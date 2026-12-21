import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H1_R1_H2_R1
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

/-! Shared rank-seven certificate helpers. -/

namespace FangRankSevenSharedAF064F3CEFE1B891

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

def Slot.minimum (s : Slot) : ℕ × ℕ := (s.prime, s.exponent)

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

theorem slot_index_le {s : Slot} {x : ℕ × ℕ} (h : s.Fits x) :
    index x.1 x.2 ≤ s.upper := by
  obtain ⟨hp, hs, _, he⟩ := h
  cases hf : s.fixed
  · simpa [Slot.upper, hf, hs] using (index_le_limitingIndex (e := x.2) hp.one_lt)
  · simp [Slot.upper, hf, hs, he hf]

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

theorem slot_prod_upper {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) :
    (xs.map fun x => index x.1 x.2).prod ≤ (ss.map Slot.upper).prod := by
  induction h with
  | nil => simp
  | cons h₁ _ ih =>
    simp only [List.map_cons, List.prod_cons]
    refine mul_le_mul (slot_index_le h₁) ih ?_ ((index_nonneg _ _).trans (slot_index_le h₁))
    exact coordinate_prod_nonneg _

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

theorem deficient_iff_divisorSum_lt {xs : Coordinates} (hs : PrimeCoordinates xs) :
    (number xs).Deficient ↔ divisorSum xs < 2 * number xs := by
  rw [divisorSum_eq hs, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  unfold Nat.Deficient
  omega

theorem slot_fits_split {s : Slot} {x : ℕ × ℕ} (h : s.Fits x) (hf : s.fixed = false) :
    ({s with fixed := true} : Slot).Fits x ∨ ({s with exponent := s.exponent + 1} : Slot).Fits x := by
  obtain ⟨hp, hq, he, _⟩ := h
  by_cases eq : s.exponent = x.2
  · exact Or.inl ⟨hp, hq, he, fun _ => eq⟩
  · exact Or.inr ⟨hp, hq, by dsimp; omega, by simp [hf]⟩

theorem minimum_dvd {ss : List Slot} {xs : Coordinates} (h : List.Forall₂ Slot.Fits ss xs) :
    number (ss.map Slot.minimum) ∣ number xs := by
  induction h with
  | nil => exact dvd_rfl
  | @cons s x ss xs hfit _ ih =>
    simp only [List.map_cons, number_cons, Slot.minimum, hfit.2.1]
    exact Nat.mul_dvd_mul (pow_dvd_pow _ hfit.2.2.1) ih

theorem exists_fit_of_mem {s : Slot} {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) (hm : s ∈ ss) : ∃ x ∈ xs, s.Fits x := by
  induction h with
  | nil => simp at hm
  | @cons t x ts xs hfit ht ih =>
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨x, by simp, hfit⟩
    · obtain ⟨y, hy, hsy⟩ := ih hm
      exact ⟨y, List.mem_cons_of_mem _ hy, hsy⟩

theorem minimum_valid {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) (hxs : PrimeCoordinates xs) :
    PrimeCoordinates (ss.map Slot.minimum) := by
  induction h with
  | nil => simp [PrimeCoordinates]
  | @cons s x ss xs hfit ht ih =>
    obtain ⟨hp, hpw⟩ := hxs
    obtain ⟨horder, htail⟩ := List.pairwise_cons.mp hpw
    obtain ⟨htp, htw⟩ := ih ⟨fun y hy => hp y (List.mem_cons_of_mem _ hy), htail⟩
    constructor
    · simp only [List.map_cons, List.mem_cons, forall_eq_or_imp]
      exact ⟨by simpa only [Slot.minimum, hfit.2.1] using hfit.1, htp⟩
    · simp only [List.map_cons, List.pairwise_cons]
      refine ⟨?_, htw⟩
      intro y hy
      obtain ⟨t, htmem, rfl⟩ := List.mem_map.mp hy
      obtain ⟨z, hzmem, hzfit⟩ := exists_fit_of_mem ht htmem
      simpa only [Slot.minimum, hfit.2.1, hzfit.2.1] using horder z hzmem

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

def Box.minimum (b : Box) : Coordinates := b.slots.map Slot.minimum

def Box.upper (b : Box) : ℚ := (b.slots.map Slot.upper).prod * tailUpper b.next b.remaining

def Slot.upperNum (s : Slot) : ℕ :=
  if s.fixed then powerSum s.prime s.exponent else s.prime

def Slot.upperDen (s : Slot) : ℕ :=
  if s.fixed then s.prime ^ s.exponent else s.prime - 1

def tailNum : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, r + 1 => p * tailNum (p + 2) r

def tailDen : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, r + 1 => (p - 1) * tailDen (p + 2) r

def Box.upperNum (b : Box) : ℕ := (b.slots.map Slot.upperNum).prod * tailNum b.next b.remaining

def Box.upperDen (b : Box) : ℕ := (b.slots.map Slot.upperDen).prod * tailDen b.next b.remaining

theorem Slot.upper_eq (s : Slot) (hp : 1 < s.prime) :
    s.upper = (s.upperNum : ℚ) / (s.upperDen : ℚ) := by
  cases hs : s.fixed
  · have h : 1 ≤ s.prime := by omega
    simp [Slot.upper, Slot.upperNum, Slot.upperDen, hs, limitingIndex, Nat.cast_sub h]
  · simp [Slot.upper, Slot.upperNum, Slot.upperDen, hs, index]

theorem slot_upper_eq {ss : List Slot} (h : ∀ s ∈ ss, 1 < s.prime) :
    (ss.map Slot.upper).prod = ((ss.map Slot.upperNum).prod : ℚ) /
      ((ss.map Slot.upperDen).prod : ℚ) := by
  induction ss with
  | nil => simp
  | cons s ss ih =>
    simp only [List.map_cons, List.prod_cons, Nat.cast_mul]
    rw [s.upper_eq (h s (by simp)), ih (fun t ht => h t (by simp [ht])), div_mul_div_comm]

theorem Slot.upperDen_pos (s : Slot) (hp : 1 < s.prime) : 0 < s.upperDen := by
  unfold Slot.upperDen
  split
  · exact pow_pos (by omega) _
  · omega

theorem slot_den_pos {ss : List Slot} (h : ∀ s ∈ ss, 1 < s.prime) :
    0 < (ss.map Slot.upperDen).prod := by
  induction ss with
  | nil => decide
  | cons s ss ih =>
    exact Nat.mul_pos (s.upperDen_pos (h s (by simp))) (ih (fun t ht => h t (by simp [ht])))

theorem primeCoordinates_left {xs ys : Coordinates} (h : PrimeCoordinates (xs ++ ys)) :
    PrimeCoordinates xs :=
  ⟨fun x hx => h.1 x (List.mem_append_left _ hx), (List.pairwise_append.mp h.2).1⟩

theorem close_at_nondeficient_minimum {b : Box}
    (hnondef : 2 * number b.minimum ≤ divisorSum b.minimum)
    (hpoint : ¬ (number b.minimum).Abundant ∨ (number b.minimum).Pseudoperfect ∨
      ∃ d ∈ (number b.minimum).properDivisors, ¬ d.Deficient) :
    b.Closed := by
  intro xs ys ⟨hfit, _, _⟩ hvalid hw hprimitive
  have hdvd : number b.minimum ∣ number (xs ++ ys) := by
    rw [number_append]
    exact dvd_mul_of_dvd_left (minimum_dvd hfit) _
  have hmin : PrimeCoordinates b.minimum := minimum_valid hfit (primeCoordinates_left hvalid)
  have hnd : ¬ (number b.minimum).Deficient :=
    fun h => (deficient_iff_divisorSum_lt hmin).mp h |>.not_ge hnondef
  obtain hlt | heq := lt_or_eq_of_le (Nat.le_of_dvd hw.1.pos hdvd)
  · exact hnd (hprimitive _ (Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩))
  · rw [heq] at hpoint
    rcases hpoint with h | h | ⟨d, hd, h⟩
    · exact h hw.1
    · exact hw.2 h
    · exact h (hprimitive d hd)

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

theorem pseudoperfect_of_excess_list {n : ℕ} {ds : List ℕ}
    (hn : 0 < n) (hnodup : ds.Nodup) (hdivs : ∀ d ∈ ds, d ∣ n ∧ d < n)
    (hsum : ∑ d ∈ n.divisors, d = 2 * n + ds.sum) : n.Pseudoperfect := by
  have hds : ∑ d ∈ ds.toFinset, d = ds.sum := by
    clear hsum hdivs
    induction ds with
    | nil => simp
    | cons d ds ih =>
      obtain ⟨hd, hnd⟩ := List.nodup_cons.mp hnodup
      have hd' : d ∉ ds.toFinset := by simpa using hd
      rw [List.toFinset_cons, sum_insert hd', List.sum_cons, ih hnd]
  have hsub : ds.toFinset ⊆ n.properDivisors := by
    intro d hd
    exact Nat.mem_properDivisors.mpr (hdivs d (List.mem_toFinset.mp hd))
  refine ⟨hn, n.properDivisors \ ds.toFinset, sdiff_subset, ?_⟩
  have hdiff := sum_sdiff (f := fun d : ℕ => d) hsub
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self] at hsum
  omega

theorem close_minimum_eq_two {b : Box}
    (h : divisorSum b.minimum = 2 * number b.minimum) : b.Closed := by
  intro xs ys hmatch hvalid hw hproper
  have hv : PrimeCoordinates b.minimum := minimum_valid hmatch.1 (primeCoordinates_left hvalid)
  have hp : ¬ (number b.minimum).Abundant := by
    rw [Nat.abundant_iff_sum_divisors, ← divisorSum_eq hv, h]
    exact lt_irrefl _
  exact close_at_nondeficient_minimum h.ge (Or.inl hp) xs ys hmatch hvalid hw hproper

theorem close_minimum_witness {b : Box} {ds : List ℕ}
    (hnodup : ds.Nodup) (hdivs : ∀ d ∈ ds, d ∣ number b.minimum ∧ d < number b.minimum)
    (hsum : divisorSum b.minimum = 2 * number b.minimum + ds.sum) : b.Closed := by
  intro xs ys hmatch hvalid hw hproper
  have hv : PrimeCoordinates b.minimum := minimum_valid hmatch.1 (primeCoordinates_left hvalid)
  have hnondef : 2 * number b.minimum ≤ divisorSum b.minimum := by omega
  have h : (number b.minimum).Pseudoperfect := pseudoperfect_of_excess_list
    (number_pos hv.1) hnodup hdivs (divisorSum_eq hv ▸ hsum)
  exact close_at_nondeficient_minimum hnondef (Or.inr (Or.inl h)) xs ys hmatch hvalid hw hproper

theorem close_minimum_has_nondeficient_divisor {b : Box} {d : ℕ}
    (hnondef : 2 * number b.minimum ≤ divisorSum b.minimum)
    (hdvd : d ∣ number b.minimum) (hdlt : d < number b.minimum) (hd : ¬ d.Deficient) :
    b.Closed :=
  close_at_nondeficient_minimum hnondef (Or.inr (Or.inr
    ⟨d, Nat.mem_properDivisors.mpr ⟨hdvd, hdlt⟩, hd⟩))

theorem forall₂_slot_split {ss : List Slot} {xs : Coordinates} {i : ℕ} {s : Slot}
    (h : List.Forall₂ Slot.Fits ss xs) (hi : ss[i]? = some s) (hf : s.fixed = false) :
    List.Forall₂ Slot.Fits (ss.set i {s with fixed := true}) xs ∨
    List.Forall₂ Slot.Fits (ss.set i {s with exponent := s.exponent + 1}) xs := by
  induction h generalizing i with
  | nil => simp at hi
  | @cons t x ss xs hfit _ ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst t
      rcases slot_fits_split hfit hf with h | h
      · exact Or.inl (.cons h (by assumption))
      · exact Or.inr (.cons h (by assumption))
    | succ i =>
      simp only [List.getElem?_cons_succ] at hi
      rcases ih hi with h | h
      · exact Or.inl (.cons hfit h)
      · exact Or.inr (.cons hfit h)

theorem number_gt_one_of_tail {p : ℕ} {ys : Coordinates} (h : TailFits p ys)
    (hne : ys ≠ []) : 1 < number ys := by
  induction ys generalizing p with
  | nil => contradiction
  | cons y ys ih =>
    obtain ⟨q, e⟩ := y
    obtain ⟨_, hq, hprime, _, he, ht⟩ := h
    have hpow : 1 < q ^ e := one_lt_pow₀ (by omega) he.ne'
    rw [number_cons]
    change 1 < q ^ e * number ys
    by_cases hnil : ys = []
    · simpa [hnil, number] using hpow
    · exact hpow.trans_le (Nat.le_mul_of_pos_right _ (ih ht hnil).pos)

theorem close_minimum_with_tail {b : Box} (hr : 0 < b.remaining)
    (hnondef : 2 * number b.minimum ≤ divisorSum b.minimum) : b.Closed := by
  intro xs ys ⟨hfit, htail, hylen⟩ hvalid hw hprimitive
  have hne : ys ≠ [] := by
    rintro rfl
    simp at hylen
    omega
  have hlarge := number_gt_one_of_tail htail hne
  have hxs : 0 < number xs := number_pos (primeCoordinates_left hvalid).1
  have hdvd := minimum_dvd hfit
  have hlt : number b.minimum < number (xs ++ ys) := by
    rw [number_append]
    exact (Nat.le_of_dvd hxs hdvd).trans_lt (by
      simpa using (Nat.mul_lt_mul_of_pos_left hlarge hxs))
  have hmem : number b.minimum ∈ (number (xs ++ ys)).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨by
      rw [number_append]
      exact dvd_mul_of_dvd_left hdvd _, hlt⟩
  have hv : PrimeCoordinates b.minimum := minimum_valid hfit (primeCoordinates_left hvalid)
  exact (deficient_iff_divisorSum_lt hv).mp (hprimitive _ hmem) |>.not_ge hnondef

def decrement : Coordinates → ℕ → Coordinates
  | [], _ => []
  | (p, e) :: xs, 0 => (p, e - 1) :: xs
  | x :: xs, i + 1 => x :: decrement xs i

theorem decrement_primes (xs : Coordinates) (i : ℕ) :
    (decrement xs i).map Prod.fst = xs.map Prod.fst := by
  induction xs generalizing i with
  | nil => simp [decrement]
  | cons x xs ih =>
    rcases x with ⟨p, e⟩
    cases i with
    | zero => rfl
    | succ i => simp [decrement, ih i]

theorem decrement_coordinates {xs : Coordinates} (h : PrimeCoordinates xs) (i : ℕ) :
    PrimeCoordinates (decrement xs i) := by
  have hprime (ls : Coordinates) :
      (∀ x ∈ ls, Nat.Prime x.1) ↔ ∀ p ∈ ls.map Prod.fst, Nat.Prime p := by simp
  have hordered (ls : Coordinates) :
      ls.Pairwise (fun x y => x.1 < y.1) ↔ (ls.map Prod.fst).Pairwise (· < ·) :=
    List.pairwise_map.symm
  rw [PrimeCoordinates, hprime, hordered, decrement_primes]
  exact ⟨(hprime xs).mp h.1, (hordered xs).mp h.2⟩

theorem decrement_dvd (xs : Coordinates) (i : ℕ) :
    number (decrement xs i) ∣ number xs := by
  induction xs generalizing i with
  | nil => simp [decrement]
  | cons x xs ih =>
    rcases x with ⟨p, e⟩
    cases i with
    | zero =>
      simp only [decrement, number_cons]
      exact Nat.mul_dvd_mul (pow_dvd_pow p (Nat.sub_le e 1)) dvd_rfl
    | succ i =>
      exact Nat.mul_dvd_mul dvd_rfl (ih i)

theorem close_minimum_decrement {b : Box} {i : ℕ}
    (hnondef : 2 * number b.minimum ≤ divisorSum b.minimum)
    (hlt : number (decrement b.minimum i) < number b.minimum)
    (hdec : 2 * number (decrement b.minimum i) ≤ divisorSum (decrement b.minimum i)) :
    b.Closed := by
  intro xs ys hfit hvalid hw hprim
  have hv : PrimeCoordinates b.minimum := minimum_valid hfit.1 (primeCoordinates_left hvalid)
  have hd : ¬ (number (decrement b.minimum i)).Deficient :=
    fun h => (deficient_iff_divisorSum_lt (decrement_coordinates hv i)).mp h |>.not_ge hdec
  exact close_minimum_has_nondeficient_divisor hnondef (decrement_dvd b.minimum i)
    hlt hd xs ys hfit hvalid hw hprim

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def witnessOk (n s : ℕ) (ds : List ℕ) : Bool :=
  ds.all (fun d => decide (d ∣ n ∧ d < n)) && tightlySorted ds && decide (s = 2 * n + ds.sum)

theorem witnessOk_closes {b : Box} {ds : List ℕ}
    (h : witnessOk (number b.minimum) (divisorSum b.minimum) ds = true) :
    b.Closed := by
  simp only [witnessOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact close_minimum_witness (tightlySorted_nodup h.1.2) (by simpa using h.1.1) h.2

def decrementOk (fs : Coordinates) (i : ℕ) : Bool :=
  let ds := decrement fs i
  decide (number ds < number fs ∧ 2 * number ds ≤ divisorSum ds)

def minimumOk (witness : ℕ → List ℕ) (b : Box) : Bool :=
  let n := number b.minimum
  let s := divisorSum b.minimum
  decide (0 < b.remaining) || decide (s = 2 * n) ||
    (List.range b.slots.length).any (decrementOk b.minimum) || witnessOk n s (witness n)

theorem minimumOk_closes {witness : ℕ → List ℕ} {b : Box}
    (hnondef : 2 * number b.minimum ≤ divisorSum b.minimum)
    (h : minimumOk witness b = true) : b.Closed := by
  simp only [minimumOk, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at h
  rcases h with ((h | h) | h) | h
  · exact close_minimum_with_tail h hnondef
  · exact close_minimum_eq_two h
  · obtain ⟨i, _, hi⟩ := h
    simp only [decrementOk, decide_eq_true_eq] at hi
    exact close_minimum_decrement hnondef hi.1 hi.2
  · exact witnessOk_closes h

def slotEqual (a b : Slot) : Bool :=
  decide ((a.prime, a.exponent, a.fixed) = (b.prime, b.exponent, b.fixed))

theorem slotEqual_iff_eq (a b : Slot) : slotEqual a b = true ↔ a = b := by
  cases a; cases b; simp [slotEqual, Slot.mk.injEq]

def slotsEqual : List Slot → List Slot → Bool
  | [], [] => true
  | a :: as, b :: bs => slotEqual a b && slotsEqual as bs
  | _, _ => false

theorem slotsEqual_iff_eq (as bs : List Slot) : slotsEqual as bs = true ↔ as = bs := by
  induction as generalizing bs <;> cases bs <;>
    simp [slotsEqual, slotEqual_iff_eq, *]

def boxEqual (a b : Box) : Bool :=
  slotsEqual a.slots b.slots && decide (a.next = b.next) && decide (a.remaining = b.remaining)

theorem boxEqual_iff_eq (a b : Box) : boxEqual a b = true ↔ a = b := by
  cases a; cases b; simp [boxEqual, slotsEqual_iff_eq, Box.mk.injEq, and_assoc]

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def Box.ClosedBelow (b : Box) (B : ℕ) : Prop :=
  ∀ xs ys, b.Matches xs ys → PrimeCoordinates (xs ++ ys) →
    number (xs ++ ys) < B → (number (xs ++ ys)).Weird →
    (∀ d ∈ (number (xs ++ ys)).properDivisors, d.Deficient) → False

theorem closedBelow_of_closed {b : Box} (h : b.Closed) (B : ℕ) : b.ClosedBelow B :=
  fun xs ys hm hv _ hw hp => h xs ys hm hv hw hp

theorem closeBelow_split_slot {b : Box} {B i : ℕ} {s : Slot}
    (hi : b.slots[i]? = some s) (hf : s.fixed = false)
    (h₁ : ({b with slots := b.slots.set i {s with fixed := true}} : Box).ClosedBelow B)
    (h₂ : ({b with slots := b.slots.set i {s with exponent := s.exponent + 1}} : Box).ClosedBelow B) :
    b.ClosedBelow B := by
  intro xs ys ⟨hf₂, ht, hr⟩ hp hlt hw hprim
  rcases forall₂_slot_split hf₂ hi hf with h | h
  · exact h₁ xs ys ⟨h, ht, hr⟩ hp hlt hw hprim
  · exact h₂ xs ys ⟨h, ht, hr⟩ hp hlt hw hprim

theorem closeBelow_split_next {ss : List Slot} {B p r : ℕ} (hodd : Odd p)
    (hskip : (⟨ss, p + 2, r + 1⟩ : Box).ClosedBelow B)
    (htake : p.Prime → (⟨ss ++ [⟨p, 1, false⟩], p + 2, r⟩ : Box).ClosedBelow B) :
    (⟨ss, p, r + 1⟩ : Box).ClosedBelow B := by
  intro xs ys ⟨hx, hy, hlen⟩ hcoord hlt hw hprim
  cases ys with
  | nil => simp at hlen
  | cons y ys =>
    obtain ⟨q, e⟩ := y
    obtain ⟨hpq, hqlo, hq, hqodd, he, ht⟩ := hy
    change p ≤ q at hpq
    by_cases heq : q = p
    · subst q
      have hfit : Slot.Fits ⟨p, 1, false⟩ (p, e) := ⟨hq, rfl, he, by simp⟩
      have eq : xs ++ (p, e) :: ys = (xs ++ [(p, e)]) ++ ys := by simp [List.append_assoc]
      rw [eq] at hcoord hlt hw hprim
      exact htake hq (xs ++ [(p, e)]) ys
        ⟨List.rel_append hx (.cons hfit .nil), ht, by simpa using hlen⟩ hcoord hlt hw hprim
    · have hqmin : p + 2 ≤ q := by
        obtain ⟨a, ha⟩ := hodd
        obtain ⟨b, hb⟩ := hqodd
        omega
      exact hskip xs ((q, e) :: ys) ⟨hx, ⟨hqmin, hqlo, hq, hqodd, he, ht⟩, hlen⟩
        hcoord hlt hw hprim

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

theorem number_ge_floor_product {ps : List ℕ} {xs : Coordinates}
    (hr : RankFloor ps xs) (hlen : ps.length ≤ xs.length)
    (hp : ∀ x ∈ xs, x.1.Prime ∧ 0 < x.2) : ps.prod ≤ number xs := by
  induction ps generalizing xs with
  | nil => exact number_pos (fun x hx => (hp x hx).1)
  | cons p ps ih =>
    cases xs with
    | nil => simp at hlen
    | cons x xs =>
      obtain ⟨q, e⟩ := x
      obtain ⟨hle, ht⟩ := hr
      obtain ⟨hq, he⟩ := hp (q, e) (by simp)
      have hpq : p ≤ q ^ e := hle.trans (by
        simpa using Nat.pow_le_pow_right hq.pos (show 1 ≤ e by omega))
      exact Nat.mul_le_mul hpq
        (ih ht (by simpa using hlen) (fun y hy => hp y (List.mem_cons_of_mem _ hy)))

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

theorem squarefreeExcess {m q s : ℕ} (hq : q.Prime) (hfresh : ¬ q ∣ m)
    (hs : (∑ d ∈ m.divisors, d) = s) (hdef : s ≤ 2 * m) :
    (∑ d ∈ (m * q).divisors, d) + (2 * m - s) * q = 2 * (m * q) + s := by
  have hc : m.Coprime q := (hq.coprime_iff_not_dvd.mpr hfresh).symm
  have hqsum : (∑ d ∈ q.divisors, d) = 1 + q := by
    rw [hq.divisors]
    simp [hq.ne_one.symm]
  have hadd := congrArg (· * q) (Nat.sub_add_cancel hdef)
  rw [Nat.add_mul, Nat.mul_assoc] at hadd
  rw [hc.sum_divisors_mul, hs, hqsum, Nat.mul_add, Nat.mul_one]
  omega

theorem squarefreePseudoperfectOfSubset {m q s h : ℕ} (hq : q.Prime) (hfresh : ¬ q ∣ m)
    (hs : (∑ d ∈ m.divisors, d) = s) (hdef : s ≤ 2 * m)
    (hh : h = 0 ∨ h ∈ m.properDivisors) {t : Finset ℕ} (ht : t ⊆ m.divisors)
    (htsum : (∑ d ∈ t, d) + (2 * m - s + h) * q = s) :
    (m * q).Pseudoperfect := by
  have hm : 0 < m := Nat.pos_of_ne_zero (fun hm => hfresh (hm ▸ dvd_zero q))
  have hmq : 0 < m * q := Nat.mul_pos hm hq.pos
  have hltmq : m < m * q := by simpa using Nat.mul_lt_mul_of_pos_left hq.one_lt hm
  have heq := squarefreeExcess hq hfresh hs hdef
  rw [Nat.add_mul] at htsum
  have hbase : t ⊆ (m * q).properDivisors := by
    intro d hd
    have hdvd := (Nat.mem_divisors.mp (ht hd)).1
    exact Nat.mem_properDivisors.mpr
      ⟨hdvd.trans (dvd_mul_right m q),
        (Nat.le_of_dvd hm hdvd).trans_lt hltmq⟩
  suffices hex : ∃ u ⊆ (m * q).properDivisors, ∑ d ∈ u, d = (∑ d ∈ t, d) + h * q by
    obtain ⟨u, hu, hus⟩ := hex
    refine ⟨hmq, (m * q).properDivisors \ u, Finset.sdiff_subset, ?_⟩
    have hc := Finset.sum_sdiff (f := fun d : ℕ => d) hu
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self] at heq
    omega
  rcases hh with rfl | hh
  · exact ⟨t, hbase, by simp⟩
  · obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp hh
    have hmem : h * q ∈ (m * q).properDivisors := Nat.mem_properDivisors.mpr
      ⟨Nat.mul_dvd_mul_right hdiv q, Nat.mul_lt_mul_of_pos_right hlt hq.pos⟩
    have hnot : h * q ∉ t := fun htq =>
      hfresh ((dvd_mul_left q h).trans (Nat.mem_divisors.mp (ht htq)).1)
    refine ⟨insert (h * q) t, Finset.insert_subset hmem hbase, ?_⟩
    rw [Finset.sum_insert hnot, Nat.add_comm]

theorem squarefreePseudoperfectOfInterval {m q s h a b : ℕ} (hq : q.Prime)
    (hfresh : ¬ q ∣ m) (hs : (∑ d ∈ m.divisors, d) = s) (hdef : s ≤ 2 * m)
    (hh : h = 0 ∨ h ∈ m.properDivisors)
    (hcover : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ m.divisors, ∑ d ∈ t, d = x)
    (hlo : a + (2 * m - s + h) * q ≤ s)
    (hhi : s ≤ b + (2 * m - s + h) * q) : (m * q).Pseudoperfect := by
  obtain ⟨t, ht, hsum⟩ := hcover (s - (2 * m - s + h) * q) (by omega) (by omega)
  exact squarefreePseudoperfectOfSubset hq hfresh hs hdef hh ht (by omega)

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

theorem squarefreePseudoperfectOfProperInterval {m q s h a b c : ℕ} (hq : q.Prime)
    (hfresh : ¬ q ∣ m) (hs : (∑ d ∈ m.divisors, d) = s) (hdef : s ≤ 2 * m)
    (hh : h = 0 ∨ h ∈ m.properDivisors) (hc : c = 0 ∨ c = m)
    (hcover : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ m.properDivisors, ∑ d ∈ t, d = x)
    (hlo : a + c + (2 * m - s + h) * q ≤ s)
    (hhi : s ≤ b + c + (2 * m - s + h) * q) : (m * q).Pseudoperfect := by
  refine squarefreePseudoperfectOfInterval hq hfresh hs hdef hh ?_ hlo hhi
  intro x hx hy
  have hm : m ≠ 0 := fun hm => hfresh (hm ▸ dvd_zero q)
  obtain ⟨t, ht, hsum⟩ := hcover (x - c) (by omega) (by omega)
  have hbase : t ⊆ m.divisors := fun d hd =>
    Nat.mem_divisors.mpr ⟨(Nat.mem_properDivisors.mp (ht hd)).1, hm⟩
  rcases hc with hz | he
  · subst c
    exact ⟨t, hbase, by simpa using hsum⟩
  · subst c
    have hnot : m ∉ t := fun h => (lt_irrefl m) (Nat.mem_properDivisors.mp (ht h)).2
    refine ⟨insert m t, Finset.insert_subset (Nat.mem_divisors.mpr ⟨dvd_rfl, hm⟩) hbase, ?_⟩
    rw [Finset.sum_insert hnot, hsum]
    omega

end OddWeirdSubproblems

namespace OddWeirdSubproblems

theorem close_squarefree_interval
    {ss : List Slot} {q next : ℕ} {m s h a b c : ℕ}
    (hm : number (ss.map Slot.minimum) = m)
    (hs : divisorSum (ss.map Slot.minimum) = s)
    (hdef : s ≤ 2 * m)
    (hh : h = 0 ∨ (h ∣ m ∧ h < m)) (hc : c = 0 ∨ c = m)
    (hcover : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ m.properDivisors, ∑ d ∈ t, d = x)
    (hlo : a + c + (2 * m - s + h) * q ≤ s)
    (hhi : s ≤ b + c + (2 * m - s + h) * q)
    (hnd : (2 * m - s) * q ≤ s) :
    (⟨ss ++ [⟨q, 1, false⟩], next, 0⟩ : Box).Closed := by
  let box : Box := ⟨ss ++ [⟨q, 1, false⟩], next, 0⟩
  intro xs ys hmatch hvalid hw hprim
  have hminimum : PrimeCoordinates box.minimum :=
    minimum_valid hmatch.1 (primeCoordinates_left hvalid)
  have hcoords : box.minimum = ss.map Slot.minimum ++ [(q, 1)] := by
    simp [box, Box.minimum, Slot.minimum]
  rw [hcoords] at hminimum
  have hq : q.Prime := hminimum.1 (q, 1) (by simp)
  have hqcop : q.Coprime m := by
    rw [← hm]
    apply Nat.coprime_list_prod_right_iff.mpr
    intro w hw
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hw
    have hyq := (List.pairwise_append.mp hminimum.2).2.2 y hy (q, 1) (by simp)
    rw [← pow_one q]
    exact Nat.coprime_pow_primes _ _ hq (hminimum.1 y (List.mem_append_left _ hy)) (Ne.symm hyq.ne)
  have hsum : ∑ d ∈ m.divisors, d = s := by
    rw [← hm, ← divisorSum_eq (primeCoordinates_left hminimum), hs]
  have hnot : ¬ q ∣ m := hq.coprime_iff_not_dvd.mp hqcop
  have hpp : (m * q).Pseudoperfect := squarefreePseudoperfectOfProperInterval hq hnot
    hsum hdef (hh.imp_right Nat.mem_properDivisors.mpr) hc hcover hlo hhi
  have hn : number box.minimum = m * q := by
    rw [hcoords, number_append, hm]
    simp [number]
  have hd : 2 * number box.minimum ≤ divisorSum box.minimum := by
    rw [divisorSum_eq (hcoords.symm ▸ hminimum), hn]
    have he := squarefreeExcess hq hnot hsum hdef
    omega
  exact close_at_nondeficient_minimum hd (Or.inr (Or.inl (hn.symm ▸ hpp)))
    xs ys hmatch hvalid hw hprim

theorem close_nondeficient_squarefree_prefix {ss : List Slot} {q next r : ℕ}
    (hr : 0 < r)
    (hnondef : 2 * number (ss.map Slot.minimum) * q ≤
      divisorSum (ss.map Slot.minimum) * (1 + q)) :
    (⟨ss ++ [⟨q, 1, false⟩], next, r⟩ : Box).Closed := by
  apply close_minimum_with_tail (b := ⟨ss ++ [({ prime := q, exponent := 1, fixed := false } : Slot)], next, r⟩) hr
  change 2 * number ((ss ++ [({ prime := q, exponent := 1, fixed := false } : Slot)]).map Slot.minimum) ≤
    divisorSum ((ss ++ [({ prime := q, exponent := 1, fixed := false } : Slot)]).map Slot.minimum)
  rw [List.map_append, number_append, divisorSum_append, ← Nat.mul_assoc]
  simpa [Slot.minimum, number, divisorSum, powerSum] using hnondef

def HeadRangeClosed (ss : List Slot) (r lo hi : ℕ) : Prop :=
  ∀ q, lo ≤ q → q < hi → q.Prime → Odd q →
    (⟨ss ++ [⟨q, 1, false⟩], q + 2, r⟩ : Box).Closed

theorem headRange_join {ss : List Slot} {r lo mid hi : ℕ}
    (h₁ : HeadRangeClosed ss r lo mid) (h₂ : HeadRangeClosed ss r mid hi) :
    HeadRangeClosed ss r lo hi := by
  intro q hqlo hqhi hp ho
  by_cases h : q < mid
  · exact h₁ q hqlo h hp ho
  · exact h₂ q (Nat.le_of_not_gt h) hqhi hp ho

theorem headRange_single {ss : List Slot} {r q : ℕ}
    (h : q.Prime → Odd q → (⟨ss ++ [⟨q, 1, false⟩], q + 2, r⟩ : Box).Closed) :
    HeadRangeClosed ss r q (q + 1) := by
  intro p hlo hhi hp ho
  have e : p = q := by omega
  subst p
  exact h hp ho

theorem headRange_squarefree {ss : List Slot} {m s h a b c lo hi : ℕ}
    (hm : number (ss.map Slot.minimum) = m)
    (hs : divisorSum (ss.map Slot.minimum) = s)
    (hdef : s ≤ 2 * m)
    (hh : h = 0 ∨ (h ∣ m ∧ h < m)) (hc : c = 0 ∨ c = m)
    (hcover : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ m.properDivisors, ∑ d ∈ t, d = x)
    (hlow : s ≤ b + c + (2 * m - s + h) * lo)
    (hhigh : a + c + (2 * m - s + h) * (hi - 1) ≤ s) :
    HeadRangeClosed ss 0 lo hi := by
  intro q hqlo hqhi _ _
  have hu : q ≤ hi - 1 := by omega
  have ha := Nat.mul_le_mul_left (2 * m - s + h) hu
  have hb := Nat.mul_le_mul_left (2 * m - s + h) hqlo
  have hc' := Nat.mul_le_mul_right q (show 2 * m - s ≤ 2 * m - s + h by omega)
  exact close_squarefree_interval hm hs hdef hh hc hcover (by omega) (by omega) (by omega)

theorem decrement_append_left {xs ys : Coordinates} {i : ℕ} (hi : i < xs.length) :
    decrement (xs ++ ys) i = decrement xs i ++ ys := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    rcases x with ⟨p, e⟩
    cases i with
    | zero => rfl
    | succ i =>
      have hi' : i < xs.length := by simpa using hi
      simp [decrement, ih hi']

theorem product_after_head (ss : List Slot) (q : ℕ) :
    number ((ss ++ [({ prime := q, exponent := 1, fixed := false } : Slot)]).map Slot.minimum)
    = number (ss.map Slot.minimum) * q := by
  rw [List.map_append, number_append]
  simp [number, Slot.minimum]

theorem headRange_decrement_nondeficient {ss : List Slot} {r lo hi i z t : ℕ}
    (hi' : i < ss.length)
    (hz : number (decrement (ss.map Slot.minimum) i) = z)
    (ht : divisorSum (decrement (ss.map Slot.minimum) i) = t)
    (hzlt : z < number (ss.map Slot.minimum))
    (hcut : (2 * z - t) * (hi - 1) ≤ t) :
    HeadRangeClosed ss r lo hi := by
  intro q _ hqhi hq _
  let b : Box := ⟨ss ++ [⟨q, 1, false⟩], q + 2, r⟩
  intro xs ys hfit hcoord hw hprim
  have hv : PrimeCoordinates b.minimum :=
    minimum_valid hfit.1 (primeCoordinates_left hcoord)
  have hminimum : b.minimum = ss.map Slot.minimum ++ [(q, 1)] := by
    simp [b, Box.minimum, Slot.minimum]
  have hcut' : 2 * (z * q) ≤ t * (1 + q) := by
    have hq' : q ≤ hi - 1 := by omega
    have h₁ := (Nat.mul_le_mul_left (2 * z - t) hq').trans hcut
    have h₂ := Nat.mul_le_mul_right q (show 2 * z ≤ 2 * z - t + t by omega)
    rw [Nat.add_mul] at h₂
    rw [← Nat.mul_assoc, Nat.mul_add]
    simp only [Nat.mul_one]
    omega
  have hdcoords : decrement b.minimum i = decrement (ss.map Slot.minimum) i ++ [(q, 1)] := by
    rw [hminimum, decrement_append_left (by simpa using hi')]
  have hdn : number (decrement b.minimum i) = z * q := by
    rw [hdcoords, number_append, hz]
    simp [number]
  have hds : divisorSum (decrement b.minimum i) = t * (1 + q) := by
    rw [hdcoords, divisorSum_append, ht]
    simp [divisorSum, powerSum]
  have hdnd : ¬ (number (decrement b.minimum i)).Deficient := by
    rw [deficient_iff_divisorSum_lt (decrement_coordinates hv i), hdn, hds]
    exact hcut'.not_gt
  have hdnlt : number (decrement b.minimum i) < number b.minimum := by
    rw [hdn, show number b.minimum = _ from product_after_head ss q]
    exact Nat.mul_lt_mul_of_pos_right hzlt hq.pos
  have hminDvd : number b.minimum ∣ number (xs ++ ys) := by
    rw [number_append]
    exact dvd_mul_of_dvd_left (minimum_dvd hfit.1) _
  have hdvd := (decrement_dvd b.minimum i).trans hminDvd
  have hlt := hdnlt.trans_le (Nat.le_of_dvd hw.1.pos hminDvd)
  exact hdnd (hprim _ (Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩))

end OddWeirdSubproblems

namespace OddWeirdSubproblems

theorem closeBelow_jump_next {ss : List Slot} {B p stop r : ℕ}
    (hskip : (⟨ss, stop, r + 1⟩ : Box).ClosedBelow B)
    (htake : ∀ q, p ≤ q → q < stop → q.Prime → Odd q →
      (⟨ss ++ [⟨q, 1, false⟩], q + 2, r⟩ : Box).ClosedBelow B) :
    (⟨ss, p, r + 1⟩ : Box).ClosedBelow B := by
  intro xs ys ⟨hx, hy, hlen⟩ hcoord hsize hw hprim
  cases ys with
  | nil => simp at hlen
  | cons y ys =>
    obtain ⟨q, e⟩ := y
    obtain ⟨hpq, hqlo, hq, hqodd, he, ht⟩ := hy
    by_cases hqcut : q < stop
    · have hfit : Slot.Fits ⟨q, 1, false⟩ (q, e) := ⟨hq, rfl, he, by simp⟩
      have hsplit : xs ++ (q, e) :: ys = (xs ++ [(q, e)]) ++ ys := by simp [List.append_assoc]
      rw [hsplit] at hcoord hsize hw hprim
      exact htake q hpq hqcut hq hqodd (xs ++ [(q, e)]) ys
        ⟨List.rel_append hx (.cons hfit .nil), ht, by simpa using hlen⟩ hcoord hsize hw hprim
    · exact hskip xs ((q, e) :: ys)
        ⟨hx, ⟨Nat.le_of_not_gt hqcut, hqlo, hq, hqodd, he, ht⟩, hlen⟩ hcoord hsize hw hprim

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def hasOddFactor (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, d =>
    if n < d * d then false
    else if n % d = 0 then true
    else hasOddFactor n fuel (d + 2)

theorem hasOddFactor_false_of_prime {n : ℕ} (hp : n.Prime) (fuel d : ℕ)
    (hd : 2 ≤ d) : hasOddFactor n fuel d = false := by
  induction fuel generalizing d with
  | zero => rfl
  | succ fuel ih =>
    rw [hasOddFactor]
    split
    · rfl
    · next h =>
      have hlt : d < n := by
        have h₂ := Nat.mul_le_mul_right d hd
        omega
      have hmod : n % d ≠ 0 := by
        intro hmod
        rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hmod) with h₁ | hn
        · omega
        · omega
      exact (if_neg hmod).trans (ih (d + 2) (by omega))

def mayBeOddPrime (n : ℕ) : Bool := !hasOddFactor n n 3

theorem mayBeOddPrime_of_prime {n : ℕ} (hp : n.Prime) : mayBeOddPrime n = true := by
  simp [mayBeOddPrime, hasOddFactor_false_of_prime hp]

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def firstAllowedOdd (p : ℕ) : ℕ → ℕ
  | 0 => p
  | fuel + 1 => if mayBeOddPrime p then p else firstAllowedOdd (p + 2) fuel

theorem firstAllowedOdd_ge (p fuel : ℕ) : p ≤ firstAllowedOdd p fuel := by
  induction fuel generalizing p with
  | zero => rfl
  | succ fuel ih =>
    rw [firstAllowedOdd]
    split
    · rfl
    · exact (Nat.le_add_right _ _).trans (ih _)

theorem firstAllowedOdd_odd {p : ℕ} (hp : Odd p) (fuel : ℕ) : Odd (firstAllowedOdd p fuel) := by
  induction fuel generalizing p with
  | zero => exact hp
  | succ fuel ih =>
    rw [firstAllowedOdd]
    split
    · exact hp
    · exact ih (by obtain ⟨k, hk⟩ := hp; exact ⟨k + 1, by omega⟩)

theorem firstAllowedOdd_le_prime {p q : ℕ} (hp : Odd p) (hq : Odd q)
    (hprime : q.Prime) (hle : p ≤ q) (fuel : ℕ) : firstAllowedOdd p fuel ≤ q := by
  induction fuel generalizing p with
  | zero => exact hle
  | succ fuel ih =>
    rw [firstAllowedOdd]
    split
    · exact hle
    · next h =>
      have hneq : p ≠ q := by
        intro he
        subst q
        exact h (mayBeOddPrime_of_prime hprime)
      obtain ⟨a, ha⟩ := hp
      obtain ⟨b, hb⟩ := hq
      exact ih ⟨a + 1, by omega⟩ (by omega)

def tailPrimeFloor (p : ℕ) : ℕ → List ℕ
  | 0 => []
  | r + 1 =>
    let q := firstAllowedOdd p 32
    q :: tailPrimeFloor (q + 2) r

theorem tailPrimeFloor_length (p r : ℕ) : (tailPrimeFloor p r).length = r := by
  induction r generalizing p with
  | zero => rfl
  | succ r ih => simp only [tailPrimeFloor, List.length_cons, ih]

theorem tailPrimeFloor_gt_one {p : ℕ} (hp : 1 < p) (r : ℕ) :
    ∀ q ∈ tailPrimeFloor p r, 1 < q := by
  induction r generalizing p with
  | zero => simp [tailPrimeFloor]
  | succ r ih =>
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hp.trans_le (firstAllowedOdd_ge _ _)
    · apply ih (hp.trans_le ((firstAllowedOdd_ge _ _).trans (Nat.le_add_right _ _))) _ hq

theorem tailPrimeFloor_correct {p : ℕ} (hp : Odd p) {xs : Coordinates} (ht : TailFits p xs)
    (r : ℕ) : RankFloor (tailPrimeFloor p r) xs := by
  induction r generalizing p xs with
  | zero => trivial
  | succ r ih =>
    cases xs with
    | nil => trivial
    | cons x xs =>
      obtain ⟨q, e⟩ := x
      obtain ⟨hlo, _, hprime, hodd, _, ht'⟩ := ht
      have hfirst := firstAllowedOdd_le_prime hp hodd hprime hlo 32
      have hodd' : Odd (firstAllowedOdd p 32 + 2) := by
        obtain ⟨k, hk⟩ := firstAllowedOdd_odd hp 32
        exact ⟨k + 1, by omega⟩
      exact ⟨hfirst, ih hodd' (tailFits_weaken (by omega) ht')⟩

private theorem tailFits_prime_pos {p : ℕ} {xs : Coordinates} (ht : TailFits p xs) :
    ∀ x ∈ xs, x.1.Prime ∧ 0 < x.2 := by
  induction xs generalizing p with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨q, e⟩ := x
    obtain ⟨_, _, hq, _, he, htail⟩ := ht
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨hq, he⟩
    · exact ih htail y hy

theorem tailPrimeFloor_product_le {p : ℕ} (hp : Odd p) {xs : Coordinates} (ht : TailFits p xs)
    {r : ℕ} (hr : r ≤ xs.length) : (tailPrimeFloor p r).prod ≤ number xs := by
  exact number_ge_floor_product (tailPrimeFloor_correct hp ht _)
    (by simpa only [tailPrimeFloor_length] using hr) (tailFits_prime_pos ht)

theorem closeBelow_of_ranked_minimum_ge {b : Box} {B : ℕ} (hodd : Odd b.next)
    (hB : B ≤ number b.minimum * (tailPrimeFloor b.next b.remaining).prod) : b.ClosedBelow B := by
  intro xs ys ⟨hf, ht, hy⟩ hcoord hlt _ _
  have hx := Nat.le_of_dvd (number_pos (primeCoordinates_left hcoord).1) (minimum_dvd hf)
  have hy' := tailPrimeFloor_product_le hodd ht hy.ge
  rw [number_append] at hlt
  exact hlt.not_ge (hB.trans (Nat.mul_le_mul hx hy'))

def rankedUpperNum (b : Box) : ℕ :=
  (b.slots.map Slot.upperNum).prod * (tailPrimeFloor b.next b.remaining).prod

def rankedUpperDen (b : Box) : ℕ :=
  (b.slots.map Slot.upperDen).prod * ((tailPrimeFloor b.next b.remaining).map (· - 1)).prod

private theorem ranked_indices_eq {ps : List ℕ} (h : ∀ p ∈ ps, 1 < p) :
    (ps.map limitingIndex).prod = (ps.prod : ℚ) / (((ps.map (· - 1)).prod : ℕ) : ℚ) := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have hp : 1 ≤ p := (h p (by simp)).le.trans (by omega)
    simp only [List.map_cons, List.prod_cons, Nat.cast_mul]
    rw [ih (fun q hq => h q (by simp [hq])), ← div_mul_div_comm, limitingIndex, Nat.cast_sub hp]
    simp

private theorem ranked_floor_den_pos {ps : List ℕ} (h : ∀ p ∈ ps, 1 < p) :
    0 < (ps.map (· - 1)).prod := by
  induction ps with
  | nil => decide
  | cons p ps ih =>
    have hp := h p (by simp)
    exact Nat.mul_pos (by omega : 0 < p - 1) (ih (fun q hq => h q (by simp [hq])))

theorem close_of_ranked_upper {b : Box} (hnext : 1 < b.next) (hodd : Odd b.next)
    (hbound : rankedUpperNum b ≤ 2 * rankedUpperDen b) : b.Closed := by
  intro xs ys ⟨hslots, htail, hlen⟩ hvalid hw _
  let ps := tailPrimeFloor b.next b.remaining
  have hp : ∀ q ∈ ps, 1 < q := tailPrimeFloor_gt_one hnext _
  have hslot (s : Slot) (hs : s ∈ b.slots) : 1 < s.prime := by
    obtain ⟨x, _, hx⟩ := exists_fit_of_mem hslots hs
    rw [hx.2.1]
    exact hx.1.one_lt
  have hden : 0 < rankedUpperDen b := Nat.mul_pos (slot_den_pos hslot) (ranked_floor_den_pos hp)
  have hupper : (b.slots.map Slot.upper).prod * (ps.map limitingIndex).prod ≤ 2 := by
    rw [slot_upper_eq hslot, ranked_indices_eq hp, div_mul_div_comm, ← Nat.cast_mul, ← Nat.cast_mul]
    change (rankedUpperNum b : ℚ) / (rankedUpperDen b : ℚ) ≤ 2
    rw [div_le_iff₀ (by exact_mod_cast hden)]
    exact_mod_cast hbound
  have hrat := floorIndex_upper (tailPrimeFloor_correct hodd htail b.remaining)
    (by simpa only [tailPrimeFloor_length] using hlen.le) hp
  have hle : ((xs ++ ys).map (fun x => index x.1 x.2)).prod ≤ 2 := by
    rw [List.map_append, List.prod_append]
    exact (mul_le_mul (slot_prod_upper hslots) hrat (coordinate_prod_nonneg _)
      ((coordinate_prod_nonneg _).trans (slot_prod_upper hslots))).trans hupper
  rw [coordinate_index_eq, divisorSum_eq hvalid, ← Nat.abundancyIndex] at hle
  exact (Nat.abundant_iff_two_lt_abundancyIndex.mp hw.1).not_ge hle

end OddWeirdSubproblems

namespace OddWeirdSubproblems

theorem closeBelow_fix_slot_of_size {b : Box} {B i : ℕ} {s : Slot}
    (hi : b.slots[i]? = some s) (hf : s.fixed = false) (hodd : Odd b.next)
    (hB : B ≤ number ({b with slots := b.slots.set i {s with exponent := s.exponent + 1}} : Box).minimum *
      (tailPrimeFloor b.next b.remaining).prod)
    (hfixed : ({b with slots := b.slots.set i {s with fixed := true}} : Box).ClosedBelow B) :
    b.ClosedBelow B :=
  closeBelow_split_slot hi hf hfixed (closeBelow_of_ranked_minimum_ge hodd hB)

def sizeFixedSlot (B : ℕ) (b : Box) : Option (ℕ × Slot) :=
  let floor := (tailPrimeFloor b.next b.remaining).prod
  ((List.range b.slots.length).filterMap fun i => b.slots[i]?.map fun s => (i, s)).find?
    fun (i, s) => !s.fixed &&
      decide (B ≤ number ({b with slots := b.slots.set i {s with exponent := s.exponent + 1}} : Box).minimum * floor)

theorem sizeFixedSlot_closes {B i : ℕ} {b : Box} {s : Slot}
    (h : sizeFixedSlot B b = some (i, s)) (hodd : Odd b.next)
    (hfixed : ({b with slots := b.slots.set i {s with fixed := true}} : Box).ClosedBelow B) :
    b.ClosedBelow B := by
  unfold sizeFixedSlot at h
  have hmem := List.find?_some h
  have hprune := List.mem_of_find?_eq_some h
  obtain ⟨j, _, hslot⟩ := List.mem_filterMap.mp hprune
  obtain ⟨u, hu, he⟩ := Option.map_eq_some_iff.mp hslot
  cases he
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hmem
  exact closeBelow_fix_slot_of_size hu hmem.1 hodd hmem.2 hfixed

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def exponentBudget (B : ℕ) (b : Box) : ℕ :=
  (B - 1) / (number b.minimum * (tailPrimeFloor b.next b.remaining).prod)

private def floorSlot (p : ℕ) : Slot := ⟨p, 1, false⟩

def exponentCapSlot (R : ℕ) (s : Slot) : ℕ × ℕ :=
  (s.prime, if s.fixed then s.exponent else s.exponent + Nat.log s.prime R)

def exponentCapSlots (b : Box) : List Slot :=
  b.slots ++ (tailPrimeFloor b.next b.remaining).map floorSlot

def exponentCapCoordinates (B : ℕ) (b : Box) : Coordinates :=
  (exponentCapSlots b).map (exponentCapSlot (exponentBudget B b))

def exponentCapOk (B : ℕ) (b : Box) : Bool :=
  let cs := exponentCapCoordinates B b
  decide (divisorSum cs ≤ 2 * number cs)

private theorem index_succ_of_pos {p e : ℕ} (hp : 0 < p) :
    index p (e + 1) = index p e + 1 / (p : ℚ) ^ (e + 1) := by
  have hsum : powerSum p (e + 1) = p * powerSum p e + 1 := by
    simp only [powerSum_eq_sum]
    exact geom_sum_succ
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  unfold index
  rw [hsum, Nat.cast_add, Nat.cast_mul, Nat.cast_one, add_div, pow_succ',
    mul_div_mul_left _ _ hp0]

private theorem index_mono_exponent {p : ℕ} (hp : 0 < p) : Monotone (index p) := by
  apply monotone_nat_of_le_succ
  intro e
  rw [index_succ_of_pos hp]
  exact le_add_of_nonneg_right (by positivity)

private theorem index_antitone_base {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q) (e : ℕ) :
    index q e ≤ index p e := by
  induction e with
  | zero => simp [index, powerSum]
  | succ e ih =>
    rw [index_succ_of_pos hp, index_succ_of_pos (hp.trans_le hpq)]
    have hpR : (0 : ℚ) < p := by exact_mod_cast hp
    have hpqR : (p : ℚ) ≤ q := by exact_mod_cast hpq
    exact add_le_add ih (one_div_le_one_div_of_le (pow_pos hpR _)
      (pow_le_pow_left₀ hpR.le hpqR _))

def NumericalFit (s : Slot) (x : ℕ × ℕ) : Prop :=
  1 < s.prime ∧ s.prime ≤ x.1 ∧ s.exponent ≤ x.2 ∧ (s.fixed = true → s.exponent = x.2)

theorem index_le_of_numericalFit {s : Slot} {x : ℕ × ℕ} {e : ℕ}
    (hx : NumericalFit s x) (he : x.2 ≤ e) : index x.1 x.2 ≤ index s.prime e :=
  have hp : 0 < s.prime := Nat.zero_lt_one.trans hx.1
  (index_antitone_base hp hx.2.1 _).trans (index_mono_exponent hp he)

private theorem numericalFit_of_slotFits {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) : List.Forall₂ NumericalFit ss xs := by
  apply h.imp
  intro s x hx
  obtain ⟨hp, hq, he, hfix⟩ := hx
  exact ⟨hq ▸ hp.one_lt, hq.le, he, hfix⟩

private theorem numericalFit_of_rankFloor {ps : List ℕ} {xs : Coordinates} {p : ℕ}
    (hr : RankFloor ps xs) (hl : ps.length = xs.length)
    (hps : ∀ q ∈ ps, 1 < q) (ht : TailFits p xs) :
    List.Forall₂ NumericalFit (ps.map floorSlot) xs := by
  induction ps generalizing xs p with
  | nil =>
    have hx : xs = [] := List.length_eq_zero_iff.mp hl.symm
    subst xs
    exact .nil
  | cons q ps ih =>
    cases xs with
    | nil => simp at hl
    | cons x xs =>
      obtain ⟨t, e⟩ := x
      obtain ⟨hle, htail⟩ := hr
      obtain ⟨_, _, _, _, he, ht'⟩ := ht
      exact .cons ⟨hps q (by simp), hle, he, by simp [floorSlot]⟩
        (ih htail (by simpa using hl) (fun q' hq' => hps q' (List.mem_cons_of_mem _ hq')) ht')

private theorem numericalFit_pow_le {s : Slot} {x : ℕ × ℕ} (h : NumericalFit s x) :
    s.prime ^ s.exponent ≤ x.1 ^ x.2 :=
  (Nat.pow_le_pow_right (Nat.zero_lt_one.trans h.1) h.2.2.1).trans
    (Nat.pow_le_pow_left h.2.1 _)

private theorem numericalFit_minimum_pos_le {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ NumericalFit ss xs) :
    0 < number (ss.map Slot.minimum) ∧ number (ss.map Slot.minimum) ≤ number xs := by
  induction h with
  | nil => exact ⟨Nat.one_pos, le_rfl⟩
  | @cons s x ss xs hx _ ih =>
    simp only [List.map_cons, number_cons, Slot.minimum]
    exact ⟨Nat.mul_pos (pow_pos (Nat.zero_lt_one.trans hx.1) _) ih.1,
      Nat.mul_le_mul (numericalFit_pow_le hx) ih.2⟩

private theorem numericalFit_cap {ss : List Slot} {xs : Coordinates} {R : ℕ}
    (h : List.Forall₂ NumericalFit ss xs)
    (hsize : number xs < number (ss.map Slot.minimum) * (R + 1)) :
    List.Forall₂ (fun s x => NumericalFit s x ∧ x.2 ≤ (exponentCapSlot R s).2) ss xs := by
  induction h with
  | nil => exact .nil
  | @cons s x ss xs hx ht ih =>
    simp only [List.map_cons, number_cons, Slot.minimum] at hsize
    have htail := numericalFit_minimum_pos_le ht
    have hp : 0 < s.prime := Nat.zero_lt_one.trans hx.1
    have hsizeTail : number xs < number (ss.map Slot.minimum) * (R + 1) := by
      apply Nat.lt_of_mul_lt_mul_left (a := s.prime ^ s.exponent)
      rw [← Nat.mul_assoc]
      exact (Nat.mul_le_mul_right _ (numericalFit_pow_le hx)).trans_lt hsize
    have hpower : s.prime ^ (x.2 - s.exponent) ≤ R := by
      by_contra! hh
      have hmul : (s.prime ^ s.exponent * number (ss.map Slot.minimum)) *
          s.prime ^ (x.2 - s.exponent) ≤ x.1 ^ x.2 * number xs := by
        calc
          _ = s.prime ^ x.2 * number (ss.map Slot.minimum) := by
            rw [mul_right_comm, ← pow_add, Nat.add_sub_of_le hx.2.2.1]
          _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_left hx.2.1 _) htail.2
      exact hsize.not_ge ((Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hh)).trans hmul)
    have he : x.2 ≤ (exponentCapSlot R s).2 := by
      cases hf : s.fixed
      · have hh := Nat.le_log_of_pow_le hx.1 hpower
        simp only [exponentCapSlot, hf, Bool.false_eq_true, if_false]
        have hle := hx.2.2.1
        omega
      · simp [exponentCapSlot, hf, hx.2.2.2 hf]
    exact .cons ⟨hx, he⟩ (ih hsizeTail)

private theorem indices_le_exponentCap {ss : List Slot} {xs : Coordinates} {R : ℕ}
    (h : List.Forall₂ (fun s x => NumericalFit s x ∧ x.2 ≤ (exponentCapSlot R s).2) ss xs) :
    (xs.map (fun x => index x.1 x.2)).prod ≤
      ((ss.map (exponentCapSlot R)).map (fun x => index x.1 x.2)).prod := by
  induction h with
  | nil => simp
  | @cons s x ss xs hx _ ih =>
    have hhead : index x.1 x.2 ≤ index (exponentCapSlot R s).1 (exponentCapSlot R s).2 :=
      index_le_of_numericalFit hx.1 hx.2
    simp only [List.map_cons, List.prod_cons]
    exact mul_le_mul hhead ih (coordinate_prod_nonneg xs) (index_nonneg _ _)

theorem numericalFit_of_matches {b : Box} {xs ys : Coordinates}
    (hnext : 1 < b.next) (hodd : Odd b.next) (hmatch : b.Matches xs ys) :
    List.Forall₂ NumericalFit (exponentCapSlots b) (xs ++ ys) := by
  obtain ⟨hslots, ht, hl⟩ := hmatch
  exact List.rel_append (numericalFit_of_slotFits hslots)
    (numericalFit_of_rankFloor (tailPrimeFloor_correct hodd ht b.remaining)
      ((tailPrimeFloor_length b.next b.remaining).trans hl.symm)
      (tailPrimeFloor_gt_one hnext _) ht)

theorem exponentCapSlots_minimum_eq (b : Box) :
    number ((exponentCapSlots b).map Slot.minimum) =
      number b.minimum * (tailPrimeFloor b.next b.remaining).prod := by
  simp only [exponentCapSlots, Box.minimum, List.map_append, number_append]
  congr 1
  generalize tailPrimeFloor b.next b.remaining = ps
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [List.map_cons, number_cons, List.prod_cons, Slot.minimum, floorSlot,
      pow_one, ih]

private theorem match_capped_numericalFit {b : Box} {B : ℕ} {xs ys : Coordinates}
    (hnext : 1 < b.next) (hodd : Odd b.next) (hmatch : b.Matches xs ys)
    (hsize : number (xs ++ ys) < B) :
    List.Forall₂ (fun s x => NumericalFit s x ∧ x.2 ≤ (exponentCapSlot (exponentBudget B b) s).2)
      (exponentCapSlots b) (xs ++ ys) := by
  let ps := tailPrimeFloor b.next b.remaining
  let ss := exponentCapSlots b
  let A := number b.minimum * ps.prod
  let R := exponentBudget B b
  have hfit : List.Forall₂ NumericalFit ss (xs ++ ys) := numericalFit_of_matches hnext hodd hmatch
  have hAeq : number (ss.map Slot.minimum) = A := exponentCapSlots_minimum_eq b
  have hA : 0 < A := hAeq ▸ (numericalFit_minimum_pos_le hfit).1
  have hnextSize : B - 1 < A * (R + 1) := by
    rw [Nat.mul_comm, ← Nat.div_lt_iff_lt_mul hA]
    exact Nat.lt_succ_self _
  have hR : number (xs ++ ys) < number (ss.map Slot.minimum) * (R + 1) := by
    rw [hAeq]
    omega
  exact numericalFit_cap hfit hR

theorem abundancyIndex_le_exponentCap_of_matches_below {b : Box} {B : ℕ} {xs ys : Coordinates}
    (hnext : 1 < b.next) (hodd : Odd b.next) (hmatch : b.Matches xs ys)
    (hcoords : PrimeCoordinates (xs ++ ys)) (hsize : number (xs ++ ys) < B) :
    (number (xs ++ ys)).abundancyIndex ≤
      (divisorSum (exponentCapCoordinates B b) : ℚ) / (number (exponentCapCoordinates B b) : ℚ) := by
  have h := indices_le_exponentCap (match_capped_numericalFit hnext hodd hmatch hsize)
  change _ ≤ ((exponentCapCoordinates B b).map (fun x => index x.1 x.2)).prod at h
  rw [coordinate_index_eq, coordinate_index_eq, divisorSum_eq hcoords, ← Nat.abundancyIndex] at h
  exact h

theorem closeBelow_of_exponentCap {b : Box} {B : ℕ} (hnext : 1 < b.next) (hodd : Odd b.next)
    (hcap : divisorSum (exponentCapCoordinates B b) ≤ 2 * number (exponentCapCoordinates B b)) :
    b.ClosedBelow B := by
  intro xs ys hmatch hcoords hsize hw _
  have h := abundancyIndex_le_exponentCap_of_matches_below hnext hodd hmatch hcoords hsize
  let z := (number (exponentCapCoordinates B b) : ℚ)
  have hz : 0 ≤ z := by positivity
  have hh : (divisorSum (exponentCapCoordinates B b) : ℚ) ≤ 2 * z := by
    dsimp only [z]
    exact_mod_cast hcap
  have hle : (divisorSum (exponentCapCoordinates B b) : ℚ) / z ≤ 2 := by
    refine (div_le_div_of_nonneg_right hh hz).trans ?_
    by_cases h0 : z = 0
    · simp [h0]
    · simp [h0]
  exact (Nat.abundant_iff_two_lt_abundancyIndex.mp hw.1).not_ge (h.trans hle)

theorem exponentCapOk_closes {b : Box} {B : ℕ} (hnext : 1 < b.next) (hodd : Odd b.next)
    (h : exponentCapOk B b = true) : b.ClosedBelow B :=
  closeBelow_of_exponentCap hnext hodd (of_decide_eq_true h)

private def freezeSlot (R : ℕ) (s : Slot) : Slot :=
  {s with fixed := s.fixed || decide (R < s.prime)}

def freezeSizeSlots (B : ℕ) (b : Box) : Box :=
  {b with slots := b.slots.map (freezeSlot (exponentBudget B b))}

private theorem slots_fit_frozen {ss : List Slot} {xs : Coordinates} {R : ℕ}
    (hf : List.Forall₂ Slot.Fits ss xs)
    (hcap : List.Forall₂ (fun s x => NumericalFit s x ∧ x.2 ≤ (exponentCapSlot R s).2) ss xs) :
    List.Forall₂ Slot.Fits (ss.map (freezeSlot R)) xs := by
  induction hf with
  | nil => exact .nil
  | @cons s x ss xs hs _ ih =>
    cases hcap with
    | cons hc hcs =>
      refine .cons ⟨hs.1, hs.2.1, hs.2.2.1, ?_⟩ (ih hcs)
      intro hfix
      change (s.fixed || decide (R < s.prime)) = true at hfix
      obtain hf | hsmall := Bool.or_eq_true_iff.mp hfix
      · exact hs.2.2.2 hf
      · have hlog : Nat.log s.prime R = 0 := Nat.log_of_lt (of_decide_eq_true hsmall)
        apply Nat.le_antisymm hs.2.2.1
        have hre := hc.2
        simp only [exponentCapSlot, hlog, Nat.add_zero, ite_self] at hre
        exact hre

theorem freezeSizeSlots_closes {B : ℕ} {b : Box} (hnext : 1 < b.next) (hodd : Odd b.next)
    (h : (freezeSizeSlots B b).ClosedBelow B) : b.ClosedBelow B := by
  intro xs ys hmatch hcoords hsize hw hproper
  have hslots := List.forall₂_take b.slots.length
    (match_capped_numericalFit hnext hodd hmatch hsize)
  rw [hmatch.1.length_eq] at hslots
  have hx : (exponentCapSlots b).take xs.length = b.slots := by
    rw [← hmatch.1.length_eq]
    simp [exponentCapSlots]
  rw [hx, List.take_left] at hslots
  exact h xs ys ⟨slots_fit_frozen hmatch.1 hslots, hmatch.2⟩ hcoords hsize hw hproper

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

def divisorsFromCoordinates : Coordinates → List ℕ
  | [] => [1]
  | (p, e) :: fs =>
    let ds := divisorsFromCoordinates fs
    (List.range (e + 1)).flatMap (fun i => ds.map (fun d => d * p ^ i))

def mergeDivisors : ℕ → List ℕ → List ℕ → List ℕ
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | fuel + 1, x :: xs, y :: ys =>
    if x ≤ y then x :: mergeDivisors fuel xs (y :: ys)
    else y :: mergeDivisors fuel (x :: xs) ys

def sortDivisors : ℕ → List ℕ → List ℕ
  | 0, ds => ds
  | fuel + 1, ds =>
    if ds.length < 2 then ds
    else
      let mid := ds.length / 2
      mergeDivisors ds.length (sortDivisors fuel (ds.take mid)) (sortDivisors fuel (ds.drop mid))

def sortedDivisors (fs : Coordinates) : List ℕ :=
  sortDivisors 30 (divisorsFromCoordinates fs)

def smallPrefix : ℕ → List ℕ → List ℕ
  | _, [] => []
  | room, d :: ds => if d ≤ room then d :: smallPrefix (room - d) ds else []

def highestPresent : ℕ → ℕ → ℕ → ℕ
  | 0, _, lo => lo
  | fuel + 1, bits, lo =>
    let mid := lo + 2 ^ fuel
    if bits >>> mid = 0 then highestPresent fuel bits lo
    else highestPresent fuel bits mid

def effectiveLow (bits total : ℕ) : ℕ :=
  let mask := 2 ^ (total / 2 + 1) - 1
  let missing := mask ^^^ (mask &&& bits)
  if missing = 0 then 0 else highestPresent 10 missing 0 + 1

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

def bestDeletionBound (ss : List Slot) (stop : ℕ) : Option (ℕ × ℕ) :=
  let fs := ss.map Slot.minimum
  (List.range ss.length).foldl (fun best i =>
    let ds := decrement fs i
    let z := number ds
    let t := divisorSum ds
    let d := 2 * z - t
    let jump := if d = 0 then stop else min stop (t / d + 1)
    if z < number fs && (best.map Prod.snd).getD 0 < jump then some (i, jump) else best) none

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def nextThreshold (b : Box) : ℕ :=
  let n := number b.minimum
  let s := divisorSum b.minimum
  let bound := s / (2 * n - s)
  2 * ((bound + 1) / 2) + 1

theorem nextThreshold_odd (b : Box) : Odd (nextThreshold b) :=
  ⟨_, rfl⟩

theorem threshold_odd_product_le {b : Box} {q : ℕ} (hq : Odd q)
    (hlt : q < nextThreshold b)
    (hdef : divisorSum b.minimum < 2 * number b.minimum) :
    (2 * number b.minimum - divisorSum b.minimum) * q ≤ divisorSum b.minimum := by
  let d := 2 * number b.minimum - divisorSum b.minimum
  have hd : 0 < d := Nat.sub_pos_of_lt hdef
  let k := divisorSum b.minimum / d
  have hqk : q ≤ k := by
    obtain ⟨a, ha⟩ := hq
    change q < 2 * ((k + 1) / 2) + 1 at hlt
    omega
  exact (Nat.mul_le_mul_left d hqk).trans (Nat.mul_div_le _ _)

def chooseWideSlot (b : Box) : Option ℕ :=
  let num := (b.slots.map Slot.upperNum).prod
  let den := (b.slots.map Slot.upperDen).prod
  let limit := if b.remaining = 1 then
      if num < 2 * den && (2 * den - 1) / (2 * den - num) - b.next < 20
      then b.next else 0
    else if b.remaining = 2 && 100 < b.next then b.next * b.next else b.next
  ((b.slots.zipIdx.filter (fun (s, _) => !s.fixed)).foldl
    (fun best (s, i) =>
      let key := s.prime ^ (s.exponent + 1)
      if (limit = 0 || b.remaining = 0 || key < limit) &&
        key < best.1
      then (key, some i) else best)
    (b.slots.foldl (fun n s => max n (s.prime ^ (s.exponent + 1) + 1)) 1, none)).2

end OddWeirdSubproblems

namespace OddWeirdSubproblems

structure LiteralInterval where
  seed : List ℕ
  growth : List ℕ
  low : ℕ
  seedHigh : ℕ
  multiple : ℕ
  shift : ℕ

def literalIntervalOk (n s first stop : ℕ) (a : LiteralInterval) : Bool :=
  let high := a.seedHigh + a.growth.sum
  let slope := 2 * n - s + a.multiple
  divisorListOk n (a.seed ++ a.growth) &&
  bitIntervalOk a.seed a.low a.seedHigh &&
  growIntervalOk a.low a.seedHigh a.growth &&
  decide (s ≤ 2 * n ∧ (a.multiple = 0 ∨ (a.multiple ∣ n ∧ a.multiple < n)) ∧
    (a.shift = 0 ∨ a.shift = n) ∧
    s ≤ high + a.shift + slope * first ∧ a.low + a.shift + slope * (stop - 1) ≤ s)

theorem literalIntervalOk_closes {ss : List Slot} {first stop : ℕ} {a : LiteralInterval}
    (h : literalIntervalOk (number (ss.map Slot.minimum)) (divisorSum (ss.map Slot.minimum))
      first stop a = true) : HeadRangeClosed ss 0 first stop := by
  simp only [literalIntervalOk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact headRange_squarefree rfl rfl h.2.1 h.2.2.1 h.2.2.2.1
    (cover_of_validated_growth h.1.1.1 h.1.1.2 h.1.2) h.2.2.2.2.1 h.2.2.2.2.2

inductive SweepAction where
  | nonprimitive (i stop : ℕ)
  | interval (stop : ℕ) (cert : LiteralInterval)
  | composite (stop : ℕ)
  | point (witness : List ℕ)

def SweepAction.stop (first : ℕ) : SweepAction → ℕ
  | .nonprimitive _ stop | .interval stop _ | .composite stop => stop
  | .point _ => first + 1

def sweepActionOk (ss : List Slot) (first : ℕ) : SweepAction → Bool
  | .nonprimitive i stop =>
    let fs := ss.map Slot.minimum
    let ds := decrement fs i
    let z := number ds
    let t := divisorSum ds
    decide (i < ss.length ∧ z < number fs ∧ (2 * z - t) * (stop - 1) ≤ t)
  | .interval stop cert =>
    let fs := ss.map Slot.minimum
    literalIntervalOk (number fs) (divisorSum fs) first stop cert
  | .composite stop =>
    (List.range (stop - first)).all
      (fun j => decide ((first + j) % 2 = 0) || !mayBeOddPrime (first + j))
  | .point ds =>
    let b : Box := ⟨ss ++ [⟨first, 1, false⟩], first + 2, 0⟩
    decide (2 * number b.minimum ≤ divisorSum b.minimum) &&
      minimumOk (fun _ => ds) b

theorem sweepActionOk_closes {ss : List Slot} {first : ℕ} {a : SweepAction}
    (h : sweepActionOk ss first a = true) : HeadRangeClosed ss 0 first (a.stop first) := by
  cases a with
  | nonprimitive i stop =>
    simp only [sweepActionOk, decide_eq_true_eq] at h
    exact headRange_decrement_nondeficient h.1 rfl rfl h.2.1 h.2.2
  | interval stop cert =>
    exact literalIntervalOk_closes h
  | composite stop =>
    simp only [sweepActionOk, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      Bool.not_eq_true'] at h
    intro q hlo hhi hp ho
    change q < stop at hhi
    have hno := h (q - first) (List.mem_range.mpr (by omega))
    rw [show first + (q - first) = q by omega] at hno
    rcases hno with he | hnp
    · obtain ⟨k, hk⟩ := ho
      omega
    · exact (Bool.false_ne_true (hnp.symm.trans (mayBeOddPrime_of_prime hp))).elim
  | point ds =>
    simp only [sweepActionOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact headRange_single (fun _ _ => minimumOk_closes h.1 h.2)

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def divisorsAtMost : Coordinates → ℕ → List ℕ
  | [], B => if 1 ≤ B then [1] else []
  | (p, e) :: fs, B =>
    (List.range (e + 1)).flatMap (fun i =>
      let w := p ^ i
      if w ≤ B then (divisorsAtMost fs (B / w)).map (fun d => d * w)
      else [])

def cappedExponent (p cap : ℕ) : ℕ → ℕ
  | 0 => 0
  | e + 1 => if p ^ (e + 1) ≤ cap then e + 1 else cappedExponent p cap e

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def readVarNat : ℕ → List ℕ → Option (ℕ × List ℕ)
  | 0, _ | _, [] => none
  | fuel + 1, b :: bs =>
    if b < 128 then some (b, bs)
    else (readVarNat fuel bs).map (fun (n, rest) => (b % 128 + 128 * n, rest))

def readNatList : ℕ → List ℕ → Option (List ℕ × List ℕ)
  | 0, rest => some ([], rest)
  | n + 1, bs => do
    let (value, tail) ← readVarNat 64 bs
    let (values, rest) ← readNatList n tail
    pure (value :: values, rest)

def readLengthPrefixed (bs : List ℕ) : Option (List ℕ × List ℕ) := do
  let (n, rest) ← readVarNat 64 bs
  readNatList n rest

def bytesFromNat : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, v => v % 256 :: bytesFromNat n (v / 256)

private def readLittleBytes : ℕ → List ℕ → Option (ℕ × List ℕ)
  | 0, data => some (0, data)
  | _ + 1, [] => none
  | n + 1, byte :: data => do
    let (value, rest) ← readLittleBytes n data
    pure (byte + (value <<< 8), rest)

private def copyPacked (value size distance count : ℕ) : ℕ :=
  let chunk := value >>> (8 * (size - distance))
  let wholeBytes := count - count % distance
  let whole := chunk * (((1 <<< (8 * wholeBytes)) - 1) / ((1 <<< (8 * distance)) - 1))
  let remainder := chunk % (1 <<< (8 * (count % distance)))
  whole + (remainder <<< (8 * wholeBytes))

def expandPackedTokens : ℕ → List ℕ → ℕ → ℕ → Option (List ℕ)
  | _, [], size, value => some (bytesFromNat size value)
  | 0, _ :: _, _, _ => none
  | fuel + 1, token :: data, size, value => do
    let (arg, rest) ← readVarNat 64 data
    if token = 0 then
      let (chunk, rest) ← readLittleBytes arg rest
      expandPackedTokens fuel rest (size + arg) (value + (chunk <<< (8 * size)))
    else if token = 1 && 0 < arg && arg ≤ size then
      let (count, rest) ← readVarNat 64 rest
      let chunk := copyPacked value size arg count
      expandPackedTokens fuel rest (size + count) (value + (chunk <<< (8 * size)))
    else none

def decodeInterval (bs : List ℕ) : Option (LiteralInterval × List ℕ) := do
  let (seed, rest) ← readLengthPrefixed bs
  let (growth, rest) ← readLengthPrefixed rest
  let (lo, rest) ← readVarNat 64 rest
  let (hi, rest) ← readVarNat 64 rest
  let (h, rest) ← readVarNat 64 rest
  let (c, rest) ← readVarNat 64 rest
  pure (⟨seed, growth, lo, hi, h, c⟩, rest)

def decodeSweepAction : List ℕ → Option (SweepAction × List ℕ)
  | [] => none
  | 0 :: rest => do
    let (i, rest) ← readVarNat 64 rest
    let (stop, rest) ← readVarNat 64 rest
    pure (.nonprimitive i stop, rest)
  | 1 :: rest => do
    let (stop, rest) ← readVarNat 64 rest
    let (cert, rest) ← decodeInterval rest
    pure (.interval stop cert, rest)
  | 2 :: rest => do
    let (stop, rest) ← readVarNat 64 rest
    pure (.composite stop, rest)
  | 3 :: rest => do
    let (ds, rest) ← readLengthPrefixed rest
    pure (.point ds, rest)
  | _ => none

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def minimumNeedsWitness (b : Box) : Bool := !minimumOk (fun _ => []) b

structure PointReplay where
  verify : Box → List ℕ → Option (List ℕ)
  sound : ∀ {b data tail}, verify b data = some tail → b.Closed

def PointReplay.ofDivisors (read : Box → List ℕ → Option (List ℕ × List ℕ)) : PointReplay where
  verify b data := do
    let (ds, tail) ← read b data
    if witnessOk (number b.minimum) (divisorSum b.minimum) ds then some tail else none
  sound := by
    intro b data tail h
    obtain ⟨⟨ds, tail'⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split at h
    · exact witnessOk_closes ‹_›
    · contradiction

def consumeMinimum (checkPoint : PointReplay) (b : Box) (data : List ℕ) : Option (List ℕ) :=
  if minimumNeedsWitness b then checkPoint.verify b data else some data

theorem consumeMinimum_closes
    {readPoint : PointReplay} {b : Box} {data tail : List ℕ}
    (hnd : 2 * number b.minimum ≤ divisorSum b.minimum)
    (h : consumeMinimum readPoint b data = some tail) : b.Closed := by
  unfold consumeMinimum minimumNeedsWitness at h
  split at h
  · exact readPoint.sound h
  · next hn =>
    have hm : minimumOk (fun _ => []) b = true := by simpa using hn
    exact minimumOk_closes hnd hm

def divisorOfRank (rank : ℕ) (xs : Coordinates) : ℕ :=
  let result := xs.reverse.foldl (fun (r, value) (p, e) =>
    (r / (e + 1), value * p ^ (r % (e + 1)))) (rank, 1)
  result.2

def rankDivisorList (fs : Coordinates) (gaps : List ℕ) : List ℕ :=
  let result := gaps.foldl (fun (previous, ds) gap =>
    let rank := previous + gap
    (rank, divisorOfRank (rank - 1) fs :: ds)) (0, [])
  sortDivisors 20 result.2

def decodeRankDivisors (fs : Coordinates) (bs : List ℕ) :
    Option (List ℕ × List ℕ) := do
  let (ds, rest) ← readLengthPrefixed bs
  pure (rankDivisorList fs ds, rest)

abbrev SweepReader := Box → ℕ → ℕ → List ℕ → Option (SweepAction × List ℕ)

structure SweepVerifier where
  run : Box → ℕ → ℕ → List ℕ → Option (ℕ × List ℕ)
  sound : ∀ {b first top data stop tail}, run b first top data = some (stop, tail) →
    HeadRangeClosed b.slots 0 first stop

def SweepVerifier.ofActions (reader : SweepReader) : SweepVerifier where
  run b first top data := do
    let (a, rest) ← reader b first top data
    if sweepActionOk b.slots first a then some (a.stop first, rest) else none
  sound := by
    intro b first top data stop tail h
    obtain ⟨⟨a, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split at h
    · have he : a.stop first = stop := by simpa using congrArg (Option.map Prod.fst) h
      exact he ▸ sweepActionOk_closes ‹_›
    · contradiction

def consumeSweep (readSweep : SweepVerifier) (b : Box) (stop : ℕ) : ℕ → ℕ → List ℕ → Option (List ℕ)
  | 0, first, data => if stop ≤ first then some data else none
  | fuel + 1, first, data =>
    if stop ≤ first then none else do
      let (next, rest) ← readSweep.run b first stop data
      if first < next then
        consumeSweep readSweep b stop fuel next rest
      else none

theorem consumeSweep_closes {readSweep : SweepVerifier} {b : Box} {stop fuel first : ℕ}
    {data tail : List ℕ} (h : consumeSweep readSweep b stop fuel first data = some tail) :
    HeadRangeClosed b.slots 0 first stop := by
  induction fuel generalizing first data with
  | zero =>
    simp only [consumeSweep] at h
    split at h
    · intro q hlo hhi
      omega
    · contradiction
  | succ fuel ih =>
    simp only [consumeSweep] at h
    split at h
    · contradiction
    · next hl =>
      obtain ⟨⟨next, rest⟩, ha, h⟩ := Option.bind_eq_some_iff.mp h
      dsimp only at h
      split at h
      · exact headRange_join (readSweep.sound ha) (ih h)
      · contradiction

def consumeWholeSweep (readSweep : SweepVerifier) (b : Box) (stop : ℕ) (data : List ℕ) : Option (List ℕ) := do
  let (count, rest) ← readVarNat 64 data
  match bestDeletionBound b.slots stop with
  | some (i, jump) =>
    if b.next < jump then
      if sweepActionOk b.slots b.next (.nonprimitive i jump) then
        consumeSweep readSweep b stop count jump rest
      else none
    else consumeSweep readSweep b stop count b.next rest
  | none => consumeSweep readSweep b stop count b.next rest

theorem consumeWholeSweep_closes {readSweep : SweepVerifier} {b : Box} {stop : ℕ} {data tail : List ℕ}
    (h : consumeWholeSweep readSweep b stop data = some tail) : HeadRangeClosed b.slots 0 b.next stop := by
  unfold consumeWholeSweep at h
  cases hd : readVarNat 64 data with
  | none => simp [hd] at h
  | some row =>
    obtain ⟨count, rest⟩ := row
    rw [hd] at h
    dsimp only at h
    split at h
    · next i jump heq =>
      split at h
      · split at h
        · exact headRange_join (sweepActionOk_closes (a := .nonprimitive i jump) ‹_›) (consumeSweep_closes h)
        · contradiction
      · exact consumeSweep_closes h
    · exact consumeSweep_closes h

structure BranchPruning where
  verify : Box → List ℕ → Option (Bool × List ℕ)
  sound : ∀ {b data tail}, verify b data = some (true, tail) → b.Closed

def BranchPruning.none : BranchPruning where
  verify _ data := some (false, data)
  sound := by
    intro _ _ _ h
    simp at h

inductive ClosedCuts : List Box → Prop
  | nil : ClosedCuts []
  | cons {b : Box} {bs : List Box} : b.Closed → ClosedCuts bs → ClosedCuts (b :: bs)

theorem ClosedCuts.closedOfMem {cuts : List Box} (hcuts : ClosedCuts cuts)
    {b : Box} (hb : b ∈ cuts) : b.Closed := by
  induction hcuts with
  | nil => simp at hb
  | cons hd _ ih =>
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hd
    · exact ih hb

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def boundedSweepEnd (B : ℕ) (b : Box) : ℕ :=
  min (nextThreshold b) (2 * (((B - 1) / number b.minimum + 1) / 2) + 1)

private theorem boundedSweep_closes {B : ℕ} {b : Box} {data tail : List ℕ}
    {readSweep : SweepVerifier}
    (h : consumeWholeSweep readSweep b (boundedSweepEnd B b) data = some tail)
    (hrest : ({b with next := nextThreshold b} : Box).ClosedBelow B)
    (hr : b.remaining = 1) : b.ClosedBelow B := by
  rcases b with ⟨ss, p, r⟩
  change r = 1 at hr
  subst r
  apply closeBelow_jump_next (stop := nextThreshold ⟨ss, p, 1⟩) hrest
  intro q hq hqhi hp hodd
  by_cases hcut : q < boundedSweepEnd B ⟨ss, p, 1⟩
  · exact closedBelow_of_closed (consumeWholeSweep_closes h q hq hcut hp hodd) B
  · intro xs ys hm hv hlt _ _
    have hy : ys = [] := List.length_eq_zero_iff.mp hm.2.2
    have hx := Nat.le_of_dvd (number_pos (primeCoordinates_left hv).1) (minimum_dvd hm.1)
    have hmpos : 0 < number (ss.map Slot.minimum) := by
      have hvalid := minimum_valid hm.1 (primeCoordinates_left hv)
      simp only [List.map_append, List.map_cons, List.map_nil] at hvalid
      exact number_pos (primeCoordinates_left hvalid).1
    have hu : (B - 1) / number (ss.map Slot.minimum) < q := by
      unfold boundedSweepEnd at hcut
      change ¬ q < min (nextThreshold ⟨ss, p, 1⟩)
        (2 * (((B - 1) / number (ss.map Slot.minimum) + 1) / 2) + 1) at hcut
      omega
    have hsize := Nat.lt_mul_of_div_lt hu hmpos
    rw [Nat.mul_comm] at hsize
    dsimp only at hx
    rw [List.map_append] at hx
    change number (ss.map Slot.minimum ++ [(q, 1)]) ≤ number xs at hx
    rw [number_append, number_cons] at hx
    simp only [pow_one, show number [] = 1 from rfl, mul_one] at hx
    simp only [hy, List.append_nil] at hlt
    omega

private theorem thresholdSweep_closes {B : ℕ} {b : Box} {data tail : List ℕ}
    {readSweep : SweepVerifier} {limited : Bool}
    (h : consumeWholeSweep readSweep b
      (if limited then boundedSweepEnd B b else nextThreshold b) data = some tail)
    (hrest : ({b with next := nextThreshold b} : Box).ClosedBelow B)
    (hr : b.remaining = 1) : b.ClosedBelow B := by
  cases limited
  · rcases b with ⟨ss, p, r⟩
    change r = 1 at hr
    subst r
    apply closeBelow_jump_next (stop := nextThreshold ⟨ss, p, 1⟩) hrest
    intro q hq hqhi hp hodd
    exact closedBelow_of_closed (consumeWholeSweep_closes h q hq hqhi hp hodd) B
  · exact boundedSweep_closes h hrest hr

private theorem closeBelow_skip_composites {ss : List Slot} {B p r fuel : ℕ}
    (hodd : Odd p) (h : (⟨ss, firstAllowedOdd p fuel, r + 1⟩ : Box).ClosedBelow B) :
    (⟨ss, p, r + 1⟩ : Box).ClosedBelow B :=
  closeBelow_jump_next h fun _ hlo hhi hp hq =>
    (hhi.not_ge (firstAllowedOdd_le_prime hodd hq hp hlo fuel)).elim

private def normalizeSlots (fast : Bool) (B : ℕ) (b : Box) : Box :=
  if fast then freezeSizeSlots B b else b

private theorem normalizeSlots_closedBelow {B : ℕ} {b : Box} (fast : Bool)
    (hlo : 1 < b.next) (hodd : Odd b.next)
    (h : (normalizeSlots fast B b).ClosedBelow B) : b.ClosedBelow B := by
  cases fast
  · exact h
  · exact freezeSizeSlots_closes hlo hodd h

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

structure BoundedBranchPruning (B : ℕ) where
  verify : Box → List ℕ → Option (Bool × List ℕ)
  sound : ∀ {b data tail}, verify b data = some (true, tail) → b.ClosedBelow B

def replayWithSizeLimit (limited fast : Bool) (B : ℕ) (readPoint : PointReplay) (readSweep : SweepVerifier)
    (prune : BoundedBranchPruning B) (oddSplit : OddSplitReplay)
    (cut : Box → Bool) : ℕ → Box → List ℕ → Option (List ℕ)
  | 0, _, _ => none
  | fuel + 1, b, data =>
    if cut b then some data
    else if limited && decide (B ≤ number b.minimum * (tailPrimeFloor b.next b.remaining).prod) then some data
    else if (limited && fast) && exponentCapOk B b then some data
    else
      let b := normalizeSlots (limited && fast) B b
      match (if !limited || fast then none else sizeFixedSlot B b) with
      | some (i, s) =>
        replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel
          {b with slots := b.slots.set i {s with fixed := true}} data
      | none =>
        if rankedUpperNum b ≤ 2 * rankedUpperDen b then some data
        else do
          let (closed, data) ← prune.verify b data
          if closed then some data
          else do
            let (split, data) ← oddSplit.verify b data
            match split with
            | some (i, s) => do
              let data ← (if Even s.exponent then
                  replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel
                    {b with slots := b.slots.set i {s with fixed := true}} data
                else some data)
              replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel
                (raiseAfterOddExclusion b i s) data
            | none =>
              if 2 * number b.minimum ≤ divisorSum b.minimum then consumeMinimum readPoint b data
              else if 0 < b.remaining && b.next < nextThreshold b then
                (if b.remaining = 1 then consumeWholeSweep readSweep b
                    (if limited then boundedSweepEnd B b else nextThreshold b) data
                  else some data).bind
                  (replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel {b with next := nextThreshold b})
              else match (chooseWideSlot b).bind (fun i => b.slots[i]?.map (fun s => (i, s))) with
              | some (i, s) => do
                if s.fixed then none else
                  let data ← replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel
                    {b with slots := b.slots.set i {s with fixed := true}} data
                  replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel
                    {b with slots := b.slots.set i {s with exponent := s.exponent + 1}} data
              | none =>
                match b.remaining with
                | 0 => none
                | r + 1 =>
                  let q := firstAllowedOdd b.next 32
                  if b.next < q then
                    replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel ⟨b.slots, q, r + 1⟩ data
                  else do
                    let data ← replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel
                      ⟨b.slots, b.next + 2, r + 1⟩ data
                    if mayBeOddPrime b.next then
                      replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel
                        ⟨b.slots ++ [⟨b.next, 1, false⟩], b.next + 2, r⟩ data
                    else some data

theorem replayWithSizeLimit_closes
    {limited fast : Bool} {B : ℕ} {readPoint : PointReplay} {readSweep : SweepVerifier}
    {prune : BoundedBranchPruning B}
    {oddSplit : OddSplitReplay} {cut : Box → Bool} {fuel : ℕ} {b : Box} {data tail : List ℕ}
    (hcut : ∀ box, cut box = true → box.ClosedBelow B)
    (hlo : 1 < b.next) (hodd : Odd b.next)
    (h : replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel b data = some tail) :
    b.ClosedBelow B := by
  induction fuel generalizing b data tail with
  | zero => contradiction
  | succ fuel ih =>
    rw [replayWithSizeLimit] at h
    split at h
    · exact hcut b ‹_›
    split at h
    · exact closeBelow_of_ranked_minimum_ge hodd (of_decide_eq_true (Bool.and_eq_true_iff.mp ‹_›).2)
    split at h
    · exact exponentCapOk_closes hlo hodd ((Bool.and_eq_true_iff.mp ‹_›).2)
    apply normalizeSlots_closedBelow (limited && fast) hlo hodd
    have hlo' : 1 < (normalizeSlots (limited && fast) B b).next := by
      cases limited <;> cases fast <;> simpa [normalizeSlots, freezeSizeSlots] using hlo
    have hodd' : Odd (normalizeSlots (limited && fast) B b).next := by
      cases limited <;> cases fast <;> simpa [normalizeSlots, freezeSizeSlots] using hodd
    dsimp only at h
    generalize hbox : normalizeSlots (limited && fast) B b = normalized at h ⊢
    rw [hbox] at hlo' hodd'
    clear hlo hodd
    rename_i h_cut h_min h_cap
    clear h_cut h_min h_cap hbox b
    have hlo := hlo'
    have hodd := hodd'
    clear hlo' hodd'
    split at h
    · next i s hsize =>
      have hsize' : sizeFixedSlot B normalized = some (i, s) := by cases limited <;> cases fast <;> simp_all
      exact sizeFixedSlot_closes hsize' hodd (ih hlo hodd h)
    · split at h
      · exact closedBelow_of_closed (close_of_ranked_upper hlo hodd ‹_›) B
      obtain ⟨⟨closed, input⟩, hprune, h⟩ := Option.bind_eq_some_iff.mp h
      cases closed
      · simp only [Bool.false_eq_true, if_false] at h
        obtain ⟨⟨split, rest⟩, hsplit, h⟩ := Option.bind_eq_some_iff.mp h
        cases split with
        | some row =>
          obtain ⟨i, s⟩ := row
          dsimp only at h
          obtain ⟨mid, hfixed, hraise⟩ := Option.bind_eq_some_iff.mp h
          apply oddSplit.sound hsplit _ (ih hlo hodd hraise)
          intro heven
          rw [if_pos heven] at hfixed
          exact ih hlo hodd hfixed
        | none =>
          dsimp only at h
          split at h
          · exact closedBelow_of_closed (consumeMinimum_closes ‹_› h) B
          next hnondef =>
            split at h
            next hguard =>
              obtain ⟨hr, hnext⟩ : 0 < normalized.remaining ∧ normalized.next < nextThreshold normalized := by simpa using hguard
              obtain ⟨mid, hmid, hend⟩ := Option.bind_eq_some_iff.mp h
              have hskip := ih (hlo.trans hnext) (nextThreshold_odd _) hend
              rcases normalized with ⟨ss, p, r⟩
              cases r with
              | zero => exact (Nat.lt_irrefl 0 hr).elim
              | succ r =>
                cases r with
                | zero => exact thresholdSweep_closes (limited := limited) (by simpa using hmid) hskip rfl
                | succ r =>
                  apply closeBelow_jump_next hskip
                  intro q _ hq _ ho
                  apply closedBelow_of_closed _ B
                  apply close_nondeficient_squarefree_prefix (by omega)
                  have hnd : divisorSum (ss.map Slot.minimum) <
                      2 * number (ss.map Slot.minimum) := Nat.lt_of_not_ge hnondef
                  have hu := threshold_odd_product_le ho hq hnd
                  have hbase := Nat.mul_le_mul_right q
                    (show 2 * number (ss.map Slot.minimum) ≤
                      2 * number (ss.map Slot.minimum) - divisorSum (ss.map Slot.minimum) +
                        divisorSum (ss.map Slot.minimum) by omega)
                  rw [Nat.add_mul] at hbase
                  rw [Nat.mul_add, Nat.mul_one]
                  exact le_trans hbase (Nat.add_le_add_right hu _)
            next =>
              split at h
              next i s hs =>
                have hi : normalized.slots[i]? = some s := by
                  obtain ⟨j, _, hj⟩ := Option.bind_eq_some_iff.mp hs
                  cases hg : normalized.slots[j]? <;> simp_all
                split at h
                · contradiction
                · have hf : s.fixed = false := by simp_all
                  obtain ⟨mid, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
                  exact closeBelow_split_slot hi hf (ih hlo hodd h₁) (ih hlo hodd h₂)
              next =>
                rcases normalized with ⟨ss, p, r⟩
                cases r with
                | zero => contradiction
                | succ r =>
                  dsimp only at h
                  split at h
                  · exact closeBelow_skip_composites hodd
                      (ih (hlo.trans_le (firstAllowedOdd_ge _ _)) (firstAllowedOdd_odd hodd _) h)
                  · obtain ⟨mid, hskip, htake⟩ := Option.bind_eq_some_iff.mp h
                    have hodd' : Odd (p + 2) := by
                      obtain ⟨k, hk⟩ := hodd
                      exact ⟨k + 1, by dsimp at hk; omega⟩
                    have hlo' : 1 < p + 2 := by dsimp at hlo; omega
                    apply closeBelow_split_next hodd (ih hlo' hodd' hskip)
                    intro hp
                    exact ih hlo' hodd' (by simpa only [if_pos (mayBeOddPrime_of_prime hp)] using htake)
      · exact prune.sound hprune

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

def lowDensityOk (ds : List ℕ) (C G : ℕ) : Bool :=
  let bits := subsetBits ds
  (List.range (C + 1 - G)).all (fun j =>
    (List.range G).any (fun i => bits.testBit (j + i)))

theorem lowDensityOk_sound {ds : List ℕ} {C G : ℕ} (hn : ds.Nodup)
    (h : lowDensityOk ds C G = true) : DenseLowSums ds.toFinset C G := by
  intro j hj
  simp only [lowDensityOk, List.all_eq_true, List.any_eq_true, List.mem_range] at h
  obtain ⟨i, hi, hbit⟩ := h j (by omega)
  exact ⟨j + i, by omega, by omega, testBit_subsetBits hn hbit⟩

def lowModulusOk (ds : List ℕ) (C M : ℕ) : Bool :=
  let bits := subsetBits ds
  (List.range C).all (fun i => !(decide (M ∣ i)) || bits.testBit i)

theorem lowModulusOk_sound {ds : List ℕ} {C M : ℕ} (hn : ds.Nodup)
    (h : lowModulusOk ds C M = true) : ∀ i < C, M ∣ i → HasSubsetSum ds.toFinset i := by
  intro i hi hd
  simp only [lowModulusOk, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not] at h
  exact testBit_subsetBits hn ((h i hi).resolve_left fun hno => hno hd)

theorem pseudoperfect_of_central_and_modulus {n C M : ℕ}
    (hA : n.Abundant) (hc : C ≤ n)
    (hcover : Covered n.properDivisors C ((∑ d ∈ n.properDivisors, d) - C))
    (hsmall : ∀ x < C, M ∣ x → HasSubsetSum n.properDivisors x)
    (hm : M ∣ 2 * n) (hs : M ∣ ∑ d ∈ n.divisors, d) : n.Pseudoperfect := by
  let T := ∑ d ∈ n.properDivisors, d
  let excess := T - n
  have ha : n < T := hA
  have heq := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  change (∑ d ∈ n.divisors, d) = T + n at heq
  have hdvd : M ∣ excess := by
    have hd := Nat.dvd_sub hs hm
    rwa [heq, show T + n - 2 * n = excess by dsimp [excess]; omega] at hd
  have hwitness : HasSubsetSum n.properDivisors excess := by
    by_cases h : excess < C
    · exact hsmall excess h hdvd
    · exact hcover excess (by omega) (by dsimp [excess]; omega : excess ≤ T - C)
  obtain ⟨t, ht, hsum⟩ := hwitness
  refine ⟨hA.pos, n.properDivisors \ t, sdiff_subset, ?_⟩
  have hdiff := sum_sdiff (f := fun v : ℕ => v) ht
  change (∑ v ∈ n.properDivisors \ t, v) + (∑ v ∈ t, v) = T at hdiff
  dsimp [excess] at hsum
  omega

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

theorem cover_of_fresh_finset_steps {D E : Finset ℕ} {C T : ℕ}
    (hcover : Covered D C (T - C)) (hdis : Disjoint D E)
    (hstep : ∀ d ∈ E, d + 2 * C ≤ T + (∑ x ∈ E.filter (· < d), x) + 1) :
    Covered (D ∪ E) C (T + (∑ x ∈ E, x) - C) := by
  induction E using Finset.induction_on_max with
  | empty => simpa using hcover
  | insert d E hlt ih =>
    have hnd : d ∉ E := fun hd => (lt_irrefl d) (hlt d hd)
    have hfilter (x : ℕ) (hx : x ≤ d) : (insert d E).filter (· < x) = E.filter (· < x) := by
      rw [Finset.filter_insert, if_neg (not_lt_of_ge hx)]
    have hc := ih (hdis.mono_right (Finset.subset_insert _ _)) (fun x hx => by
      have h := hstep x (Finset.mem_insert_of_mem hx)
      rwa [hfilter x (hlt x hx).le] at h)
    have hb := hstep d (Finset.mem_insert_self _ _)
    rw [hfilter d le_rfl, Finset.filter_true_of_mem hlt] at hb
    have hnot : d ∉ D ∪ E := by
      have hdD : d ∉ D := fun hd =>
        (Finset.disjoint_left.mp hdis) hd (Finset.mem_insert_self _ _)
      simp [hdD, hnd]
    have hc' := subsetSumIntervalInsert hnot hc (by omega : C + d ≤ T + (∑ x ∈ E, x) - C + 1)
    rw [Finset.sum_insert hnd, Finset.union_insert]
    rw [show T + (d + ∑ x ∈ E, x) - C = T + (∑ x ∈ E, x) - C + d by omega]
    exact hc'

theorem cover_raise_existing_prime {u q a C G : ℕ}
    (hu : 0 < u) (hq : q.Prime) (hqu : ¬ q ∣ u) (ha : 0 < a) :
    let n := u * q ^ a
    let T := ∑ d ∈ n.properDivisors, d
    GapUpTo n G → Covered n.properDivisors C (T - C) →
    q * G + 2 * C ≤ (∑ d ∈ u.divisors, d) + 1 →
    Covered (n * q).properDivisors C ((∑ d ∈ (n * q).properDivisors, d) - C) := by
  intro n T hgap hcover hbound
  let D := n.properDivisors
  let E := (n * q).properDivisors \ D
  have hn : 0 < n := Nat.mul_pos hu (pow_pos hq.pos a)
  have hnlt : n < n * q := by
    simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hq.one_lt hn
  have hDn : D ⊆ (n * q).properDivisors := by
    intro d hd
    obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp hd
    exact Nat.mem_properDivisors.mpr ⟨hdiv.trans (dvd_mul_right n q), hlt.trans hnlt⟩
  have hDis : Disjoint D E := Finset.sdiff_disjoint.symm
  have hUnion : D ∪ E = (n * q).properDivisors := by
    exact (Finset.union_comm D E).trans (Finset.sdiff_union_of_subset hDn)
  have hqn : q ∣ n := by
    have hqa : q ∣ q ^ a := by
      simpa only [pow_one] using pow_dvd_pow q ha
    exact dvd_mul_of_dvd_right hqa u
  have hU : u.divisors ⊆ D := by
    have hpow : 1 < q ^ a := by
      simpa only [pow_zero] using pow_lt_pow_right₀ hq.one_lt ha
    have hult : u < n := by
      simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hpow hu
    intro d hd
    have hdu := Nat.dvd_of_mem_divisors hd
    exact Nat.mem_properDivisors.mpr
      ⟨hdu.trans (dvd_mul_right u (q ^ a)), (Nat.le_of_dvd hu hdu).trans_lt hult⟩
  have hstep (d : ℕ) (hd : d ∈ E) :
      d + 2 * C ≤ T + (∑ x ∈ E.filter (· < d), x) + 1 := by
    obtain ⟨hdnq, hdn⟩ := Finset.mem_sdiff.mp hd
    obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp hdnq
    have hqd : q ∣ d := by
      by_contra hnot
      have hcop := (hq.coprime_iff_not_dvd.mpr hnot).symm
      have hdiv' := hcop.dvd_of_dvd_mul_right hdiv
      have hdlt : d < n := lt_of_le_of_ne (Nat.le_of_dvd hn hdiv')
        (fun heq => hnot (heq.symm ▸ hqn))
      exact hdn (Nat.mem_properDivisors.mpr ⟨hdiv', hdlt⟩)
    obtain ⟨w, rfl⟩ := hqd
    have hw : w ∈ D := Nat.mem_properDivisors.mpr
      ⟨(Nat.mul_dvd_mul_iff_left hq.pos).mp (by simpa only [mul_comm n q] using hdiv),
        (Nat.mul_lt_mul_left hq.pos).mp (by simpa only [mul_comm n q] using hlt)⟩
    let I := (D.filter (· < w)).image (q * ·)
    have hscale : I ⊆ D ∪ E.filter (· < q * w) := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hyD, hyw⟩ := Finset.mem_filter.mp hy
      obtain ⟨hyd, hyn⟩ := Nat.mem_properDivisors.mp hyD
      by_cases hmem : q * y ∈ D
      · exact Finset.mem_union_left _ hmem
      · have hnew : q * y ∈ (n * q).properDivisors := by
          rw [mul_comm n q]
          exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_left q hyd, Nat.mul_lt_mul_of_pos_left hyn hq.pos⟩
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨hnew, hmem⟩, Nat.mul_lt_mul_of_pos_left hyw hq.pos⟩)
    have hIU : Disjoint u.divisors I := by
      apply Finset.disjoint_left.mpr
      intro x hx hxI
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hxI
      exact hqu ((dvd_mul_right q y).trans (Nat.dvd_of_mem_divisors hx))
    have htot := Finset.sum_le_sum_of_subset (f := fun x : ℕ => x)
      (Finset.union_subset (hU.trans Finset.subset_union_left) hscale)
    rw [Finset.sum_union hIU, Finset.sum_union (hDis.mono_right (Finset.filter_subset _ _))] at htot
    have hgw := Nat.mul_le_mul_left q (hgap w hw)
    rw [Nat.mul_add] at hgw
    have hIsum : (∑ x ∈ I, x) = q * (∑ x ∈ D.filter (· < w), x) := by
      unfold I
      rw [Finset.sum_image (fun _ _ _ _ h => mul_left_cancel₀ hq.ne_zero h), ← Finset.mul_sum]
    change _ ≤ q * G + q * (∑ x ∈ D.filter (· < w), x) at hgw
    rw [← hIsum] at hgw
    change _ ≤ T + (∑ x ∈ E.filter (· < q * w), x) at htot
    omega
  have hf := cover_of_fresh_finset_steps hcover hDis hstep
  change Covered (D ∪ E) C (((∑ x ∈ D, x) + ∑ x ∈ E, x) - C) at hf
  rw [← Finset.sum_union hDis, hUnion] at hf
  exact hf

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

private theorem properDivisorSubsetOfDvd {n m : ℕ} (hm : 0 < m) (h : n ∣ m) :
    n.properDivisors ⊆ m.properDivisors := by
  intro d hd
  obtain ⟨hdvd, hdlt⟩ := Nat.mem_properDivisors.mp hd
  exact Nat.mem_properDivisors.mpr ⟨hdvd.trans h, hdlt.trans_le (Nat.le_of_dvd hm h)⟩

theorem cover_mul_existing_prime_factors {u k C G : ℕ} (hu : 0 < u) (hk : 0 < k)
    (hG : 0 < G) (hC : 2 * C ≤ ∑ d ∈ u.properDivisors, d)
    (hcovered : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C))
    (hlow : DenseLowSums u.properDivisors C G)
    (hprimes : ∀ q : ℕ, q.Prime → q ∣ k →
      q ∣ u ∧ q * G + 2 * C ≤ (∑ d ∈ (ordCompl[q] u).divisors, d) + 1) :
    Covered (u * k).properDivisors C ((∑ d ∈ (u * k).properDivisors, d) - C) := by
  revert hk hprimes
  induction k using induction_on_primes with
  | zero => omega
  | one =>
    intro _ _
    simpa using hcovered
  | prime_mul q k hq ih =>
    intro hkq hprimes
    have hk : 0 < k := Nat.pos_of_mul_pos_left hkq
    have hcov := ih hk (fun p hp hpk => hprimes p hp (dvd_mul_of_dvd_right hpk q))
    let n := u * k
    have hn : 0 < n := Nat.mul_pos hu hk
    have hun : u ∣ n := dvd_mul_right u k
    have hsub := properDivisorSubsetOfDvd hn hun
    have hgap : GapUpTo n G :=
      gapUpTo_of_central_and_low hG (hC.trans (Finset.sum_le_sum_of_subset hsub))
        hcov (hlow.mono hsub)
    obtain ⟨hqu, hbound⟩ := hprimes q hq (dvd_mul_right q k)
    let v := ordCompl[q] n
    have hv : 0 < v := Nat.ordCompl_pos q hn.ne'
    have hqv : ¬ q ∣ v := hq.coprime_iff_not_dvd.mp (Nat.coprime_ordCompl hq hn.ne')
    have hqn : q ∣ n := dvd_mul_of_dvd_left hqu k
    have ha : 0 < n.factorization q := hq.factorization_pos_of_dvd hn.ne' hqn
    have hvn : v * q ^ n.factorization q = n :=
      (mul_comm _ _).trans (Nat.ordProj_mul_ordCompl_eq_self n q)
    have hsubv : (ordCompl[q] u).divisors ⊆ v.divisors :=
      Nat.divisors_subset_of_dvd hv.ne' (Nat.ordCompl_dvd_ordCompl_of_dvd hun q)
    have hbudget : q * G + 2 * C ≤ (∑ d ∈ v.divisors, d) + 1 :=
      hbound.trans (Nat.add_le_add_right (Finset.sum_le_sum_of_subset hsubv) 1)
    have hlift := cover_raise_existing_prime (C := C) (G := G) hv hq hqv ha
      (by simpa only [hvn] using hgap) (by simpa only [hvn] using hcov) hbudget
    simpa only [hvn, n, Nat.mul_assoc, mul_comm k q] using hlift

end OddWeirdSubproblems

namespace OddWeirdSubproblems

theorem freshPrime_deficiency_lt {u s t r : ℕ} (hu : 0 < u) (ht : 1 < t)
    (hs : s ≤ 2 * u)
    (hratio : 2 < ((s : ℚ) / u) * ((t : ℚ) / ((t : ℚ) - 1)) ^ r) :
    (2 * u - s) * t < 2 * r * u := by
  have huq : (0 : ℚ) < u := by exact_mod_cast hu
  have htq : (1 : ℚ) < t := by exact_mod_cast ht
  have htq0 : (0 : ℚ) < t := zero_lt_one.trans htq
  have hz : (0 : ℚ) < ((t : ℚ) - 1) / t := div_pos (sub_pos.mpr htq) htq0
  have hrecip : ((t : ℚ) / ((t : ℚ) - 1)) ^ r =
      ((((t : ℚ) - 1) / t) ^ r)⁻¹ := by
    rw [← inv_pow, inv_div]
  rw [hrecip, ← div_eq_mul_inv, lt_div_iff₀ (pow_pos hz r)] at hratio
  have hzsub : ((t : ℚ) - 1) / t - 1 = -(1 / (t : ℚ)) := by
    rw [sub_div, div_self htq0.ne', sub_sub_cancel_left]
  have hbern := one_add_mul_sub_le_pow ((by norm_num : (-1 : ℚ) ≤ 0).trans hz.le) r
  rw [hzsub, mul_neg, ← sub_eq_add_neg, mul_one_div] at hbern
  have hmul := mul_lt_mul_of_pos_right
    ((lt_div_iff₀ huq).mp ((mul_le_mul_of_nonneg_left hbern (by norm_num : (0 : ℚ) ≤ 2)).trans_lt
      hratio)) htq0
  have hclear : 2 * (1 - (r : ℚ) / t) * (u : ℚ) * (t : ℚ) =
      2 * (u : ℚ) * (t : ℚ) - 2 * (r : ℚ) * (u : ℚ) := by
    calc
      _ = 2 * (u : ℚ) * ((1 - (r : ℚ) / t) * (t : ℚ)) := by ring
      _ = _ := by rw [sub_mul, one_mul, div_mul_cancel₀ _ htq0.ne']; ring
  rw [hclear] at hmul
  have hq : (2 * (u : ℚ) - s) * (t : ℚ) < 2 * (r : ℚ) * (u : ℚ) := by
    nlinarith only [hmul]
  exact_mod_cast (show (((2 * u - s : ℕ) : ℚ) * (t : ℚ)) < 2 * (r : ℚ) * (u : ℚ) by
    simpa only [Nat.cast_sub hs, Nat.cast_mul, Nat.cast_ofNat] using hq)

theorem freshPrimeBudget_of_ratio {u s t P r : ℕ} (hu : 0 < u) (ht : 1 < t)
    (hus : u ≤ s) (hs : s ≤ 2 * u) (hP : 2 * r ≤ P) (hPt : P ≤ t)
    (hratio : 2 < ((s : ℚ) / u) * ((t : ℚ) / ((t : ℚ) - 1)) ^ r) :
    (2 * u - s) * t < 2 * r * u ∧ (P - 2 * r) * u < P * (s - u) := by
  have htbudget := freshPrime_deficiency_lt hu ht hs hratio
  have hPbudget := (Nat.mul_le_mul_left (2 * u - s) hPt).trans_lt htbudget
  have hsum : 2 * u - s + (s - u) = u := by omega
  have h₁ := congrArg (fun n : ℕ => P * n) hsum
  have h₂ := congrArg (fun n : ℕ => n * u) (Nat.sub_add_cancel hP)
  simp only [Nat.mul_add, Nat.add_mul] at h₁ h₂
  rw [Nat.mul_comm (2 * u - s) P] at hPbudget
  exact ⟨htbudget, by omega⟩

theorem freshPrimeBudget {u t P r : ℕ} (hu : 0 < u) (hdef : u.Deficient)
    (ht : 1 < t) (hP : 2 * r ≤ P) (hPt : P ≤ t)
    (hratio : 2 < u.abundancyIndex * ((t : ℚ) / ((t : ℚ) - 1)) ^ r) :
    (2 * u - ∑ d ∈ u.divisors, d) * t < 2 * r * u ∧
      (P - 2 * r) * u < P * (∑ d ∈ u.properDivisors, d) := by
  have hsum : (∑ d ∈ u.divisors, d) = (∑ d ∈ u.properDivisors, d) + u :=
    Nat.sum_divisors_eq_sum_properDivisors_add_self
  have hus : u ≤ ∑ d ∈ u.divisors, d := by omega
  have hs : (∑ d ∈ u.divisors, d) ≤ 2 * u := by
    unfold Nat.Deficient at hdef
    omega
  have h := freshPrimeBudget_of_ratio hu ht hus hs hP hPt hratio
  simpa only [hsum, Nat.add_sub_cancel_right] using h

theorem abundancyIndex_le_pow_of_fresh_primes {v t r : ℕ} (hv : 0 < v) (ht : 1 < t)
    (hcard : v.primeFactors.card ≤ r) (hmin : ∀ p ∈ v.primeFactors, t ≤ p) :
    v.abundancyIndex ≤ ((t : ℚ) / ((t : ℚ) - 1)) ^ r := by
  let localIndex (p : ℕ) : ℚ :=
    (∑ i ∈ Finset.range (v.factorization p + 1), (p : ℚ) ^ i) /
      (p : ℚ) ^ v.factorization p
  have hindex : v.abundancyIndex = ∏ p ∈ v.primeFactors, localIndex p := by
    have hsigma := ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul
      (k := 1) hv.ne'
    rw [ArithmeticFunction.sigma_one_apply] at hsigma
    simp only [mul_one] at hsigma
    rw [Nat.abundancyIndex, hsigma]
    conv_lhs => arg 2; rw [Nat.prod_primeFactors_pow_factorization hv.ne']
    simp only [localIndex, Nat.cast_prod, Nat.cast_sum, Nat.cast_pow, ← Finset.prod_div_distrib]
  have htq : (1 : ℚ) < t := by exact_mod_cast ht
  have hone : (1 : ℚ) ≤ (t : ℚ) / ((t : ℚ) - 1) := by
    exact (one_le_div (sub_pos.mpr htq)).mpr (by linarith)
  rw [hindex]
  refine (Finset.prod_le_prod (g := fun _ => (t : ℚ) / ((t : ℚ) - 1))
    (fun p _ => ?_) (fun p hp => ?_)).trans ?_
  · unfold localIndex
    exact div_nonneg (Finset.sum_nonneg fun _ _ => pow_nonneg (Nat.cast_nonneg p) _)
      (pow_nonneg (Nat.cast_nonneg p) _)
  · have hpq : (t : ℚ) ≤ p := by exact_mod_cast hmin p hp
    have hpq1 := htq.trans_le hpq
    calc
      localIndex p ≤ (p : ℚ) / ((p : ℚ) - 1) := by
        unfold localIndex
        rw [div_le_div_iff₀ (pow_pos (show (0 : ℚ) < p by linarith) _) (sub_pos.mpr hpq1),
          geom_sum_mul, pow_succ]
        linarith
      _ ≤ (t : ℚ) / ((t : ℚ) - 1) := by
        rw [div_le_div_iff₀ (sub_pos.mpr hpq1) (sub_pos.mpr htq)]
        nlinarith
  · rw [Finset.prod_const]
    exact pow_le_pow_right₀ hone hcard

theorem freshPrimeBudget_of_coprime_completion {u v t P r : ℕ}
    (hdef : u.Deficient) (hcop : u.Coprime v) (habund : (u * v).Abundant)
    (ht : 1 < t) (hP : 2 * r ≤ P) (hPt : P ≤ t)
    (hcard : v.primeFactors.card ≤ r) (hmin : ∀ p ∈ v.primeFactors, t ≤ p) :
    (2 * u - ∑ d ∈ u.divisors, d) * t < 2 * r * u ∧
      (P - 2 * r) * u < P * (∑ d ∈ u.properDivisors, d) := by
  have hu := Nat.pos_of_mul_pos_right habund.pos
  have hv := Nat.pos_of_mul_pos_left habund.pos
  have hidx := Nat.abundant_iff_two_lt_abundancyIndex.mp habund
  have hmul : (u * v).abundancyIndex = u.abundancyIndex * v.abundancyIndex := by
    simp only [Nat.abundancyIndex, hcop.sum_divisors_mul, Nat.cast_mul, div_mul_div_comm]
  rw [hmul] at hidx
  have huindex : 0 ≤ u.abundancyIndex := by unfold Nat.abundancyIndex; positivity
  exact freshPrimeBudget hu hdef ht hP hPt
    (hidx.trans_le (mul_le_mul_of_nonneg_left
      (abundancyIndex_le_pow_of_fresh_primes hv ht hcard hmin) huindex))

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

theorem erase_coordinate {fs : Coordinates} {p e : ℕ}
    (hv : PrimeCoordinates fs) (hm : (p, e) ∈ fs) :
    let rest := fs.erase (p, e)
    PrimeCoordinates rest ∧ p.Prime ∧ ¬p ∣ number rest ∧ number fs = number rest * p ^ e := by
  intro rest
  have hrest : PrimeCoordinates rest :=
    ⟨fun x hx => hv.1 x (List.erase_subset hx), hv.2.erase (p, e)⟩
  have hp := hv.1 (p, e) hm
  have hpw : (fs.map Prod.fst).Pairwise (· ≠ ·) :=
    List.pairwise_map.mpr (hv.2.imp fun h => Nat.ne_of_lt h)
  have hperm := List.perm_cons_erase hm
  have hn : p ∉ rest.map Prod.fst := by
    have hd := (hperm.map Prod.fst).nodup_iff.mp hpw
    exact (List.nodup_cons.mp hd).1
  have hfresh (x : ℕ × ℕ) (hx : x ∈ rest) : p ≠ x.1 := by
    intro he
    apply hn
    rw [he]
    exact List.mem_map_of_mem hx
  refine ⟨hrest, hp, hp.coprime_iff_not_dvd.mp (coprime_coordinateProduct hp hrest.1 hfresh), ?_⟩
  have hnum := (hperm.map (fun x => x.1 ^ x.2)).prod_nat
  simpa [number, Nat.mul_comm] using hnum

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

private theorem affine_mul_bound_of_le {base u a b c : ℕ}
    (hbase : 0 < base) (hu : base ≤ u) (h : a * base + c ≤ b * base) :
    a * u + c ≤ b * u := by
  have hab : a ≤ b := (Nat.mul_le_mul_right_iff hbase).mp (le_trans (Nat.le_add_right _ _) h)
  have hd := Nat.mul_le_mul_left (b - a) hu
  have hb := Nat.sub_add_cancel hab
  have hb₁ := congrArg (· * base) hb
  have hb₂ := congrArg (· * u) hb
  rw [Nat.add_mul] at hb₁ hb₂
  omega

def FreshIntervalBudget (base P r C G M : ℕ) : Prop :=
  let R := base * (P - 2 * r)
  let Z := base * P
  let K := (2 * C - 1) * P
  2 * r * G * Z + M * K ≤ M * R ∧ Z + K ≤ (P + 1) * R

instance (base P r C G M : ℕ) : Decidable (FreshIntervalBudget base P r C G M) := by
  unfold FreshIntervalBudget
  infer_instance

theorem FreshIntervalBudget.lift {base P r C G M u v p a : ℕ}
    (hbudget : FreshIntervalBudget base P r C G M) (hbase : 0 < base) (hle : base ≤ u)
    (hC : 0 < C) (hP : 2 * r < P) (hPt : P ≤ p)
    (hp : p.Prime) (hpu : ¬ p ∣ u) (hdef : u.Deficient)
    (hcop : u.Coprime v) (hA : (u * v).Abundant)
    (hcard : v.primeFactors.card ≤ r) (hmin : ∀ q ∈ v.primeFactors, p ≤ q)
    (hM : M ∣ 2 * u - ∑ d ∈ u.divisors, d) (hgap : GapUpTo u G)
    (hcover : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C)) :
    Covered (u * p ^ a).properDivisors C ((∑ d ∈ (u * p ^ a).properDivisors, d) - C) := by
  let T := ∑ d ∈ u.properDivisors, d
  let delta := 2 * u - ∑ d ∈ u.divisors, d
  let k := 2 * C - 1
  have hu := hbase.trans_le hle
  have hp0 : 0 < P := Nat.zero_le _ |>.trans_lt hP
  have hT : T < u := hdef
  have hs := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u)
  have hdelta : 0 < delta := by dsimp [delta, T] at *; omega
  have hM0 : 0 < M := Nat.pos_of_dvd_of_pos hM hdelta
  have hMle := Nat.le_of_dvd hdelta hM
  have ⟨hpbound, hTbound⟩ :=
    freshPrimeBudget_of_coprime_completion hdef hcop hA hp.one_lt hP.le hPt hcard hmin
  change delta * p < 2 * r * u at hpbound
  change (P - 2 * r) * u < P * T at hTbound
  have ha₁ : (2 * r * G * P) * u + M * (k * P) ≤ (M * (P - 2 * r)) * u := by
    apply affine_mul_bound_of_le hbase hle
    simpa only [FreshIntervalBudget, k, Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using hbudget.1
  have hb₁ : p * G + k ≤ T := by
    apply (Nat.mul_le_mul_right_iff (Nat.mul_pos hM0 hp0)).mp
    calc
      (p * G + k) * (M * P) ≤ (2 * r * G * P) * u + M * (k * P) := by
        have hm := Nat.mul_le_mul_right (G * P)
          ((Nat.mul_le_mul_right p hMle).trans hpbound.le)
        rw [Nat.add_mul]
        apply Nat.add_le_add
        · simpa only [Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using hm
        · exact le_of_eq (by ac_rfl)
      _ ≤ (M * (P - 2 * r)) * u := ha₁
      _ ≤ T * (M * P) := by
        simpa only [Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using
          Nat.mul_le_mul_left M hTbound.le
  have ha₂ : P * u + k * P ≤ ((P + 1) * (P - 2 * r)) * u := by
    apply affine_mul_bound_of_le hbase hle
    simpa only [FreshIntervalBudget, k, Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using hbudget.2
  have hb₂ : u + k ≤ (p + 1) * T := by
    apply (Nat.mul_le_mul_right_iff hp0).mp
    calc
      (u + k) * P = P * u + k * P := by rw [Nat.add_mul, mul_comm u P]
      _ ≤ ((P + 1) * (P - 2 * r)) * u := ha₂
      _ ≤ ((P + 1) * T) * P := by
        simpa only [Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using
          Nat.mul_le_mul_left (P + 1) hTbound.le
      _ ≤ ((p + 1) * T) * P := by
        exact Nat.mul_le_mul_right P (Nat.mul_le_mul_right T (Nat.succ_le_succ hPt))
  have ha := cover_raise_coprime_prime_power_add (a := 0) hu hp hpu hC
    (Finset.sort_nodup _ _) (Finset.sort_toFinset _ _) hgap.prefixGapBound_sort
  simp only [pow_zero, mul_one, zero_add, pow_one] at ha
  refine ha hcover (by dsimp [k] at hb₁; omega) ?_ a
  change u + 2 * C ≤ T + p * T + 1
  rw [Nat.add_mul, Nat.one_mul] at hb₂
  dsimp [k] at hb₂
  omega

theorem coordinatePrime_dvd_exists {p : ℕ} {ys : Coordinates} (hp : p.Prime)
    (hvalid : ∀ x ∈ ys, x.1.Prime) (hd : p ∣ number ys) : ∃ x ∈ ys, x.1 = p := by
  induction ys with
  | nil =>
    have h := Nat.dvd_one.mp (show p ∣ 1 by simpa [number] using hd)
    exact (hp.ne_one h).elim
  | cons y ys ih =>
    rw [number_cons] at hd
    rcases hp.dvd_mul.mp hd with h | h
    · rcases (Nat.dvd_prime (hvalid y (by simp))).mp (hp.dvd_of_dvd_pow h) with h | h
      · exact (hp.ne_one h).elim
      · exact ⟨y, by simp, h.symm⟩
    · obtain ⟨q, hq, he⟩ := ih (fun x hx => hvalid x (List.mem_cons_of_mem _ hx)) h
      exact ⟨q, List.mem_cons_of_mem _ hq, he⟩

theorem primeFactors_card_number_le {ys : Coordinates} (hv : ∀ x ∈ ys, x.1.Prime) :
    (number ys).primeFactors.card ≤ ys.length := by
  have hsub : (number ys).primeFactors ⊆ (ys.map Prod.fst).toFinset := by
    intro p hp
    obtain ⟨x, hx, he⟩ := coordinatePrime_dvd_exists
      (Nat.prime_of_mem_primeFactors hp) hv (Nat.dvd_of_mem_primeFactors hp)
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, hx, he⟩)
  exact (card_le_card hsub).trans (by simpa using List.toFinset_card_le (ys.map Prod.fst))

theorem properDivisors_subset_of_dvd {u v : ℕ} (hv : 0 < v) (huv : u ∣ v) :
    u.properDivisors ⊆ v.properDivisors := by
  intro d h
  obtain ⟨hd, hlt⟩ := Nat.mem_properDivisors.mp h
  exact Nat.mem_properDivisors.mpr ⟨hd.trans huv, hlt.trans_le (Nat.le_of_dvd hv huv)⟩

private theorem tailFits_mono_start {xs : Coordinates} {p q : ℕ} (hle : p ≤ q)
    (h : TailFits q xs) : TailFits p xs := by
  cases xs with
  | nil => trivial
  | cons x xs =>
    obtain ⟨u, e⟩ := x
    exact ⟨hle.trans h.1, h.2⟩

theorem cover_fresh_tail_with_lift {base P r C G M u : ℕ} {ys : Coordinates}
    (hbase : 0 < base) (hbu : base ≤ u) (hG : 0 < G)
    (lift : ∀ {x v p a}, base ≤ x → P ≤ p → p.Prime → ¬ p ∣ x → x.Deficient →
      x.Coprime v → (x * v).Abundant → v.primeFactors.card ≤ r →
      (∀ q ∈ v.primeFactors, p ≤ q) → M ∣ (2 * x - ∑ d ∈ x.divisors, d) →
      GapUpTo x G →
      Covered x.properDivisors C ((∑ d ∈ x.properDivisors, d) - C) →
      Covered (x * p ^ a).properDivisors C ((∑ d ∈ (x * p ^ a).properDivisors, d) - C))
    (hv : PrimeCoordinates ys) (htail : TailFits P ys) (hr : ys.length ≤ r)
    (hcop : u.Coprime (number ys))
    (hA : (u * number ys).Abundant)
    (hprim : ∀ d ∈ (u * number ys).properDivisors, d.Deficient)
    (hsigma : M ∣ ∑ d ∈ u.divisors, d) (h2u : M ∣ 2 * u)
    (hCT : 2 * C ≤ ∑ d ∈ u.properDivisors, d)
    (hlow : DenseLowSums u.properDivisors C G)
    (hcover : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C)) :
    Covered (u * number ys).properDivisors C ((∑ d ∈ (u * number ys).properDivisors, d) - C) := by
  induction ys generalizing u with
  | nil => simpa [number] using hcover
  | cons y ys ih =>
    obtain ⟨p, e⟩ := y
    obtain ⟨hPt, _, hp, _, he, htail'⟩ := htail
    have hu : 0 < u := hbase.trans_le hbu
    have hv' : PrimeCoordinates ys :=
      ⟨fun x hx => hv.1 x (List.mem_cons_of_mem _ hx), (List.pairwise_cons.mp hv.2).2⟩
    have he' : 1 ≤ e := by omega
    have hnum : 1 < number ((p, e) :: ys) := by
      rw [number_cons]
      have hw : p ≤ p ^ e := by simpa using Nat.pow_le_pow_right hp.pos he'
      exact (hp.one_lt.trans_le hw).trans_le (Nat.le_mul_of_pos_right _ (number_pos hv'.1))
    have hdef : u.Deficient := hprim u (Nat.mem_properDivisors.mpr
      ⟨dvd_mul_right _ _, by simpa using Nat.mul_lt_mul_of_pos_left hnum hu⟩)
    have hM := Nat.dvd_sub h2u hsigma
    have hpmin (q : ℕ) (hq : q ∈ (number ((p, e) :: ys)).primeFactors) : p ≤ q := by
      obtain ⟨x, hx, hxe⟩ := coordinatePrime_dvd_exists (Nat.prime_of_mem_primeFactors hq)
        hv.1 (Nat.dvd_of_mem_primeFactors hq)
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hxe.symm ▸ le_rfl
      · exact hxe ▸ ((List.pairwise_cons.mp hv.2).1 x hx).le
    have hpu : u.Coprime p := by
      apply hcop.of_dvd_right
      rw [number_cons]
      exact (dvd_pow_self p (by omega : e ≠ 0)).trans (dvd_mul_right _ _)
    have hc : Covered (u * p ^ e).properDivisors C
        ((∑ d ∈ (u * p ^ e).properDivisors, d) - C) :=
      lift hbu hPt hp (hp.coprime_iff_not_dvd.mp hpu.symm) hdef
        hcop hA ((primeFactors_card_number_le hv.1).trans hr) hpmin hM
        (gapUpTo_of_central_and_low hG hCT hcover hlow) hcover
    let u' := u * p ^ e
    have hu' : 0 < u' := Nat.mul_pos hu (pow_pos hp.pos _)
    have hdiv : u ∣ u' := dvd_mul_right _ _
    have hsub := properDivisors_subset_of_dvd hu' hdiv
    have heq : u * number ((p, e) :: ys) = u' * number ys := by
      rw [number_cons, Nat.mul_assoc]
    rw [heq] at hA hprim ⊢
    apply ih (hbu.trans (Nat.le_of_dvd hu' hdiv)) hv' _ _ _ hA hprim _ _
      (hCT.trans (sum_le_sum_of_subset hsub)) (hlow.mono hsub) hc
    · exact tailFits_mono_start (show P ≤ p + 2 by omega) htail'
    · exact (Nat.le_succ _).trans hr
    · apply Nat.Coprime.mul_left
      · apply hcop.of_dvd_right
        rw [number_cons]
        exact dvd_mul_left _ _
      · apply Nat.Coprime.pow_left
        exact coprime_coordinateProduct hp hv'.1
          (fun x hx => ((List.pairwise_cons.mp hv.2).1 x hx).ne)
    · change M ∣ ∑ d ∈ (u * p ^ e).divisors, d
      rw [(hpu.pow_right e).sum_divisors_mul]
      exact hsigma.trans (dvd_mul_right _ _)
    · exact h2u.trans (by dsimp [u']; rw [← Nat.mul_assoc]; exact dvd_mul_right _ _)

theorem cover_fresh_tail {base P r C G M u : ℕ} {ys : Coordinates}
    (hbase : 0 < base) (hbu : base ≤ u) (hC : 0 < C) (hG : 0 < G)
    (hP : 2 * r < P) (hbudget : FreshIntervalBudget base P r C G M)
    (hv : PrimeCoordinates ys) (htail : TailFits P ys) (hr : ys.length ≤ r)
    (hcop : u.Coprime (number ys))
    (hA : (u * number ys).Abundant)
    (hprim : ∀ d ∈ (u * number ys).properDivisors, d.Deficient)
    (hsigma : M ∣ ∑ d ∈ u.divisors, d) (h2u : M ∣ 2 * u)
    (hCT : 2 * C ≤ ∑ d ∈ u.properDivisors, d)
    (hlow : DenseLowSums u.properDivisors C G)
    (hcover : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C)) :
    Covered (u * number ys).properDivisors C ((∑ d ∈ (u * number ys).properDivisors, d) - C) :=
  cover_fresh_tail_with_lift hbase hbu hG (fun hx => hbudget.lift hbase hx hC hP)
    hv htail hr hcop hA hprim hsigma h2u hCT hlow hcover

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

private def properSum (n : ℕ) : ℕ := ∑ d ∈ n.properDivisors, d

private theorem sumDivisors_fresh_pow {u q : ℕ} (hq : q.Prime) (hqu : ¬ q ∣ u)
    (a : ℕ) :
    (∑ d ∈ (u * q ^ a).divisors, d) =
      (∑ d ∈ u.divisors, d) * ∑ j ∈ range (a + 1), q ^ j := by
  rw [((hq.coprime_iff_not_dvd.mpr hqu).symm.pow_right a).sum_divisors_mul,
    Nat.sum_divisors_prime_pow hq]

private theorem properSum_fresh_pow_step {u q : ℕ} (hq : q.Prime) (hqu : ¬ q ∣ u)
    (a : ℕ) :
    properSum (u * q ^ (a + 1)) = properSum (u * q ^ a) + q ^ (a + 1) * properSum u +
      u * q ^ a := by
  have h := calc
    (∑ d ∈ (u * q ^ (a + 1)).divisors, d) =
        (∑ d ∈ u.divisors, d) * ∑ j ∈ range (a + 1 + 1), q ^ j :=
      sumDivisors_fresh_pow hq hqu (a + 1)
    _ = (∑ d ∈ (u * q ^ a).divisors, d) + (∑ d ∈ u.divisors, d) * q ^ (a + 1) := by
      rw [sum_range_succ, Nat.mul_add, sumDivisors_fresh_pow hq hqu a]
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * q ^ (a + 1)),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * q ^ a),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u), Nat.add_mul,
    mul_comm (∑ d ∈ u.properDivisors, d)] at h
  unfold properSum
  omega

private theorem properSum_scale_le_fresh_pow {u q : ℕ} (hq : q.Prime) (hqu : ¬ q ∣ u)
    (a : ℕ) : q * properSum (u * q ^ a) ≤ properSum (u * q ^ (a + 1)) := by
  have h : (∑ d ∈ (u * q ^ (a + 1)).divisors, d) =
      q * (∑ d ∈ (u * q ^ a).divisors, d) + ∑ d ∈ u.divisors, d := by
    rw [sumDivisors_fresh_pow hq hqu (a + 1), sumDivisors_fresh_pow hq hqu a,
      geom_sum_succ, Nat.mul_add, Nat.mul_one, mul_left_comm]
  have hscale : u * q ^ (a + 1) = q * (u * q ^ a) := by
    rw [pow_succ]
    ac_rfl
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * q ^ (a + 1)),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * q ^ a), Nat.mul_add] at h
  conv at h =>
    lhs
    arg 2
    rw [hscale]
  unfold properSum
  omega

private theorem cover_raise_fresh_pow_alternate {u q a C G : ℕ} {ds : List ℕ}
    (hu : 1 < u) (hq : q.Prime) (hqu : ¬ q ∣ u) (hnd : ds.Nodup)
    (hds : ds.toFinset = u.properDivisors.erase 1) (hgap : PrefixGapBound (G + 1) ds) :
    let m := u * q ^ a
    let v := q ^ (a + 1)
    let T := properSum m
    Covered m.properDivisors C (T - C) →
      v + 2 * C ≤ T + 1 →
      m + 2 * C ≤ T + v + 1 →
      v * G + 2 * C ≤ T + m + 1 →
      Covered (u * q ^ (a + 1)).properDivisors C (properSum (u * q ^ (a + 1)) - C) := by
  intro m v T hcover hfirst hsecond hthird
  let n := u * q ^ (a + 1)
  let ws := ds.map (v * ·)
  have hv : 0 < v := pow_pos hq.pos _
  have hm : 0 < m := Nat.mul_pos (Nat.zero_lt_one.trans hu) (pow_pos hq.pos _)
  have hn : n = m * q := by simp only [n, m, pow_succ, mul_assoc]
  have hvnot : ¬ v ∣ m := by
    intro h
    apply hqu
    apply (Nat.mul_dvd_mul_iff_left (pow_pos hq.pos a)).mp
    simpa only [v, m, pow_succ, mul_comm q, mul_comm u] using h
  have hvm : v ≠ m := fun he => hvnot (he ▸ dvd_rfl)
  have hvfresh : v ∉ m.properDivisors := fun h => hvnot (Nat.mem_properDivisors.mp h).1
  have hmfresh : m ∉ insert v m.properDivisors := by
    intro h
    rcases Finset.mem_insert.mp h with he | hm'
    · exact hvm he.symm
    · exact Nat.self_notMem_properDivisors hm'
  have hcover₁ := subsetSumIntervalInsert hvfresh hcover (by omega : C + v ≤ T - C + 1)
  have hcover₂ := subsetSumIntervalInsert hmfresh hcover₁ (by omega : C + m ≤ T - C + v + 1)
  have hinterval : Covered (insert m (insert v m.properDivisors)) C (T + v + m - C) := by
    rwa [show T + v + m - C = T - C + v + m by omega]
  have hval {d : ℕ} (hd : d ∈ ws.toFinset) : ∃ e ∈ u.properDivisors, e ≠ 1 ∧ d = v * e := by
    obtain ⟨e, he, heq⟩ := List.mem_map.mp (List.mem_toFinset.mp hd)
    have hei := Finset.mem_erase.mp (hds ▸ List.mem_toFinset.mpr he)
    exact ⟨e, hei.2, hei.1, heq.symm⟩
  have hdisjoint : Disjoint (insert m (insert v m.properDivisors)) ws.toFinset := by
    apply Finset.disjoint_left.mpr
    intro d hd hd'
    obtain ⟨e, _, he, rfl⟩ := hval hd'
    rcases Finset.mem_insert.mp hd with hm' | hd
    · exact hvnot ⟨e, hm'.symm⟩
    rcases Finset.mem_insert.mp hd with hv' | hd
    · apply he
      apply mul_left_cancel₀ hv.ne'
      simpa only [mul_one] using hv'
    · exact hvnot ((dvd_mul_right v e).trans (Nat.mem_properDivisors.mp hd).1)
  have hws : ws.Nodup := hnd.map (mul_right_injective₀ hv.ne')
  have hwidth : v * (G + 1) + 2 * C ≤ T + v + m + 1 := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hfinal := cover_of_fresh_prefixGapBound hinterval hws hdisjoint (hgap.scale v) hwidth
  have hsub : insert m (insert v m.properDivisors) ∪ ws.toFinset ⊆ n.properDivisors := by
    have hmlt : m < n := by
      rw [hn]
      simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hq.one_lt hm
    have hmdvd : m ∣ n := hn ▸ dvd_mul_right m q
    intro d hd
    rcases Finset.mem_union.mp hd with hd | hd
    · rcases Finset.mem_insert.mp hd with rfl | hd
      · exact Nat.mem_properDivisors.mpr ⟨hmdvd, hmlt⟩
      rcases Finset.mem_insert.mp hd with rfl | hd
      · refine Nat.mem_properDivisors.mpr ⟨dvd_mul_left v u, ?_⟩
        simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hu hv
      · obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp hd
        exact Nat.mem_properDivisors.mpr ⟨hdvd.trans hmdvd, hlt.trans hmlt⟩
    · obtain ⟨e, he, _, rfl⟩ := hval hd
      obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp he
      change v * e ∈ (u * v).properDivisors
      rw [mul_comm u v]
      exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_left v hdvd, Nat.mul_lt_mul_of_pos_left hlt hv⟩
  have hone : 1 ∈ u.properDivisors := Nat.mem_properDivisors.mpr ⟨one_dvd _, hu⟩
  have hsum : ds.sum + 1 = properSum u := by
    rw [← sum_toFinset_of_nodup hnd, hds]
    exact Finset.sum_erase_add _ (fun d => d) hone
  have hscaled : ws.sum = v * ds.sum := by
    simpa only [List.map_id, ws, id_eq] using List.sum_map_mul_left ds id v
  have htotal : properSum n = T + v + m + ws.sum := by
    rw [show properSum n = T + v * properSum u + m from properSum_fresh_pow_step hq hqu a,
      ← hsum, hscaled, Nat.mul_add, Nat.mul_one]
    ac_rfl
  change Covered n.properDivisors C (properSum n - C)
  rw [htotal]
  exact cover_mono hsub hfinal

theorem cover_coprime_prime_power_alternate {u q C G : ℕ}
    (hu : 0 < u) (hq : q.Prime) (hqu : ¬ q ∣ u) (hC : 0 < C)
    (hgap : GapUpTo u G) :
    let T := ∑ d ∈ u.properDivisors, d
    Covered u.properDivisors C (T - C) →
    q + 2 * C ≤ T + 1 →
    u + 2 * C ≤ T + q + 1 →
    q * G + 2 * C ≤ T + u + 1 →
    ∀ a : ℕ, Covered (u * q ^ a).properDivisors C ((∑ d ∈ (u * q ^ a).properDivisors, d) - C) := by
  intro T hcover hfirst hsecond hthird
  have hu' : 1 < u := by
    by_contra! h
    have he : u = 1 := by omega
    have hT : T = 0 := by simp [T, he]
    have hp := hq.one_lt
    omega
  let ds := (u.properDivisors.erase 1).sort
  have hone : 1 ∈ u.properDivisors := Nat.mem_properDivisors.mpr ⟨one_dvd _, hu'⟩
  have hs : u.properDivisors.sort = 1 :: ds := by
    calc
      _ = (insert 1 (u.properDivisors.erase 1)).sort := by rw [Finset.insert_erase hone]
      _ = _ := by
        apply Finset.sort_insert (· ≤ ·)
        · intro d hd
          have hdiv := (Nat.mem_properDivisors.mp ((Finset.mem_erase.mp hd).2)).1
          exact Nat.pos_of_dvd_of_pos hdiv hu
        · simp
  have hds : ds.toFinset = u.properDivisors.erase 1 := Finset.sort_toFinset _ _
  have hrest : PrefixGapBound (G + 1) ds := by
    have hg := hgap.prefixGapBound_sort
    rw [hs] at hg
    exact hg.2
  let M (a : ℕ) := u * q ^ a
  let V (a : ℕ) := q ^ (a + 1)
  let S (a : ℕ) := properSum (M a)
  have hpush {x y : ℕ} (h : x + 2 * C ≤ y + 1) : q * x + 2 * C ≤ q * y + 1 := by
    have hm := Nat.mul_le_mul_left q (show x + (2 * C - 1) ≤ y by omega)
    rw [Nat.mul_add] at hm
    have hl := Nat.le_mul_of_pos_left (2 * C - 1) hq.pos
    omega
  have hall (a : ℕ) : Covered (M a).properDivisors C (S a - C) ∧
      V a + 2 * C ≤ S a + 1 ∧ M a + 2 * C ≤ S a + V a + 1 ∧
      V a * G + 2 * C ≤ S a + M a + 1 := by
    induction a with
    | zero => simpa [M, V, S, properSum, T] using ⟨hcover, hfirst, hsecond, hthird⟩
    | succ a ih =>
      obtain ⟨hc, h₁, h₂, h₃⟩ := ih
      have hm : M (a + 1) = q * M a := by unfold M; rw [pow_succ]; ac_rfl
      have hv : V (a + 1) = q * V a := by simp only [V, pow_succ']
      have hs : q * S a ≤ S (a + 1) := properSum_scale_le_fresh_pow hq hqu a
      refine ⟨cover_raise_fresh_pow_alternate (a := a) hu' hq hqu
          (Finset.sort_nodup _ _) hds hrest hc h₁ h₂ h₃, ?_, ?_, ?_⟩
      · rw [hv]
        exact (hpush h₁).trans (Nat.add_le_add_right hs 1)
      · rw [hm, hv]
        have hh := hpush h₂
        rw [Nat.mul_add] at hh
        exact hh.trans (Nat.add_le_add_right (Nat.add_le_add_right hs _) 1)
      · rw [hv, mul_assoc, hm]
        have hh := hpush h₃
        rw [Nat.mul_add] at hh
        exact hh.trans (Nat.add_le_add_right (Nat.add_le_add_right hs _) 1)
  intro a
  exact (hall a).1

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

private theorem affine_mul_mono {base u a b c : ℕ}
    (hb : 0 < base) (hu : base ≤ u) (h : a * base + c ≤ b * base) :
    a * u + c ≤ b * u := by
  have hab : a ≤ b := (Nat.mul_le_mul_right_iff hb).mp (le_trans (Nat.le_add_right _ _) h)
  have hbase : c ≤ (b - a) * base := by
    have he := congrArg (· * base) (Nat.sub_add_cancel hab)
    rw [Nat.add_mul] at he
    omega
  have hnew := hbase.trans (Nat.mul_le_mul_left _ hu)
  have he := congrArg (· * u) (Nat.sub_add_cancel hab)
  rw [Nat.add_mul] at he
  omega

theorem FreshTwoCaseBudget.alternatives {base u T P r C G M p : ℕ}
    (h : FreshTwoCaseBudget base P r C G M) (hbase : 0 < base) (hle : base ≤ u)
    (hC : 0 < C) (hP : 2 * r < P) (hPp : P ≤ p) (hT : T < u)
    (hM : M ∣ u - T) (hprime : (u - T) * p < 2 * r * u)
    (hratio : (P - 2 * r) * u < P * T) :
    (p * G + 2 * C ≤ T + 1 ∧ u + 2 * C ≤ (p + 1) * T + 1) ∨
    (p + 2 * C ≤ T + 1 ∧ u + 2 * C ≤ T + p + 1 ∧
      p * G + 2 * C ≤ T + u + 1) := by
  let k := 2 * C - 1
  let R := (P - 2 * r) * u
  have hPpos : 0 < P := by omega
  have hdelta : 0 < u - T := by omega
  have hMpos : 0 < M := Nat.pos_of_dvd_of_pos hM hdelta
  have hMle : M ≤ u - T := Nat.le_of_dvd hdelta hM
  have hMp : M * p ≤ 2 * r * u := ((Nat.mul_le_mul_right p hMle).trans_lt hprime).le
  have hk₂ : k + 1 = 2 * C := by dsimp [k]; omega
  change 2 * r * (base * P) + M * (k * P) ≤ M * (base * (P - 2 * r)) ∧
    base * P + k * P ≤ (P + 1) * (base * (P - 2 * r)) ∧
    2 * r * G * (base * P) + M * (k * P) ≤ M * (base * (P - 2 * r) + base * P) ∧
    2 * r * G * base + (G + 1) * (k * P) ≤ base * (P - 2 * r) at h
  have ha : 2 * r * (u * P) + M * (k * P) ≤ M * R := by
    have hx : (2 * r * P) * base + M * (k * P) ≤ (M * (P - 2 * r)) * base :=
      by simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h.1
    simpa only [R, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using affine_mul_mono hbase hle hx
  have hb : u * P + k * P ≤ (P + 1) * R := by
    have hx : P * base + k * P ≤ ((P + 1) * (P - 2 * r)) * base :=
      by simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h.2.1
    simpa only [R, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using affine_mul_mono hbase hle hx
  have hc : 2 * r * G * (u * P) + M * (k * P) ≤ M * (R + P * u) := by
    have hx : (2 * r * G * P) * base + M * (k * P) ≤
        (M * (P - 2 * r + P)) * base := by
      simp only [Nat.mul_add, Nat.add_mul]
      simpa only [Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h.2.2.1
    have hv := affine_mul_mono hbase hle hx
    simpa only [R, Nat.mul_add, Nat.add_mul, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hv
  have hd : 2 * r * G * u + (G + 1) * (k * P) ≤ R := by
    apply affine_mul_mono hbase hle
    simpa only [Nat.mul_comm (P - 2 * r) base] using h.2.2.2
  have hR : R ≤ P * T := hratio.le
  have hqk : p + k ≤ T := by
    apply (Nat.mul_le_mul_right_iff (Nat.mul_pos hMpos hPpos)).mp
    calc
      (p + k) * (M * P) = (M * p) * P + M * (k * P) := by rw [Nat.add_mul]; ac_rfl
      _ ≤ 2 * r * (u * P) + M * (k * P) := by
        simpa only [Nat.mul_assoc] using Nat.add_le_add_right (Nat.mul_le_mul_right P hMp) _
      _ ≤ M * R := ha
      _ ≤ T * (M * P) := by
        simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using Nat.mul_le_mul_left M hR
  have hlast : u + k ≤ (p + 1) * T := by
    apply (Nat.mul_le_mul_right_iff hPpos).mp
    rw [Nat.add_mul]
    calc
      _ ≤ (P + 1) * R := hb
      _ ≤ (P + 1) * (P * T) := Nat.mul_le_mul_left _ hR
      _ ≤ (p + 1) * T * P := by
        have hm := Nat.mul_le_mul_right (P * T) (Nat.succ_le_succ hPp)
        simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hm
  by_cases hsmall : p * G + k ≤ T
  · left
    omega
  · right
    have hscaled : p * G + k ≤ T + u := by
      apply (Nat.mul_le_mul_right_iff (Nat.mul_pos hMpos hPpos)).mp
      calc
        (p * G + k) * (M * P) = (M * p) * (G * P) + M * (k * P) := by rw [Nat.add_mul]; ac_rfl
        _ ≤ 2 * r * G * (u * P) + M * (k * P) := by
          simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
            Nat.add_le_add_right (Nat.mul_le_mul_right (G * P) hMp) _
        _ ≤ M * (R + P * u) := hc
        _ ≤ (T + u) * (M * P) := by
          simpa only [Nat.mul_add, Nat.add_mul, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
            Nat.mul_le_mul_left M (Nat.add_le_add_right hR (P * u))
    have hmiss : G * (u - T + k) + k ≤ T := by
      apply (Nat.mul_le_mul_right_iff hPpos).mp
      have huT : (u - T) * P + T * P = u * P := by rw [← Nat.add_mul, Nat.sub_add_cancel hT.le]
      have hd₀ : P * u - T * P ≤ 2 * r * u := by
        have hsum : R + 2 * r * u = P * u := by
          unfold R
          rw [← Nat.add_mul, Nat.sub_add_cancel hP.le]
        have hRT : R ≤ T * P := by simpa only [Nat.mul_comm T P] using hR
        exact Nat.sub_le_iff_le_add.mpr (by
          rw [← hsum, Nat.add_comm]
          exact Nat.add_le_add_left hRT _)
      have he := Nat.mul_le_mul_left G hd₀
      have hd₁ : (u - T) * P = P * u - T * P := by
        rw [Nat.mul_comm P u]
        omega
      rw [← hd₁] at he
      calc
        _ = G * ((u - T) * P) + (G + 1) * (k * P) := by
          simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul]
          ac_rfl
        _ ≤ 2 * r * G * u + (G + 1) * (k * P) := by
          simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
            Nat.add_le_add_right he ((G + 1) * (k * P))
        _ ≤ R := hd
        _ ≤ T * P := by simpa only [Nat.mul_comm T P] using hR
    have hwide : u - T + k < p := by
      by_contra! hm
      have hx := Nat.mul_le_mul_right G hm
      rw [Nat.mul_comm (u - T + k) G] at hx
      omega
    exact ⟨by omega, by omega, by omega⟩

open Finset

theorem FreshTwoCaseBudget.lift {base P r C G M u v p a : ℕ}
    (hbudget : FreshTwoCaseBudget base P r C G M) (hbase : 0 < base) (hle : base ≤ u)
    (hC : 0 < C) (hP : 2 * r < P) (hPt : P ≤ p)
    (hp : p.Prime) (hpu : ¬ p ∣ u) (hdef : u.Deficient)
    (hcop : u.Coprime v) (hA : (u * v).Abundant)
    (hcard : v.primeFactors.card ≤ r) (hmin : ∀ q ∈ v.primeFactors, p ≤ q)
    (hM : M ∣ 2 * u - ∑ d ∈ u.divisors, d) (hgap : GapUpTo u G)
    (hcover : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C)) :
    Covered (u * p ^ a).properDivisors C ((∑ d ∈ (u * p ^ a).properDivisors, d) - C) := by
  let T := ∑ d ∈ u.properDivisors, d
  have hsum : (∑ d ∈ u.divisors, d) = T + u := Nat.sum_divisors_eq_sum_properDivisors_add_self
  have hdeficiency : 2 * u - (∑ d ∈ u.divisors, d) = u - T := by rw [hsum]; omega
  obtain ⟨hprime, hratio⟩ :=
    freshPrimeBudget_of_coprime_completion hdef hcop hA hp.one_lt hP.le hPt hcard hmin
  rw [hdeficiency] at hprime hM
  obtain ⟨hw, hlast⟩ | ⟨hfirst, hsecond, hthird⟩ :=
    hbudget.alternatives hbase hle hC hP hPt hdef hM hprime hratio
  · have hstep := cover_raise_coprime_prime_power_add (a := 0) (hbase.trans_le hle) hp hpu hC
      (Finset.sort_nodup _ _) (Finset.sort_toFinset _ _) hgap.prefixGapBound_sort
    simp only [pow_zero, mul_one, zero_add, pow_one] at hstep
    apply hstep hcover hw _ a
    change u + 2 * C ≤ T + p * T + 1
    calc
      _ ≤ (p + 1) * T + 1 := hlast
      _ = _ := by rw [Nat.add_mul, Nat.one_mul]; ac_rfl
  · exact cover_coprime_prime_power_alternate (hbase.trans_le hle) hp hpu hC hgap
      hcover hfirst hsecond hthird a

theorem cover_fresh_tail_of_twoCaseBudget {base P r C G M u : ℕ} {ys : Coordinates}
    (hbase : 0 < base) (hbu : base ≤ u) (hC : 0 < C) (hG : 0 < G)
    (hP : 2 * r < P) (hbudget : FreshTwoCaseBudget base P r C G M)
    (hv : PrimeCoordinates ys) (htail : TailFits P ys) (hr : ys.length ≤ r)
    (hcop : u.Coprime (number ys))
    (hA : (u * number ys).Abundant)
    (hprim : ∀ d ∈ (u * number ys).properDivisors, d.Deficient)
    (hsigma : M ∣ ∑ d ∈ u.divisors, d) (h2u : M ∣ 2 * u)
    (hCT : 2 * C ≤ ∑ d ∈ u.properDivisors, d)
    (hlow : DenseLowSums u.properDivisors C G)
    (hcover : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C)) :
    Covered (u * number ys).properDivisors C ((∑ d ∈ (u * number ys).properDivisors, d) - C) :=
  cover_fresh_tail_with_lift hbase hbu hG (fun hx => hbudget.lift hbase hx hC hP)
    hv htail hr hcop hA hprim hsigma h2u hCT hlow hcover

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def CentralCoverData.growUntil (low target : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | high, d :: ds =>
    if high < target && low + d ≤ high + 1 then
      d :: CentralCoverData.growUntil low target (high + d) ds
    else []

def buildCentralCover (fs : Coordinates) : CentralCoverData :=
  let n := number fs
  let total := divisorSum fs - n
  let ds := (sortedDivisors fs).takeWhile (· < n)
  let seed := smallPrefix 1024 ds
  let low := effectiveLow (subsetBits seed) seed.sum
  let high := seed.sum - low
  let growth := CentralCoverData.growUntil low (total / 2) high (ds.drop seed.length)
  ⟨seed, growth, low, high⟩

theorem headRange_of_valid_core {ss : List Slot} {first stop : ℕ}
    (h : PrimeCoordinates (ss.map Slot.minimum) → HeadRangeClosed ss 0 first stop) :
    HeadRangeClosed ss 0 first stop := by
  intro q hlo hhi hp ho xs ys hmatch hvalid hw hproper
  have hc := minimum_valid hmatch.1 (primeCoordinates_left hvalid)
  have hpref : PrimeCoordinates (ss.map Slot.minimum) := by
    change PrimeCoordinates ((ss ++ [(⟨q, 1, false⟩ : Slot)]).map Slot.minimum) at hc
    rw [List.map_append] at hc
    exact primeCoordinates_left hc
  exact h hpref q hlo hhi hp ho xs ys hmatch hvalid hw hproper

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def paletteModulus (b : Box) : ℕ :=
  Nat.gcd (2 * number b.minimum)
    ((b.slots.filter Slot.fixed).map fun s => powerSum s.prime s.exponent).prod

theorem fixedPowerSum_prod_dvd {ss : List Slot} {xs : Coordinates}
    (hfit : List.Forall₂ Slot.Fits ss xs) :
    ((ss.filter Slot.fixed).map fun s => powerSum s.prime s.exponent).prod ∣ divisorSum xs := by
  induction hfit with
  | nil => simp [divisorSum]
  | @cons s x ss xs hs _ ih =>
    cases hf : s.fixed
    · simpa [List.filter_cons, hf, divisorSum] using
        dvd_mul_of_dvd_right ih (powerSum x.1 x.2)
    · have hsum : powerSum s.prime s.exponent = powerSum x.1 x.2 := by
        rw [hs.2.1, hs.2.2.2 hf]
      simpa [List.filter_cons, hf, hsum, divisorSum] using
        Nat.mul_dvd_mul (dvd_rfl : powerSum x.1 x.2 ∣ powerSum x.1 x.2) ih

theorem paletteModulus_dvd_append {b : Box} {xs : Coordinates}
    (hfit : List.Forall₂ Slot.Fits b.slots xs) (tail : Coordinates) :
    paletteModulus b ∣ 2 * number (xs ++ tail) ∧
      paletteModulus b ∣ divisorSum (xs ++ tail) := by
  constructor
  · have hmin : number b.minimum ∣ number xs := minimum_dvd hfit
    have hg : paletteModulus b ∣ 2 * number b.minimum := Nat.gcd_dvd_left _ _
    rw [number_append]
    exact hg.trans (Nat.mul_dvd_mul_left 2 (dvd_mul_of_dvd_left hmin _))
  · have hg : paletteModulus b ∣
        ((b.slots.filter Slot.fixed).map fun s => powerSum s.prime s.exponent).prod :=
      Nat.gcd_dvd_right _ _
    rw [divisorSum_append]
    exact dvd_mul_of_dvd_left (hg.trans (fixedPowerSum_prod_dvd hfit)) _

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

private theorem number_of_fits_mul {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) :
    ∃ k : ℕ, 0 < k ∧ number xs = number (ss.map Slot.minimum) * k ∧
      ∀ q, q.Prime → q ∣ k → ∃ s ∈ ss, s.fixed = false ∧ s.prime = q := by
  induction h with
  | nil =>
    refine ⟨1, Nat.one_pos, by simp [number], ?_⟩
    exact fun q hq hd => (hq.ne_one (Nat.dvd_one.mp hd)).elim
  | @cons s x ss xs hx htail ih =>
    obtain ⟨hq, he, hle, hfix⟩ := hx
    obtain ⟨k, hk, hnumber, hprimes⟩ := ih
    let extra := x.2 - s.exponent
    refine ⟨s.prime ^ extra * k, Nat.mul_pos (pow_pos (he ▸ hq.pos) _) hk, ?_, ?_⟩
    · simp only [number_cons, List.map_cons, Slot.minimum, hnumber]
      rw [← he, ← Nat.add_sub_of_le hle, pow_add]
      dsimp [extra]
      ac_rfl
    · intro p hp hd
      rcases hp.dvd_mul.mp hd with h | h
      · have hf : s.fixed = false := by
          cases hf : s.fixed
          · rfl
          · have hzero : extra = 0 := by dsimp [extra]; rw [hfix hf]; simp
            rw [hzero, pow_zero] at h
            exact (hp.ne_one (Nat.dvd_one.mp h)).elim
        have hs : s.prime.Prime := he ▸ hq
        rcases (Nat.dvd_prime hs).mp (hp.dvd_of_dvd_pow h) with h | hp'
        · exact (hp.ne_one h).elim
        · exact ⟨s, by simp, hf, hp'.symm⟩
      · obtain ⟨t, ht, hfix', heq⟩ := hprimes p hp h
        exact ⟨t, List.mem_cons_of_mem _ ht, hfix', heq⟩

private theorem coprime_coordinate_concat {xs ys : Coordinates} (hv : PrimeCoordinates (xs ++ ys)) :
    (number xs).Coprime (number ys) := by
  apply Nat.coprime_list_prod_right_iff.mpr
  intro z hz
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
  have hy' := hv.1 y (List.mem_append_right _ hy)
  apply Nat.Coprime.pow_right
  apply Nat.Coprime.symm
  exact coprime_coordinateProduct hy'
    (primeCoordinates_left hv).1 (fun x hx =>
      ((List.pairwise_append.mp hv.2).2.2 x hx y hy).ne.symm)

theorem properSum_of_validCoordinates {fs : Coordinates} (hv : PrimeCoordinates fs) :
    ∑ d ∈ (number fs).properDivisors, d = divisorSum fs - number fs := by
  have hs := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := number fs)
  rw [← divisorSum_eq hv] at hs
  omega

def paletteBudgetsOkAt (useAlternate : Bool) (b : Box) (M G : ℕ) (data : CentralCoverData) : Bool :=
  let fs := b.minimum
  let n := number fs
  let T := divisorSum fs - n
  let C := data.low
  lowDensityOk data.seed C G && lowModulusOk data.seed C M &&
    decide (0 < C ∧ 0 < G ∧ C ≤ n ∧ 2 * C ≤ T) &&
    b.slots.all (fun s => s.fixed || decide (0 < s.exponent ∧
      s.prime * G + 2 * C ≤ divisorSum (fs.erase s.minimum) + 1)) &&
    decide (b.remaining = 0 ∨ (2 * b.remaining < b.next ∧
      (FreshIntervalBudget n b.next b.remaining C G M ∨
        (useAlternate = true ∧ FreshTwoCaseBudget n b.next b.remaining C G M))))

def paletteBudgetsOkWith (useAlternate : Bool) (b : Box) (G : ℕ)
    (data : CentralCoverData) : Bool :=
  paletteBudgetsOkAt useAlternate b (paletteModulus b) G data

theorem paletteBudgetsOkAt_excludes {useAlternate : Bool} {b : Box} {M G : ℕ}
    {data : CentralCoverData} {Q : Coordinates → Prop}
    (hM : ∀ {xs}, List.Forall₂ Slot.Fits b.slots xs → Q xs → ∀ ys,
      M ∣ 2 * number (xs ++ ys) ∧ M ∣ divisorSum (xs ++ ys))
    (hdata : PrimeCoordinates b.minimum →
      Covered (number b.minimum).properDivisors data.low
        (divisorSum b.minimum - number b.minimum - data.low) ∧
      data.seed.Nodup ∧ data.seed.toFinset ⊆ (number b.minimum).properDivisors)
    (hok : paletteBudgetsOkAt useAlternate b M G data = true) :
    ∀ xs ys, b.Matches xs ys → Q xs → PrimeCoordinates (xs ++ ys) →
      (number (xs ++ ys)).Weird → (∀ d ∈ (number (xs ++ ys)).properDivisors, d.Deficient) →
      False := by
  intro xs ys hmatch hQ hv hw hprim
  have hxs := primeCoordinates_left hv
  have hys : PrimeCoordinates ys :=
    ⟨fun y hy => hv.1 y (List.mem_append_right _ hy), (List.pairwise_append.mp hv.2).2.1⟩
  have hbase := minimum_valid hmatch.1 hxs
  let n := number b.minimum
  let C := data.low
  let u := number xs
  simp only [paletteBudgetsOkAt, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.all_eq_true] at hok
  obtain ⟨⟨⟨⟨hlow, hmod⟩, hc, hg, hcn, hcT⟩, hslots⟩, htail⟩ := hok
  obtain ⟨hcert, hsnd, hseedsub⟩ := hdata hbase
  have hbaseT := properSum_of_validCoordinates hbase
  have hfixedLow : DenseLowSums n.properDivisors C G := (lowDensityOk_sound hsnd hlow).mono hseedsub
  have hfixedMod : ∀ x < C, M ∣ x → HasSubsetSum n.properDivisors x := by
    intro x hx hdx
    obtain ⟨t, ht, hs⟩ := lowModulusOk_sound hsnd hmod x hx hdx
    exact ⟨t, ht.trans hseedsub, hs⟩
  have hn : 0 < n := number_pos hbase.1
  have hu : 0 < u := number_pos hxs.1
  obtain ⟨k, hk, heq, hprimes⟩ := number_of_fits_mul hmatch.1
  have heq' : u = n * k := heq
  have hnU : n ∣ u := ⟨k, heq'⟩
  have hNle : n ≤ u := Nat.le_of_dvd hu hnU
  have hsub := properDivisors_subset_of_dvd hu hnU
  have hcofactor (q : ℕ) (hp : q.Prime) (hd : q ∣ k) :
      q ∣ n ∧ q * G + 2 * C ≤ (∑ d ∈ (ordCompl[q] n).divisors, d) + 1 := by
    obtain ⟨s, hs, hfix, hp'⟩ := hprimes q hp hd
    obtain ⟨he, hbudget⟩ := (hslots s hs).resolve_left (by simp [hfix])
    have hsm : (q, s.exponent) ∈ b.minimum := by
      exact List.mem_map.mpr ⟨s, hs, by simp [Slot.minimum, hp']⟩
    let rest := b.minimum.erase (q, s.exponent)
    obtain ⟨hrest, hq, hnot, hnumber⟩ := erase_coordinate hbase hsm
    have hrest' : PrimeCoordinates rest := hrest
    have hnot' : ¬ q ∣ number rest := hnot
    have hnumber' : n = number rest * q ^ s.exponent := hnumber
    have hc : ordCompl[q] n = number rest := by
      rw [hnumber', Nat.mul_comm, Nat.ordCompl_pow_mul_of_not_dvd _ hq hnot']
    constructor
    · have hdvd : q ^ s.exponent ∣ n := by
        rw [hnumber']
        exact dvd_mul_left _ _
      exact (dvd_pow_self q he.ne').trans hdvd
    · rw [hc, ← divisorSum_eq hrest']
      simpa only [Slot.minimum, hp'] using hbudget
  have hpreCover : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C) := by
    rw [heq']
    exact cover_mul_existing_prime_factors hn hk hg (hbaseT.symm ▸ hcT)
      (hbaseT.symm ▸ hcert) hfixedLow hcofactor
  rw [number_append] at hw hprim
  have hfull : Covered (u * number ys).properDivisors C
      ((∑ d ∈ (u * number ys).properDivisors, d) - C) := by
    rcases htail with hzero | ⟨hf, hb⟩
    · have he : ys = [] := List.length_eq_zero_iff.mp (hmatch.2.2.trans hzero)
      simpa [he, number] using hpreCover
    · have hmd := hM hmatch.1 hQ []
      simp only [List.append_nil] at hmd
      have hsigma : M ∣ ∑ d ∈ u.divisors, d := by rw [← divisorSum_eq hxs]; exact hmd.2
      have hct := (hbaseT.symm ▸ hcT).trans (sum_le_sum_of_subset hsub)
      rcases hb with hb | ⟨_, hb⟩
      · exact cover_fresh_tail hn hNle hc hg hf hb hys hmatch.2.1 hmatch.2.2.le
          (coprime_coordinate_concat hv) hw.1 hprim hsigma hmd.1 hct (hfixedLow.mono hsub) hpreCover
      · exact cover_fresh_tail_of_twoCaseBudget hn hNle hc hg hf hb hys hmatch.2.1
          hmatch.2.2.le (coprime_coordinate_concat hv) hw.1 hprim hsigma hmd.1
          hct (hfixedLow.mono hsub) hpreCover
  have hmul : n ∣ u * number ys := hnU.trans (dvd_mul_right _ _)
  have hfullSub := properDivisors_subset_of_dvd hw.1.pos hmul
  have hs : divisorSum (xs ++ ys) = ∑ d ∈ (u * number ys).divisors, d := by
    rw [divisorSum_eq hv, number_append]
  have hm := hM hmatch.1 hQ ys
  rw [number_append, hs] at hm
  apply hw.2
  apply pseudoperfect_of_central_and_modulus hw.1
    (hcn.trans (Nat.le_of_dvd hw.1.pos hmul)) hfull _ hm.1 hm.2
  intro x hx hdx
  obtain ⟨t, ht, hs⟩ := hfixedMod x hx hdx
  exact ⟨t, ht.trans hfullSub, hs⟩

theorem paletteBudgetsOkWith_closes {useAlternate : Bool} {b : Box} {G : ℕ} {data : CentralCoverData}
    (hdata : PrimeCoordinates b.minimum →
      Covered (number b.minimum).properDivisors data.low
        (divisorSum b.minimum - number b.minimum - data.low) ∧
      data.seed.Nodup ∧ data.seed.toFinset ⊆ (number b.minimum).properDivisors)
    (hok : paletteBudgetsOkWith useAlternate b G data = true) : b.Closed := by
  intro xs ys hm hv hw hp
  exact paletteBudgetsOkAt_excludes (Q := fun _ => True)
    (fun hfit _ ys => paletteModulus_dvd_append hfit ys) hdata hok xs ys hm trivial hv hw hp

theorem CentralCoverData.seed_sound {data : CentralCoverData} {n T : ℕ}
    (hok : data.ok n T = true) : data.seed.Nodup ∧ data.seed.toFinset ⊆ n.properDivisors := by
  simp only [CentralCoverData.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨hnodup, hseed⟩ := divisorListOk_sound hok.1.1.1
  refine ⟨(List.nodup_append.mp hnodup).1, ?_⟩
  intro x hx
  exact hseed (List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp hx)))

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

def prefixPaletteOkWith (useAlternate : Bool) (b : Box) (G k : ℕ) : Bool :=
  let pre := b.minimum.take k
  let data := buildCentralCover pre
  data.ok (number pre) (divisorSum pre - number pre) &&
  decide (2 * data.low ≤ divisorSum pre - number pre) &&
  knownTailLiftOk data.low G pre (b.minimum.drop k) &&
  paletteBudgetsOkWith useAlternate b G data

theorem prefixCoverFromData {b : Box} {G k : ℕ}
    (hv : PrimeCoordinates b.minimum) :
    let pre := b.minimum.take k
    let data := buildCentralCover pre
    data.ok (number pre) (divisorSum pre - number pre) = true →
    2 * data.low ≤ divisorSum pre - number pre →
    0 < data.low → 0 < G → lowDensityOk data.seed data.low G = true →
    knownTailLiftOk data.low G pre (b.minimum.drop k) = true →
    Covered (number b.minimum).properDivisors data.low
      (divisorSum b.minimum - number b.minimum - data.low) ∧
    data.seed.Nodup ∧ data.seed.toFinset ⊆ (number b.minimum).properDivisors := by
  intro pre data hdata hCT hC hG hlow htail
  let ys := b.minimum.drop k
  have heq : pre ++ ys = b.minimum := List.take_append_drop k _
  have hv' : PrimeCoordinates (pre ++ ys) := heq.symm ▸ hv
  have hpre := primeCoordinates_left hv'
  have hsum := properSum_of_validCoordinates hpre
  have hcovered := CentralCoverData.sound hsum hdata
  have ⟨hnd, hsub⟩ := CentralCoverData.seed_sound hdata
  have hdense := (lowDensityOk_sound hnd hlow).mono hsub
  have hc := knownTailLiftOk_sound hv' hC hG
    (hsum.symm ▸ hCT) hdense (hsum.symm ▸ hcovered) htail
  have hdvd : number pre ∣ number b.minimum := by
    rw [← heq, number_append]
    exact dvd_mul_right _ _
  rw [heq, properSum_of_validCoordinates hv] at hc
  exact ⟨hc, hnd, hsub.trans (properDivisors_subset_of_dvd (number_pos hv.1) hdvd)⟩

theorem prefixPaletteOkWith_closes {useAlternate : Bool} {b : Box} {G k : ℕ}
    (hok : prefixPaletteOkWith useAlternate b G k = true) : b.Closed := by
  simp only [prefixPaletteOkWith, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hdata, hCT⟩, htail⟩, hbudget⟩ := hok
  apply paletteBudgetsOkWith_closes _ hbudget
  intro hv
  have hstats := hbudget
  simp only [paletteBudgetsOkWith, paletteBudgetsOkAt, Bool.and_eq_true, decide_eq_true_eq] at hstats
  exact prefixCoverFromData hv hdata hCT hstats.1.1.2.1 hstats.1.1.2.2.1 hstats.1.1.1.1 htail

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def prefixSweepOk (b : Box) (first stop G k h shift : ℕ) : Bool :=
  let fs := b.minimum
  let pre := fs.take k
  let data := buildCentralCover pre
  let n := number fs
  let s := divisorSum fs
  let slope := 2 * n - s + h
  data.ok (number pre) (divisorSum pre - number pre) &&
    lowDensityOk data.seed data.low G &&
    knownTailLiftOk data.low G pre (fs.drop k) &&
    decide (2 * data.low ≤ divisorSum pre - number pre ∧ 0 < data.low ∧ 0 < G ∧
      s ≤ 2 * n ∧ (h = 0 ∨ (h ∣ n ∧ h < n)) ∧ (shift = 0 ∨ shift = n) ∧
      s ≤ s - n - data.low + shift + slope * first ∧
      data.low + shift + slope * (stop - 1) ≤ s)

theorem prefixSweepOk_closes {b : Box} {first stop G k h shift : ℕ}
    (hok : prefixSweepOk b first stop G k h shift = true) : HeadRangeClosed b.slots 0 first stop := by
  simp only [prefixSweepOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hdata, hdense⟩, htail⟩, hwidth, hC, hG, hs, hh, hshift, hfirst, hstop⟩ := hok
  apply headRange_of_valid_core
  intro hv
  have hcover := (prefixCoverFromData hv hdata hwidth hC hG hdense htail).1
  exact headRange_squarefree rfl rfl hs hh hshift hcover hfirst hstop

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def pointBitsOk (n s : ℕ) (seed picks : List ℕ) (shift : ℕ) : Bool :=
  let used := 2 * n + picks.sum + shift
  divisorListOk n (seed ++ picks) &&
    (decide (shift = 0) ||
      (decide (shift ∣ n ∧ shift < n) && !(seed ++ picks).contains shift)) &&
    decide (used ≤ s) && (subsetBits seed).testBit (s - used)

theorem pointBitsOk_closes {b : Box} {seed picks : List ℕ} {shift : ℕ}
    (h : pointBitsOk (number b.minimum) (divisorSum b.minimum) seed picks shift = true) :
    b.Closed := by
  simp only [pointBitsOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    Bool.not_eq_true'] at h
  obtain ⟨⟨⟨hdiv, hshift⟩, hbudget⟩, hbits⟩ := h
  obtain ⟨hnd, hsub⟩ := divisorListOk_sound hdiv
  obtain ⟨hseed, hpicks, hd⟩ := List.nodup_append.mp hnd
  obtain ⟨t, ht, hsum⟩ := testBit_subsetBits hseed hbits
  have htdiv : t ⊆ (number b.minimum).properDivisors := by
    intro d hdmem
    exact hsub (List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp (ht hdmem))))
  have hpdiv : picks.toFinset ⊆ (number b.minimum).properDivisors := by
    intro d hdmem
    exact hsub (List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_toFinset.mp hdmem)))
  have hdisj : Disjoint t picks.toFinset := by
    refine Finset.disjoint_left.mpr (fun d hdt hdp => ?_)
    exact hd d (List.mem_toFinset.mp (ht hdt)) d (List.mem_toFinset.mp hdp) rfl
  let u := t ∪ picks.toFinset
  have hudiv : u ⊆ (number b.minimum).properDivisors := union_subset htdiv hpdiv
  have husum : ∑ d ∈ u, d = (∑ d ∈ t, d) + picks.sum := by
    dsimp [u]
    rw [sum_union hdisj, sum_toFinset_of_nodup hpicks]
  have close (v : Finset ℕ) (hv : v ⊆ (number b.minimum).properDivisors)
      (hs : divisorSum b.minimum = 2 * number b.minimum + ∑ d ∈ v, d) : b.Closed := by
    apply close_minimum_witness (ds := v.toList) (Finset.nodup_toList v)
    · intro d hm
      exact Nat.mem_properDivisors.mp (hv (Finset.mem_toList.mp hm))
    · simpa only [Finset.sum_toList] using hs
  rcases hshift with rfl | ⟨hproper, hnot⟩
  · apply close u hudiv
    omega
  · have hnot' : shift ∉ u := by
      intro hm
      have havoid : shift ∉ seed ++ picks := by simpa using hnot
      rcases Finset.mem_union.mp hm with htm | hpm
      · exact havoid (List.mem_append_left _ (List.mem_toFinset.mp (ht htm)))
      · exact havoid (List.mem_append_right _ (List.mem_toFinset.mp hpm))
    apply close (insert shift u) (insert_subset (Nat.mem_properDivisors.mpr hproper) hudiv)
    rw [sum_insert hnot']
    omega

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def pivotPosition (xs : Coordinates) : ℕ :=
  ((xs.zipIdx).foldl (fun (largest, best) ((_, e), i) =>
    if largest < e then (e, i) else (largest, best)) (0, 0)).2

def reconstructLargePicks (fs : Coordinates) (p e : ℕ) :
    List ℕ → ℕ → ℕ → List ℕ × ℕ
  | [], _, target => ([], target)
  | rank :: ranks, cap, target =>
    let base := divisorOfRank rank fs
    let exponent := cappedExponent p (min cap target / base) e
    let d := base * p ^ exponent
    let (ds, remainder) := reconstructLargePicks fs p e ranks (d - 1) (target - d)
    (d :: ds, remainder)

def guidedBitPointOk (b : Box) (slot h : ℕ) (ranks : List ℕ) : Bool :=
  let fs := b.minimum
  let rest := fs.eraseIdx slot
  let k := pivotPosition rest
  let (p, e) := rest[k]?.getD (1, 0)
  let shift := (fs[slot]?.map Prod.fst).getD 0 * h
  let target := divisorSum fs - 2 * number fs - shift
  let (ds, _) := reconstructLargePicks (rest.eraseIdx k) p e ranks (number rest) target
  let seed := smallPrefix 1024 (sortDivisors 20 (divisorsAtMost rest 1024))
  pointBitsOk (number fs) (divisorSum fs) seed ds.reverse shift

def verifyGuidedBitPoint (b : Box) (data : List ℕ) : Option (List ℕ) := do
  let (tag, rest) ← readVarNat 64 data
  let i := tag / 8
  let j := tag % 8
  let fs := b.minimum
  let h := if j < 2 then j else ((fs.eraseIdx i)[j - 2]?.map Prod.fst).getD 0
  let (ranks, rest) ← readLengthPrefixed rest
  if guidedBitPointOk b i h ranks then some rest else none

def guidedBitPoint : PointReplay where
  verify := verifyGuidedBitPoint
  sound := by
    intro b data tail h
    unfold verifyGuidedBitPoint at h
    obtain ⟨⟨tag, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    obtain ⟨⟨ranks, rest'⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    generalize hok : guidedBitPointOk b (tag / 8) _ ranks = ok at h
    cases ok
    · contradiction
    · exact pointBitsOk_closes (by simpa only [guidedBitPointOk] using hok)

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private def rankedBoundedPoint : PointReplay :=
  PointReplay.ofDivisors fun b data => do
    let (count, tail) ← readVarNat 64 data
    if count = 0 then decodeRankDivisors b.minimum tail else readNatList count tail

private def verifyBoundedPoint (b : Box) (data : List ℕ) : Option (List ℕ) :=
  match data with
  | 0 :: 0 :: rest => guidedBitPoint.verify b rest
  | _ => rankedBoundedPoint.verify b data

def boundedPoint : PointReplay where
  verify := verifyBoundedPoint
  sound := by
    intro b data tail h
    unfold verifyBoundedPoint at h
    split at h
    · exact guidedBitPoint.sound h
    · exact rankedBoundedPoint.sound h

private def decodeBoundedSweepAction : SweepReader := fun b first _ data =>
  match data with
  | 5 :: tail => do
    let (ds, rest) ← decodeRankDivisors (b.minimum ++ [(first, 1)]) tail
    pure (.point ds, rest)
  | _ => decodeSweepAction data

private def literalBoundedSweep : SweepVerifier :=
  SweepVerifier.ofActions decodeBoundedSweepAction

private def sweepCoreShift (b : Box) (tag : ℕ) : ℕ :=
  if tag = 1 then number b.minimum else 0

private def verifyPrefixSweep (b : Box) (first : ℕ) (data : List ℕ) :
    Option (ℕ × List ℕ) := do
  let (params, rest) ← readNatList 5 data
  let [stop, G, k, h, j] := params | none
  if prefixSweepOk b first stop G k h (sweepCoreShift b j) then some (stop, rest) else none

private theorem verifyPrefixSweep_sound {b : Box} {first stop : ℕ} {data tail : List ℕ}
    (h : verifyPrefixSweep b first data = some (stop, tail)) : HeadRangeClosed b.slots 0 first stop := by
  unfold verifyPrefixSweep at h
  obtain ⟨⟨params, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h
  · split at h
    · have he := congrArg Prod.fst (Option.some.inj h)
      dsimp only at he
      subst stop
      exact prefixSweepOk_closes ‹_›
    · contradiction
  · contradiction

def boundedSweep : SweepVerifier where
  run b first top data :=
    if data.head? = some 4 then verifyPrefixSweep b first (data.drop 1)
    else literalBoundedSweep.run b first top data
  sound := by
    intro b first top data stop tail h
    change (if data.head? = some 4 then verifyPrefixSweep b first (data.drop 1)
      else literalBoundedSweep.run b first top data) = some (stop, tail) at h
    split at h
    · exact verifyPrefixSweep_sound h
    · exact literalBoundedSweep.sound h

def boundedPalettePruningWith (useAlternate : Bool) : BranchPruning where
  verify b data := do
    let (G, rest) ← readVarNat 64 data
    if G = 0 then some (false, rest)
    else do
      let (k, rest) ← readVarNat 64 rest
      if prefixPaletteOkWith useAlternate b G k then some (true, rest) else none
  sound := by
    intro b data tail h
    obtain ⟨⟨G, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split at h
    · simp at h
    · obtain ⟨⟨k, input⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      dsimp only at h
      split at h
      · exact prefixPaletteOkWith_closes ‹_›
      · contradiction

inductive ClosedBelowCuts (B : ℕ) : List Box → Prop
  | nil : ClosedBelowCuts B []
  | cons {b : Box} {bs : List Box} :
      b.ClosedBelow B → ClosedBelowCuts B bs → ClosedBelowCuts B (b :: bs)

theorem ClosedBelowCuts.closedOfMem {B : ℕ} {cuts : List Box} (hcuts : ClosedBelowCuts B cuts)
    {b : Box} (hb : b ∈ cuts) : b.ClosedBelow B := by
  induction hcuts with
  | nil => simp at hb
  | cons hd _ ih =>
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hd
    · exact ih hb

def checkBoundedBlockWithPruning (oddSplit : OddSplitReplay) (fast : Bool) (B : ℕ)
    (prune : BoundedBranchPruning B) (fuel : ℕ) (b : Box) (cuts : List Box) (count value : ℕ) : Bool :=
  match expandPackedTokens count (bytesFromNat count value) 0 0 with
  | none => false
  | some data =>
    match replayWithSizeLimit true fast B boundedPoint boundedSweep prune oddSplit
        (fun q => cuts.any (boxEqual q)) fuel b data with
    | some [] => true
    | _ => false

theorem checkBoundedBlockWithPruning_closes {oddSplit : OddSplitReplay} {fast : Bool} {B : ℕ}
    {prune : BoundedBranchPruning B} {b : Box} {cuts : List Box}
    (hcuts : ClosedBelowCuts B cuts) (fuel count value : ℕ)
    (hlo : 1 < b.next) (hodd : Odd b.next)
    (h : checkBoundedBlockWithPruning oddSplit fast B prune fuel b cuts count value = true) :
    b.ClosedBelow B := by
  unfold checkBoundedBlockWithPruning at h
  split at h
  · contradiction
  · split at h
    · apply replayWithSizeLimit_closes _ hlo hodd ‹_›
      intro q hq
      obtain ⟨c, hc, he⟩ := List.any_eq_true.mp hq
      exact (boxEqual_iff_eq q c).mp he ▸ hcuts.closedOfMem hc
    · contradiction

end OddWeirdSubproblems

namespace OddWeirdSubproblems

theorem primeSucc_dvd_powerSum_of_odd (p : ℕ) {e : ℕ} (he : Odd e) :
    p + 1 ∣ powerSum p e := by
  obtain ⟨k, rfl⟩ := he
  induction k with
  | zero => simp [powerSum, Nat.add_comm]
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by omega, powerSum, powerSum]
    rw [Nat.add_assoc]
    apply Nat.dvd_add ih
    have heq : 2 * k + 2 + 1 = (2 * k + 1 + 1) + 1 := by omega
    rw [heq, pow_succ p (2 * k + 1 + 1)]
    have hs : p ^ (2 * k + 1 + 1) + p ^ (2 * k + 1 + 1) * p =
        p ^ (2 * k + 1 + 1) * (p + 1) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
    rw [hs]
    exact dvd_mul_left _ _

private def fixedSigma (ss : List Slot) : ℕ :=
  ((ss.filter Slot.fixed).map fun s => powerSum s.prime s.exponent).prod

private theorem oddSlot_product_dvd {ss : List Slot} {xs : Coordinates} {i : ℕ} {s : Slot}
    {x : ℕ × ℕ} (hfit : List.Forall₂ Slot.Fits ss xs)
    (hi : ss[i]? = some s) (hx : xs[i]? = some x) (hopen : s.fixed = false) (he : Odd x.2) :
    fixedSigma ss * (s.prime + 1) ∣ divisorSum xs := by
  induction hfit generalizing i with
  | nil => simp at hi
  | @cons t y ts ys ht _ ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi hx
      subst t
      subst y
      have hd : s.prime + 1 ∣ powerSum x.1 x.2 := by
        rw [ht.2.1]
        exact primeSucc_dvd_powerSum_of_odd x.1 he
      have htail : fixedSigma ts ∣ divisorSum ys := fixedPowerSum_prod_dvd ‹_›
      simpa only [fixedSigma, List.filter_cons, hopen, Bool.false_eq_true, if_false, divisorSum,
        List.map_cons, List.prod_cons, Nat.mul_comm] using Nat.mul_dvd_mul hd htail
    | succ i =>
      simp only [List.getElem?_cons_succ] at hi hx
      have hd := ih hi hx
      cases htFixed : t.fixed
      · simpa only [fixedSigma, List.filter_cons, htFixed, Bool.false_eq_true, if_false, divisorSum,
          List.map_cons, List.prod_cons] using dvd_mul_of_dvd_right hd (powerSum y.1 y.2)
      · have heq : powerSum t.prime t.exponent = powerSum y.1 y.2 := by
          rw [ht.2.1, ht.2.2.2 htFixed]
        simpa only [fixedSigma, List.filter_cons, htFixed, if_true, divisorSum, List.map_cons,
          List.prod_cons, heq, Nat.mul_assoc] using
          Nat.mul_dvd_mul_left (powerSum y.1 y.2) hd

def oddSlotModulus (b : Box) (s : Slot) : ℕ :=
  Nat.gcd (2 * number b.minimum) (fixedSigma b.slots * (s.prime + 1))

theorem oddSlotModulus_dvd_append {b : Box} {xs : Coordinates} {i : ℕ} {s : Slot}
    {x : ℕ × ℕ} (hfit : List.Forall₂ Slot.Fits b.slots xs)
    (hi : b.slots[i]? = some s) (hx : xs[i]? = some x) (hopen : s.fixed = false) (he : Odd x.2)
    (tail : Coordinates) :
    oddSlotModulus b s ∣ 2 * number (xs ++ tail) ∧ oddSlotModulus b s ∣ divisorSum (xs ++ tail) := by
  constructor
  · rw [number_append]
    exact (Nat.gcd_dvd_left _ _).trans
      (Nat.mul_dvd_mul_left 2 (dvd_mul_of_dvd_left (minimum_dvd hfit) _))
  · rw [divisorSum_append]
    exact dvd_mul_of_dvd_left
      ((Nat.gcd_dvd_right _ _).trans (oddSlot_product_dvd hfit hi hx hopen he)) _

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def oddPrefixPaletteOk (b : Box) (s : Slot) (G k : ℕ) : Bool :=
  let pre := b.minimum.take k
  let data := buildCentralCover pre
  data.ok (number pre) (divisorSum pre - number pre) &&
    decide (2 * data.low ≤ divisorSum pre - number pre) &&
    knownTailLiftOk data.low G pre (b.minimum.drop k) &&
    paletteBudgetsOkAt true b (oddSlotModulus b s) G data

theorem oddPrefixPaletteOk_excludes {b : Box} {i G k : ℕ} {s : Slot}
    (hi : b.slots[i]? = some s) (hopen : s.fixed = false) (hok : oddPrefixPaletteOk b s G k = true)
    {xs ys : Coordinates} {x : ℕ × ℕ}
    (hmatch : b.Matches xs ys) (hx : xs[i]? = some x) (he : Odd x.2)
    (hv : PrimeCoordinates (xs ++ ys)) (hw : (number (xs ++ ys)).Weird)
    (hproper : ∀ d ∈ (number (xs ++ ys)).properDivisors, d.Deficient) : False := by
  simp only [oddPrefixPaletteOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hdata, hCT⟩, htail⟩, hbudget⟩ := hok
  apply paletteBudgetsOkAt_excludes
    (Q := fun cs => ∃ x, cs[i]? = some x ∧ Odd x.2) _ _ hbudget xs ys hmatch ⟨x, hx, he⟩
    hv hw hproper
  · rintro cs hfit ⟨y, hy, hyodd⟩ ts
    exact oddSlotModulus_dvd_append hfit hi hy hopen hyodd ts
  · intro hvalid
    have hstats := hbudget
    simp only [paletteBudgetsOkAt, Bool.and_eq_true, decide_eq_true_eq] at hstats
    exact prefixCoverFromData hvalid hdata hCT hstats.1.1.2.1 hstats.1.1.2.2.1
      hstats.1.1.1.1 htail

private theorem forall₂_slot_at {ss : List Slot} {xs : Coordinates} {i : ℕ} {s : Slot}
    (hfit : List.Forall₂ Slot.Fits ss xs) (hi : ss[i]? = some s) :
    ∃ x, xs[i]? = some x ∧ s.Fits x ∧
      ∀ t : Slot, t.Fits x → List.Forall₂ Slot.Fits (ss.set i t) xs := by
  induction hfit generalizing i with
  | nil => simp at hi
  | @cons t x ss xs hf rest ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst t
      exact ⟨x, rfl, hf, fun v hv => .cons hv rest⟩
    | succ i =>
      obtain ⟨y, hy, hfy, hreplace⟩ := ih hi
      exact ⟨y, hy, hfy, fun v hv => .cons hf (hreplace v hv)⟩

theorem closeBelow_of_oddSlotSplit {b : Box} {B i G k : ℕ} {s : Slot}
    (hi : b.slots[i]? = some s) (hopen : s.fixed = false)
    (hok : oddPrefixPaletteOk b s G k = true)
    (hfixed : Even s.exponent →
      ({b with slots := b.slots.set i {s with fixed := true}} : Box).ClosedBelow B)
    (hraise : let step := if Even s.exponent then 2 else 1
      ({b with slots := b.slots.set i {s with exponent := s.exponent + step}} : Box).ClosedBelow B) :
    b.ClosedBelow B := by
  intro xs ys hmatch hv hsize hw hproper
  obtain ⟨x, hx, hfit, hreplace⟩ := forall₂_slot_at hmatch.1 hi
  obtain heven | hodd := Nat.even_or_odd x.2
  · have hmin := hfit.2.2.1
    by_cases hs : Even s.exponent
    · by_cases heq : s.exponent = x.2
      · exact hfixed hs xs ys
          ⟨hreplace _ ⟨hfit.1, hfit.2.1, hmin, fun _ => heq⟩, hmatch.2⟩ hv hsize hw hproper
      · have hstep : s.exponent + 2 ≤ x.2 := by
          obtain ⟨a, ha⟩ := hs
          obtain ⟨c, hc⟩ := heven
          omega
        exact hraise xs ys
          ⟨hreplace _ ⟨hfit.1, hfit.2.1, by simp [hs, hstep], by simp [hopen]⟩,
            hmatch.2⟩ hv hsize hw hproper
    · have hstep : s.exponent + 1 ≤ x.2 := by
        have hne : s.exponent ≠ x.2 := fun heq => hs (heq.symm ▸ heven)
        omega
      exact hraise xs ys
        ⟨hreplace _ ⟨hfit.1, hfit.2.1, by simp [hs, hstep], by simp [hopen]⟩,
          hmatch.2⟩ hv hsize hw hproper
  · exact oddPrefixPaletteOk_excludes hi hopen hok hmatch hx hodd hv hw hproper

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private def readOddSplit (b : Box) (data : List ℕ) : Option (Option (ℕ × Slot) × List ℕ) := do
  let (tag, rest) ← readVarNat 64 data
  if tag = 0 then some (none, rest)
  else do
    let s ← b.slots[tag - 1]?
    let (G, rest) ← readVarNat 64 rest
    let (k, rest) ← readVarNat 64 rest
    if !s.fixed && oddPrefixPaletteOk b s G k then some (some (tag - 1, s), rest)
    else none

def fangOddSplit : OddSplitReplay where
  verify := readOddSplit
  sound := by
    intro b data i s rest B h
    unfold readOddSplit at h
    obtain ⟨⟨tag, input⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split at h
    · simp at h
    · obtain ⟨s', hs, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨G, input⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨k, remaining⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      dsimp only at h
      split at h
      · have hgood : (!s'.fixed && oddPrefixPaletteOk b s' G k) = true := by assumption
        have ⟨he, htail⟩ := Prod.mk.inj (Option.some.inj h)
        have ⟨hi, hval⟩ := Prod.mk.inj (Option.some.inj he)
        subst i
        subst s
        obtain ⟨hopen, hcheck⟩ := Bool.and_eq_true_iff.mp hgood
        exact closeBelow_of_oddSlotSplit hs (by simpa using hopen) hcheck
      · contradiction

end OddWeirdSubproblems

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1

open Finset ArithmeticFunction

namespace OddWeirdFinalPrime

theorem final_prime_alternatives {P D q L g E : ℤ}
    (hg : 1 ≤ g) (hL : 1 ≤ L) (hD : 2 ≤ D) (hq : 3 ≤ q)
    (big : (2*g+1)*(2*L+8*g+8) ≤ P)
    (excess : E = 2*P-D*(q-1)) (low : L ≤ E) :
    (g*q ≤ P-2*L+1 ∧ D+2*L-1 ≤ q*P) ∨
    (q ≤ P-2*L+1 ∧ D+2*L-1 ≤ q ∧ E ≤ 2*P+D+q-L) ∨
    (L ≤ E ∧ E ≤ P-L) := by
  have gL : 0 ≤ g*L := mul_nonneg (by omega) (by omega)
  have gg : 0 ≤ g*g := mul_self_nonneg g
  have g1L : 0 ≤ (g-1)*L := mul_nonneg (by omega) (by omega)
  have pbound : 5*L ≤ P := by nlinarith only [big,hg,hL,gg,g1L]
  have dpos : 0 ≤ D := by omega
  have dlt : D < P := by nlinarith only [excess,low,hL,mul_nonneg (show 0 ≤ q-3 by omega) dpos]
  by_cases small : g*q ≤ P-2*L+1
  · left
    refine ⟨small,?_⟩
    have t := mul_le_mul_of_nonneg_right hq (show 0 ≤ P by omega)
    nlinarith only [t,dlt,pbound,hL]
  · have dcap : D < 8*g := by
      by_contra! h
      have k := mul_le_mul_of_nonneg_left h (show 0 ≤ q-1 by omega)
      have w := mul_nonneg (show 0 ≤ g by omega) (show 0 ≤ q-2 by omega)
      nlinarith only [small,k,w,excess,low,pbound,hL]
    have bigq : 2*L+8*g+8 < q := by
      by_contra! h
      have k := mul_le_mul_of_nonneg_left h (show 0 ≤ g by omega)
      nlinarith only [k,small,big,gg,gL,hg]
    by_cases overlap : q ≤ P-2*L+1
    · right; left
      have h := mul_nonneg dpos (show 0 ≤ q-1 by omega)
      exact ⟨overlap,by omega,by linarith only [excess,h,hD,bigq,hg,hL]⟩
    · right; right
      have k := mul_le_mul_of_nonneg_left hD (show 0 ≤ q-1 by omega)
      exact ⟨low,by nlinarith only [k,excess,overlap,pbound]⟩

theorem four_interval_join {P D q L A : ℤ} (w : q ≤ P-2*L+1) (v : D+2*L-1 ≤ q)
    (lo : L ≤ A) (hi : A ≤ 2*P+D+q-L) :
    (L ≤ A ∧ A ≤ P-L) ∨ (L ≤ A-q ∧ A-q ≤ P-L) ∨
    (L ≤ A-(P+D) ∧ A-(P+D) ≤ P-L) ∨
    (L ≤ A-(P+D+q) ∧ A-(P+D+q) ≤ P-L) := by omega

end OddWeirdFinalPrime

namespace OddWeirdRepeatedFinal

theorem repeated_bounds {P D q L : ℤ} (hD : 0<D) (hq : 3≤q)
    (large : 6*L≤P) (low : D*(q-2)<2*P) (high : 2*P<D*(q-1))
    (divone : ¬ D ∣ 2*P) :
    3≤D ∧ q≤P-2*L+1 := by
  have three : 3≤D := by
    by_contra! bad
    interval_cases D <;> simp at divone
  refine ⟨three,?_⟩
  have a := mul_le_mul_of_nonneg_right three (show 0≤q-2 by omega)
  omega

theorem nondivisor {P D q : ℤ} (hD : 0<D)
    (low : D*(q-2)<2*P) (high : 2*P<D*(q-1)) : ¬D ∣ 2*P := by
  rintro ⟨x,h⟩
  rw [h] at low high
  have a := (mul_lt_mul_iff_right₀ hD).mp low
  have b := (mul_lt_mul_iff_right₀ hD).mp high
  omega

theorem repeated_alternatives {P D q L g E : ℤ} (hg : 1≤g) (hL : 1≤L)
    (hD : 0<D) (hq : 3≤q) (big : (2*g+1)*(2*L+8*g+8)≤P)
    (low : D*(q-2)<2*P) (high : 2*P<D*(q-1)) (excess : E≤2*P+D-q) :
    (g*q≤P-2*L+1 ∧ D+2*L-1≤q*P ∧ E≤2*P+D+q*P-L) ∨
    (q≤P-2*L+1 ∧ D+2*L-1≤q ∧ E≤2*P+D+q-L) := by
  have gL := mul_nonneg (show 0≤g-1 by omega) (show 0≤L by omega)
  have gg := mul_self_nonneg g
  have pl : 6*L≤P := by nlinarith only [big,hg,gL,gg]
  have pd : D<2*P := by nlinarith only [low,mul_nonneg (show 0≤D by omega) (show 0≤q-3 by omega)]
  obtain ⟨_,qw⟩ := repeated_bounds hD hq pl low high (nondivisor hD low high)
  by_cases small : g*q≤P-2*L+1
  · left
    have covers := mul_le_mul_of_nonneg_right hq (show 0≤P by omega)
    exact ⟨small, by omega, by omega⟩
  · right
    have largeQ : 2*L+8*g+8<q := by
      by_contra! h
      have k := mul_le_mul_of_nonneg_left h (show 0≤g by omega)
      nlinarith only [k,small,big,gg,gL,hg,hL]
    have dcap : D<8*g := by
      by_contra! h
      have k := mul_le_mul_of_nonneg_right h (show 0≤q-2 by omega)
      have w := mul_nonneg (show 0≤g by omega) (show 0≤q-4 by omega)
      nlinarith only [k,low,small,pl,hL,w]
    exact ⟨qw,by omega,by omega⟩

theorem repeat_from_excess {P D q : ℤ} (hq : 0 < q-1) (hs : 0 < 2*P+D)
    (E : ℕ → ℤ) (base : E 0 = -D)
    (next : ∀ j, E (j+1) = q*E j+(2*P+D))
    (j : ℕ) (firstDef : E 1 < 0) (previousDef : E j < 0) (abundant : 0 < E (j+1)) :
    D*(q-2)<2*P ∧ 2*P<D*(q-1) ∧ E (j+1)≤2*P+D-q := by
  have closed (t : ℕ) : (q-1)*E t = q^t*(2*P-D*(q-2))-(2*P+D) := by
    induction t with
    | zero => rw [base,pow_zero]; ring
    | succ t ih =>
      rw [next,pow_succ]
      calc
        _ = q*((q-1)*E t)+(q-1)*(2*P+D) := by ring
        _ = _ := by rw [ih]; ring
  have c := closed (j+1)
  have prodPos := mul_pos hq abundant
  have pos : 0 < 2*P-D*(q-2) := by
    by_contra! h
    have x := mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (show 0 ≤ q by omega) (j+1)) h
    omega
  have one := next 0
  rw [base] at one
  have qNonneg : 0≤q := by omega
  have neg := mul_le_mul_of_nonneg_left (show E j ≤ -1 by omega) qNonneg
  refine ⟨by omega,?_,?_⟩
  · nlinarith only [firstDef,one]
  · rw [next]; linarith only [neg]

end OddWeirdRepeatedFinal

namespace OddWeirdPowerLayers

theorem index_for_translate {A : Set ℤ} {T L H g r x : ℤ}
    (hr : 0<r) (wide : r*g≤H-L+1) (last : T∈A)
    (gap : ∀ k : ℤ,0≤k → k<T → ∃ i ∈ A, k - g < i ∧ i ≤ k)
    (lo : L≤x) (hi : x≤H+r*T) :
    ∃ i ∈ A,  L≤x-r*i ∧ x-r*i≤H := by
  by_cases finished : L+r*T≤x
  · exact ⟨T,last,by omega,by omega⟩
  let k := (x-L)/r
  have kp : k<T := Int.ediv_lt_of_lt_mul hr (by rw [mul_comm T r]; omega)
  obtain ⟨i,mem,lower,upper⟩ := gap k (Int.ediv_nonneg (by omega) (by omega)) kp
  have decomp := Int.emod_add_mul_ediv (x-L) r
  change (x-L)%r + r*k = x-L at decomp
  have remLo := Int.emod_nonneg (x-L) (by omega : r≠0)
  have remHi := Int.emod_lt_of_pos (x-L) hr
  have left := mul_le_mul_of_nonneg_left upper (le_of_lt hr)
  have right := mul_le_mul_of_nonneg_left (show k-g+1 ≤ i by omega) (le_of_lt hr)
  rw [mul_add,mul_sub,mul_one] at right
  exact ⟨i,mem,by omega,by omega⟩

theorem middle_next {A B C : Set ℤ} {T P b L g r : ℤ}
    (hr : 0<r) (wide : r*g≤P-2*L+1) (overlap : b+2*L≤P+r*T+1)
    (endA : T∈A) (gap : ∀ k : ℤ,0≤k → k<T → ∃ i ∈ A, k - g < i ∧ i ≤ k)
    (central : ∀ y : ℤ,L≤y → y≤P-L → y∈B)
    (layers : ∀ i ∈ A, ∀ y∈B,y+r*i∈C ∧ b+y+r*i∈C) :
    ∀ x : ℤ,L≤x → x≤b+P+r*T-L → x∈C := by
  intro x low high
  by_cases first : x≤P-L+r*T
  · obtain ⟨i,hi,h,k⟩ := index_for_translate hr (show r*g≤(P-L)-L+1 by omega) endA gap low first
    have represented := (layers i hi _ (central _ h k)).1
    convert represented using 1
    ring
  · obtain ⟨i,hi,h,k⟩ := index_for_translate (x:=x-b) hr (show r*g≤(P-L)-L+1 by omega) endA gap
      (show L≤x-b by omega) (show x-b≤(P-L)+r*T by omega)
    have represented := (layers i hi _ (central _ h k)).2
    convert represented using 1
    ring

end OddWeirdPowerLayers

theorem pseudoperfect_of_excess {m : ℕ} (pos : 0 < m) {s : Finset ℕ}
    (subset : s ⊆ m.properDivisors)
    (sum : (∑ d ∈ s, (d : ℤ)) = (sigma 1 m : ℤ) - 2 * (m : ℤ)) : m.Pseudoperfect := by
  classical
  have total : (sigma 1 m : ℤ) = (∑ d ∈ m.properDivisors, (d : ℤ)) + m := by
    rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    simp
  have rest := sum_sdiff subset (f := fun x : ℕ => (x : ℤ))
  refine ⟨pos, m.properDivisors \ s, sdiff_subset, Int.ofNat_inj.mp ?_⟩
  push_cast
  linarith only [sum,total,rest]

set_option maxHeartbeats 2400000 in

theorem certified_prime_power {b q j : ℕ} (bpos : 1 < b) (hq : q.Prime)
    (coprime : b.Coprime q) (q3 : 3 ≤ q)
    (primitive : ∀ d ∈ (b*q^(j+1)).properDivisors, d.Deficient)
    (L g : ℤ) (lpos : 1 ≤ L) (gpos : 1 ≤ g)
    (high : L ≤ (sigma 1 (b*q^(j+1)) : ℤ) - 2 * (b*q^(j+1) : ℕ)) :
    let P := ∑ d ∈ b.properDivisors, (d : ℤ)
    let R := fun x : ℤ => ∃ s ⊆ b.properDivisors, (∑ d ∈ s, (d : ℤ)) = x
    (2*g+1)*(2*L+8*g+8) ≤ P → (j = 0 → 2 ≤ (b : ℤ) - P) →
    (∀ y : ℤ, L ≤ y → y ≤ P-L → R y) →
    (∀ k : ℤ, 0 ≤ k → k < P → ∃ i : ℤ, R i ∧ k-g < i ∧ i ≤ k) →
    ¬(b*q^(j+1)).Weird := by
  classical
  let represented (n : ℕ) (x : ℤ) : Prop :=
    ∃ s : Finset ℕ, s ⊆ n.properDivisors ∧ (∑ d ∈ s, (d : ℤ)) = x
  let properTotal (n : ℕ) : ℤ := ∑ d ∈ n.properDivisors, (d : ℤ)
  let excess (n : ℕ) : ℤ := (sigma 1 n : ℕ) - 2*(n : ℤ)

  have combine {b m q : ℕ} (hm : 0 < m) (bm : b ∣ m) (hn : ¬q ∣ b)
      (hq : 1 < q) {s t : Finset ℕ} (hs : s ⊆ b.divisors) (ht : t ⊆ m.properDivisors) :
      represented (q*m) ((∑ d ∈ s, (d : ℤ)) + q * ∑ d ∈ t, (d : ℤ)) := by
    let f (x : ℕ) := q*x
    have positive : 0 < q := by omega
    have inj : Function.Injective f := fun x y eq => Nat.eq_of_mul_eq_mul_left positive eq
    have subset : s ⊆ (q*m).properDivisors := by
      intro x hx
      have d := Nat.dvd_of_mem_divisors (hs hx)
      have dm := d.trans bm
      refine Nat.mem_properDivisors.mpr ⟨dm.trans (dvd_mul_left _ _),?_⟩
      exact lt_of_le_of_lt (Nat.le_of_dvd hm dm) (by simpa using Nat.mul_lt_mul_of_pos_right hq hm)
    have scaled : t.image f ⊆ (q*m).properDivisors := by
      intro x hx
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
      obtain ⟨div,lt⟩ := Nat.mem_properDivisors.mp (ht hz)
      exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul_left q div,Nat.mul_lt_mul_of_pos_left lt positive⟩
    have separate : Disjoint s (t.image f) := by
      apply Finset.disjoint_left.mpr
      intro x hx hx'
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hx'
      exact hn ((dvd_mul_right q z).trans (Nat.dvd_of_mem_divisors (hs hx)))
    refine ⟨s ∪ t.image f,Finset.union_subset subset scaled,?_⟩
    rw [sum_union separate,sum_image (fun x _ y _ eq => inj eq),Finset.mul_sum]
    simp [f]

  have layers {b m q : ℕ} (hm : 0 < m) (bm : b ∣ m) (hn : ¬q ∣ b)
      (hq : 1<q) {i y : ℤ} (hi : represented m i) (hy : represented b y) :
      represented (q*m) (y+q*i) ∧ represented (q*m) (b+y+q*i) := by
    obtain ⟨s,hs,rfl⟩ := hy
    obtain ⟨t,ht,rfl⟩ := hi
    have hb : b≠0 := by
      intro z
      subst b
      exact hm.ne' (by simpa using bm)
    have full : insert b s ⊆ b.divisors := by
      rw [←Nat.insert_self_properDivisors hb]
      exact Finset.insert_subset_insert _ hs
    constructor
    · exact combine hm bm hn hq (hs.trans Nat.properDivisors_subset_divisors) ht
    · have nb : b ∉ s := fun h => Nat.self_notMem_properDivisors (hs h)
      simpa [sum_insert nb] using combine hm bm hn hq full ht
  have complement {n : ℕ} (hn : 0<n) {e : ℤ} (rep : represented n e)
      (total : (∑ x ∈ n.properDivisors, (x : ℤ)) = n+e) : ¬n.Weird := by
    obtain ⟨s,hs,h⟩ := rep
    rintro ⟨_,no⟩
    apply no (pseudoperfect_of_excess hn hs ?_)
    rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    push_cast
    linarith only [h,total]
  have sigma_split (n : ℕ) : (sigma 1 n : ℤ) = properTotal n + n := by
    rw [ArithmeticFunction.sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    simp [properTotal]

  have excess_step {b q : ℕ} (prime : q.Prime) (cop : b.Coprime q) (j : ℕ) :
      excess (b*q^(j+1)) = q*excess (b*q^j)+(sigma 1 b : ℕ) := by
    have recurEq : sigma 1 (b*q^(j+1)) = q*sigma 1 (b*q^j)+sigma 1 b := by
      rw [isMultiplicative_sigma.map_mul_of_coprime (cop.pow_right (j+1)),
          isMultiplicative_sigma.map_mul_of_coprime (cop.pow_right j),
          sigma_one_apply_prime_pow prime,sigma_one_apply_prime_pow prime,geom_sum_succ]
      ring
    dsimp [excess]
    rw [recurEq]
    push_cast
    ring

  have not_weird_repeated_final {b q j : ℕ} (basePos : 1 < b) (prime : q.Prime)
      (cop : b.Coprime q) (q3 : 3≤q) (L g : ℤ) (gpos : 1≤g) (lpos : 1≤L)
      (deficient : properTotal b < b)
      (large : (2*g+1)*(2*L+8*g+8)≤properTotal b)
      (middle : ∀ y : ℤ,L≤y → y≤properTotal b-L → represented b y)
      (gap : ∀ k : ℤ,0≤k → k<properTotal b → ∃ i : ℤ, represented b i ∧ k-g < i ∧ i ≤ k)
      (firstDef : excess (b*q)<0) (prevDef : excess (b*q^j)<0)
      (high : L≤excess (b*q^(j+1))) : ¬(b*q^(j+1)).Weird := by
    let P := properTotal b
    let D : ℤ := b-P
    let E (t : ℕ) := excess (b*q^t)
    have bpos : 0<b := by omega
    have qpos : 0<q := prime.pos
    have hq : (3 : ℤ)≤q := by exact_mod_cast q3
    have sig : (sigma 1 b : ℤ)=2*P+D := by rw [sigma_split]; dsimp [P,D]; ring
    have sPos : 0<2*P+D := by rw [←sig]; exact_mod_cast (sigma_pos_iff.mpr bpos : 0<sigma 1 b)
    have dPos : 0<D := by dsimp [D,P]; omega
    have recurEq (t : ℕ) : E (t+1)=(q : ℤ)*E t+(2*P+D) := by rw [←sig]; exact excess_step prime cop t
    have e0 : E 0 = -D := by simp only [E,pow_zero,mul_one,excess,sig]; dsimp [D]; ring
    have one : E 1<0 := by simpa [E] using firstDef
    obtain ⟨l,h,e⟩ := OddWeirdRepeatedFinal.repeat_from_excess (q:=(q:ℤ)) (by omega) sPos
      E e0 recurEq j one prevDef (lt_of_lt_of_le (by omega : 0<L) high)
    have alt := OddWeirdRepeatedFinal.repeated_alternatives (P:=P) (D:=D) (E:=E (j+1)) gpos lpos dPos hq large l h e
    have total : represented b P := ⟨_,fun _ h => h,rfl⟩
    have zero : represented b 0 := ⟨∅,by simp,by simp⟩
    have unit : represented b 1 := ⟨{1},by simpa using Nat.one_mem_properDivisors_iff_one_lt.mpr basePos,by simp⟩
    have translate (i y : ℤ) (hi : represented b i) (hy : represented b y) :
        represented (b*q^(j+1)) (y+q*i) ∧ represented (b*q^(j+1)) (b+y+q*i) := by
      have divis : b ∣ b*q^j := dvd_mul_right _ _
      have pos : 0<b*q^j := by positivity
      obtain ⟨t,sub,ht⟩ := hi
      have inclusion : represented (b*q^j) i := by
        refine ⟨t,fun d hd => ?_,ht⟩
        obtain ⟨dvd,lt⟩ := Nat.mem_properDivisors.mp (sub hd)
        exact Nat.mem_properDivisors.mpr ⟨dvd.trans divis,lt_of_lt_of_le lt (Nat.le_of_dvd pos divis)⟩
      have holds := layers pos divis (prime.coprime_iff_not_dvd.mp cop.symm) prime.one_lt inclusion hy
      convert holds using 2 <;> ring
    have can : represented (b*q^(j+1)) (E (j+1)) := by
      rcases alt with ⟨wide,join,cap⟩|⟨wide,join,cap⟩
      · exact OddWeirdPowerLayers.middle_next (A:=fun i => represented b i) (B:=fun y => represented b y)
          (C:=fun z => represented (b*q^(j+1)) z) (P:=P) (T:=P) (b:=(b:ℤ))
          (by omega : (0:ℤ)<q) (by simpa only [mul_comm (q:ℤ) g] using wide) (by change (b:ℤ)-P+2*L-1 ≤ q*P at join; omega) total gap middle (fun i hi y hy => translate i y hi hy)
          _ high (by change E (j+1) ≤ 2*P+((b:ℤ)-P)+q*P-L at cap; omega)
      · have bEq : P+D=(b:ℤ) := by dsimp [D]; ring
        rcases OddWeirdFinalPrime.four_interval_join wide join high cap with h|h|h|h
        · simpa using (translate 0 _ zero (middle _ h.1 h.2)).1
        · simpa using (translate 1 _ unit (middle _ h.1 h.2)).1
        · rw [bEq] at h
          simpa using (translate 0 _ zero (middle _ h.1 h.2)).2
        · rw [bEq] at h
          convert (translate 1 _ unit (middle _ h.1 h.2)).2 using 1
          ring
    apply complement (by positivity) can
    change properTotal (b*q^(j+1)) = _ + excess (b*q^(j+1))
    dsimp only [excess]
    rw [sigma_split]
    ring

  have not_weird_simple_final {b q : ℕ} (basePos : 1 < b) (prime : q.Prime)
      (cop : b.Coprime q) (q3 : 3≤q) (L g : ℤ) (gpos : 1≤g) (lpos : 1≤L)
      (deficient : 2 ≤ (b:ℤ) - properTotal b)
      (large : (2*g+1)*(2*L+8*g+8)≤properTotal b)
      (middle : ∀ y : ℤ,L≤y → y≤properTotal b-L → represented b y)
      (gap : ∀ k : ℤ,0≤k → k<properTotal b → ∃ i : ℤ, represented b i ∧ k-g < i ∧ i ≤ k)
      (high : L≤excess (b*q)) : ¬(b*q).Weird := by
    let P := properTotal b
    let D : ℤ := b-P
    let E := excess (b*q)
    have bpos : 0<b := by omega
    have qpos : 0<q := prime.pos
    have hq : (3 : ℤ)≤q := by exact_mod_cast q3
    have formula : E=2*P-D*(q-1) := by
      have first := excess_step prime cop 0
      simp only [pow_zero,pow_one,mul_one,zero_add] at first
      dsimp only [E,P,D]
      rw [first]
      unfold excess
      rw [sigma_split b]
      ring
    have cases' := OddWeirdFinalPrime.final_prime_alternatives gpos lpos deficient hq large formula high
    have total : represented b P := ⟨_,fun _ h => h,rfl⟩
    have zero : represented b 0 := ⟨∅,by simp,by simp⟩
    have unit : represented b 1 := ⟨{1},by simpa using Nat.one_mem_properDivisors_iff_one_lt.mpr basePos,by simp⟩
    have translate (i y : ℤ) (hi : represented b i) (hy : represented b y) :
        represented (b*q) (y+q*i) ∧ represented (b*q) (b+y+q*i) := by
      simpa only [mul_comm q b] using layers bpos (dvd_refl _) (prime.coprime_iff_not_dvd.mp cop.symm) prime.one_lt hi hy
    have can : represented (b*q) E := by
      rcases cases' with ⟨wide,join⟩|⟨wide,join,cap⟩|basic
      · have gb := mul_nonneg (show 0≤g-1 by omega) (show 0≤L by omega)
        have gg := mul_self_nonneg g
        have pL : L≤P := by change _≤P at large; nlinarith only [large,gpos,lpos,gb,gg]
        have qP := mul_le_mul_of_nonneg_right hq (show 0≤P by omega)
        have prod := mul_nonneg (show 0≤D by exact le_trans (by decide : (0:ℤ)≤2) deficient) (show 0≤(q:ℤ)-1 by omega)
        exact OddWeirdPowerLayers.middle_next (A:=fun i => represented b i) (B:=fun y => represented b y)
          (C:=fun z => represented (b*q) z) (P:=P) (T:=P) (b:=(b:ℤ)) (by omega : (0:ℤ)<q)
          (by simpa only [mul_comm (q:ℤ) g] using wide)
          (by change (b:ℤ)-P+2*L-1 ≤ q*P at join; omega) total gap middle (fun i hi y hy => translate i y hi hy)
          _ high (by dsimp only [D] at formula prod; omega)
      · have eq : P+D=(b:ℤ) := by dsimp [D]; ring
        rcases OddWeirdFinalPrime.four_interval_join wide join high cap with h|h|h|h
        · simpa using (translate 0 _ zero (middle _ h.1 h.2)).1
        · simpa using (translate 1 _ unit (middle _ h.1 h.2)).1
        · rw [eq] at h
          simpa using (translate 0 _ zero (middle _ h.1 h.2)).2
        · rw [eq] at h
          convert (translate 1 _ unit (middle _ h.1 h.2)).2 using 1
          ring
      · simpa using (translate 0 _ zero (middle _ basic.1 basic.2)).1
    apply complement (by positivity) can
    change properTotal (b*q) = _ + excess (b*q)
    dsimp only [excess]
    rw [sigma_split]
    ring

  intro P R large simple middle gap weird
  change (2*g+1)*(2*L+8*g+8) ≤ properTotal b at large
  change L ≤ excess (b*q^(j+1)) at high
  by_cases zero : j = 0
  · subst j
    simp only [zero_add, pow_one] at weird high
    exact not_weird_simple_final bpos hq coprime q3 L g gpos lpos
      (simple rfl) large middle gap high weird
  · have earlier (k : ℕ) (hk : k < j+1) : properTotal (b*q^k) < (b*q^k : ℕ) := by
      have mem : b*q^k ∈ (b*q^(j+1)).properDivisors := Nat.mem_properDivisors.mpr
        ⟨Nat.mul_dvd_mul_left b (pow_dvd_pow q hk.le),
         Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right hq.one_lt hk) (by omega)⟩
      have defic := primitive _ mem
      change ∑ d ∈ (b*q^k).properDivisors, d < b*q^k at defic
      dsimp only [properTotal]
      rw [← Nat.cast_sum]
      exact_mod_cast defic
    have earlierEx (k : ℕ) (hk : k < j+1) : excess (b*q^k) < 0 := by
      dsimp only [excess]
      rw [sigma_split]
      linarith only [earlier k hk]
    have defBase : properTotal b < b := by simpa using earlier 0 (by omega)
    have defFirst : excess (b*q) < 0 := by simpa using earlierEx 1 (by omega)
    exact not_weird_repeated_final bpos hq coprime q3 L g gpos lpos defBase
      large middle gap defFirst (earlierEx j (by omega)) high weird

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1

namespace OddWeird

theorem primePowerCompletionIdentity {m q a e s : ℕ} (hq : q.Prime) (hc : m.Coprime q)
    (hs : (∑ d ∈ m.divisors, d) = s)
    (he : (∑ d ∈ (m * q ^ a).divisors, d) = 2 * (m * q ^ a) + e) :
    (2 * (m : ℤ) - (2 * m - s) * q) * (q : ℤ) ^ a = s + e * (q - 1 : ℤ) := by
  rw [(hc.pow_right a).sum_divisors_mul, hs, Nat.sum_divisors_prime_pow hq] at he
  have h := congrArg (fun v : ℕ => (v : ℤ)) he
  push_cast at h
  have hg := geom_sum_mul (q : ℤ) (a + 1)
  rw [pow_succ] at hg
  linear_combination (q - 1 : ℤ) * h - (s : ℤ) * hg

theorem primePowerCompletionWindow {m q a e s : ℕ} (hq : q.Prime) (hc : m.Coprime q)
    (hs : (∑ d ∈ m.divisors, d) = s) (ha : 2 ≤ a) (helt : e < s)
    (he : (∑ d ∈ (m * q ^ a).divisors, d) = 2 * (m * q ^ a) + e) :
    (s : ℤ) < (2 * m - s : ℤ) * q ∧ (2 * m - s : ℤ) * q < 2 * m := by
  have hi := primePowerCompletionIdentity hq hc hs he
  let Q : ℤ := q
  let S : ℤ := s
  let D : ℤ := 2 * m - S
  let H : ℤ := 2 * m - D * Q
  change H * Q ^ a = S + e * (Q - 1) at hi
  have hQ : 1 < Q := by dsimp [Q]; exact_mod_cast hq.one_lt
  have hE : (e : ℤ) < S := by dsimp [S]; exact_mod_cast helt
  have hS : 0 < S := by have := Int.natCast_nonneg e; omega
  have hH : 0 < H := by
    by_contra! h
    have ht := mul_nonpos_of_nonpos_of_nonneg h (pow_nonneg (by omega : 0 ≤ Q) a)
    have hh := mul_nonneg (Int.natCast_nonneg e) (by omega : 0 ≤ Q-1)
    omega
  have hpow : Q ^ 2 ≤ Q ^ a := pow_le_pow_right₀ (by omega) ha
  have hupper := mul_le_mul_of_nonneg_left hpow hH.le
  have heq := mul_lt_mul_of_pos_right hE (by omega : 0 < Q-1)
  have hl : H * Q * Q < S * Q := by nlinarith [hi, hupper, heq]
  have hl' : H * Q < S := lt_of_mul_lt_mul_right hl (by omega : 0 ≤ Q)
  change S < D * Q ∧ D * Q < 2 * m
  refine ⟨?_, by dsimp [H] at hH; omega⟩
  by_contra! h
  have hmul := mul_nonneg (sub_nonneg.mpr h) (by omega : 0 ≤ Q-1)
  dsimp [H, D] at hl' hmul
  nlinarith

end OddWeird

namespace OddWeirdSubproblems

open Finset

private theorem attained_below_of_prefixGap {ds : List ℕ} {G : ℕ}
    (hgap : PrefixGapBound G ds) (hG : 0 < G) (hnd : ds.Nodup) :
    ∀ k ≤ ds.sum, ∃ i, k < i + G ∧ i ≤ k ∧ HasSubsetSum ds.toFinset i := by
  induction ds using List.reverseRecOn with
  | nil =>
    intro k hk
    have hk0 : k = 0 := by simpa using hk
    subst k
    exact ⟨0, by omega, le_rfl, ∅, by simp, by simp⟩
  | append_singleton ds d ih =>
    rw [List.nodup_append] at hnd
    have split {ws : List ℕ} {R : ℕ} (h : PrefixGapBound R (ws ++ [d])) :
        PrefixGapBound R ws ∧ d ≤ R + ws.sum := by
      induction ws generalizing R with
      | nil => exact ⟨trivial, by simpa [PrefixGapBound] using h.1⟩
      | cons a as ih =>
        obtain ⟨ha, hh⟩ := h
        obtain ⟨hg, hd⟩ := ih hh
        exact ⟨⟨ha, hg⟩, by simp only [List.sum_cons]; omega⟩
    obtain ⟨hp, hd⟩ := split hgap
    have old_subset : ds.toFinset ⊆ (ds ++ [d]).toFinset := by
      intro x hx
      exact List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp hx))
    intro k hk
    simp only [List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero] at hk
    by_cases hsmall : k ≤ ds.sum
    · obtain ⟨i, hg, hi, t, ht, hs⟩ := ih hp hnd.1 k hsmall
      exact ⟨i, hg, hi, t, ht.trans old_subset, hs⟩
    by_cases hbefore : k < d
    · exact ⟨ds.sum, by omega, by omega, ds.toFinset, old_subset,
        sum_toFinset_of_nodup hnd.1⟩
    · obtain ⟨i, hg, hi, t, ht, hs⟩ := ih hp hnd.1 (k - d) (by omega)
      have hnot : d ∉ t := by
        intro h
        exact hnd.2.2 d (List.mem_toFinset.mp (ht h)) d (by simp) rfl
      refine ⟨d + i, by omega, by omega, insert d t, ?_, ?_⟩
      · exact insert_subset (by simp) (ht.trans old_subset)
      · rw [sum_insert hnot, hs]

theorem attained_below_of_gapUpTo {n G k : ℕ}
    (hgap : GapUpTo n G) (hG : 0 < G) (hk : k ≤ ∑ d ∈ n.properDivisors, d) :
    ∃ i, k < i + G ∧ i ≤ k ∧ HasSubsetSum n.properDivisors i := by
  let ds := n.properDivisors.sort
  have hnd : ds.Nodup := Finset.sort_nodup _ _
  have hset : ds.toFinset = n.properDivisors := Finset.sort_toFinset _ _
  have hsum := sum_toFinset_of_nodup hnd
  rw [hset] at hsum
  have h : ∃ i, k < i + G ∧ i ≤ k ∧ HasSubsetSum ds.toFinset i :=
    attained_below_of_prefixGap hgap.prefixGapBound_sort hG hnd k (hsum ▸ hk)
  rwa [hset] at h

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

theorem lastPrime_dvd_of_excess {u p E : ℕ} (hp : p.Prime) (hc : u.Coprime p)
    (he : (∑ d ∈ (u * p).divisors, d) = 2 * (u * p) + E) :
    let s := ∑ d ∈ u.divisors, d
    let D := 2 * u - s
    D * p = s - E := by
  dsimp only
  have primeSum : (∑ d ∈ p.divisors, d) = p + 1 := by
    simpa [Finset.sum_range_succ, Nat.add_comm] using
      (Nat.sum_divisors_prime_pow (k := 1) (f := id) hp)
  rw [hc.sum_divisors_mul, primeSum, Nat.mul_add, Nat.mul_one] at he
  have hmul := Nat.sub_mul (2 * u) (∑ d ∈ u.divisors, d) p
  rw [Nat.mul_assoc] at hmul
  omega

theorem lastPrime_forced_of_small_excess {u p a E : ℕ} (hp : p.Prime)
    (hc : u.Coprime p) (ha : 2 ≤ a) (hdef : u.Deficient)
    (hE : E < ∑ d ∈ u.divisors, d)
    (he : (∑ d ∈ (u * p ^ a).divisors, d) = 2 * (u * p ^ a) + E) :
    let s := ∑ d ∈ u.divisors, d
    let D := 2 * u - s
    p = (2 * u - 1) / D ∧
      (2 * u - D * p) * p ^ a = s + E * (p - 1) := by
  let s := ∑ d ∈ u.divisors, d
  let D := 2 * u - s
  change p = (2 * u - 1) / D ∧ (2 * u - D * p) * p ^ a = s + E * (p - 1)
  have hss : s < 2 * u := by
    change (∑ d ∈ u.divisors, d) < 2 * u
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
    unfold Nat.Deficient at hdef
    omega
  have hd : (D : ℤ) = 2 * (u : ℤ) - s := by
    dsimp [D]
    push_cast [Nat.cast_sub hss.le]
    rfl
  obtain ⟨hl, hh⟩ := OddWeird.primePowerCompletionWindow hp hc (s := s) rfl ha hE he
  rw [← hd] at hl hh
  have hl' : s < D * p := by exact_mod_cast hl
  have hh' : D * p < 2 * u := by exact_mod_cast hh
  have hd' : D + s = 2 * u := Nat.sub_add_cancel hss.le
  constructor
  · symm
    apply Nat.div_eq_of_lt_le
    · rw [Nat.mul_comm]
      omega
    · rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm p D]
      omega
  have iden := OddWeird.primePowerCompletionIdentity hp hc (s := s) rfl he
  rw [← hd] at iden
  have hmul : D * p ≤ 2 * u := hh'.le
  have hpre : 1 ≤ p := hp.one_lt.le
  exact_mod_cast (show ((2 * u - D * p : ℕ) : ℤ) * (p : ℤ)^a =
      (s : ℤ) + (E : ℤ) * ((p - 1 : ℕ) : ℤ) by
    push_cast [Nat.cast_sub hmul, Nat.cast_sub hpre]
    exact iden)

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset
open OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1

theorem lastPrime_not_weird_of_small_excess_check {B u p a C G : ℕ}
    (hu : 1 < u) (hp : p.Prime) (hp3 : 3 ≤ p) (hc : u.Coprime p) (ha : 0 < a)
    (hbound : u * p ^ a < B)
    (hprim : ∀ d ∈ (u * p ^ a).properDivisors, d.Deficient)
    (hC : 0 < C) (hG : 0 < G)
    (hwidth : (2 * G + 1) * (2 * C + 8 * G + 8) ≤ ∑ d ∈ u.properDivisors, d)
    (hdef : 2 ≤ u - ∑ d ∈ u.properDivisors, d)
    (hcover : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C))
    (hdense : DenseLowSums u.properDivisors C G)
    (hsmall : let s := ∑ d ∈ u.divisors, d
      let D := 2 * u - s
      let q := (2 * u - 1) / D
      ∀ E, 0 < E → E < C →
        HasSubsetSum u.properDivisors E ∨
          ((s - E) % D ≠ 0 ∧ (p ≠ q ∨ B ≤ u * q ^ 2 ∨
            s + E * (q - 1) < (2 * u - D * q) * q ^ 2))) :
    ¬ (u * p ^ a).Weird := by
  intro hw
  let n := u * p ^ a
  let T := ∑ d ∈ u.properDivisors, d
  let E := (∑ d ∈ n.properDivisors, d) - n
  let s := ∑ d ∈ u.divisors, d
  let D := 2 * u - s
  have hs : s = T + u := Nat.sum_divisors_eq_sum_properDivisors_add_self
  have hT : 2 * C ≤ T := by
    have h := (Nat.le_mul_of_pos_left (2 * C + 8 * G + 8) (by omega : 0 < 2 * G + 1)).trans hwidth
    omega
  have hdefT : 2 ≤ u - T := hdef
  have hsC : C ≤ s := by omega
  have he0 : 0 < E := Nat.sub_pos_of_lt hw.1
  have he : (∑ d ∈ n.divisors, d) = 2 * n + E := by
    have h := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
    have hab : n < ∑ d ∈ n.properDivisors, d := hw.1
    dsimp [E]
    omega
  have hcastE : ((ArithmeticFunction.sigma 1 n : ℕ) : ℤ) - 2 * (n : ℤ) = E := by
    rw [ArithmeticFunction.sigma_one_apply, he]
    push_cast
    ring
  by_cases hlow : E < C
  · rcases hsmall E he0 hlow with ⟨t, ht, hsum⟩ | ⟨hrem, hpower⟩
    · have hsub := properDivisors_subset_of_dvd hw.1.pos (dvd_mul_right u (p ^ a))
      have hcast : (∑ d ∈ t, (d : ℤ)) = (E : ℤ) := by rw [← Nat.cast_sum, hsum]
      exact hw.2 (pseudoperfect_of_excess hw.1.pos (ht.trans hsub) (hcast.trans hcastE.symm))
    by_cases hfirst : a = 1
    · have hfirstE : (∑ d ∈ (u * p).divisors, d) = 2 * (u * p) + E := by
        simpa [n, hfirst] using he
      have hmul : D * p = s - E := lastPrime_dvd_of_excess hp hc hfirstE
      exact hrem (Nat.mod_eq_zero_of_dvd ⟨p, hmul.symm⟩)
    · have ha2 : 2 ≤ a := by omega
      have hdefu : u.Deficient := by change T < u; omega
      obtain ⟨hforced, hid⟩ :=
        lastPrime_forced_of_small_excess hp hc ha2 hdefu (hlow.trans_le hsC) he
      have hpow : p ^ 2 ≤ p ^ a := Nat.pow_le_pow_right hp.pos ha2
      rcases hpower with h | h | h
      · exact h hforced
      · rw [← hforced] at h
        exact hbound.not_ge (h.trans (Nat.mul_le_mul_left u hpow))
      · rw [← hforced] at h
        exact (h.not_ge ((Nat.mul_le_mul_left (2 * u - D * p) hpow).trans_eq hid))
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
    have high : (C : ℤ) ≤ (ArithmeticFunction.sigma 1 (u * p ^ (j + 1)) : ℤ) -
        2 * ((u * p ^ (j + 1) : ℕ) : ℤ) := by
      change (C : ℤ) ≤ _ - 2 * (n : ℤ)
      rw [hcastE]
      exact_mod_cast Nat.le_of_not_lt hlow
    have hTZ : (∑ d ∈ u.properDivisors, (d : ℤ)) = (T : ℤ) := by simp [T]
    have hbig : (2 * (G : ℤ) + 1) * (2 * (C : ℤ) + 8 * (G : ℤ) + 8) ≤
        ∑ d ∈ u.properDivisors, (d : ℤ) := by
      rw [hTZ]
      exact_mod_cast hwidth
    have hdefZ : (2 : ℤ) ≤ (u : ℤ) - ∑ d ∈ u.properDivisors, (d : ℤ) := by
      rw [hTZ]
      omega
    refine certified_prime_power hu hp hc hp3 hprim (C : ℤ) (G : ℤ)
      (by omega) (by omega) high hbig (fun _ => hdefZ) ?_ ?_ hw
    · intro y hy hy'
      rw [hTZ] at hy'
      have hyn : y = (y.toNat : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
      obtain ⟨t, ht, hs'⟩ := hcover y.toNat (by omega) (by omega)
      refine ⟨t, ht, ?_⟩
      rw [hyn, ← Nat.cast_sum, hs']
    · intro k hk hk'
      rw [hTZ] at hk'
      have hkn : k = (k.toNat : ℤ) := (Int.toNat_of_nonneg hk).symm
      obtain ⟨i, hi, hik, t, ht, hs'⟩ := attained_below_of_gapUpTo
        (gapUpTo_of_central_and_low hG hT hcover hdense) hG (k := k.toNat) (by omega)
      refine ⟨(i : ℤ), ⟨t, ht, ?_⟩, by omega, by omega⟩
      rw [← Nat.cast_sum, hs']

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def lastPrimeBoxOk (B : ℕ) (b : Box) (G k : ℕ) : Bool :=
  let fs := b.minimum
  let u := number fs
  let s := divisorSum fs
  let T := s - u
  let D := 2 * u - s
  let q := (2 * u - 1) / D
  let pre := fs.take k
  let data := buildCentralCover pre
  let C := data.low
  let bits := subsetBits data.seed
  decide (1 < u ∧ 0 < G ∧ 0 < C ∧ 2 ≤ D ∧ b.remaining = 1 ∧
    (2 * G + 1) * (2 * C + 8 * G + 8) ≤ T ∧
    2 * C ≤ divisorSum pre - number pre) &&
  b.slots.all Slot.fixed &&
  data.ok (number pre) (divisorSum pre - number pre) &&
  lowDensityOk data.seed C G &&
  knownTailLiftOk C G pre (fs.drop k) &&
  (List.range C).all (fun E => decide (E = 0) || bits.testBit E ||
    decide ((s - E) % D ≠ 0 ∧ (q < b.next ∨ q % 2 = 0 ∨ B ≤ u * q ^ 2 ∨
      s + E * (q - 1) < (2 * u - D * q) * q ^ 2)))

private theorem coordinates_eq_of_fixed {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) (hf : ∀ s ∈ ss, s.fixed = true) :
    xs = ss.map Slot.minimum := by
  induction h with
  | nil => rfl
  | @cons s x ss xs hx _ ih =>
    have hx' : x = s.minimum := Prod.ext hx.2.1.symm (hx.2.2.2 (hf s (by simp))).symm
    rw [List.map_cons, hx', ih (fun t ht => hf t (List.mem_cons_of_mem _ ht))]

theorem lastPrimeBoxOk_closes {B G k : ℕ} {b : Box}
    (hok : lastPrimeBoxOk B b G k = true) : b.ClosedBelow B := by
  dsimp only [lastPrimeBoxOk] at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨hu, hG, hC, hD, hr, hwidth, hpre⟩, hfixed⟩, hdata⟩, hden⟩, htail⟩, hlow⟩ := hok
  intro xs ys ⟨hfit, htailFit, hlen⟩ hv hB hw hprim
  have hxs : xs = b.minimum := coordinates_eq_of_fixed hfit hfixed
  subst xs
  have hyLen : ys.length = 1 := hlen.trans hr
  obtain ⟨⟨p, a⟩, rfl⟩ : ∃ y : ℕ × ℕ, ys = [y] := by
    cases ys with
    | nil => simp at hyLen
    | cons y rest =>
      have he : rest = [] := List.length_eq_zero_iff.mp (by simpa using hyLen)
      exact ⟨y, by rw [he]⟩
  obtain ⟨hpNext, hp3, hp, hodd, ha, _⟩ := htailFit
  have hnum : number (b.minimum ++ [(p, a)]) = number b.minimum * p ^ a := by
    rw [number_append, number_cons]
    simp only [show number [] = 1 from rfl, mul_one]
  rw [hnum] at hB hw hprim
  have hvm := primeCoordinates_left hv
  have hsum := divisorSum_eq hvm
  have hproperSum := properSum_of_validCoordinates hvm
  have hsub := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := number b.minimum)
  have hc : (number b.minimum).Coprime p := by
    apply Nat.Coprime.symm
    exact coprime_coordinateProduct hp hvm.1 fun x hx =>
      ((List.pairwise_append.mp hv.2).2.2 x hx (p, a) (by simp)).ne.symm
  obtain ⟨hcover, hnd, hseed⟩ :=
    prefixCoverFromData hvm hdata hpre hC hG hden htail
  rw [← hproperSum] at hcover hwidth
  have hdef : 2 ≤ number b.minimum - ∑ d ∈ (number b.minimum).properDivisors, d := by
    rw [hsum, hsub] at hD
    omega
  refine lastPrime_not_weird_of_small_excess_check hu hp hp3 hc ha hB hprim hC hG
    hwidth hdef hcover ((lowDensityOk_sound hnd hden).mono hseed) ?_ hw
  dsimp only
  intro E hE0 hEC
  obtain h0 | hbit | ⟨hrem, hprime⟩ :=
    (by
      have h := hlow E (List.mem_range.mpr hEC)
      simpa only [Bool.or_eq_true, decide_eq_true_eq, or_assoc] using h :
        E = 0 ∨ (subsetBits (buildCentralCover (b.minimum.take k)).seed).testBit E = true ∨
          ((divisorSum b.minimum - E) % (2 * number b.minimum - divisorSum b.minimum) ≠ 0 ∧ _))
  · omega
  · obtain ⟨t, ht, hsum⟩ := testBit_subsetBits hnd hbit
    exact Or.inl ⟨t, ht.trans hseed, hsum⟩
  · rw [← hsum]
    refine Or.inr ⟨hrem, ?_⟩
    rcases hprime with h | h | h | h
    · exact Or.inl (fun he => (h.not_ge (he ▸ hpNext)).elim)
    · refine Or.inl fun he => ?_
      obtain ⟨i, hi⟩ := hodd
      rw [← he] at h
      omega
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private def readLastPrimePruning (B : ℕ) (b : Box) (data : List ℕ) :
    Option (Bool × List ℕ) :=
  match data with

  | 128 :: 0 :: tail => do
    let (G, tail) ← readVarNat 64 tail
    let (k, tail) ← readVarNat 64 tail
    if lastPrimeBoxOk B b G k then some (true, tail) else none
  | _ => (boundedPalettePruningWith true).verify b data

def lastPrimePruning (B : ℕ) : BoundedBranchPruning B where
  verify := readLastPrimePruning B
  sound := by
    intro b data tail h
    unfold readLastPrimePruning at h
    split at h
    · obtain ⟨⟨G, rest⟩, _, he⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨k, remaining⟩, _, he⟩ := Option.bind_eq_some_iff.mp he
      dsimp only at he
      split at he
      · exact lastPrimeBoxOk_closes ‹_›
      · contradiction
    · exact closedBelow_of_closed ((boundedPalettePruningWith true).sound h) B

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private def splitPivot {α : Type} : List α → ℕ → Option (List α × α × List α)
  | [], _ => none
  | a :: as, 0 => some ([], a, as)
  | a :: as, i + 1 =>
    (splitPivot as i).map fun (left, pivot, right) => (a :: left, pivot, right)

private theorem splitPivot_rel {α β : Type} {rel : α → β → Prop}
    {as : List α} {bs : List β} (h : List.Forall₂ rel as bs) (i : ℕ)
    {left : List α} {s : α} {right : List α}
    (hs : splitPivot as i = some (left, s, right)) :
    as = left ++ s :: right ∧
      ∃ ys x zs, bs = ys ++ x :: zs ∧ List.Forall₂ rel left ys ∧
        rel s x ∧ List.Forall₂ rel right zs := by
  induction h generalizing i left s right with
  | nil => simp [splitPivot] at hs
  | @cons a b as bs hab habs ih =>
    cases i with
    | zero =>
      simp only [splitPivot, Option.some.injEq, Prod.mk.injEq] at hs
      rcases hs with ⟨rfl, rfl, rfl⟩
      exact ⟨rfl, [], b, bs, rfl, .nil, hab, habs⟩
    | succ i =>
      cases hp : splitPivot as i with
      | none => simp [splitPivot, hp] at hs
      | some triple =>
        obtain ⟨ls, p, rs⟩ := triple
        simp only [splitPivot, hp, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hs
        rcases hs with ⟨rfl, rfl, rfl⟩
        obtain ⟨has, ys, x, zs, hbs, hy, hx, hz⟩ := ih i hp
        exact ⟨congrArg (List.cons a) has, b :: ys, x, zs,
          congrArg (List.cons b) hbs, .cons hab hy, hx, hz⟩

private def capCoordinates (room : ℕ) (left : List Slot) (pivot : Slot) (right : List Slot)
    (raise : ℕ) : Coordinates :=
  left.map (exponentCapSlot room) ++
    (pivot.prime, pivot.exponent + raise) :: right.map (exponentCapSlot room)

def capNonabundant (cs : Coordinates) : Bool :=
  decide (divisorSum cs ≤ 2 * number cs)

def jointExponentCapOk (B : ℕ) (b : Box) (i threshold : ℕ) : Bool :=
  match splitPivot (exponentCapSlots b) i with
  | none => false
  | some (left, pivot, right) =>
    let room := exponentBudget B b
    (decide (0 < threshold ∧ threshold ≤ Nat.log pivot.prime room) && !pivot.fixed) &&
      capNonabundant (capCoordinates room left pivot right (threshold - 1)) &&
      capNonabundant (capCoordinates (room / pivot.prime ^ threshold) left pivot right
        (Nat.log pivot.prime room))

def exponentCost : List Slot → Coordinates → ℕ
  | s :: ss, x :: xs => s.prime ^ (x.2 - s.exponent) * exponentCost ss xs
  | _, _ => 1

theorem cost_pos_and_bound {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ NumericalFit ss xs) :
    0 < number (ss.map Slot.minimum) ∧ 0 < exponentCost ss xs ∧
      number (ss.map Slot.minimum) * exponentCost ss xs ≤ number xs := by
  induction h with
  | nil => decide
  | @cons s x ss xs hx h ih =>
    have hp : 0 < s.prime := Nat.zero_lt_one.trans hx.1
    have he := hx.2.2.1
    obtain ⟨hm, hc, hbound⟩ := ih
    simp only [List.map_cons, number_cons, Slot.minimum, exponentCost]
    refine ⟨Nat.mul_pos (pow_pos hp _) hm, Nat.mul_pos (pow_pos hp _) hc, ?_⟩
    calc
      s.prime ^ s.exponent * number (ss.map Slot.minimum) *
          (s.prime ^ (x.2 - s.exponent) * exponentCost ss xs) =
        (s.prime ^ s.exponent * s.prime ^ (x.2 - s.exponent)) *
          (number (ss.map Slot.minimum) * exponentCost ss xs) := by ac_rfl
      _ = s.prime ^ x.2 * (number (ss.map Slot.minimum) * exponentCost ss xs) := by
        rw [← pow_add, Nat.add_sub_of_le he]
      _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_left hx.2.1 _) hbound

def indexProduct (cs : Coordinates) : ℚ :=
  (cs.map fun x => index x.1 x.2).prod

theorem indexProduct_cap {ss : List Slot} {xs : Coordinates} {room : ℕ}
    (hf : List.Forall₂ NumericalFit ss xs) (hc : exponentCost ss xs ≤ room) :
    indexProduct xs ≤ indexProduct (ss.map (exponentCapSlot room)) := by
  induction hf with
  | nil => exact le_rfl
  | @cons s x ss xs hx hf ih =>
    obtain ⟨_, ht, _⟩ := cost_pos_and_bound hf
    have hp : 0 < s.prime := Nat.zero_lt_one.trans hx.1
    have hd : 0 < s.prime ^ (x.2 - s.exponent) := pow_pos hp _
    change s.prime ^ (x.2 - s.exponent) * exponentCost ss xs ≤ room at hc
    have hhead := (Nat.le_mul_of_pos_right _ ht).trans hc
    have htail := (Nat.le_mul_of_pos_left _ hd).trans hc
    have he : x.2 ≤ (exponentCapSlot room s).2 := by
      cases hs : s.fixed
      · have hl := Nat.le_log_of_pow_le hx.1 hhead
        have he := hx.2.2.1
        simp only [exponentCapSlot, hs, Bool.false_eq_true, if_false]
        omega
      · simpa [exponentCapSlot, hs] using (hx.2.2.2 hs).ge
    simp only [indexProduct, List.map_cons, List.prod_cons]
    exact mul_le_mul (index_le_of_numericalFit hx he) (ih htail)
      (coordinate_prod_nonneg xs) (index_nonneg _ _)

private theorem cost_append {ls rs : List Slot} {ys zs : Coordinates}
    (h : List.Forall₂ NumericalFit ls ys) :
    exponentCost (ls ++ rs) (ys ++ zs) = exponentCost ls ys * exponentCost rs zs := by
  induction h with
  | nil => simp [exponentCost]
  | cons hx _ ih => simp only [List.cons_append, exponentCost, ih, Nat.mul_assoc]

private theorem jointCaps_sound {B : ℕ} {b : Box} {xs ys : Coordinates} {i threshold : ℕ}
    (hnext : 1 < b.next) (hodd : Odd b.next)
    (hfit : b.Matches xs ys) (hsize : number (xs ++ ys) < B)
    (hcheck : jointExponentCapOk B b i threshold = true) :
    ∃ cs, indexProduct (xs ++ ys) ≤ indexProduct cs ∧ capNonabundant cs = true := by
  cases hp : splitPivot (exponentCapSlots b) i with
  | none => simp [jointExponentCapOk, hp] at hcheck
  | some triple =>
    obtain ⟨left, pivot, right⟩ := triple
    simp only [jointExponentCapOk, hp, Bool.and_eq_true, decide_eq_true_eq] at hcheck
    obtain ⟨⟨⟨⟨ht, _⟩, _⟩, hlo⟩, hhi⟩ := hcheck
    have hf := numericalFit_of_matches hnext hodd hfit
    obtain ⟨hslots, before, actual, after, hactual, hb, hx, ha⟩ := splitPivot_rel hf i hp
    let room := exponentBudget B b
    have hcost : exponentCost (exponentCapSlots b) (xs ++ ys) ≤ room := by
      obtain ⟨hpos, _, hbound⟩ := cost_pos_and_bound hf
      apply (Nat.le_div_iff_mul_le (exponentCapSlots_minimum_eq b ▸ hpos)).2
      rw [← exponentCapSlots_minimum_eq, Nat.mul_comm]
      exact hbound.trans (by omega)
    let w := pivot.prime ^ (actual.2 - pivot.exponent)
    let l := exponentCost left before
    let r := exponentCost right after
    have hjoint : l * w * r ≤ room := by
      simpa only [hslots, hactual, cost_append hb, exponentCost, Nat.mul_assoc, w, l, r] using hcost
    have hlpos : 0 < l := (cost_pos_and_bound hb).2.1
    have hrpos : 0 < r := (cost_pos_and_bound ha).2.1
    have hp0 : 0 < pivot.prime := Nat.zero_lt_one.trans hx.1
    have hwpos : 0 < w := pow_pos hp0 _
    have hlo_cap : l ≤ room := (Nat.le_mul_of_pos_right _ hwpos).trans
      ((Nat.le_mul_of_pos_right _ hrpos).trans hjoint)
    have hro_cap : r ≤ room := (Nat.le_mul_of_pos_left _ (Nat.mul_pos hlpos hwpos)).trans hjoint
    have hw_cap : w ≤ room := (Nat.le_mul_of_pos_left _ hlpos).trans
      ((Nat.le_mul_of_pos_right _ hrpos).trans hjoint)
    have hcombine (R e : ℕ) (hl : l ≤ R) (hr : r ≤ R)
        (he : actual.2 ≤ pivot.exponent + e) :
        indexProduct (xs ++ ys) ≤ indexProduct (capCoordinates R left pivot right e) := by
      have hleft := indexProduct_cap hb hl
      have hright := indexProduct_cap ha hr
      have hpivot := index_le_of_numericalFit hx he
      rw [hactual]
      simp only [capCoordinates, indexProduct, List.map_append, List.prod_append,
        List.map_cons, List.prod_cons] at hleft hright ⊢
      exact mul_le_mul hleft
        (mul_le_mul hpivot hright (coordinate_prod_nonneg after) (index_nonneg _ _))
        (mul_nonneg (index_nonneg _ _) (coordinate_prod_nonneg after))
        (coordinate_prod_nonneg (left.map (exponentCapSlot R)))
    by_cases hbelow : actual.2 < pivot.exponent + threshold
    · exact ⟨_, hcombine room (threshold - 1) hlo_cap hro_cap (by omega), hlo⟩
    · have hpower : pivot.prime ^ threshold ≤ w := Nat.pow_le_pow_right hp0 (by omega)
      have hcharge : pivot.prime ^ threshold * (l * r) ≤ room := by
        calc
          pivot.prime ^ threshold * (l * r) ≤ w * (l * r) :=
            Nat.mul_le_mul_right _ hpower
          _ = l * w * r := by ac_rfl
          _ ≤ room := hjoint
      have hroom : l * r ≤ room / pivot.prime ^ threshold :=
        (Nat.le_div_iff_mul_le (pow_pos hp0 _)).2 (by rw [Nat.mul_comm]; exact hcharge)
      have hlog : actual.2 - pivot.exponent ≤ Nat.log pivot.prime room :=
        Nat.le_log_of_pow_le hx.1 hw_cap
      have hbase := hx.2.2.1
      exact ⟨_, hcombine _ (Nat.log pivot.prime room)
        ((Nat.le_mul_of_pos_right _ hrpos).trans hroom)
        ((Nat.le_mul_of_pos_left _ hlpos).trans hroom) (by omega), hhi⟩

theorem jointExponentCapOk_closes {b : Box} {B i threshold : ℕ}
    (hnext : 1 < b.next) (hodd : Odd b.next)
    (hcheck : jointExponentCapOk B b i threshold = true) : b.ClosedBelow B := by
  intro xs ys hmatch hcoords hsize hw _
  obtain ⟨cs, hle, hcap⟩ := jointCaps_sound hnext hodd hmatch hsize hcheck
  unfold indexProduct at hle
  rw [coordinate_index_eq, coordinate_index_eq, divisorSum_eq hcoords, ← Nat.abundancyIndex] at hle
  have hc : (divisorSum cs : ℚ) ≤ 2 * number cs := by
    exact_mod_cast (of_decide_eq_true hcap : divisorSum cs ≤ 2 * number cs)
  have hz : (0 : ℚ) ≤ number cs := by positivity
  have hupper : (divisorSum cs : ℚ) / number cs ≤ 2 := by
    refine (div_le_div_of_nonneg_right hc hz).trans ?_
    by_cases h0 : (number cs : ℚ) = 0 <;> simp [h0]
  exact (Nat.abundant_iff_two_lt_abundancyIndex.mp hw.1).not_ge (hle.trans hupper)

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private def readJointExponentPruning (B : ℕ) (b : Box) (data : List ℕ) :
    Option (Bool × List ℕ) :=
  match data with

  | 129 :: 0 :: tail => do
    let (i, tail) ← readVarNat 64 tail
    let (threshold, tail) ← readVarNat 64 tail
    if 1 < b.next ∧ Odd b.next ∧ jointExponentCapOk B b i threshold = true then
      some (true, tail)
    else none
  | _ => (lastPrimePruning B).verify b data

def jointExponentPruning (B : ℕ) : BoundedBranchPruning B where
  verify := readJointExponentPruning B
  sound := by
    intro b data tail h
    unfold readJointExponentPruning at h
    split at h
    · obtain ⟨⟨i, rest⟩, _, he⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨threshold, remaining⟩, _, he⟩ := Option.bind_eq_some_iff.mp he
      dsimp only at he
      split at he
      · rename_i hcheck
        exact jointExponentCapOk_closes hcheck.1 hcheck.2.1 hcheck.2.2
      · contradiction
    · exact (lastPrimePruning B).sound h

def checkJointExponentBlock (B : ℕ) : ℕ → Box → List Box → ℕ → ℕ → Bool :=
  checkBoundedBlockWithPruning fangOddSplit true B (jointExponentPruning B)

theorem checkJointExponentBlock_closes {B : ℕ} {b : Box} {cuts : List Box}
    (hcuts : ClosedBelowCuts B cuts) (fuel count value : ℕ)
    (hlo : 1 < b.next) (hodd : Odd b.next)
    (hc : checkJointExponentBlock B fuel b cuts count value = true) : b.ClosedBelow B :=
  checkBoundedBlockWithPruning_closes hcuts fuel count value hlo hodd hc

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def rawFangClosedBelow (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) : Prop :=
  ∀ xs ys : List (ℕ × ℕ),
    List.Forall₂ (fun s x =>
      x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
    (ys.foldr (fun x rest cutoff =>
      cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
      (fun _ : ℕ => True) next) ∧ ys.length = remaining →
    ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
    let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
    n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False

private theorem rawTail_eq (ys : Coordinates) (next : ℕ) :
    ys.foldr (fun x rest cutoff =>
      cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
      (fun _ : ℕ => True) next = TailFits next ys := by
  induction ys generalizing next with
  | nil => rfl
  | cons y ys ih =>
    obtain ⟨q, e⟩ := y
    simp only [List.foldr_cons, TailFits, ih]

theorem box_closedBelow_iff_raw {slots : List (ℕ × ℕ × Bool)} {next remaining bound : ℕ} :
    (⟨slots.map (fun s => ⟨s.1, s.2.1, s.2.2⟩), next, remaining⟩ : Box).ClosedBelow bound ↔
      rawFangClosedBelow slots next remaining bound := by
  simp only [Box.ClosedBelow, Box.Matches, Slot.Fits, PrimeCoordinates, number,
    rawFangClosedBelow, List.forall₂_map_left_iff, rawTail_eq] <;> rfl

end OddWeirdSubproblems

end FangRankSevenSharedAF064F3CEFE1B891

namespace FangRankSevenLeafE4D8E1DB88774BD3

open FangRankSevenSharedAF064F3CEFE1B891.OddWeirdSubproblems

namespace OddWeirdSubproblems

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankSevenAnchor315component_05Block0 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,false⟩,⟨457,1,false⟩],459,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      9 239 0xb050403350101b12601aa0b23020c0000000306030903030305030201092b0101a30d05018f1c0a11330202182d001836010101000c4701090608010f0501ad2625100301aa29060e11000a2f01e702010300092901e1025906015502010806020f0c00077501030100080101091601010100064c010000010600810600066c0103e5020b02020105090d0202010b0203010e0503df02060101320902032f091008010c0503d30202010238030503090727090806010101100506000003e3020107011030281d03010601010c0503df020201020101010904032d030702370809100503d3020566000b0101000100
      (by decide) ⟨229, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block1 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,true⟩,⟨449,1,false⟩],451,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      13 508 0x401020202041e0a580a0a0120700f030705040114000602fc01510407020308020114101603040301010111020c010202021819000b6401050601ef020103000501ce010902050102030408091602070c030901100502000003e9020101114e080e2723011502020c0503e7280012039d0104060701820f1c0866060d0503060603011012000a01fc01f3020712201010251309080503eb02050203102010040c280110080c0503e702010302020110250b0d1b17120c2d00057801102801012e0b0d0f020a0503d302030f000601e901022a0402010d031c0d0709030101010101180503cf0209070201010702120203050301030302100503cd020d000003ed02120102021c020c0303020a0503eb020402011309450005019f01010101010e0500057b010c2b0408052b1807020a0a000501810101150b170204233503040202010e0503d302080308080d03090808050a00000301030518390f17191c140b0d2c00057b0103010101030101020102020a0e1402020b01060501011617000a6101eb0226010301020101110e0b0005160103010301120503e7020202010d030903020101030204040202100503df0201020101010d2803050201350b0805020101120503d302070000080a04325c0335136b0b040e08010e4700091e0103e7020238060236100205010101020c0503df02031500110101000100
      (by decide) ⟨225, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block2 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,2,false⟩,⟨443,1,false⟩],445,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      12 240 0x106008104000601800121040b01b31e071c1a01900111020c101801100000000a020c06020602011401c4122301990a280f1029000b6e01052a01f902080201020501020106010b170d091008020111070203030518050200000106008103f7020127001a019d010487020100000d050202060903060401010101200105100b28023701161d000a3a01fd02010000110301020301040303040201010201240828131800052b01180000000303062963082550100c140e01020e130009320103f70201000003f502040201010101010202081e04040201050a010405140503f30203000003f102012900150101000100
      (by decide) ⟨222, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block3 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,false⟩],445,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_05Block0 (.cons fangRankSevenAnchor315component_05Block1 (.nil)))
      14 260 0x51601f50100050601f102010300063d010701e401eb02010300116e01f50206020103010202010104030f0911070f02030302140503f30203000003ef0201000003ed020a0102040708051c03010101010603060901120502000003e9020c0201011847010838150b07020b02010101120503e757000d0197010a5401e1020b06020500050501020202010112080b190803050709030802031a0502000000000c010204041a0a5e33530c0d0704190110000000160e0105030201170d140b0c030f05030301124000050101051601df02010300062b010106008103df02010000000003dd0201010201020101011508031808150a42100503d302032500130101000100
      (by decide) ⟨222, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block4 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,true⟩,⟨439,1,true⟩],441,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      18 814 0x3bb1dc002bb0ebbfeba870884f0f5cb03b8f9c4d70288c8f6810192fdec9d5898a7ab1db2e2b91d9b83df158bf7f509deabf505ebe7930381daa301b3ffbb6aea953bbabd19dbad0befad08c98f068c8f02ebb3028485019c8356d72593189d190aa507b703bb68001101b10111049101010000010301050104140405050301050102020202130303011600000005010202080f013b0c4332050c002f000a03b201c113a102bb0ed5898fe50892e8cff103bef5fdd5028c93cbb30194fcd4c759b199911de5dddb1dcdd5ed15b0c0cf09ef9ccf079095c504a3a6c302b0879701b2afb7549bc12bb7f119bdd10c83f7068c8f02f0a9028485019ded56d734cf18c70cb11a07b703c16700127c010489010100000003c913a902bb08a5b2f2f903c6f19efd0290f792cb0197d0b4ff5afd86991ea9d7b31e9198d515e1a1c70a85ddc707a0b5ed04ad86db02b5bccf01b2afb755dbc92c9af919bdd10c9faf068c8f02f6f102848501a0d556d735c718ff0cb11907b703c903b702bd02bb693f2d23150f09070503011003ff0101000003fb020204020101100e01010207080c0503f702110d060802010101060604010c0503f30211060a0a02020201050208020c0503eb020104010101340c111e0f030c020101c60005019601e70217060101060404020105040606020109100503df02040503042904082b20010a0503d3020227000601be01330604030d033d07000601bc010e00000c01050103010f1c010202010108050304061200000002020202030202011848134d031227000d01ea01f70201040201013e0101052b150801030e0503f3020d02010d020109050101030204060101100503eb020502010a360a2509010d0a020c0503e7020402010213250b093601080104040e0503df02020c072404010413181f09010c0503d3020b000006020216480401090c032f2506030103100000001477000609010b1d03010400053601120501011405000a5501f302210506020304010802020a0503eb02020a36011037050201020a0503e702070301010101010610040202030804010103120503df02070000090301021b0d016b114a360809100202104b00090d0103e7020104001b0101000100
      (by decide) ⟨220, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block5 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,2,false⟩,⟨439,1,false⟩],441,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      16 235 0x86c01056601830100053a01ff020206040201850b01770e1c13010c0503fd02031500050193010100000f1a040c321f1804010b0317070c0e1200087101f7020103000501a1010101001c01b601049502010000048d0208183c010b480a0c02190a05048b020201030102030106180b070704050b0510050400000481020100001c0e02013101a1130184192c07330c420009580103fd0201000003fb020c020a0201010f1d02010604080601011900061801f502130204010303180d0307010801080404100502000003e90209040202031701480d0a0128200c0409100503e7020330001d0101000100
      (by decide) ⟨220, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block6 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,false⟩],441,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_05Block3 (.cons fangRankSevenAnchor315component_05Block2 (.nil)))
      16 611 0x4850200054a01fb020100000106008103f70201000006130204052d0c0409010107030e0904100000000a0609030201290006048901051c03190802051e0201160b000c03b0010101000503f8010101000c01010a039101c113a502bb0ee696a9f1089ca8eccd03c2ff9ca1028eccaac70196aab48b5a99b8ed1e88bdcf1df099d915b0c0cf09faddf3079095c504a3a6c302b0879701b3ffbb54fddd2bb7f119dbad0c91fb068c8f02f0a9028485019ded56d734cf18c70cb11a07b703c16700127c010483010100000003c913ad02bb08af88e5b503cb83e2a90293b5baff019981a0e35be793d51ecd86c71eb4aba115e1a1c70a91b98b07a0b5ed04ad86db02b5bccf01b3ffbb56bfc52c9af919dbad0cadd3068c8f02f6f102848501a0d556d735c718ff0cb11907b703c903bb02bd02bb693f2d23150f09070503011003f90101000003f502012a2e180401030404010a0503f30202010201010812020202010701090e0503eb0210050102110401010d0501b1000501d2010610280308050a011c140b0104010e0503df0216032916011c08050f0701010c0503d302123007450403010101020a050c000002020402050202060302020404060702060803020204020702020103030201021906050124580009018a0103f3021402010301020b08050209110f00054e010819040305040404080503e7020301020310250201080f19180b010401100503df0209020425000506012801000501010103100503d30209000003ef021028080110300304010107010c0503eb0213050c050303020310010a0503e702090101100103060e09010a0503df02073d001b0101000100
      (by decide) ⟨220, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block7 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,2,false⟩,⟨433,1,true⟩],435,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      18 220 0x1a0b020324130604040101081102080310000000060105010304120f5b1160301809030124000b5c01a30201000016010301245d030b0a1a492006180a011000000014020304020b0c18110806080f0601050304122c000a26019d01000541019502010000170602050401060204020203681c0d0f101600095301048b020f03010213080d04050109050403040110050489020300000485020100000483020100000d11042713020e01020317090c000000050304020603180c01016c7f111809020101124a0009130103fd0201000003f102010a001f0101000100
      (by decide) ⟨217, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankSevenAnchor315component_05Block8 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,true⟩,⟨433,1,false⟩],435,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      18 941 0x50a01a30100083801049d020104000502e401010000160c01010f042e0305080a070b010e1200084001890202000604c7010100000481020100000106008103fd0201000003ef020117002007b40104a1020003b71da402bb0e9297ab9507edd489e103aeffbb850282ccbd83018fd593d75699bf811cddeaab1cc6d09d14f3c7b909c29adf06fbed9304978ea502a9a4b101ae83e9519bb12abc871991870bcd87068c8f02e88f59000b01840181010006018401b7010013018401a00100050184019b020003bb1da802bb0ea2d6c3e107f6e8fafd03b2f690910284fa89d70190fcdadb56fe839d1cffabdf1ce7f6c9158bf7f509cda7c30783fda7049bfeb102abff8d0180c8e151fa8d2aedcb1991870bdacb068c8f02ebb3028485019c835e00050184019d010006018401bb0100130184019a010200000493020003c11dae02bb0ebbb5a8d30884c8a4e703b8e88fe30288bebcd50192f885a15894e9c71db1cded1d99f08b15b0c0cf09ddfad9079095c504a3a6c302b0879701aff7b15388972bb7f11991870beef1068c8f02f0a9028485019ded640005018101c7010006018101c101001301810192010200000003c91db602bb0edcb3d9eb0896f2879f03c0d5b9fb028d99d5fd0195c793a959ddf1ff1df4d0d51ddcbce315e1a1c709f494a107a0b5ed04ad86db02b5bccf01aff7b154c5cf2c9af91991870c89f9068c8f02f6f102848501a0d556d732df18ff196800057f01c90100137f0187010100000483020003cd1dba02bb08a086f8bb03c4cc8f87028fc7a2d10196eedaad5ac2b69b1e9692891dfde38f15f9d28309ffa18507a8c68104b1f6e702b897ab01aff7b155a4ab2cccbd1991870c97bd068c8f02fa9502848501a28956d73481199b180a9307b703cd03b102bd02bb693f2d23150f09070503011104820102000003ff020102100131010a22140907010c0503fd020b010201011603050305020603010e0503f702020101010a0333010d440a0503f3020102030f01250b10360201c4000a78010d04250a0a1f1305050b0a00067801020121130606014e0505040102020e0503df020603340103010601081830010c0503d3020f000003fb0201010e02012d0206024502030c0503f7020402010301020d01020802030102020906010101140503f30203091003010101010701050201010e0503eb0201250813180f0f066f00052801053501010101010d2c07074101080c0503df020b000003ed0201020240052c1903020101010c0503eb02080f026003081501080503e702053500210101000100
      (by decide) ⟨217, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block9 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,false⟩],435,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_05Block6 (.cons fangRankSevenAnchor315component_05Block5 (.cons fangRankSevenAnchor315component_05Block4 (.nil))))
      22 188 0x493020100001f09010507161c02040202012201010110170007019a01048b020604000a140101060200050901040304020102050108000536011a200502000004810800050601fb0201000003f9020b010501010102011a0e01020403050709010102140502000003f50202030101011603410303014f11190e050200002d0407010405030101012411080a0e050304050401021600000007020343020307010101010a080509020102126400090d0103e702010400230101000100
      (by decide) ⟨217, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block10 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,true⟩,⟨431,1,true⟩],433,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      19 1170 0x2040401194719430707030b010d000501c3010505030218450b341f01100603040e000c01b101b11d9602bb1791fef5fb0df198f9fd07dbaaa7a903a79290ed01fdf1a3db018d8685cf54d0b6c91c9ae7c31c8483c514cefedf09ac819705cdcdc102f8ffe901aff7b166c1f73aafe51991870bb1ff08b0ad068c8f02e39958000801ad01259317d71a05000501ad01b101001301ad01ad01010000270207000501b101090304030301010712100000000402035b0901090f330f060315010e1c000b01b101b71d9c02bb0e89e98ecb07e981c0ff03ad80d2db0281b3cb9d018f809bc955e6c3df1cccebf51cb5dfc314f3c7b909bccac106fbed9304978ea502a9a4b101ad9cf750ebaf2abc871982990bc699068c8f02e88f54000b01b1018101000601b101b701001301b101a3010100000c040101040102010103180f02020309100212000000041c0005069a01010118480f5e0604020110000c000a05c901bb1da002bb0e9a9ec6ff07f290fce303b0f4fecf0283dfe5c90190a6ffc556caccc31cee99c11cd6f297158bf7f509c7d0dd0783fda7049bfeb102abff8d0180c8e151c9d32aedcb1982990bd3d5068c8f02ebb3028485019c835a00050181019d010006018101bb0100130181019d010100000003c11da602bb0eb2eedbcd07ffe896b903b6e3c0bd0287a28d8b0192a195bf57e0d9d91da09df31d88ce9515b0c0cf09d89a87079095c504a3a6c302b0879701af8faf52d7892bb7f11982990be7ef068c8f02f0a9028485019ded610005019f01c7010006019f01c1010013019f01950101000002060201020208120b67250182090814000c03ad01048b020003c91dae02bb0ed3d9ccb50892878e8103becc98a5028bfac1e30194eeddb759a8eba11de2f98b1dcaf3bd15e1a1c709eea6bf07a0b5ed04ad86db02b5bccf4300057c0193d12c9af91982990c82e7068c8f02f6f102848501a0d556d732c118ff191e00057c01c90100137c018a010200000003cd1db202bb089b96c9e503c2c0c499028ea6dc8f019695c1b35a8cf4851e84a6d71dec869115f9d28309f9acdb07a8c68104b1f6e702b897ab01af8faf54f1f52cccbd1982990c90a3068c8f02fa9502848501a28956d73481199b180a8d07b703cd03af02bd02bb693f2d23150f0907050301110485010100000483020b05010303031a11080503fd0201910005400101010e0309060a06020e0503f70212050b0903020106050202031a0005019c0111070203000501b401020105030405060005019c010105030f2a17180f090c020101010e000501db010802010d04291720091403010c0503df0208112502020303060b3c04010c0503d3020f000039010206040119170107020307020334000514010703020116020a0904030a06030201011011000901920103fd02090105151501050101020a0503f702011120080502010f2a07030e0c0503f3020402010132040801010f01320e010e0503eb02020101020102030907050402020a010302010201140503e702040101102c0e021f27020a0503df020b000003f102120102060c01060801010f020c0503eb020f050201011506040406030201020e0503e70205018900210101000100
      (by decide) ⟨216, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block11 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,2,false⟩,⟨431,1,true⟩],433,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      23 232 0x4b102080a1a0615050707010302030c1000051a01a7020a070201010201020810110c040502010701121500052001a1023b03010102070005010101160101080804020106040708011805020000049715000537018d020b01010101195f012816030a0d090e05048b0203000001e20b0e1e01874a030d03100a25000b75010487020005060185020100000481020104141c03050301070602010c050200007e0d050a0402020918152401030905040c151101142e000a2801f3020100001d020606020106040205110e17250907010d02031b070201181e00090d0103eb02010400250101000100
      (by decide) ⟨216, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block12 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,2,false⟩,⟨431,1,false⟩],433,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_05Block11 (.nil))
      24 207 0x51001b30100051001a9020100000106008104a30b00050601990100053c018f02010000130701040b0106081323104805070901010112000000080b010c041a390f0914060c0d020202102c0009770104890200050601870201000004810201000003f5025907030203010101011b060719050101180802010101160503f3020300000401030104040301040c010104063703010912100833060118000000060302030702030c010201020506100224190c1112070b010209010401011e6700090d0103eb02010400270101000100
      (by decide) ⟨216, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block13 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,false⟩,⟨431,1,false⟩],433,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_05Block12 (.cons fangRankSevenAnchor315component_05Block10 (.nil)))
      20 180 0x4af020a030101011913010101010314030e1200051c01a5021703010101010102020122090203050705030203141700051a019f02050401011206013a0e06122429100101010112050200000497020100002f19180c0514040103010101071e0e00000005020203030201020222034b0b03132448241f040101164800093501048b0200050601870201000004850201000003ff020501011102054107184602050a0a0e0502000003f102012500250101000100
      (by decide) ⟨216, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block14 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,true⟩,⟨421,2,false⟩],423,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      22 103 0x4c50200052001080407030179172467020332070b020102121200074b0104c10200050601b70100050601b10100050601a701000506019b01000506019501000506019302010000048f0201000003ff0d00080a0103f702010000010600810a00270101000100
      (by decide) ⟨211, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block15 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,2,false⟩,⟨421,1,true⟩],435,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      24 211 0xb0609010c025c0a08581301d92424071406041214000c2101b70201000009370180091212012a366309270d030e000017000a2801b10100052801a9020100001802032f050201881a2d018a012210061e01101800094c01049d02000506019701000506019501000506018f020100000481020100001b02070603010125170109010101070e040c1200000005020524511b180c5a070b071d2e000c2e01f7020100003b040426010b0b10030918010c00000002030606284e1e01482d12210c010e2400090d0103f302010400270101000100
      (by decide) ⟨217, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankSevenAnchor315component_05Block16 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,2,false⟩,⟨421,1,false⟩],423,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_05Block15 (.nil))
      25 281 0x4c70201040008029b01150701020405020101010136080a08110b0718051001160006480103070307020306010506060102401813031f0101030f010318190007420101060081000004b90800053e010301070104020406010104065a05010f010d131006010118000000150f0e05030e571202090109130605030202122e000a019501b30100050601a90100051f019f025a06010101020d18040c0f0b180d0e05049d0203000004991a00050601970100050601910100056401830201000003f902100a022560022b033c1b150d0b0a0102100502000003f5020208032301652b530c120c140c05022f002401010a290104c50201000004c3020109011503370f09411e0a0501010101100504c102031f00090101000100
      (by decide) ⟨211, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block17 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,false⟩,⟨421,1,false⟩],423,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_05Block16 (.cons fangRankSevenAnchor315component_05Block14 (.nil)))
      24 1222 0x4c3020003af1cec02bb16bff3dbf70dbff8d0e107bffbf3fd039bb58d9101f6ecd4d7018991d9db52a49c9d1bb6dedf1ba0cbc914c2e6c1098aeec306ebcceb048dae8d02a3eef901a68fe54dc38d29d8ff18b7f30b89cb068c8f02e1c75e000b018601c9010006018601af010013018601c2010006039301b11cee02bb16cda2a4e90dc7fafcbf07c4b68ca3039da9bc8f01f7ffa4890189e3948552d58c831bc784811bb0e3d714cefedf0990a19d06efd4f5048fe69302a59ca701a6f2bb4df19329f1e118b7f30b9095068c8f02e39959000a01890117d7020006018901b1010013018901bf010005048f01b5020003b71cf402bb16f5adffbf0de081ffd907d1e4d59503a386c98901fbb7929f018bd7c38353e7dbb51bf7f3e71be1ac8114f3c7b909a0b9ab06fbed9304978ea502a9a4b101a99abd4efba52abc8718b7f30ba3f3068c8f02e88f5d000b018401811a020005018401b7010013018401b40102000004af020003bb1cf802bb0df086d79507dad985e103a6efa78501fddcb183018cfab7d754c9bb811c98beab1c81dc9d158bf7f509ab9edf0783fda7049bfeb102abff8d01ab87a54fd7b12aedcb18b7f30bb187068c8f02ebb3028485019c836400050181019d010006018101bb010013018101ae010006038601c11cfe02bb0e888ddaaf07e887ced303acccb3ff0281949f99018eeee6d555dc8ab31cc9ae911cb2a4c715b0c0cf09bbb6ed079095c504a3a6c302b0879701ad87eb50e1c32bb7f118b7f30bc4e5068c8f02f0a9028485019ded5a0005018101c7010006018101c1010013018101a5010100000003c91d8602bb0ea89789a707f9f0afeb03b49deff70285dedce10191b4cffd579fc9cb1d8ac3991cf384ff15e1a1c709d181d507a0b5ed04ad86db02b5bccf01b092c35299db2c9af91ac3af0bdf8d0892d102f6f102d9ad01a0d556d731ab18ff670006018401c90100130184019901000502850195020003cd1d8a02bb0eb89be0e30882e4e0b703b886cdf3028883fbc50192d7c4d15881a9971dab8ddd1d93b59b15f9d28309dbe78907a8c68104b1f6e702b897ab01b1d7ef52f5e72cccbd1ae18b0beca10892d102fa95580005018101890100050181019b010006018101cd01001301810194010200000003cf1d8c02bb0ec09e8cc108879ef8dd03b9fafcf1028996caf70193a8fefb58b298fd1dbbb2ff1da3cda91685eaa109e199e307acce8b04b4aeed02b9c4d901b2bac553a3ed2ce59f1aeff90bf2eb0892d102fbe702d9ad01a2e356d731ab19a9196800057f01cf0100137f019101010000048d020003d31d9002bb089093a9a903bde3daed028bbbe9db0194cbf3cf5993f8c91ddbfdc31dc3fdc5169e9add09ebff9707b4de9f04b99ef902bc9fb501b3fff153fff92d96e31b8dd50bffff0892d102ff8b02d9ad01a49756d7348119c51809ef07b703d303a502bd02bb693f2d23150f090705030111048c0102000003ff020d010101011b04010d0201020c0503fd0201401323011a0201080503f7020f41290407050701080503f302060201030102010101070102010207010101020101020206020203051c0503eb0201040c2507010201034507020c0503e7020b000003f5022b010101010108080706010109010701100503f3023805112c0703050701010a0503eb0205028f002d0101000100
      (by decide) ⟨211, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block18 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,true⟩,⟨419,1,true⟩],421,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      25 1468 0x356090309010e182d0a10020c0000000e020402030103010e0719020b0b02011021000b04da01a51cda02bb15efdca6cb0d8feacaad07a59ee299038ffaf39d01effcf8ab0185a8fbdf4ffefdb91ad4ff931abfbaf51485edab08eabea705a6a5b102f8ea8d01e28cbb79cd993982b720a6ad0ae28f0892d1068c8f02d9ad58000b01890183010006018901a5010013018901d901000504d601c7020003af1ce402bb16b29cc2a10db7ddf4c707bbb4968b0399baf79701f5d6c7c10188bea7dd51f297eb1ba687f91b90829f14c2e6c10985abb506ebcceb048dae8d02a3eef901a5aae34d93fb29d8ff18a9850b82ed068c8f02e1c75d000b018901c9010006018901af010013018901c60102000004c3020003b11ce602bb16bfc2faff0dbfdbb09907bfebd3d5039bae91c901f6e8bddf01898fb0c352a2e9f51bb6a3a71ba090c114cefedf098adaeb06efd4f5048fe69302a59ca701a68cfd4dc1e529f1e118a9850b89b3068c8f02e39963000a019d0117d7020006019d01b1010013019d01c2010200001202071b051003140201010111000903c801b9020003b71cec02bb16e7b6a5990dd7d3e38f07cd928cb303a187e0df01fa9ea0b9018b82caf553b4e0931be6f5b11bd0bba714f3c7b9099ae98d06fbed9304978ea502a9a4b101a8b3cb4ecba32abc8718a9850b9d85068c8f02e88f5d000b01a701811a02000501a701b701001301a701b801020000550502020302010301010201241603030302020d06020c0101031a20000c07ca0103bb1cf002bb0de7cedab307d68187c703a4ee95c301fcc28cf5018ca4dcc1549684a71c87ac8d1bf0d7eb158bf7f509a5c7f90783fda7049bfeb102abff8d01aa9fa34fa6f72aedcb18a9850baa91068c8f02ebb3028485019c835b00050184019d010006018401bb010013018401b1010005039d01a9020003c11cf602bb0dffc78da907e3a7c0a503aac7e4d901fff7efcf018e97f6f355a7fac51cb7fe971ca182d115b0c0cf09b5d69b079095c504a3a6c302b0879701ac9ecd50b0b52bb7f11a87f70bbde3088dd702f0a902d7db019ded5e0005019801c7010006019801c1010013019801a8010200001a0104020106131202020d0f0c12000705ad01049d020003c91cfe02bb0e9fbcfbf107f585b6cd03b294cea10284bfc8c70190dc9a8b56eac2ed1cf8ebcf1ce1bbd915e1a1c709cb93f307a0b5ed04ad86db02b5bccf01afa7b551e7dd2c9af91ac3af0bd7fb088dd702f6f102d7db01a0d556d7318d18ff650006018101c90100130181019c010006028501cd1d8202bb0eafb7f39507fdf4b1e103b5fb83850286e3b5830191feabd757cbe7811d99a2ab1d81d89d15f9d28309d5f2df07a8c68104b1f6e702b897ab01b0ebe952c3b12cccbd1ae18b0be587088dd702fa95540005018401890100050184019b010006018401cd0100130184019701000502800195020003cf1d8402bb0eb7b5aee70882abefab03b7ee9db70287f5aba10192cfb4bd57fcb98b1da9bdd91d91e6bf1685eaa109dba29507acce8b04b4aeed02b9c4d901b1ce8352f19b2ce59f1aeff90bebcd088dd702fbe702d7db01a2e356d7318d19a9196500057c01cf0100137c0194010200000003d31d8802bb088b9aeabf03bbd4d29b028a9997dd0193f1c68958dddd9f1dc9f4b51db28383169e9add09e6818107b4de9f04b99ef902bc9fb501b392b753ccef2d96e31b8dd50bf8d9088dd702ff8b02d7db01a49756d7348119c51809e907b703d303a302bd02bb693f2d23150f090705030111048f010100000481022b08010302040602080503fd020502011904010211080503f7020d0101030611040101010e030c0503f3020802060402020204010408010c0503eb020113240108030927190403010c0503e7020b000003f9021002010201011507020211010c0503f702010101010111270504091f18080401020101120503f302050c062b1635030404010a0503eb0207000003f5020f0a160308070101080503f3020302a2002f0101000100
      (by decide) ⟨210, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block19 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,2,false⟩,⟨419,1,true⟩],431,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      26 251 0xc0504111b1308018e02120333366c0c031e0602021416000c018301c9010005018301c7020100000a1075080201080e7a07050c0a1200055d01030406018a110e04126702120f06010e10000a4c01bb0214030202011015050303090804010201100504b91600055201b50209010118060d040315020a0504b3020300000c0717011124018e1408012e01cf07030e25000b6e0104ab02000521019f020c020301030201010f091509030807011005049d02030000049b1c00050601970100050601930201000004830201000003fb0201000006060303062214070101821e0101080e01d410021201142800090d0103f7020104002b0101000100
      (by decide) ⟨215, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block20 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,2,false⟩,⟨419,2,false⟩],421,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      25 271 0x11051037741b1310266a3701020b012203010213000518013e0a100306030301041909090b3611130f0201011415000a3f01df0201000002090b0904020336018f130f018133031207010a0f130201160000000b03080c050c36019f0312071c01751716112634000b5e01cb0100050601c90100055801bd024f0509040202040f18150305060607061102120502000004b7020100002005070104081d292401060e140a020501300005160104070709011c157e2920016f36120f240301121300094f0104ad0200051001a10100081c01049b020005060199010005060195020100000485020100000106008103fd0201000003f9020c0d265815070c019b02050a0503f7020329002f0101000100
      (by decide) ⟨210, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block21 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,false⟩,⟨419,1,false⟩],421,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_05Block18 (.cons fangRankSevenAnchor315component_05Block20 (.cons fangRankSevenAnchor315component_05Block19 (.nil))))
      27 244 0x70d060806020135011f0313010b190901030103010116000019000a018301dd0203080f09300a0e0216400f120c05021100096901db02050101090c034667070d0a0502000004c91300055701c5020100000106008104bb0210020402010a140d020101010604020b0101120504b902030000266104070a621912020712030c00000001090309022450170401080616244825104700095c0104b30200050601ab0100052b019f020a03000504010203020116010110020201010101010c020604011a05049d0203000004991e00050601970100050601910201000004830700050601f90201000003f502010900330101000100
      (by decide) ⟨210, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block22 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,true⟩,⟨409,2,false⟩],421,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      27 225 0x4f10200050601dd0100055d011c06055a116d0c1a1003100c000000230155011204226e050b11040c1c000a019e01d902010101050201020211050e010702010103140201140504d71a00053301cd0211040a110a0711030b010a0502000004c71300052101bd02030602011507025a062e1a0a0a030101100504bb0203000004b11c00050601ab0100051001a7010008460104a30200053601930201000007020204021b0a4c150b126a3812000512010d01030302012a0d0403080225010e0f00091d010489020100000485020100000106008103fd02011400330101000100
      (by decide) ⟨210, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block23 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,true⟩,⟨409,1,true⟩],411,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      29 1724 0x3a31cb002bb159ff5d2970cdff9e4c1078ad1f0dd0384c7d4f101e991b2f70181c2c6fb4ddb90fd19f3daff19dee5a913f9d58d08caa1e306d39caf03fedde9029bdee5019cf2c5499bed28c4b318a9850abaeb07f4f502d7db5b000a01860116f5020006018601a3010013018601f3010100000003a51cb202bb15acf3ba910ce7deefd7078efbe8db0386b588a701ea9febb1018291d88d4e8acebb1a83c4e919eec2af1485edab08cfc0e506d7a4b9048195ef029d8c93019dd2b349c8cb28dd9518b7f30ac19d07f4f502d9ad60000b01890183010006018901a5010013018901ef01000503e801db020003af1cbc02bb15ede8c1f30d8ed8a7c507a4cdc0d1038fd889b501efe885d301859dade74ff881f11ad2d5fb1abd93cd14c2e6c108e9dbef06ebcceb048dae8d02a3eef947000501a501a8a129d8ff1982990ae19707f4f502e1c711000b01a501c901000601a501af01001301a501da010200000500050ac001020101160343030208400c180903011410000803e201d7020003b11cbe02bb15fae6a9ed0d96bdb2db07a8f7b8cf0391c5bceb01f0f6be8d0185ecbef950a7bfaf1ae2bfe51accf0d314cefedf08eefaf106efd4f5048fe69302a59ca701a697994bd4ff29f1e11991870ae7c907f4f502e3995d000a01ba0117d702000601ba01b101001301ba01d6010200000c0304020219090902040702010f0e0000000203020401010304110304090204020302020103060906011830000a09e20103b71cc402bb16a1dfe1db0dadecd49d07b5f5a0c903978dd78d01f4a1e7bb0187d9f2af51b5f7e91b91fda31afc87e514f3c7b908fed7f706fbed9304978ea502a9a4b101a697994cdb992abc8719bdd10afadf07f4f502e88f5a000b01890181010006018901b7010013018901cb01000505ac01c5020003bb1cc802bb16bbdbb1cf0dbdb6eac907bec990c5039ae8bdf901f6bed8af0188f894d35294f2e51bb1d0f71b9bc1f1158bf7f5098995fb0783fda7049bfeb102abff8d01a697994db4d52aedcb19dbad0b87c307f4f502ebb302cfc1019c83630005019a019d1a020005019a01bb010013019a01c4010200000302010402020b0814050f0509010e14000707bb0104bb020003c11cce02bb0dd4e68c8b07cbc6f8bf03a0b0d89b01f9ea81dd018ae5c88953a3ab9f1be18eb51bcad98315b0c0cf0998f381079095c504a3a6c302b0879701a890b74ebaef2bb7f11a87f70b9ad907f4f502f0a902cfc1019ded5f0005018401c7010006018401c1010013018401ba010005018401af020003c91cd602bb0df3fab8e307dceed8b703a7e6a5f301fea3e3c5018da28cd154e1a1971ca0b5dd1c89cd9b15e1a1c709adef8907a0b5ed04ad86db02b5bccf01ab8fef4fede72c9af91ac3af0bb4a107f4f502f6f102cfc101a0d556d72ff718ff640006018401c9010013018401ae010005038501a9020003cd1cda02bb0e83c4cf8f07e5c2c8b303abc18cdf0280c0d4b9018ec0aef555c09c931cc089b11ca987a715f9d28309b8ad8d07a8c68104b1f6e702b897ab01accfcb50c7a32cccbd1ae18b0bc18507f4f502fa95580005018101890100050181019b010006018101cd010013018101a8010200000003cf1cdc02bb0e8ba9daa507e9ecc0b103adaec0950281cf8cf3018f8fc08755efd9d11ccff39b1cb8e4ad1685eaa109bdcc8f07acce8b04b4aeed02b9c4d901adafb950f4812ce59f1aeff90bc7b707f4f502fbe702cfc101a2e3610005018001a919020005018001cf010013018001a50101000004a1020003d31ce002bb0e9af3f0d107f2c0b0ad03b189a7810283ebfde70190ade2ab56ced4cd1cefc6ef1cd89eb913bcdbf709c88a9304b99ef902e48d9101aeef9551cdbd2d96e31b8dd50bd49b07f4f502ff8b02cfc101a49756d72ff719c51809cb07b703d3039902bd02bb693f2d23150f09070503011104a001020000049102010203030d0b0201010107010301010102011205048b0211070b010103040405040a050489020a04020101040802010105030103020101020708140503fd02070301020101090107050402050701010701120503f70206102906011028080506040201ea00055d0104020f010329061118110f0503010e0f00055f010208011215040201030a0503e7020f00000487020102013d030f2a020d090a0503fd020301020309270d02010505062e02103200064e010402010101330d0f2c0e03050c0503f3020806010101010106040c040303010e03100503eb020900000483020907061116020102080503fd0201020102122c12032907080103030101100503f70201020c072f063b0c04010a0503f30207000003fb0201040c370d2d1103080503f702037100370101000100
      (by decide) ⟨205, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankSevenAnchor315component_05Block24 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,2,false⟩,⟨409,1,true⟩],441,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      24 248 0x4c90200055e01bf023803020406010808080a0705010702010709120504bb02030000120a140136018a17356b06141f270c0202102e000c1e01b10201000001120101431e1b16090c0b010c000014000a3e01ab0100053e01a9020100000f0501020101060204280113060b0c05020c0501140000001605040601020e0c022b02010c04080d102e000a2301a3020100000493020100001905476c1f170c012901bd120a0c1900094601048b0203540410184e0a0601020a05048902030000048502010000070e020123015d0e0f03065548280005130105071e0d044a2401901201050408010e1000090d0103fd02010400270101000100
      (by decide) ⟨220, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block25 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,2,false⟩,⟨409,2,false⟩],435,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      23 326 0x307170501a32d091012019f17020606160c0401010114000000190e020101d503363644170a160a0b0c03032c000c01f201d1020100001d06010e03232714011e031203010e1400083f01cb020100000106008104c10201000027417828020d019527112002040d020e0000000e0e0306020301010203040302380651140234000b019701b30201000006160807033601a20826086c0c1812022e061700057401770209030c0303020402020427020a250b03022016021617000a5a01ad0100050601ab0100055401a502020c0a01254e221d4a280f0608030101100502000004950201000015252a01a2140e01800e2803210c06010e0000002e0c0305030201090b1c27040e0203161e01124400093501048b0201000004870201000003ff020a010205010203030101030201020101250c0502061c070803021a05022c002b0101000100
      (by decide) ⟨217, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block26 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,false⟩,⟨409,1,false⟩],411,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_05Block23 (.cons fangRankSevenAnchor315component_05Block22 (.cons fangRankSevenAnchor315component_05Block24 (.cons fangRankSevenAnchor315component_05Block25 (.nil)))))
      16 286 0x4fb02090d0901010101011d071805070d040601010b0114050200000106008104f52200056101e102080902060209262406040d0207030101100504df0203000004dd02011e000e01c201380227040601230e110103030c0000004b07060303020104020102010109011a1725080514000027000901b201052201f3020100000c020b24482202245003231306020e1400085001df0201000004db020b02040502080e270b010a0504d90202020601110106400f0f022c25070801100504d70205000042011e01010302021103243402051f010905030114000000004800084001cf021002040201180b05050206040e020e050213000a01010a26010204031d09610827461b0a011101070c101100070b0104f702010400090101000100
      (by decide) ⟨205, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block27 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,true⟩,⟨401,1,true⟩],441,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      23 1219 0x702040201010202261705080d02030f010101011415000d03dc01bb1ca802bb1683bbc7970d9bd6f7c107abe997dd0392e3f7f101f1d5c7f70186a1a7fb50c797fd1aed87ff1ad7b0a9158bf7f508f2bae30783fda7049bfeb102abff8d01a2f7914d92872aedcb19dbad0aebeb07e18d02ebb302c8f9019c835f000501b0019d01000601b001bb01001301b001d50101000005010404194503154a0109030a030e0000001d01010102022b030b03070401010e26000b02ac01c11cae02bb16a9d3bd950db2cbd7f307b8c6bf8703989e9b8301f4f8c3b501888a898151d2ebe71b9bcecd1b85d1ab15b0c0cf0981f0b9079095c504a3a6c302b0879701a4ebbf4e97e52bb7f11a87f70afed107e18d02f0a902c8f9019ded5f0005018401c71a020005018401c1010013018401cb01000502a701bf020003c91cb602bb0dd192838b07c9c2f3bf039fc19f9b01f9a792dd018ac0b589538d869f1bd9d7b51bc3a88315e1a1c70996b88107a0b5ed04ad86db02b5bccf01a7e3b74fca8d2c9af91ac3af0b97d907e18d02f6f102c8f901a0d556d72eff18ff64000601a301c901001301a301be010200000c090101010a0005049d010324012102090a0d01030101160d000c06a10103cd1cba02bb0de0b598d707d2818ddb03a392e1a701fbbebab1018bdbcb8d53ea93bb1bf8dbe91be293af15f9d28309a0dbe507a8c68104b1f6e702b897ab01a99fb350a3a12cccbd1ae18b0ba49d07e18d02fa95550005018001890100050180019b19020005018001cd010013018001b701000501fd01b5020003cf1cbc02bb0de886e3bd07d6a09ae903a4fbc2ad01fcca8e9b018ca9968f5498da891c889e831bf1c9852e00057d01a5edd704b4aeed07000501fd01a9fdb150cfeb2ce59f1aeff90baabf07e18d02fbe702c8f901a2e31b00057d01a90100067d01cf0100137d01b4010200000003d31cc002bb0df7a9f98907dedeb58503a8cd84b901fee1b5ef018dc4ac9354f5e7a51ca7a2b71c90b4b1310005018001b091bb05d08abd039085e901bddfd366ef9b36a7db1b8dd50bb78307e18d02ff8b02c8f901a49756d72eff19c52d0006018001d3010013018001af01010000049f020003df1ccc02bb0ea593b9ed07f89983d903b3c1cadd0285a7aceb019195ee9f578d8ef91d84afd31cecf6b5138bfaff09cefce705e2caf102dd91c901c2cfdf69c1c736a7db1be6e90bdccf07e18d0388f702c8f901a8b356d72eff16a51809b307b703df039102bd02bb693f2d23150f090705030111049e0102000004950203010201020201034d24041008010e05048b02050a0160070e0205030201a500057801080a01110203040502110a0503fd022d0206030107050402020101010706041f000601b701010402000512010808010f01050408100503f30203010101010109072801143308010602100503eb020d00000491020904010101030c01010c0201010d02021005048b020b0701010708040b01120a050489020a06150405010802030201025800053d0138010b3e0203040207010a0503f7021c020101030604080402020201030b010101120503f3020b00000487020a010107492801070805033700062c0117030102070c03060202010109060102100503f7020500000483024401040507181805030701010c0503fd02032d002b0101000100
      (by decide) ⟨220, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block28 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,true⟩,⟨401,2,false⟩],435,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      26 252 0x2a0c0304020402151209100b021c0101010412000000530902030504262412040601010402011027000a01ce01df020100000d0204047a161c027a1704030c00000001010137050d02010f0e04010c22000e5401d70100055401cd0207040108010101300409070202020e0502130006320104c10201000005221c66032106421c1509150c000000580a02020101010225190a0307160303102700074e0101060081000004b90800050601b70100050601b10100050601a1010005060197010005320193020100000608060203170d080a070a1e04040e00000057120407061a5f1824010a2200091301048902010000048502010a002f0101000100
      (by decide) ⟨217, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block29 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,true⟩,⟨401,1,true⟩],403,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_05Block27 (.nil))
      16 878 0xf020403000504fd012c01030302090d07000a02d601a1020003991c8602bb14ab89aacd0c99ebfffb08dbcd92a106e3d8b8ef02f3ef868b01df8fb6ed7bfaacd94aafe7cf18e5a2c518d19ff313bcdbf7089b8ad106bef3fd03f2c5cb0294fbff019693e7479c9d27c8c917dedf0a81a907e18d02cfc161000801b1012ff716af1b05000501b1019901001301b101a00102000017030208000503d90102170118070804030201120000001105010503050f061b0810010c1b000b04f101a31c9002bb14eadbef9f0cc083f5f906f8f3fab502fcfaeba901e4c9d9ff7efea3e34c98c8d519b2edc7199eaca113f9d58d08b4e48b06d39caf03fedde9029bdee501a2f79148fb8f28c4b318a9850aa0d307e18d02d7db58000a01a00116f502000601a001a301001301a0018701010000150301180117030a03020101020102011016000702b3010583020003a51c9202bb14f7b996c90cc7d5c0df06fd9387c302fee3ccaf01e5d5ade97fcbeee54cc78fa319c2afe119ade1f71485edab08b9f5fd06d7a4b9048195ef029d8c9301a2f79149a7d928dd9518b7f30aa6f507e18d02d9ad5d000b01890183010006018901a501001201890105820102000004ed020003af1c9c02bb15b78bdb9b0cededb6dd0792aec9890387efb1cd01eb8fd0fb0182cfe5ef4eaff0a91a8ffae319faeea514c2e6c108d3cfb706ebcceb048dae8d02a3eef94e000501ab0186cb29d8ff1982990ac69f07e18d02e1c711000b01ab01c901000601ab01af01001301ab01ec0102000010060005080101030101010201010308030c0d0304040b020c011a150007019d0104e9020003b11c9e02bb15c3e982c50cf5bf81c30796cdd6970389d892d301ec9ba4e501839db0f14edeb6f71a9fbcfd1a8aa3fb14cefedf08d8e1a906efd4f5048fe69302a59ca701a2f7914bb39529f1e11991870accc107e18d02e3995e000a019e0117d7020006019e01b1010013019e01e80102000003010216017a1e3c410711020c12000c018f0103b71ca402bb15ea80f8c30d8cb3e1f507a3aafdc1038f92b5e501efbea0a301858691f74fea8ae11ace83cb1ab8c4fd14f3c7b908e896ff06fbed9304978ea502a9a4b101a2f7914cb8f32abc8719bdd10adfa707e18d02e88f02c8f9019c8356d72eff18811a09b307b703b7039102bd02bb693f2d23150f09070503011104dd0101018300150101000100
      (by decide) ⟨201, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block30 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,2,false⟩,⟨401,1,true⟩],457,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      19 265 0x5374d42253a040a020a12070c000000020401050202060f010f190a0a1a01011021000a3001c102010000030301080120055b0510086047020e0000003004010d010201010d0c0c081b260e26000a3701bb02440101010e210203030a05040c0504b902030000090701060101011c019f091401c31507012506020101142d000a2601b9020100000905070206090d01010101070b46031004140d090604161c000a2201b302010000190e04020102040201013608090b1b3710000018000a2801a1010005060197020100000493020100001c01028501a70207230211010a1800092601048b023710011814010101010b0a0201010e05048902030000048502011d00210101000100
      (by decide) ⟨228, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block31 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,2,false⟩,⟨401,2,false⟩],423,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      29 299 0x4f30200051001ef02010300076601e30100053201db0202017d0d1416531806200c00054a01130d0c03021b1b01a21e183601910c03020110130008019d01d1010005019d01c302090c0601010601041c210601050d0b08100502000004bd027710101b08016f130e010a050200000106008104bb02070502246102090f0138303b01010e0504b90203000004b502040e01150f030190480414240903010e0504b3020300000c090f030404060d1f0b38170b0c0301020112000000050807020304060209030307042d2b0b03210c010105018c000b4601a30100050601990100054001950201000014063b2510030e050e0101020a040101100000003b030203070203010a01090602050c21043402051f13163000091301048b02010000048702010a00350101000100
      (by decide) ⟨211, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankSevenAnchor315component_05Block32 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,2,false⟩,⟨401,1,false⟩],403,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_05Block30 (.cons fangRankSevenAnchor315component_05Block31 (.nil)))
      18 413 0x106008105a9020a07080826012905071211000701a701058f02150c0402020522120f06010b01190e05058d02030000058902150f6703026c0e1405070d0e0c29000e02eb010b0d17056b080418087007021b0d0005120110010e09010124081506040819010e0f000a3201a5020e08021e0b0501010204030702030301100505a102030000020c0c02041f0101e3192301010c28000a3e018b020f09290a04010108050101010c05020000020f080201042617070220030c0000000e030101010123180d080e010a0201011034000901960105870203030500052201140c0f01090f010e0505830b0005019201f10201000004ed02070402020101020202071e091a020e0504eb021e01040203010302010106110108080501010a10140504e90205000004e1020301020103060712080905080a060201100504df02030000010207020101010c220e0d0314020b02100000002c1101010c213a02060201040c730009380104d90203021b45030c0c400b160a0504d70203000004cf02340201030102040402190e0306010702070601021405022f00210101000100
      (by decide) ⟨201, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block33 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,false⟩],403,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_05Block26 (.cons fangRankSevenAnchor315component_05Block21 (.cons fangRankSevenAnchor315component_05Block17 (.cons fangRankSevenAnchor315component_05Block13 (.cons fangRankSevenAnchor315component_05Block9 (.cons fangRankSevenAnchor315component_05Block8 (.cons fangRankSevenAnchor315component_05Block7 (.nil))))))))
      27 157 0x4a5020902061b6a0108022203711d020111000616019f020e182a17050101050106061001020e0502000004970201000071030104040301040b0111091b12190903060b1d0212053200051c01120202030c0404020102010101012313190c0e022c0a0101181900093301048b0200050601870201000004830201000003ff0207030e0b014d0c07050402020c0502000003f102012300330101000100
      (by decide) ⟨201, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block34 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,true⟩,⟨397,1,true⟩],435,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      28 1414 0x4e7020003b71c9402bb15ce91c3f70cfbd7a8e1079a85ebfd038b94e59101ed8cbcd70183dca1db4f84949d1aac86df1a96e3c914f3c7b908dcf6c306fbed9304978ea502a9a4b101a1a78d4cb8f32abc8719bdd10ad1cb07d79902e88f5e000b01a7018101000601a701b701001301a701e601020000040101030102020c000507d80108101304011203010201160b000803ac01df020003bb1c9802bb15e7abd1fb0d8ae6fdfd07a2b99ba9038ee1d4ed01efa0ffdb0184f5f1cf4fe0aac91acae3c31ab5a7c5158bf7f508e78d970783fda7049bfeb102abff8d01a1a78d4d92872aedcb19dbad0addff07d79902ebb302c5d5019c836300050186019d010006018601bb010013018601de01000603a301c11c9e02bb168d92e7810da1bebde707af86a2ab039494fcb701f2bfe4a10186dca9bd50eacc8b1af8eed91ae38dbf15b0c0cf08f6af95079095c504a3a6c302b0879701a399834e97e52bb7f11a87f70af0cd07d79902f0a902c5d5019ded5f0005018401c71a020005018401c1010013018401d3010005049701c7020003c91ca602bb0dbfdde89f07bfed8183039baedbef01f6e8eaa901898fc9a552a2f8e31bb6a8a11ba095b715e1a1c7098adcbd07a0b5ed04ad86db02b5bccf01a68d9b4fca8d2c9af91ac3af0b89b507d79902f6f102c5d501a0d556d72ec318ff19650005019901c9010013019901c601020000080204021715018f0136361b0405010e15000a049001c1020003cd1caa02bb0dceedbdbb07c8a0b0af039efbcbcb01f8fdadad018aa9999952ff8f8f1bd585851bbed9b32e00057d0194f39105bfded70386fbdb01bba7cd64c4b135e2af1ae18b0b95e907d79902fa952100057d01890100057d019b0100067d01cd0100137d01c0010200000003cf1cac02bb0dd6b5a88907ccba888503a0e283b901fa87ceef018af6819353ad9aa51be4b3b71bcdfbb13100057d0199febb05c2e5bd0388d4e901bc8fcf64fc9b35e2af1aeff90b9c8307d79902fbe702c5d501a2e32700057d01a90100067d01cf0100137d01bd010100000003d31cb002bb0de5c4fda507d4edb7b103a4aef39501fc9c91f3018c8fd1875489b0d11c83909b1becbfad310005018001a4958f05c8f389038c878501bddfd365ebef35e2af1b8dd50ba8b707d79902ff8b02c5d501a49756d72ec319c52d0006018001d3010013018001b70101000004a7020003df1cbc02bb0e92f3fcf907ee87c5b503af95c2a90282d9daff018fdcc0e3569df3d51cdfa6c71cc88ba112f3cac309c2d98b04c7ef9d02d9d3e501ae8cdd53b4bb2eabaf1785cb0bcdd307d7990388f702c5d501a8b356d72ec316a51809a707b703df038d02bd02bb693f2d23150f09070503011104a6010200000601020507710e2e690324010c0192000a02ed019d02070401010101010c0607060110011000057c01040303010203150405010705020101021011000801dd01130125072038010700083901fd020402010e022a1324051803010c0503f702030102010203050b29070b2519082100057e010702010102030d110101090302010101100503eb020d00000497020f010101041502010102010903050e05048b0207050101010110080105010402040701100504890214030109070504040b01040101020e52000501cf0105040201010417070005019901090401100503f7020104040b01290730030d050901020e0503f3020b0000048f020810201010270b02050501020c05048b021c2c03010702072010110a0504890201060101094006211c050a0503fd0202010d290f3c0809080503f70209000008030101050103010101060b010301030a0105017400061e01030908010301200000000302040203020115020205060402180006210104070b031805000926010489020c04010101050a01010801020101010106040701140503fd02031d002f0101000100
      (by decide) ⟨217, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block35 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,true⟩,⟨397,2,false⟩],423,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      31 303 0x4f9020333030102040f04080504f70f00094401f502010000020a040602020b0186741b011211020e150008018601e90100052701e1020c01050101010203060e040b0a0201020611120504df020300000106008104d72200050601c90100055901c302050d0302011814020101010c03080101100504c11600056101bf0100056701040102010301030101020101013c0a0b0a07040103020218000000130102020202091b1125070c0c28000a6c01b90100050601a901000523019f02040402010502010201022b020f07010301011205049d02030000049902010000048f020100000808040203010401244e1b030507018301061d013c0005180102020103020202030102031e2401040122050201141500091901048b0220010803020119061f0c0a05021000350101000100
      (by decide) ⟨211, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block36 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,2,false⟩,⟨397,1,true⟩],445,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      21 302 0x320802010405000501b2011312140e02020c100601140000000a0906080101250306180101011e031d00097301391a0808010104021615010b361c110a1011000c2401d7020100001a0e06060102060605244502041b050209091200001a000a3501c90100057a01c30216023c0c0b560514080504c1020300000205020601080e6b0401b40501af281706041025000a2c01c10201000007060702030308010102040101020101010101040f035229090404021c220009760104bb02340a0102010102021601021813060e0504b91500051f01a90100051f019f02150602020116020d0107060e07010e05049d02030000049b1a000506019102010000048d021f0102010204060118060b0302010113010102021405048b02040515430b020b0704610a05042e00270101000100
      (by decide) ⟨222, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block37 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,2,false⟩,⟨397,2,false⟩],421,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      29 332 0xf080301020a02020202040228360e240307030914000870010595020903020202120d06601e4e3017010c01100505931700051d01fd01000501b701f9020305080a1d620e04086a360d0c0504f7120005019a01ed02020e0a0185060c0d113c301701080311000501ba01eb020300000805080407050a030107260c0a2a0101240d0402141a00083601e5020100001724020b120b13063401080b03120f011000000001020504030c06081005242e200e0a030301122c000901910104d9020a08150f010190520718130b020c0502000004cd020b010b060202020a075902020c0504cb2800052101c50100053c01c3020d08010204020101140e25090907010c100504c11600051b01bd02110901060213072a0706120109010101100504bb0203000004ab1c00051001a10201000001060081049d0b000506019302010000048f02010900370101000100
      (by decide) ⟨210, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block38 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,true⟩,⟨397,1,false⟩],399,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_05Block34 (.cons fangRankSevenAnchor315component_05Block35 (.nil)))
      14 987 0x5c70217031809010e02040606020202010e0505c51500055101af02010000020902040301255109324c260c14010210000000090d010123012301030d0e0303010e00002a0008039601950210020102020301020501010c0b0a070707060c0114050593020300000591020a010402010102010226090606010a010101120535001107bc0106030103020102020203210a02030b07010203011415000b03e301911bee02bb13ded9bed10bec82bf9708baefbfb506ca9dea9b02e8fabfe701d8c9bff178a8eacd4898bffb188895a917f4ddef138bfaff07fc9fa506aed3d503e8e5b3028fc6c70191dff345e9f526e5c117a3a709dbdd07daeb02c8f95d0009018d01ff16a5030006018d0191010013018d01c30101000005ad020003991bf602bb14918ddad90c8aa1e9cf08d0bcdddd06db84c8f302f0949f9f01dcf2c5f97adc8ab549d0ecd318c5cef118b1e5e713bcdbf70890cccd06bef3fd03f2c5cb0294fbff0194d48b479c9d27c8c917dedf09f4c507d79902cfc167000b01a201af1b02000501a2019901001301a201ac010200000701030101040101020101022705050a0b041218000701b0010593020003a31c8002bb14d08efde30cb088fed506f084ffa102f994b6c501e2a5edc37ddc92974bb7a4c11992b6eb18fe8fdd13f9d58d08aa859f06d39caf03fedde9029bdee501a1a78d48fb8f28c4b318a9850a93c707d79902d7db5d000a01af0116f502000601af01a301001301af0192010200000109010119390f0b0d2a1c0207050706100000000102010d0c38030d182a36010c26000a03b40103a51c8202bb14dcdc84e50cb7d0e9a306f49ed6f702fafaeeb301e3b08f857ea8fa914be5afd719a1e59d198db1db1485edab08af90c906d7a4b9048195ef029d8c9301a1a78d49a7d928dd9518b7f30a99e107d79902d9ad59000b019f0183010006019f01a5010012019f01058d01010000020402020201015403150d5e02010e15000702970104f7020003af1c8c02bb159bdda7ef0cddb7fea907899f8da50383fb85d901e8e3b6cf0181a981f34dcbe7c519eecd9719d9dbd114c2e6c108c8c99b06ebcceb048dae8d02a3eef948000501890186cb29d8ff1982990ab8e307d79902e1c711000b018901c9010006018901af010013018901f60102000004f3020003b11c8e02bb15a8aaaef10ce4ffe8f7078db8e4fb0385e1bdc701e9edd8910181f5e9ed4df9f2db19fdfbc919e8fdcf14cefedf08cdd4c506efd4f5048fe69302a59ca701a1a78d4bb39529f1e11991870abefd07d79902e39902c5d5019c8356d72ec317d71a09a707b703b1038d02bd02bb693f2d23150f09070503011104f20102018c00170101000100
      (by decide) ⟨199, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block39 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,false⟩,⟨397,1,false⟩],399,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_05Block38 (.cons fangRankSevenAnchor315component_05Block36 (.cons fangRankSevenAnchor315component_05Block37 (.nil))))
      18 296 0x5cd0200054e01b5022e040a080201011212160d0111070c01100505b302030000059902011e000501010a6501c902080a1130100206183e13040c0c0505c5020300000106008105b10201000005970212030402020a3b0201040a05059502370901030201011701100301020101090d03120505930205000001011d0502510c0d267b090601060e5b000901a001059102150406190701080a04030d030c0502000004fb0204050101540a0d5e070602010c0504f7020300000c05040602030103010d1706130b011e0106123e00081e01f7020100000a01030101010f140115080715030b02101600073b0104eb0224010204020218010d0a100101030203100504e90203000004e3020502040601180a060501010109050704100504df02033400210101000100
      (by decide) ⟨199, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankSevenAnchor315component_05Block40 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,true⟩,⟨389,1,true⟩],435,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      27 1491 0x4fb020003b71bf402bb1596b2dadf0cda9eb6b90787bbc8f5038399c3e901e8a8f5bf018188c1a34db8a79519e88d8719d3a0e112c2e9cb08c6b5cb0590d3ad02ece79901b2afb75de7ab2abc8719bdd10ab69307c3b102e88f5a000b0189018119020005018901b7010013018901fa010005018901f3020003bb1bf802bb15af8be7c30ce9878af5078fd9a2c10386dd8ee501eab7efa301829f84f74e92cfe11a869acb19f195fd158bf7f508d0b1ff0783fda7049bfeb102abff8d019e87854d92872aedcb19dbad0ac2a707c3b102ebb302bf8d019c836300050189019d010006018901bb010013018901f201000502a601e7020003c11bfe02bb15d491bad90cffa489cf079c85e8f3038c82bf9f01edcea5f9018480eab54f9a8cd31ab3aef11a9e85e715b0c0cf08dfaccd079095c504a3a6c302b08797019ff48b4e97e52bb7f11a87f70ad4c507c3b102f0a902bf8d019ded630005019d01c7010006019d01c1010013019d01e6010200000308040206134616340c1e0711000907dd01d9020003c91c8602bb1685c3d4a10d9cf5b2c707acc19c8b039389d59701f1ec99c10186adf1dd50ceddeb1aefc9f91ad9f09f15e1a1c708f3a5b507a0b5ed04ad86db02b5bccf01a2e0e34fca8d2c9af916ca930aeced07c3b102f6f102bf8d01a0d556d72dcb18ff69000601b801c901001301b801d801000502b801010103010102210d022d03235813031000000003020302040203020101010612030907040118011428000a07da0103cd1c8a02bb169e9ce1850dabde878307b4def5d70396cda09301f3fb93a50187c4b5b151a986b71b8dd7bd1af7e5bb15f9d28308fda1e907a8c68104b1f6e702b897ab01a4978f50a3a12cccbd16ca930af98107c3b102fa955a0005018001890100050180019b1a020005018001cd010013018001d101000503fd01cf020003cf1c8c02bb0db392b1a107b8ede2bd0398af85d101f582d09701888fd79b51d69add1b9cde9f1b86e0892e000501800182a08304b4aeed070005018001a4f2a550cfeb2ce59f16ca930aff8b07c3b102fbe702bf8d01a2e31b0005018001a9010006018001cf010013018001ce010005018001c9020003d31c9002bb0dc1fb85dd07c18bbc89039bf2d0cd01f791c9fb0189a69aef52b0c3a91bbaebe31ba4d5a52e00050180018c9cb704b99ef9070005018001a6a8d151a8ff2d96e316ca930b8b9f07c3b102ff8b02bf8d01a49756d72dcb19c5210006018001d3010013018001c80102000004b7020003df1c9c02bb0deeb5839107d9e4c8ed03a6bdb1c101fdbeb7a7018ce9e5eb54bfbd8d1c9594af1bfeb4f93400057d01aa91d304c7ef9d0700057d01aacbd553b4bb2eabaf16ca930bafdb07c3b10388f702bf8d01a8b31b000c7d01df0100137d01b6010200000003e71ca402bb0e8c86ac8907ea9ffc8503adc4c7b90281dcaaef018f96ed9355f48ea51cd1afb71cba9fb112c2e9cb09be8abb04d1cfb502d2d89d01adb8ad54e6e32f8eb716ca930bc88307c3b1038fbf02bf8d01ab9b56d72dcb16a518098f07b703e7038502bd02bb693f2d23150f09070503011104ab0101000004a7020d091c0188000501f101080504a302380502010b05250b0c0301010c05049d0202021001200506050e023009072300060181010101031025080806052f050b0c000501f5018902040101010301020201100c010101080104020201140503fd0203031d0005010101092f01060108010718181001140503f702060a09230607034a02020a0503f3020f000002010101540805185b0302010c31000701b601049d02060102010101093c0802013c04100006018701110d04060103050302040a05048902080201010114090101010c1a00074e010202040c012009070d033806010101100503f7020900000499020c050d0f02020303060303020c2700053b0105030d09060107060101020b00053b010913250a01030c21100408050c0503fd020700000491021e0101050b0b04010803030101010e05048b020b01020c022f0110300b05010c05048902053c00330101000100
      (by decide) ⟨217, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block41 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,true⟩,⟨389,2,false⟩],433,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      28 307 0x58b02070504030101010101141c0d04020204100502000004fd1a0009019501f5020100000b020401020204201503010b0214081400056d0111060503030301020b041028032301011000065901065f01000004e90400056701db020502010202030102020202010611100206010b0e140504d91a000501b301d502170402040101220e010d060104010e0502000031050304080101010c02161f0e100507102600084e01d10100090a01cb020100000106008104b90b00053a011216541504180a442a03031e010e0000004d01020203070203060301010516081a080201120d020301182a00094a0104ad0200050601a901000531019f0208020102010103010201010202010801060207040201020501020401011502032005049d02030000049b02010000049302013400350101000100
      (by decide) ⟨216, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block42 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,true⟩,⟨389,1,true⟩],391,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_05Block40 (.nil))
      17 994 0x1021744050c0c560a010a00000d0008058001ed0200038d1bca02bb13938b94c50bbed3bfc3089abbd1f906b183dc9703ea9beac102de93f0d301d28bf6e574dbfaf14683fcf717abfefd179991fb07dddba906a6c3c104d1e9ff480005018e01a1a78d54eac92f90c51785cb09b6c107d0ff02c5d5150009018e01c3010008018e018d010013018e01ec0102000005df020003911bce02bb13abe4a1a90bcdbc93ff08a586b2ed06b9a1b5e303ef9486d502e1d7bbcf01d49af0c975f2bec546dea5c317ca8cc117b7879707e7d7dd06aed3d504d7e7eb02d2d89d01a2f79155d7fd2fcda917a3a709c2d507c3b102c8f968000801b4012eff16a51b05000501b4019101001301b401de01020000020219450201420f0f070b1000050b01100000003f0103010101010103080d13050f06041015000b019a01991bd602bb13dd96baf10beb8dbcf708ba9bf4d506c9dce8fb02e8ded1c701d8b8e491789fc5ed4892f6db1886a7c917f2f1cf07fbd0c506bef3fd04e3e3c302d3f09701a6979957b2e530c6f117dedf09dafd07c3b102cfc159000b019a01af010006019a0199010013019a01c501010000220b2a090c06020301010a10000b02b601a31be002bb149af59aeb0c9093908d08d4d6e6f706dea788f902f1c7ccfd01ddde94cb7b97eeff49f4dc9918d1c9b318bdd6d50894c7c706d39caf04f2de9102dc97ed01aa9fa359c4a728c4b318a98509f9af07c3b102d7db59000a019a0116f51a030005019a01a3010013019a01a901010000040301011206341301302d03180113000802bf0105a5020003a51be202bb14a7a1e19d0c97c7baab06e2b5f5df02f3a9b2bb01dee5d1bd7be390e94aa1f0bf18e0d09518ccd1a333000501970199c5e104f5dd8702ddeccb01ab87a559fb8128dd9518b7f309ffb907c3b102d9ad21000b01970183010006019701a5010013019701a40102000008041b4553020e0c060401020c12000b01a701af1bec02bb14e580c1970cbccd8dc106f78095dd02fc92adf101e48b81f77edbb9fb4c83d5fd19abf1ff1997b6a92e000501a701b2bce30584d7d502e694a101af8faf5c8cc329d8ff1982990a9deb07c3b102e1c721000b01a701c901000601a701af01001301a7018b01010000011a3a0e0a3e1f1001010a00000004040910430203421e0c020405020e22000a01880103b11bee02bb14f1ad87c90cc481b7df06fb8f82c302fdf493af01e592bee97fa6dbe54cb0eaa319baf8e119a6b0f712c2e9cb08b7bafd0587d6cb02e7e8ff01aff7b15cc39d29f1e11991870aa3f507c3b102e39902bf8d019c8356d72dcb17d719098f07b703b1038502bd02bb693f2d23150f090705030111058701017e00190101000100
      (by decide) ⟨195, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block43 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,2,false⟩,⟨389,1,true⟩],445,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      23 332 0x90a06060102010124140e01190603020101121300087401eb020a05011943050b043917011402030e0504e91400051701dd020a010101183f0108530d09100c0504d912000501de01d502030402183810030511421a0301010e050200001501030101011e064e1a040f152448071d0112000000131f530c0c25481214120a0303010e3a000a3201d1020100001c03041f54180c163f32160605020e0000000a070303031c00050187010c171c2307061007000a4701cb020100000c04080402910f0211050604030c0000000d040203020406040118021c110a0a12102700071401011e01ad270f01cc011e14050a0d000b5b0104b90200052101af023402010301020402040b060305240409100504ad1600052501a901000525019f020e030102010201190b06020102010104050707021405049d02030000049b020100000495020128002b0101000100
      (by decide) ⟨222, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block44 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,2,false⟩,⟨389,2,false⟩],441,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      26 341 0x4f9020a08020403021301e9140f210202010e0504f70203000004ed021b080502010203361103070e09010202100504eb02030000500b080304011f160b1804111b0912011046000801a801df02010000051704010704050401011a04063d090101031a0701121600000018060109030c0603030b303303240e052f000801c90101060081000004d7080005018201d502060d090125600c19530a0225130202011200066401cd020e010203030202020101013b0a030d0b010c1205020000161c0e2008019c0608191401a3030708242a00055b010a02010702030c0d02320616100d023205011213000a5b01bb025207030106020508021c240d11030103100502000004b11900050601ab0100053d01a102010000080212012601b106072a5a413704010115000516010d1101a3120709140a2c019f030f011f0701101300091301049d02010000049702010a002f0101000100
      (by decide) ⟨220, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block45 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,2,false⟩,⟨389,2,false⟩],391,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_05Block44 (.nil))
      19 279 0x1802050c06091a1e0a210b13011c03010102121300081d01f5020100001009111a0901a4042c0a367f010f140e1500082201e70201000008040c060703010e28150b020f04211004031218000a4101cd02010300066e0105b1020100000e17020a0902171e013316050117010401170005370104180e0d01cb03267c1e13290c030201011012000901980105ab0201000012040609020a03010138231302060e140c17000565011a040709010101b62014051c6f6c010e10000e52019302010000058f0204042f0f091604080b0102010c05058d0203000007060a024101a1012f07660c17080b083510000000240a0107010c010412240b0e330e0c010501124400071101010600810000058102010a001d0101000100
      (by decide) ⟨195, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block46 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,2,false⟩,⟨389,1,false⟩],391,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_05Block45 (.cons fangRankSevenAnchor315component_05Block43 (.nil)))
      21 235 0x51b01f3020a060c0a4a010858020e08010c0505ef1200095001e5020b08010201010101011008070f02130202010101140505e31a00054801cb020704130c301802051148040c07021000057d0105af020916390f020b0d4d0b0303030c0505ab020300000106008105a9020503070111620551010606030c0505a50203000005910211080f100a0707020d0101010c05058d020300000c04060906070211362b0a01280701050101125c000b4101058b02010612063d0a0102500a040810010e0502000004ff020100000b010f08022424051103050502010e2b00070b0104f702010400230101000100
      (by decide) ⟨195, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block47 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,true⟩,⟨383,1,true⟩],459,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      22 1124 0x4e1020003cd1bf202bb15f2a9bcff0d91b2be9907a68de9d50390aabfc901f099bfdf0185b8eac35088bff51ad895a71ac2cec1340005018501ebc4eb04b1f6e7070005018501a1d2fd50a3a12cccbd169dc90ae3b307b4c302fa95150005018501890100050185019b010006018501cd010013018501e00102000004dd020003cf1bf402bb15febdd2f50d98d8989307aa94c6a7039288e7a301f19ef195018682f7e150b4fb871ae6fead1ad1abcb39000501a301f0b99904b4aeed07000501a301a2acdf50cfeb2ce59f169dc90ae9b107b4c302fbe702ba9701a2e356d72cf119a921000601a301cf01001301a301dc01000503c401020402040102020603020215042b13040f03011414000a02a601d7020003d31bf802bb1696e5fee10da7a3cc8707b2a1ffcb0395c5b6d701f3a9d481018797929d518df1ab1b84d0b91aeee5df129ea0f108faa1f504b99ef93f00057d01a3e0a351a8ff2d96e3169dc90af5ad07b4c302ff8b02ba9701a4971b00067d01190100057d01d30100137d01d6010200000003df1c8402bb0dd385e7e307cacaabb7039ffba4f301f9c9fcc5018ad3e1d15398d4971bddc6dd1bc7949b31000501a40197dc8904c7ef9d07000501a401a7faef53b4bb2eabaf169dc90b99a107b4c30388f702ba9701a8b31b000c01a401df01001301a401c3010100000502040101030402010203010202022401061604010201120a091a20000a04a401b9020003e71c8c02bb0df09ccfcb07dae59dff03a6f4c3db01fddfc29d018cfc96c954cac0df1c98eaf51c8288c32e000501a901abadc104d1cfb507000501a901aae1f754e6e32f8eb7169dc90bb19907b4c3038fbf02ba9701ab9b1b000c01a901e701001301a901b8010200000804030201010301011204010d06040113040201140000002a0416041008100701010a28000a03bf0103eb1c9002bb0dfee883bf07e2f2d7a303aab1938f01ffeaa589018e90b18555a3b7831cb6bd811c9fc2d7129ea0f109b5969d04d6bfc102cdbbc701ac95bb55bff72fbffb169dc90bbd9507b4c30392e302ba9701accf56d72cf116a51808fd07b703eb02ff02bd02bb693f2d23150f09070503011104b30101000004a9020c1d08040104060504a30206431024050e05030192000776011b01250a0607042d0a0a0a000576010a0a0112010b02030b0203010c05048902240101010316000501c60103060200055b010901020104000569011a0503fd0203053306161f0d05030508010c0503f7020d000004a5020106010110100805010101010c0504a30201010f300120121d01010a05049d02030102132304122f0c0d0a05048b0205020103010202010904080103010102030f0101140504896300055601010f02200904030709251b01100503fd020b0000100b020101020306290118010c0000002a01030101180c07010202060d060e3300094701049d020c040101010a1004020d010201010e05048b02010101012015030503142c1906020e050489020500000491020802010408050f01080601020c05023e00270101000100
      (by decide) ⟨229, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankSevenAnchor315component_05Block48 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,true⟩,⟨383,1,true⟩],403,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_05Block47 (.nil))
      22 1205 0x16040b0602160528041112030c0005099f0108019b01db020003991bbe02bb13b69d83830bd3de9bb508a9c3a5ef06bcdf818102e396b7a501d58dbae376b292b74784bea117d6ea8b17c3dabd07ebf3bf06bef3fd04daabd902ced19501a6979956869f2fe78317dedf09c7e707b4c302cfc15d000b019b01af010006019b0199010013019b01da010200000e0160520b0606040c010a10000805c201bd020003a31bc802bb13f381f0d10bf89add9708c3c9f9b506d180d09b02ebedfde701daa8b1f179a4d4cd48e2e5fb18a0f7a9188dabef37000501860184b9a504e988e302d6e8b701aa9fa35893c530fcd118a98509e5dd07b4c302d7db21000a01860116f5020006018601a3010013018601bc010200000003a51bca02bb13ff9686c70bffc0b79108c8e4f0c306d587aced02edcca5c101dbade3a779eee1eb498fa18d18afe0af189c88f93a000501810189add304ec81e502d8b9f101ab87a558c9b3319ac718b7f309ebdb07b4c302d9ad21000b0181018301000604bc01a5010013018101b701000506fb0103af1bd402bb14bbfaf4950ca3fcf8f306e9a8fc8702f6a3ec8301e0c8dab57ce1a4814aedc8e718f9edcd18e5daab2f0005018401a1f3b904fadeef02e0d19301af8faf5ad6d929d8ff1982990a89d107b4c302e1c721000b018401c9010006018401af0100130184019d010100000599020003b11bd602bb14c88f8a8b0caba2d2ed06edafd8d902f88293dd01e1ce8beb7dabb19f4b9a83f91988d6d318f4b7b5380005019801a6e7e704fdd7f102e2a2cd01aff7b15b8cc729f1e11991870a8fcf07b4c302e39921000a01980117d7020006019801b1010013019801980102000019018101032467170b05030a11000d03d901b71bdc02bb14eccbcbed0cc193e0db06f9c3eecf02fd9d8aeb01e4dea08d7f89d8f94c9fb5af19b591e519a0ced3129ea0f108b5c4f10586c2f702e796fb01b2afb75cae912abc8719bdd10aa1c907b4c302e88f54000b019f018119020005019f01b7010013019f018b010100000601020103011e370c7d070a02010e14000701a1010583020003bb1be002bb1584f3f7d90ccfdf94cf0781d1a7f30380d9da9f01e6e982f901809df3b54cf8abd319d2e3f119be88e7158bf7f508bfadcd0783fda7049bfeb102abff8d019bceff4d92872aedcb169dc90aadc507b4c302ebb302ba97019c8364000501a1019d01000601a101bb01001201a10105820102000012060302020101030901260c0a01010110170007019d0104f7020003c11be602bb15a9b0b9bb0ce5d0a2bd078de5bde90385f4d1ad01e9f9979b0181fc9b8f4dfddd8919ff9f8319eaa08515b0c0cf08ce8ad7079095c504a3a6c302b08797019db8b14e97e52bb7f1169dc90abfbf07b4c302f0a902ba97019ded640005019e01c7010006019e01c1010013019e01f6010200001401170601096414186c20050c12000c018f0103c91bee02bb15da8191930d82e78aa5079e80b0b1038cedf09501ee8edcf30184a4d0874fafc9d11abac39b1aa594ad15e1a1c708e1dc8f07a0b5ed04ad86db02b5bccf01a09fb94fca8d2c9af9169dc90ad7b707b4c302f6f102ba9701a0d556d72cf118ff1a08fd07b703c902ff02bd02bb693f2d23150f09070503011104e70101018300210101000100
      (by decide) ⟨201, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block49 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,true⟩,⟨383,2,false⟩],435,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      29 317 0x58f0202090c04451b3e0a18010a05058d02031300065c0105850201046201060d4c030a0b01010c05058313000501ae01f902060405020132110203010a0504f7020300000d0302010102071c1f0402080b0b072300051401030603020404255c017b230a17010301101100050101067301000004e904000501a201e3020100001f01020101011e071405060502100c07100000000d0403080a010f1d19021d090c00002800081a01df0201000024630f150e146e040c0212010c1200077d0104d9020810015501461a0b060501020c0504d71300052701c5020100000106008104bb02050501020401010113051501020903050701120504b90203000004b5020c031a49090a051833050e033500062001ab0100050601a702010000049f021f3b091b01242403090304060c05020000049302011d00370101000100
      (by decide) ⟨217, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block50 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,true⟩,⟨383,2,false⟩],385,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_05Block49 (.nil))
      17 263 0x1a0104030101030404010102010110030c0401090a0c040103100f0201011e1f000518010e04010424501208021a0a481d070f13010212130009470106a90201000006870204090509043e0802441e09030a010e050685020300000704246d030112020e482d0712050e0000001412712478060201090302020c3e000a3e01f902021c380907074124010c0a0502000005050101111664060f176c130b020420000552010103020501021959436f0f0d02040e00001100083e01dd0100053e01bf020b09021b0417070b02020a0505bd020300000106008105bb02010000010b0405020201255a120e01820519060110300007110105a102010000059b02010a001d0101000100
      (by decide) ⟨192, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block51 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,2,false⟩,⟨383,1,true⟩],459,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      21 269 0x79090103020909030103012338112508020402021415000c01d301e301000501d301e10204010609103b0d183018061001020e0504df0203000016042a5a1206100c024728061b010e0000000304062f4d190f63300c010c36000b4501d9020201010202071101130301060f010301100504d71600054301c7020100004c17080c61170f1111010a00000002030601090a1007042311150c20000a4701bb0205010107071b04010106110101010e0504b90203000004b70204071446060a025d0b050a05020000181e0109040102010b1f3d2905040802103b000b330104ab0200050601a70201000004a1020f03010101041a04010d0a0109020b031005020000049302012100270101000100
      (by decide) ⟨229, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block52 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,2,false⟩,⟨383,2,false⟩],433,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      30 255 0x9090706040101020103040103010101350136160e0f0202181900081c01a102010000091136791611343a4213170927070e14000701c801059302010000058902030a040414781d2b48031c060c0505871900053701fd0100053701ed02041122032102060a04050a0101010e1100053901e7020702012558010e05175523010f0c0505100504e51600055901e30100051e01dd020a0604020201010d18060c0e01101701100502000004c91900051c01bd020e05081b0519060e15030a05020f00072901b90100052901af02254e0c0f0b04186c0e12020101010e0504ad0203000004a9020100000106008104a302010000049502012c00390101000100
      (by decide) ⟨216, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block53 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,2,false⟩,⟨383,1,true⟩],385,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_05Block51 (.nil))
      27 397 0x2040702021f0201580182260903090d100009028d0106ab020601011503411e290c2d0a0506a9020300000689021104050108220608020d01020c0506852800054001fb020703010201183f09122e13260c0505f9024a18020f0403470102141d000502ab01000005df02070302011840020d0b06301a10020401100505dd0203000005c1020904020301011e0a0502070602010d010101120505bd020300000e010b2457070e0e0c524101040348000b2e01bb02010000040a092d110d0d010a0109030c00000004020301050205020e171a230c010e00002600083e01a101000506019d02010000058f020802011604480a08062e1c1402010e05058d020300000306080901820701243c1f10061706020110300007590105870223020403041818060303050302010101100505830203000004fb02120205040101052b01090d0101010e0504f7020300000a03030b1703700f01931601020c000000100503110d5e1448530811010c5200091e0104eb020e0c280703020603090202010c0504e9020315002d0101000100
      (by decide) ⟨192, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block54 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,false⟩,⟨383,1,false⟩],385,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_05Block50 (.cons fangRankSevenAnchor315component_05Block48 (.cons fangRankSevenAnchor315component_05Block53 (.cons fangRankSevenAnchor315component_05Block52 (.nil)))))
      20 804 0x6af020c01011e056c02117f03150605020e0506ab02030000068d020100000b100b241401a10110040b018336141010031032000a018a01ff020100000185134009260e0512011204020c1300082001e30201000014070309020d022610190b140e02130b0304121800084f01c50201000005bf02010204030a050d210d16080301010e0505bd02030000410a0a060202020503271220130302190a090801140000003912140604013824061903120e070e4500091b0105a50207090b21036a11147a0e01090c050212000d01011205b6010601e90112bcd3a7e70b8ae597f107f5b5fee306949be2cd03d8f787fb02d1e7aaa101cad7ccc7019dd2ada928001001c10112c2e9cb129ea0f108000801b901068a8afb04bcf1c503da958f03d2ecfd03999a9f02d2d89d02cdbbc702bea2d10287b6b30283aea901befb97019e8785019bceff0188b3b570f2df6f93ed51ebd343deb942d8db3fd3dd34d7d74d001b7b012f0100067b0113029c01a3010102040005029e01062a0601050b271802100537b5f9f7b503851baa02bb70cd8e8b43c7eeed16c2cfcf16b0b7d907bae7f30696a39904bcf1c502bea2d1019e878551ebd32dbbe716ca93098bfb07c3b102bf8d4c000801a1012dcb16a51405000501a1018501001201a1010391010300001f2804060201020a09010211000d01b5018d1bb202bb12eda3ffbf0ba7fbffd9088aa1db9b06a4b6d59503e2d3fff302d8e0c98901ceed929f72f5c38344f9dbb516fdf3e716ebac8107ceb9ab06a6c3c104c8d5cd44000501b501a1a78d53c38b2eb3bf1785cb09a3f307b4c302c5d515000901b501c301000801b5018d01001201b50106830101000003040401010a0c023e12102f2010010110000000011b3a05061204352a0501010c27000a01920103911bb602bb1385ccabab0bb6c7b3cd0894d7c9b706acc48eb903e7c2bbef02dc9d98bd01d0f7f58b7489ddbf45d2d1d9179bc5f31788e69507d8a28706aed3d504cec7d102cdbbc701a2f79154aee72eefab17a3a709afef07b4c302c8f902ba97019c8356d72eff16a51b08fd07b7039102ff02bd02bb693f2d23150f09070503011105f50101018800110101000100
      (by decide) ⟨192, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block55 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,true⟩,⟨379,1,true⟩],451,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      23 1289 0x3c91bde02bb15bcffb9df0cf1b2efb90794aabdf50388dbace901ebd0b4bf0182f3e4a34ec5bc951a9794871a8281e1310005019901d680cb04ad86db0700050199019ec99d4fca8d2c9af915ffed0ac99307aacf02f6f102b6f301a0d556d72cb518ff210006019901c9010013019901f1010100000302020113030248601107010c120008088d01eb020003cd1be202bb15d587a4fb0cffeae2fd079cad8ca9038c93a9ed01edd8b2db018486b8cf4f9dbbc91ab4bec31a9f94c5330005018201dfdc9704b1f6e70700050182019ffaf150a3a12cccbd15ffed0ad4ff07aacf02fa95150005018201890100050182019b010006018201cd010013018201ea010200000003cf1be402bb15e18b9ac90d8786dcdf07a0aeb3c3038defa8af01eedcb1e90184cfe2e54fc9bba31ac393e11aadddf7360005018501e4c9fd04b4aeed070005018501a0d3db50cfeb2ce59f15ffed0adaf507aacf02fbe702b6f301a2e356d72cb519a9210006018501cf010013018501e701000504e501e1020003d31be802bb15f99385e50d95bed0a307a8b181f70391a7a5b301f0e4b0850185e2b79150a1bad71ae0be9d1acaf0db1285f0b508eea5c904b99ef93f0005018001a285af51a8ff2d96e315ffed0ae6e107aacf02ff8b02b6f301a4971b000601800119010005018001d3010013018001e00102000004cd020003df1bf402bb0dc0e6aaef07c0b8ed93039bcf9cbf01f6fcaad901899ab49552a9b8f31bb8bdd11ba2a98734000501ad018bb8ad04c7ef9d07000501ad01a69aab53b4bb2eabaf15ffed0b8aa507aacf0388f702b6f301a8b31b000c01ad01df01001301ad01cc010200000102070005010101051301300f080118411d0102140000003807010201010201310c040104040e20000b01b301e71bfc02bb0dddd691f707d0be89fb03a2bf96c701fb8ca791018bbfdced53d9b7db1bf392c91bdccecf2a000501b3019eefc504d1cfb502c9fde301a8fdd354e6e32f8eb715ffed0ba1fd07aacf038fbf02b6f301ab9b27000c01b301e701001301b301c1010100001206070411081b020e0401010c000000090203020202020102040b0402030307030204020305080a020301011c32000a03de0103eb1c8002bb0dec8e85bb07d8c0d8af03a5f793cb01fd94a5ad018cd2b19954b1b78f1c90bd851bf9e1b31285f0b509a8cb9104d6bfc102ccbfdd01aaafa755bff72fbffb15ffed0bade907aacf0392e302b6f301accf56d72cb516a51808f107b703eb02fb02bd02bb693f2d23150f09070503011104bb0101000004b1020601021033040920180404010c0504ad022b0302100904030306019900053e010e0504a3020108030709020206050701010c120005018801100129060f0210130d0d040b0005018801010110290423150b0804010101020e050489020301010103072c06040320240506210007018a01040301010102112d0307450202010e0503f7020f0000040205010102030224530f0a751a20061027000901c00104ad02020101030e2b152f0f030d00055d01073a06181a0606030805049d020107020201100705030108090c05048b020b0108020105180201010305010502012e00065f010209010729060104010b20100f0101100503fd020b000004a5020201010e022b45050b010a0504a302030102132b380112020701010c05049d0211250205143d010101010a05048b0214070201010505070504030404040108100504890209000004990201060b2b142c050905030a050271002b0101000100
      (by decide) ⟨225, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankSevenAnchor315component_05Block56 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,true⟩,⟨379,1,true⟩],391,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_05Block55 (.nil))
      24 1421 0x6950200038d1ba202bb12d489f1bb0b98ecaabd07ffbb8c87069c83a5e903ddcee3bf02d593d9ad01ccd8cf9b019f9aa19571dbf38f449dc58916df978316cce88507c4a2d706a6c3c104c2c8814e000501b501a1a78d52d3b72df5bb1785cb0997bf07aacf02c5d515000901b501c316a51c04000501b5018d01001301b501940102000009040109103c04202e211110000504e501040603010119441002010603242418011011000b05fb01911ba602bb12ec91dcd70ba7a49e810889e3839306a485f49d03e2b6dfab02d8cbd6b101cee0cdb772eec7bb44f5c4bd16fcc1bf16e9fae907cdfea306aed3d504c8b29502c9fde301a2f79153be832eb0d717a3a709a3ab07aacf02c8f95e00080186012eff16a51b05000501860191010012018601068502000509dd0103991bae02bb139ca1b38f0bc4948589089eb2f1ab06b48b918502dfbbd0b901d2f0c9ef7593f09346a5c3a517b796b717a4a0b107e1b5bb06bef3fd04d486bd02cb91e901a6979955939b2fa78f17dedf09bb8307aacf02cfc15a000b018901af01000601890199010013018901e901000504eb01cb020003a31bb802bb13d8b4ff950be89fe5f308b896db8906c891d58702e887c98301d884c5b57882c3814881c1e71880c0cd17ed8fab37000501a101f9dab904e2cfef02d39e9301aa9fa3579dd930bb9518a98509d8d107aacf02d7db21000a01a10116f502000601a101a301001301a101ca0102000004030401025e021824150e031003010310160008019d01c5020003a51bba02bb13e4b8f4e30befbbdfd508bdaad6cf06cc92fca102e9e3c7c501d988c4c378cbed9748adc1c1188f95eb17fbd8dd1285f0b507fec89f04e5c4f902d4edb501ab87a557d2ff30d8e318b7f309dec707aacf02d9ad5d000b0198018301000603c901a5010013019801c4010200000104010307112104060402010c12000701aa0105ab020003af1bc402bb14a0ccc0e90c93c7c0bf06e099c0a302f2afc08f01de9cc0897bbac0854a89c08318d8c08118c4c7d733000501a90196ed9d04f48eab02dcf9df01af8faf59ddbd31ece919829909fc9507aacf02e1c721000b01a901c901000601a901af01001301a901aa01020000020102183e0301060c0c301a0f020514000503b90101193a56160e030801010a0b000b03e701b11bc602bb14acd0b6b70c9ae3baa106e49ae7bd02f48bbed101dfa0bf977c83ea9b4ab5bfdd18e7959f18d391891285f0b5089bdb8304f783b502dec98101aff7b15a92e3328ab71991870a828b07aacf02e39954000a01880117d719030005018801b1010013018801a5010100000597020003b71bcc02bb14d0dc97a10cb0b7a7c706f09edd8b02f99fba9701e2acbcc17ddfe8dd4bb9beeb199394f918feed9f14f3c7b908aaa4b506fbed9304978ea502a9a4b10199fefb4cb8f32abc8715ffed0a93ed07aacf02e88f62000b01880181010006018801b70100130188019601020000058f020003bb1bd002bb14e8e482bd0cbeef9b8b06f8a1abbf02fcd7b79b01e4b4badd7ef2bd894c91be9f19b0bfb5199c8083158bf7f508b480810783fda7049bfeb102abff8d0199fefb4d92872aedcb15ffed0a9fd907aacf02ebb302b6f3019c8368000501dc019d01000601dc01bb01001301dc018e010200000b060401021305130202010303060c01100000000c02020101010202010a050303020d06030204090c011630000720011e0105040202010103010101010108011a170d08140801011819000c018f0103c11bd602bb158cefe3a70cd4c388b10784a5a18d0381ebb2e101e7c0b8870180cebbcb4d95bdad19dcbf8f19c7dc9915b0c0cf08c2c9b3079095c504a3a6c302b08797019be5f54e97e52bb7f115ffed0ab1bb07aacf02f0a902b6f3019ded56d72cb518c71a08f107b703c102fb02bd02bb693f2d23150f09070503011105810101018300250101000100
      (by decide) ⟨195, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block57 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,true⟩,⟨379,2,false⟩],433,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      30 327 0x5a9021a020102021208011706110101010e05020000059b02011a000601800105910201000005850209050503010101010f08181503020e0505830204040903082c0c0107050a0504000004f52d00055701ed020c011c3a262f0813120201020c0504eb0203000057050c0446010103060907030302030110000000150703010404030501020101011a010305011e0301010e18184300077a0101060081000004e90800050601e30100050601cf0100056a01c3025c040b042e240c010b010a0502000004bf020202020348170109074d030c0107020101011205020000010301040701040208010d170a0308040901130b040201011800000052030702030601020517190a0a0121020101125a0009360104b30200052301af023701010302010201010202111702070c0a03120504ad0203000004a702010000049b02012600390101000100
      (by decide) ⟨216, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block58 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,true⟩,⟨379,2,false⟩],381,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_05Block57 (.nil))
      17 269 0x6030220026e6b1b0a02120c03020e00065401010500810400094c01d7020303020502260a060804020101010101100506d502030000060e01013d080201482c0a4006141e0d1d01122d000515010f04060301220102018e02420e2e130e100009570106bb020502060b4f05020e3a17030412010e0506b70201140840040402020a0c401907010e050400000699020100000689020a1837041d5d090101010a05020000080103031a6e08081c7e12010c4e000a2001ed0201000002050404040301030127280812010501101600093d0105cd0201000005c90201091b3011070a040a4803160c0505c50203000005ad020704080101021d0c0a0a080201020e0505ab020334001f0101000100
      (by decide) ⟨190, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block59 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,2,false⟩,⟨379,1,true⟩],445,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      25 328 0x10600810585023a091a03140705050b010a050583021701040201090f011105010406040b0110050400000209041631018b0e1e120f01c60801080101103e000c6801f5010005018d01ef02050752561c050c04080504eb0e000501cd010609021906051d12040f0202030e0e00083901eb0209030102030105010112060a0b070c070101120504e902030000200d0401c201151c0801b4030b1315010e00002f000a2501e30201000001940501010103021e190d1610020102200b080101141b000901850104d10200057201c50201010b400b08104d080207030c0f00071601bf0209010d032e010604090b000510010e0502000004b502120102020101020101010111040201010b05040201011004010102011c0504b32800051901af0204080118342605011830050609050e0504ad0203000004a902010000049b020122002f0101000100
      (by decide) ⟨222, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block60 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,2,false⟩,⟨379,1,true⟩],385,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_05Block59 (.nil))
      22 326 0x9010a010118096a1f5b220c07080201101100085601bd020913073f0711074a060e02030c0506bb020f040203010528070c07040201020e0506b7024201020504110111010608080205010110050600005209050102020202030a0f0926200104104c000963010601000501c101068b020c0408110138125e02080d020c050200000802050301060603024205010207080c0701122700082f01ef020100000d7e0d060222640a070c0d0202010e0000001901850a0224520112070321010c25000a4601cf0201000005c902224105041440160804010a0505c50203000005af02010f0758020e0802183603100c0505ab02030000110d0d035b0203020a030a00003e00083601a9020f020202010218040b080307060108011005020000059b02010000290e020402040201020b300804012401102e00070b01059302010400250101000100
      (by decide) ⟨192, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block61 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,2,false⟩,⟨379,2,false⟩],435,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      31 330 0x59f020100000607122501b3013666131f060714200e0000000308110136019b112203731a25270303012a000a01e40105950203100d1370021111024626020e0e0601100505930203000005890209265604365f0c010b030a0d0c0505872e00051701f9021102020f1b6d047e260c03020c0504f71200051f01f1010005019b01ed02061223016116196c0306031404010e0504eb1400052101e7021d020203010202020101010101192807180504010201160504e51c00052101d3020b0205010206010107020101162709010118010a0101160504d10203000004c7020100000f04050201040c0601050301010806044f0b1014100316000000143e09790d160616206c3606090f12071000005300082e01c10100050601b70100050601b10201000004ab0201000002013c01ba30010b01bb0b1101010c1a00070b01049d02010400370101000100
      (by decide) ⟨217, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block62 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,2,false⟩,⟨379,1,false⟩],381,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_05Block60 (.cons fangRankSevenAnchor315component_05Block61 (.nil)))
      21 381 0xa081c01d808081a0c7633290401020e10000802f701df0204030701060005019f010f34030516020b100506db0216040a0104110005010101170e0e14010e010c060203160504000006c10204030b17024824245e1b17010c0506bd2400051b019f02520401020805040221071f010b0d06071005069d02030000068f0201000001022510010183061603141b075a4808171732000c6e01f30204100413018505018505130901030c0505ef0203000005d302180d0202030201010c1707040f04060e13051205020000060f3401ad110319018f420501020c41000a2301cd02010000080603200f0701920e0216207535161204020112190009260105b10201000005ad02080104021315642c3c163c0101010e0505ab02031d001901010942013d01070e1913110d05070106040d0005120103061e0952050c2d60170d0309010e0f00071801120706010901161d0c080102160a020110001200081f0106d9024002031b060b0705030c010201010e0506d502031700070101000100
      (by decide) ⟨190, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block63 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,false⟩],381,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_05Block54 (.cons fangRankSevenAnchor315component_05Block39 (.cons fangRankSevenAnchor315component_05Block33 (.cons fangRankSevenAnchor315component_05Block32 (.cons fangRankSevenAnchor315component_05Block29 (.cons fangRankSevenAnchor315component_05Block28 (.cons fangRankSevenAnchor315component_05Block46 (.cons fangRankSevenAnchor315component_05Block42 (.cons fangRankSevenAnchor315component_05Block41 (.nil))))))))))
      23 335 0x5f102080211040347010a0e1836130c0505ef0203000009040401020f156109021113460a1b03120e0201142c0008019501e30201000005c9022301050b00060101011206060605070d0c120502000005ad02050115043e11400c0d190a0505ab1f00051701a7021002020806060c1a040c06010c0505a512000566018f020201040204144107184617040c05058d12001e01d6012f5504010d29580a17050c0501010e000a01870105a302120201060202020201062901020a08020201120505a102030000058b021e390e011853020702030a0502000001060081058502030203020118010a02030203010101030a0307010101160505830203000004ef0201000002040301016c100b08018f02020c0412011000000014021c09680103051e4924120d060e7e0009240104eb021e05010501010203180b010903020d020701120504e902031b00250101000100
      (by decide) ⟨190, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankSevenAnchor315component_05Block64 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,true⟩,⟨373,1,true⟩],467,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      21 1099 0x4f1020003d31bd002bb15ccd6d0ab0cfae796cd0799c7c5b9038afa8bbd01ecfcba8b0183d3aebf4efee8d91aaaa2f31a958195340005018001dcab8704b99ef90700050180019fbd8151a8ff2d96e315d3a30ad0ef079be102ff8b02b1fd01a4971b000601800119010005018001d3010013018001f00102000004dd020003df1bdc02bb0da5b78fc107b19ecfdd03958d8ff101f387eff7018784affb5182cffd1b80efff1aeb88a911e1a7db08f982e304c7ef9d02c4e18d01a3c9c553b4bb2eabaf15d3a30af3eb079be10388f702b1fd01a8b360000c019b01df010013019b01dc010200001f0b04030102011a0b21020109040e0602021218000c07820103e71be402bb0dc1ecb5b907c183abf5039bef92e901f78fbebf0189a586a352afea951bbace871ba4b7e12b0005019e018c92cb04d1cfb502c9e58101a6a79d54e6e32f8eb715d3a30b8b93079be1038fbf02b1fd01ab9b27000c019e01e7010013019e01cf010100000e010206010203010202340e0103031308090201141a000a02bb01cb020003eb1be802bb0dd08788b507c8f5da81039fa094a501f993a5e3018ab5b1b75386b7a11bd7bd8b1bc18fbd2e00057d0195dabf04d6bfc102ccbfdd01a7d68955bff72fbffb15d3a30b96e7079be10392e302b1fd01accf27000c7d01eb0100137d01ca010200000003f31bf002bb0decbcaead07d8dab69903a682979d01fd9af4ab018cd687df54b3d1b91c919b931bfabef511e1a7db09a8eaa704e09fd902d1f59501aab3e156f29f30a38315d3a30bae8f079be10399ab02b1fd01afb756d72bdb16a51808df07b703f302f502bd02bb693f2d23150f09070503011104bf0101000027050201191b090d080000000103019000053201104624590402020e08000718010b080106010113126c090b58150f121310000013000a01b901b90202000601d1010204040301020702010301020b03010f0006038001b302020005120101102b3b030f0404010e0504ad0d000501a5010f01230d300a090902030e0b000501aa011324010b07093804050a05049d02090304010101050a01010819000602a50105030701011605048b09000601bd0109072906040804013e02010b000501a2010106010203102c0301102709040503030101120503fd020f00000f06010502080a740a05150a6c1b0901102b000a01c701b3020f03010201011c02030b000601ce01010101120504ad02060900051b01020101090201020901020101020804040301180504a3020101020110231d300d0101020c240005019f010c052904360d03050403020c05048b0203010101070c290205280d0b0804030210050489020b000004a5022b000559011034241503080601020e0504a3020d030c07140a0605049d020c031204050101070101030103010e050600001b09020205010502011b04020213093b00052901071a0202180500092a0104a3020201030600050101010d030a0102020103020301030202011805049d02031600210101000100
      (by decide) ⟨233, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block65 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,true⟩,⟨373,1,true⟩],421,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_05Block64 (.nil))
      20 1285 0x21301860375140609130801010c0000000012000803ab01db020003a51ba202bb13bcad9a8d0bd7b4dcbb08ac93afe106bee4b3af02e486bacb01d5d0d6ad76d7be99479af28f17dea68517cb90b311e1a7db07eeb09104dbe9d702cfbadb01ab87a556a1b12ff68d18b7f309cae9079be102d9ad5d000b018d0183010006029201a5010013018d01da01000503aa01bf020003af1bac02bb13f7c6f3e70bfaf7abf108c5c2fae306d2c2a6cd02ecc0fea101dada98c779c0aa8b48f3b2ed18a6bbcf1892ebd914c2e6c10886a3f306ebcceb048dae8d02a3eef94b000501850186cb29d8ff15d3a309e7fb079be102e1c711000b018501c91b020005018501af010013018501be01000606a501b11bae02bb1483b2b8f90c8284d5af06d6bbbdd302ee99beff01dbdc8c997a88bfd5499ed9b318b4f39118a197c714cefedf088b87ed06efd4f5048fe69302a59ca70197c6f54bb39529f1e115d3a309ede5079be102e39958000a01980117d7020006019801b1010013019801b9010100000305511e09530c02080e000801a201ab020003b71bb402bb14a6f588af0c97acd1e906e2a782e502f3a3819901dee1e78f7be180b34aa0cd8518e099d718cc9b9114f3c7b90899b3db06fbed9304978ea502a9a4b10197c6f54cb8f32abc8715d3a309ffa3079be102e88f5c000b01a2018101000601a201b701001301a201aa010200000501030105010301030101050c07171304031218000802e901a1020003bb1bb802bb14becc92d30ca5c7a4e506ea99b0f102f6d482d501e0e5ceb37cf1abc74af79a9118fd88db18e8f2ed158bf7f508a2fbcf0783fda7049bfeb102abff8d0197c6f54d92872aedcb15d3a30a8af7079be102ebb302b1fd019c8362000501c9019d01000601c901bb01001301c901a001020000100b02020301010b2401020709010402100000000813054404182d120809040603042700081601040527481c0305091b5c0f0d06130e000011000b03d401c11bbe02bb14e28ee2890cbaefa19f06f684f68302fbddc4ef01e3eba9a97ec9eca54bf98de319a8afa11993f6b715b0c0cf08b1a7bd079095c504a3a6c302b087970199aa9b4e97e52bb7f115d3a30a9cb5079be102f0a902b1fd019ded5e0005019d01c71a020005019d01c1010013019d019301010000010202010102193c081c3f090c0b010115000802b5010583020003c91bc602bb1591bcf6d10cd7a4c7970785e9d29b0382bfc7e701e7f2f7f10180eac2cd4da6a7fb19e28da919cda5ef340005018201c4b7a504ad86db0700050182019c87f34fca8d2c9af915d3a30ab3dd079be102f6f102b1fd01a0d556d72bdb18ff210006018201c90100120182010582010200000003cd1bca02bb15a99480f50ce5bf9a93078ddc80a70385f0c9a301e9f6df950181faede14dfcf58719fefcad19e9fdcb37000501b201cdff9904b1f6e707000501b2019db6df50a3a12cccbd15d3a30abfb1079be102fa9515000501b2018901000c01b201cd01001301b201fb01010000040204010501020101111b010501021204011200000007040101010202090f120402010c0607102c000a01890103cf1bcc02bb15b4ffc6870cecccc3d10791d597ad0387c98a8101eaf8d2e70182c383ab4ea89bcd1a8db3ef19f8a9b911e1a7db08d2e39304b4aeed02c4e18d019e8e9550cfeb2ce59f15d3a30ac59b079be102fbe702b1fd01a2e356d72bdb16a51908df07b703cf02f502bd02bb693f2d23150f09070503011104f701017f00210101000100
      (by decide) ⟨210, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block66 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,true⟩,⟨373,2,false⟩],441,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      28 370 0x3d0406092d01070208010e0412010e0f000901f00105a3020d570c06124d030e01020a0505a102030000059702010501510b04070b0618440202010e05059502030c60183c07140c0805040000010600810585020a021108390f60050f0202010c0505834f00055301ff0100053801fb0208060506190b0a090704050101010e0502000004f302010000070a01310c0b08120402010102010e2a00086501df0100056501d302090206040207290118010a0504d1100005019601cd0210050601010301020d0c181503010e0504cb0203000006030104070104060226010617020202010d10060101160000001418150201c6290a09071102050c400009740104c10200054c01bd02150102141905060d03050a0504bb02080204010b06050248093b1c0d070401100504000004b50210030205010205012c0201010109080302010101140504b30203000004a70201000004a5020a030301041301300b0d600c07010302100504a302036400350101000100
      (by decide) ⟨220, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block67 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,true⟩,⟨373,2,false⟩],381,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_05Block66 (.nil))
      20 368 0x201030504020201010e29070b130c0101041200000032060c0201230101190a1506010a0e25000a5b01f70206020102010417033a0e0c0a26261601100506f3020203040201184503021402390f0e0a01100504000011080a0638010802070a090901010e3b00061a010308010301010124011907060b0d0b0f000b4701d90212010206020103031808120c08030e0506d50203000007040106206824046f0e11010125000701a80101060221030255130268122a0c0501011011000a3001b50201000006a3020100000f2c240201040e01060504030c000000110b15690e1f513001180a260009018801068502130a48025d010c0802030a050200000106008105e5020e03020201090c1a0f04060101010e0505e32b00051501df0209015d0e0d391b0803020a0505dd0203000005c102010000540e010402012615010e022002010e290007260105bd0201000005ad02020a020148170107113a0d0102140201100505ab02031f00250101000100
      (by decide) ⟨190, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block68 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,true⟩,⟨373,1,true⟩],375,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_05Block65 (.nil))
      20 1293 0x1506020204000502d701150b0b030113020203120a000a02d3010601940111c3daee930ac29cf5a507c1cbc1bf0f000501850103c0defcb705000a0180010195caa9bd0500427b011c0100187b0107870103c90234cb90cab902fb1af802bb05ebf3cfb102c0c3eb9501c0a8d9f36aebf987408dc8d115af989b159df7ad0789fd8f0681fae7049fcb8902adff850199fefb4dd3ef2b929315ffed08d0b707aacf02b6f356000901e401b501000802df01fb01001302df01c3010300000b03030301030101170114020101080401090102140000000c0204010202180f0501031301062b000802c70135040104010301010101010d071d02171011000a02af010601a00111dbb1f8b70ad0b7c8a107cbdec5f30f000501910103c5bd988b05000a018c01019794b2d9050010018701129ea0f111e1a7db0800087f0105f5e2c904002a7b011f0100067b011302a301f10103bb02359295e9a502ff1afc02bb05f3e5fdbd02c3f4ecd101c2acc1976bfca49b40e495dd15cc879f15bacf890793c583068a8afb04a5a9b502b19781019bceff4ebce32bccb7169dc908dc8b07b4c302ba9755000801a8012cf116a51708df07b702ff0b0013029e01b801030000050201540d3d1b09020a0602020313000b06ff010601940111fef4c7ed0ae5dfc4db07dafb8cc105ffd1c2cf03cccac1c919000a7b010199c3c0c305004276011c010006760113029e01d30103af0235fcddd7c703851b8202bb02c8feaeeb01c5b29c8d6dd4e4f941e689af15f7ade515e5d2d307a1f0f10696a39904adf6f736000501a8019e87854fda912ca3ed16ca9308edc907bda702bf8d15000801a8012dcb16a51605000501a80185010013029401a90100050294010601ac0112aea2dcb50b8294ead307efa195a9068fb69ee703d686f8f102cfe0b1e301c9b9ead5019cd7d2fb28001001840112f3cac311e1a7db0800087c0105f5e2c904b9b3cf03e3f5a703c6d4df0396dbdd1400266c01220100066c0113028001af01039902378ae8959f038d1b8a02bb6ff5bba14393a3c716b18bed169f828b07b580d906a6c3c104b9b3cf2c0005019401a1a78d51abf92d98b51785cb0984f1079be102c5d51500080194012ec316a5140500050194018d0100120194010397010300000003911b8e02bb12c5f9e6d90b90afbdcf07f9b499dd0697a8ccf303dae594c502d391b39f01cbbdd1f9019ea1dc977185e6b543e9f0d316cdfaf116bbd9e7138bfaff07bec8cd06aed3d504bf91fb02c4e18d01a2f7915294ed2dd2d917a3a70990c5079be102c8f96f000b01b901a51d02000501b9019101001301b9019f010100004404130530140202060709030c00000005050f07010b110f05020a2000070b010106008104000901a20103991b9602bb12f5a7fba10bace4e3c7088ddaa2c506a78da98b03e4a1cbed02d9f3b69701cfc5a0c173a6bcdd45978aeb1787d8f916f5899f07d1d8b506bef3fd04caced302c5f2e701a6979953e6d52ec7a117dedf09a7ed079be102cfc15f000b01a301af1b02000501a3019901001201a30106810101000003010a0701245e1d1227480b03170e15000b01920105e1020003a31ba002bb13b0c1d4fb0bd0a7b2fd08a789edc706baeb9ca902e2adf9ed01d4cee2db768fa8cf46efcbc917cfeec317bce4c511e1a7db07e9cc9704d8fac102cdeedd01aa9fa355ecf72fd8fb18a98509c4ff079be102d7db02b1fd019c8356d72bdb16f51a08df07b703a302f502bd02bb693f2d23150f09070503011105e001020187001d0101000100
      (by decide) ⟨187, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block69 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,2,false⟩,⟨373,1,true⟩],443,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      27 438 0x208256c021c086e0c0a0c0b000501820116010e260b1a01100c0a0a0b000a7401a5020b030102010303042412030b02010101100505a1020300000597023a06040201010c0a0101070d020104110201010114050595023d0301021a031a070201080242000502880100000a050104040301820905485e0c02100005700103020904170175019f090606010c0e00097901058702060101020102030103020101082707030704040114050583020300000106008104ff2500055601fb02010901010711301802114d0709060102100502000004f5020100000c01090201100206012f03061b010e00000052060305010104030201240a190118060102010101011646000901af0104df020005018b01d30223040701100d120101030d0701010e0504d11400051901cd02030304020104131701040c0108010e0504cb1400051701c3020e010303020107060804171a0c0504c11200053c01bd0201030117013711184803100301020e0504bb02120118140406010308080a0504000004b5020c050a01220e0507090102010c0504b30203000004a70201000004a50214010403290a0103040808020c0504a302035600330101000100
      (by decide) ⟨221, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block70 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,2,false⟩,⟨373,2,false⟩],435,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      30 242 0x911070201020a0431231907012b0501101100085601b30100051c01a9020f050422051a0710010a010704010e05020000059b02010000058b021503010901010b0c09042405020914012e0005710110130804030109074e090501011f060c0401010114150007370105830207067e120a150401810f030a0505810203000004ff020100001801050209261001a2365a173112170704010212300007590104f70200052c01e30204080507010702010d171e070d050b081005021500070a01d50100091601cf0100050601c50100051001bf020100000106008104b70b00050601a90201000004a702010900390101000100
      (by decide) ⟨217, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block71 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,2,false⟩,⟨373,1,true⟩],375,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_05Block69 (.nil))
      23 441 0xc052c01026c020c1104017a160d000502fc01180101170c0148140d03761a130b030410000a029401078f02360c051619010105020b04030c05078b0203000006f9020a01045a1a34091b080501010c0506f7020c0b020f010a1b07010606030c0506f3020b0b0813030a0a0b070406010c050600003c0105010201012401130b010201010107070a090202160000006700065c01000006db02030105170201880e0a20010a0506d9020b010104011d1909050305030c0506d5020500000a0604060204040113111e01070419010401123c0007620106b7020c025a18320b100b08070a0506b511000801810106a5020100000687020c30071118480209090202010c05068502090601015a080d093b0d02080604020101011205040000150601030603054009020c031002020241000b6801e502120304050e0a020d0802030511010e0505e30203000005df020303020119301816023d0508080f0e0505dd020300000106008105c302010000321710100202010d0202070a02010e000000090b246c210348100418030710010101105e0009240105bd0201000005af02253e09193d0b09010a0301010c0505ab02031b002b0101000100
      (by decide) ⟨187, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankSevenAnchor315component_05Block72 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,false⟩,⟨373,1,false⟩],375,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_05Block68 (.cons fangRankSevenAnchor315component_05Block67 (.cons fangRankSevenAnchor315component_05Block71 (.cons fangRankSevenAnchor315component_05Block70 (.nil)))))
      22 415 0x50c0e012d07037a4f06060301a3020b0d1c0113000b038c01950208030103070c020b010306016a0202223c500203140502000006ff0201000006e10201061a0406481a080224592d08010101100506df020c0403010212125f03284e1801181107100506db02050000111204040204051d132b060a140f031261000618010b1c01d1050a01021601c2022101080406011000001500083701bb020d02170236051203060a010604020e0506b70203000010010b0102020b2b01891502020d2702018a1a3202012e00085a0106ab021206010a010f4e020b030a0506a902030000068b1700054501e9020d020307010608000501b5010c04141d060102051902010101180505e702030000160d0a0a0802020201380a191208021b0c010303142a00073a0105e30201000005c702050604181368011b035130190c0505c50203000005c1020902040206020404260911180b04070210050233001e01010a4501010408010122026b16521713020612060302121300092801078d0209020301020800050101010a0f0b06060d06020202011605078b02031200090101000100
      (by decide) ⟨187, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block73 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,true⟩,⟨367,1,true⟩],467,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      21 1096 0x2042010a3d170a1302010a000000030518361c38180606130a1900081f011403011117570c09061e3636120609030112000014000b02b301d31bb802bb15a09a9af10ce08fdcf7078ade88fb0384ccf1c701e994c4910181c4a5ed4ddc96db19f487c919df91cf2f0005018501cab0c504b99ef902bfc4b7019cf4d351a8ff2d96e315a6d90abafd078cf302ff8b02ad8701a49727000c018501d3010012018501058102000502ae01ed020003df1bc402bb15e68d96f50d8a87f49307a284b2a7038ecb83a301ef93b5950184eeabe14fdbe7871ac9a2ad1ab3e7cb33000501a901e6cd9904c7ef9d02c4afc901a0f8df53b4bb2eabaf15a6d90addb1078cf30388f702ad8701a8b327000c03cf01df01001301a901ec01000505f0010a0e39090f0f2e1c08020604010101100000000b0103011850030d480c060501010e22000b01a501e71bcc02bb0da682d8fb07b1c8cdef03959f8f8b01f392d5ed01878aafd951869ccf1b8289c51aeca0f311bcdf8108f9b5d104d1cfb502c9e58101a3d0e754e6e32f8eb715a6d90af4a9078cf3038fbf02ad8701ab9b56000c01a501e701001301a501df01000502a601060401040b0d46021824241201030310000000051741080f211d1312070a1e000a04b70103eb1bd002bb0db4808baf07b9aadbd30398c994ff01f592a699018898b1d551dbb7b31b9ebd911b88bdc711bcdf810982e9ed04d6bfc102ccbfdd01a4fceb55bff72fbffb15a6d90affe5078cf30392e302ad8701accf57000c03a201eb010013018101d9010100000003f31bd802bb0dcffaf09707c8eef79b039f9da0e701f991c6f1018ab4b5cd5385ecfb1bd7a4a91bc0f6ef17e19ebd0995d2a507f5dfbf03f6fed94100090184019f8b02000701840196dd078cf30399ab02ad8701afb70e000c018401f3010013018401cd0101000004c9020003f71bdc02bb0dddf8a2cb07d0d184ff03a2c7a6db01fb91979d018bc2b7c953db87df1bf3d7f51bdd93c317f9cef9099f86c107fdefd303fb82e5440008019d014eefaf030007019d01a299078cf3039ccf02ad8701b0eb0e0006019d0119010005019d01f7010013019d01c8010200000c020204020702060202021b08030b110f110c01141a000a019901c1020003fd1be202bb07dca499d503a7c6afc901fe90cfdf018d97bac354daeff51c9ea5a71c87bec1189e97d309ad94eb088a87f1048188f701f8c3b901958eef4fe7e523c0bf15a6d90bb3b3078cf303a1c502ad87019c8356d72b8116a51808cd07b703fd02ef02bd02bb693f2d23150f09070503011104c0010200000d070101245e04230258023609010e018d000b01810104b1020b1606020403020101010a0504ad02130101030c010c07050404040c0504a3020a0804090804040308072d000527019d020601020101112907300305050e060e0508000004af021c11030d03040503010201010c0504ad02022f291107020e01080504a302042f0906043908010805049d02074400210101000100
      (by decide) ⟨233, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block74 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,true⟩,⟨367,1,true⟩],411,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_05Block73 (.nil))
      21 1362 0x62011e0e0662150203010a0b000801a901f9020003a31b8802bb1388ceaae10bb8af80870895fd808506adc4e3cb02dcd4aad701d1998081749c8e9d45ddd5ab179f9cb9178cb9df37000501a901d9bdf504cfa59302c8bfa701aa9fa354bc9528c4b315a6d909b1ad078cf302d7db21000601a9010508a601f501000601a901a301001301a901f801020000100a04010604010101012403150b061804020101141a000c01a301f3020003a51b8a02bb1394a1bfb70bbfadd9a1089afc88f306b1b5eabd02dea9add101d298e89774e38f9b4688a2dd17adb69f179ac88937000501a301de988304d28eb502ca888101ab87a554efe328dd9515a6d909b78b078cf302d9ad21000b01a3018301000601a301a501001301a301f20102000014081a6d0a1149171f031806020213000501a30108019f01d5020003af1b9402bb13cec1a6e50be2a797a308b3f7b59906c4eb8cf702e6d2bcb301d797f18577c6949147dda5d717f4b79d17e18fdb370005019f01f5dac904e09cdf070008019f0156f1e929d8ff15a6d909d3e1078cf302e1c712000b019f01c9010006019f01af010013019f01d4010200002304040202060112130502140212000905ec0105cf020003b11b9602bb13da94bbbb0be9a5f0bd08b8f6be8706c8dc93e902e8a7bfad01d897d99b788d958f4887f3891882d18317ef9e8511bcdf8107fab4d704e3868144000504bb01958eef57a5b729f1e115a6d909d9bf078cf302e39915000a01850117d7020006018501b1010013018501ce010200000003b71b9c02bb13fd8df9bd0bfea1fc8b06d4afa8bf02eda6c89b01db9791dd79e298894987db9f18ad9eb51899c98314f3c7b90888c38106fbed9304978ea502a9a4b101958eef4cb8f32abc8715a6d909ead9078cf302e88f5f000b01850181010006018501b7010013018501bf01000604e101bb1ba002bb1494b4a2e90c8c9faebf06dc91b6a302f0d0ce8f01dd96e2897af09a8549dcf68318c9d28118b5e5d7158bf7f50891f79d0783fda7049bfeb102abff8d01958eef4d92872aedcb15a6d909f695078cf302ebb302ad87019c835e00050188019d010006018801bb010013018801b50101000005a7020003c11ba602bb14b7ade0eb0ca19bba8d06e7e4caf902f5cfd6fd01e0969acb7cc59cff4adcde9918f49fb318e090d515b0c0cf08a085c7079095c504a3a6c302b087970196eec14e97e52bb7f115a6d90a87af078cf302f0a902ad87019ded56d72b8118c71a6f000501a901c101001301a901a6010200000b030856025e0203070f0a00000009030a0303020f08010e090a030b01011024000b01ab01c91bae02bb14e5fab3c30cbd969ef506f7a8e6c102fca3e2e501e495bba37ee1a0f74c8793e119ad86cb1998c9fd2e000501ab01b2edff04ad86db07000501ab0199c6c94fca8d2c9af915a6d90a9ea7078cf302f6f102ad8701a0d51b000c01ab01c901001301ab01950101000014031a060d02020102070d010112000512010f060a0201010b0e1701030f06010e0f000a028a0103cd1bb202bb14fda0dcef0ccb93d1a906ff8af4a502ffcde8d901e6958bcf7fefa2f34cdcaec519c9ba9719b4e6d12f0005018201bca29b04b1f6e70700050182019af2cd50a3a12cccbd15a6d90aa9e3078cf302fa951500050182018901000c018201cd0100130182018d01000501820103cf1bb402bb1588f3f1c50cd292aac30782fbfb970381a2ebd301e794f3e50180b6a3f14d86fbf719d7d3fd19c2f4fb11bcdf8108c0fca904b4aeed02bfc4b7019bc8cf50cfeb2ce59f15a6d90aafc1078cf302fbe702ad8701a2e356d72b8116a51908cd07b703cf02ef02bd02bb693f2d23150f090705030111058901017f00250101000100
      (by decide) ⟨205, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block75 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,true⟩,⟨367,2,false⟩],435,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      30 304 0x106008105c30600052201b9020100000206040803190a012004040e11021300094a01ab0100054a019902030802020201060e0415020d010605011200057b0105910236040703030108101404040909030e050200000703255c0f0110120263111a02012400087f01058d0201000005850202060201061811070606060204010e05058302120306020102010101050c2d07020201100504000004ef3300054e01e3020d080201020105130111060508010606100502000004dd020a1a0249482509030805022500075c01d10201000001020d05060c1d1f0e040c0401020e1400074b0104cb0201000004c30206080802011815020101020a030203010202120504c10203000004b5020a01010101084d071829240c0a030e0504b3020300000106008104b102014400390101000100
      (by decide) ⟨217, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block76 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,true⟩,⟨367,2,false⟩],369,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_05Block75 (.nil))
      22 371 0x1201040101031f27010102100703040301011213000901bf0107db0203030202124e12052524020511010e050714000502ab01140304050401170c1b0406050f01100f0005140114060303011116140b02020122010101101100050101062101000007b302080404030202032e01010c0105030301100507ad19000801ae01079b020b0203020102040101010b0d110403020a0206030101160507971d00055301fb0201041307400701093d1a020a08020201100506f7020300000307030101160f58120180141210010e2a000901a30106d30201000006c10202020208111501010607080202010e0506bd0203000006a1020e0201250c230d2a0630160601070c011005069d3600053401fd0206010101011837040b1a24240d070203100505f9020300000106008105f7020b0b0c4a05015c1606010a0505f52f00051701d9022942061236090f06060407020c0505d70203000005d3020e0501010c1f050f010a01010c0505cf02032b00290101000100
      (by decide) ⟨184, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block77 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,2,false⟩,⟨367,1,true⟩],451,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      24 370 0x599020c0c040101010d0a01011004010101010306020507021605021c000754019102070b03010101011205160201020704030402010214050200000a020906040302231a0b03031002060710000000050c020604010103021212370704060110400009018d01058d020104000601fd010585020d0d0b4701401a09080504050c0505830210010216190906040205021f00052e0104000004f1050005019e01e3020b060c4709020a3c30010a0502000004dd020c020101042c03060703030101010e050200000d0606050a17035714010c0314013c302401120000000101070302010404090a0d25061f0e4c000a4201d10201000063020201010101010b0c1c0a080101010315060401021600000009020402030104010302010202012c01090c040101180c0118380009450104cb0201000004c3023b05031d11040c0305080a0504c10203000004b50206010318300d0b120647010315010e0504b3020300000106008104b302013c002d0101000100
      (by decide) ⟨225, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block78 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,2,false⟩,⟨367,1,true⟩],385,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_05Block77 (.nil))
      25 334 0x6fd020c0301183a10164a09010c030c0506f702030000080e190b620a050c135418071b240007018701060c01000006d5020100000106008106c3020c0506020f01081a070807010c0506bd0203000006a302070e0802361004162e240402060101011005069d020300000d0706020201111423140f01014b000c019201ff020407041438080802161830190c0505f90203000051080f020a1c2616040220000501840101100200086301f90214010201010d0b1c0706040202010e0505f51400051b01d90203030005550108240103020807030401100505d70203000005d502410202010d240102070c03010c0505cf0203000004050101100d01064c2024246c010e38000a3e01c30201000005b9020100001110020103020101020101010f070d2206150b02140000005b0607020716071c0901051309020101103400090d0105ab02010400290101000100
      (by decide) ⟨192, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block79 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,2,false⟩,⟨367,2,false⟩],445,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      26 342 0x5af02560307010701010101040e10010118080201050913030101181c00055d019d020100000d08040205050a0301010829073501060e1a03030201161c0007018c010595025103020307010a010c3507090217010210050593020300000591024e0b0106010502020101180b011c0701060706060b0116050200000589020505060202010508010101142013010719020201140505870203000004f3020100000b011f0d0a0a1f370501031120030e000000030c010805033501940807120a01865d09050101120185000a3201e502010000722504051125020520070d1f141200051401100804100e01bc0f01d51f08050607010e1100095c0104df0200053201d3020f07051610745920100d17010c0f00051801cf020a060a01246701046012150412031401100502000004c71900050601b70201000004b5025705010d010f3901030812080c0504b302031a00310101000100
      (by decide) ⟨222, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankSevenAnchor315component_05Block80 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,2,false⟩,⟨367,2,false⟩],385,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_05Block79 (.nil))
      23 401 0x78302010000018f03060502010236150f0806040311121001121a00086901db020f10150368071e721206060401020e0506d902091204073b0407020d03040406040201100506d50205000006c90251070e03032421110a02040201010102100506c7020300001b0c04010b020103060202010a0229092e240f010102165f000a1e01a702010000200501063a012b06040d180a05040e14000969010683020602080103020203081b0f2e0a030e0506810203000005fd021005010e165b0b02041701020a482403031f120505f9020300000e1e010301c00303126c6c06010611120447000601a2011a070a0507101d1a3501031d05010c030111000c018c01dd02010000100902010103012511010c16090a090b12060b0114000000180e33066c0e282901921b02051f040c0310000000010400813600074f01d70201000005c7020501fe150210010214020b01010c0505c50203000012013601900106061c090196220331030e0000000d0b0d0202376c2b0407102303018025310201124500090d0105bd02010400250101000100
      (by decide) ⟨192, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block81 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,true⟩,⟨367,1,false⟩],369,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_05Block76 (.cons fangRankSevenAnchor315component_05Block74 (.nil)))
      19 1418 0x11a0145041645070e02020202010e0f000a0f8d010601b00110fcd5cfa705000501ab0107a392b4a305000501a60103b2c4a9bb05000a01a1010190ec8de9050010019c0111e1a7db11bcdf81080008019401050797018eb08503c6d4df03bfaccd02f7fddf02c4e18d130026018001230100060180011302a701d30103eb0232f680edf502f51ada02bb0a97ccfcb105d49cc58d02b6b0e6e101ba9da48767baf7cb3e89e1ad14d8cb8f14c7f09906eda5b305f5e2c9048eb08502a4b7910197c6f54b999329e3a715d3a308adbb079be102b1fd5a00090aca01db16a51804000501a701f501001302a201e90103000009060603012d020e010503030c12000802a601ad0200030006019401119fcf8da90aacc987ff07b28fceed0f000501850103b9c382d505000a018001019396abc70500427b011c0100067b011302ae01ac0103df0233deeda7fb02fb1ae002bb05dfefd9e302bbafefcf01bd9cdcc9698ffac53f89c9c3158398c114f29b9706fbb3dd0681fae70496ebeb02a9919f0199fefb4cb3fd2ab9a915ffed08bed507aacf02b6f355000901b301b501000802ae01fb01001302ae01d601040000040101020d0b023513182f1b0a0d13000a02ae0107950200040006019c0111b6f5b6d50abac6bab307bc8de0c90f0005018d0103be97be9105000a0188010194dd94db050010018301129ea0f111bcdf810800327b011e0100187b0107940103cd0234a4e0a3ff02ff1ae402bb05e7d1e7c702bed9f5c301bf9cacf56a9dfcc13fdee4a7159fcc8d158eb7eb0784e7f9068a8afb049cbeaf3c000502ca019bceff4d9b992af2d5169dc908ca9107b4c302ba9715000801cf012cf102000702ca0102ff02001302ca01ca010400001340010a02141c210f0206030b030e000016000804cf01f5020003000601b80111d9eef4d70acfc2c68107cb8afb930f000501a90103c59697ab05000a01a401019787b2b9050010019f0112c2e9cb11bcdf8108000801970105e9caab04a4fa9503da958f03bfaccd03888e8f02d2d817000502930102b0fce10287b6b30800227b01250100067b0113028b01f40103bb02358dccde8503851aea02bb05f3a4fc9d02c3d8feb101c29be5b76bf2ffbb40deccbd15ca99bf15b8e2e90792f6a30696a39904a4fa953b00050190019e87854eb6832bc8d716ca9308dbab078cf302bf8d1500080190012dcb16a51705000501900185010013028101ba01040000000600060194011288bbc7af0aebbdaae907df879ecb0682e997e503cebf8ea302caad8a991e00057601019a9584e105004271011c01000671011302a001cd0103af023699b2d68d038d1af202bb01c69b868f6e8f83b342898285168380d715f19c9107a5dedb06a6c3c104b09f9d31000501af01a1a78d5084bb2cbbaf1785cb08f2a3078cf302c5d515000801af012ec316a51505000501af018d010013029b01a60103000004030303010102011305010c0402010301030314141a0008029501bd0200030006019401129fe1f0db0af9badd9d07e985b0a7068acba5c903d393c9df02cdd7908d01c89ad6bb019bdbedf52800426c011c0100066c0113029001bc0103a30236dfa5d29103911af602bb6f9d85af42de9ce9169fb4a3168db8e507af92f706aed3d504b5f1e102bfc4b701a2f79150ebd72cf4db17a3a708fddf078cf302c8f946000b01a401a51402000501a4019101001201a401039e0104000003010115033c03170a1830020c0b0e150007019301069d020003991afe02bb12ceaec3b30b95b5c28507fd81d3df069a8fc19103dcbcc0d702d4ab9bf501cc99f79371b989a74488d2b116d89bbb16c5f28d07c1fbaf06bef3fd04c196e902c0d3e501a6979952ba8f2de7b317dedf0994d7078cf302cfc102ad87019c8356d72b8116af1b08cd07b7039902ef02bd02bb693f2d23150f090705030111069c0102018c001f0101000100
      (by decide) ⟨184, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block82 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,false⟩,⟨367,1,false⟩],369,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_05Block81 (.cons fangRankSevenAnchor315component_05Block78 (.cons fangRankSevenAnchor315component_05Block80 (.nil))))
      13 282 0x505020202260d030181100f0201d503130c0d060401141700087901e502120202180c150e060904070506010e0507df1400051b01bd02060d010801250a190304081201010201100507b90203000007a3020a0301010102020123010a0f050302010102130902020102180507a139001001bc01161008010122020818071c060c0d000a2f01dd020c0c3d0b042c2f01090807010c0507d7020300001a0f0103022505120f1607010423000c4801b5020c02040512170205010b07080c0507b3020705020201010301010118130503070702020203140507ad020500000b01120f0802026d140e02424e010e3e00092a01079d020a030201010302010f020402010b060402010107020b02031805079702032100110101000100
      (by decide) ⟨184, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block83 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,true⟩,⟨359,1,true⟩],459,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      24 1404 0x5a9020003cd1b9202bb14c2dcace70ca8849af106ebc9b9cd02f79fbda101e192f1c77d8abf8b4b86a5ed19828ccf18edf2d9330005019e01a4d0f304b1f6e707000609f801c2b550a3a12cccbd14eba10a8cfb06f98b02fa95140005019e018901000c019e01cd010013019e01a8010200000f0604284d140a01840903011803010815000f06e101cf1b9402bb14ce8f80ed0caeefb3db06efafd5cf02f8efedeb01e28ff58d7dcff9f94baffcaf198ffee518fbd9d32e0005018101a99df104b4aeed02b9c4d9019896c750cfeb2ce59f14eba10a92c906f98b02fbe702a6bf01a2e327000c018101cf010013018101a301000606e101d31b9802bb14e4f4a8f90cbcc5e5af06f6fc8dd302fc90ceff01e489fc997edaefd54c83a9b319abe3911997a7c72e0005018501b2b7ed04b99ef902bc9fb50199beeb51a8ff2d96e314eba10a9de506f98b02ff8b02a6bf01a49727000c018501d30100130185019b010100000585020003df1ba402bb15a9a4a19d0ce5c8faab078de1b5df0385f2f2bb01e9f891bd0181fbd0e94dfdb0bf19ff909519ea91a339000506d401ce85e104c7ef9d02c4afc9019db7d753b4bb2eabaf14eba10abfb906f98b0388f702a6bf01a8b327000c02a301df010012019f01058402000502a3010401193e04030306422608020c000902a30104f7020003e71bac02bb15d6eef1b50d80f5ddd3079cfaa5e7038cb4b4e301edec9fd5018491bca14fa48ac71ab6d8ed1aa1ad8b17988d8908e0b9d907ddaf8303e098dd4400080184014ad997030007018401d5f106f98b038fbf02a6bf01ab9b0e00060184011a010005018401e7010013018401f60102000004f1020003eb1bb002bb0d8ecc8fa707a4c6ddeb038fd595f701efe6a6e101859cb1fd4ff7b7cb1ad2bd991abcfaff17b0bdc508e9d3d507e5bf9703e491c9440008019b014ba7db030007019b01e18d06f98b0392e302a6bf01accf0e000c019b01eb010013019b01f001020000030313246b1f3c201605160801010e14000d019d01f31bb802bb0da9f8f2cf07b3dfcdf3039696d89f01f3dab4f90187b29db5519e91d31b8a85f11af496e717e19ebd08fc87cd07f5dfbf03ec83a13a0006019d01eee74cc4e3050006019d010af7c506f98b0399ab02a6bf01afb70f000c019d01f3010013019d01e301010000030d020901050201061a2803180603011016000c04c20103f71bbc02bb0db7cfa4a307bbac85f70399b7b9b301f5d4bc850188bd939151f1bed71ba5ea9d1b8fe4db17f9cef90985a1c907fdefd303effc8d3b000501810191fdd54d93a706000701810182e106f98b039ccf080012018101f7010013018101dd01000501810103fd1bc202bb0dcc90eee107c6ded9fd039ea8cb9101f8cbc6d7018a8dc3db52eec29d1bcfc0df1bb999c9189e97d3099388c3088a87f103f5f1af01f38e810193dcc74e898d460007780193cb06f98b03a1c508000c78011908b507b703fd0700137801d5010100000004891bce02bb07ddc4828903a88aeecd01feb9dbfb018daea4ef54e8c9a91ca2ede31c8c83a5118bfe8908a2b8ad0481dbf302b8c8ef01979aab4ff4d922ddb714eba10bb59f06f98b03abb102a6bf019c8356d72a8916a51708b507b7048902e702bd02bb693f2d23150f09070503011104c50101000004c30202020101102c04101c080c0305040302100504c1020638083003110805080504bb020104030c01300b051020080403020e0504b9020801b6000629010104090c02010108040206120504b302050213230d0b05182004020101010e0504ad02020103010202070301010203050101020101020309050102180504a30223050402010d04070c0204080c05049d020f000004af0201020209082b04053c040c010c0504ad020b010301010101160b03080101010102100504a302057e002d0101000100
      (by decide) ⟨229, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block84 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,true⟩,⟨359,1,true⟩],401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_05Block83 (.nil))
      23 1480 0x10006019c0111ececd3b30adaf4b28507d39ca3df05f9cef19103c8fc90d719000a0183010198a9b09d0500107e01138bfaff118bfe8908003276011e01000676011302c301e70103b70235c6c5fa9903911ad602bb02c6b48bf501c3ec87936ce6d9a741a482b115e1abbb15cfe28d079acbaf06aed3d504a9c6e9360005038101a2f7914f8a8f2bf7b314eba108e4d706f98b02c8f915000601cd01060baa011601000501cd019101001201cd0103b301030000021b48024d10030c0202060312000a01e00106c5020003991ade02bb129ab7a3cb0af6a195ad07e6e0ead70688e7e19903d28b878f02ccf5ce9d01c7e095ab019baead856efcc4df42cadcb91698f4931686fdf513bcdbf7460005049201acffa706bef3fd05d9aa8304b4ccb103f2c5cb03b5ccb50393a4a302e48d9102b9d58d02b8c8ef0294fbff0191eee750d48727c8c914eba108fb8f06f98b02cfc141000b01b401af2502000501b4019901001301b401c40103a302030000080604010d0c1107080506060c0000000c041d48183e01090303060d24000c079601a31ae802bb12d3b4c7e90b98b991bf07ff96c3ad069be6eda303ddbddb9502d587c18f01ccd1a78971d7eb85449b8d8316deaf8116cc80d707c4809d06d39caf04c2b3ab440008018e0152d0bd28c4b314eba109979506f98b02d7db120006018e010508a901f5010006018e01a3010013018e019d010100000697020003a51aea02bb12dee79bef0b9fa4aaa9088487d58b069fcd89a503dfe1b8e302d6d7f1d901cdceaacf729da5f344c4e3c516eca19716d9e7d107c8cd9b06d7a4b904c594dd4e000801b0015382fb28dd9514eba1099ce306f98b02d9ad02a6bf019c8318000501b001831b02000501b001a501001201b001069601020000020b1a06120601050204010301020e0000000e02030302090d010f090d0606010e27000b01a801af1af402bb1397e4c08d0bc1bca6bb089cbdade106b2cc95af02dee9e4cb01d2bfbcad74f8cc994695948f17b1dc85179eeab333000501a801dfce9104d2fbd707000801a80154ffb129d8ff14eba109b8e906f98b02e1c712000b01a801c901000601a801af01001301a801f501010000020218350d110d4f0f030a0000000d02035609010a0706620a1e000b03ab01b11af602bb13a39794930bc8a7bfa508a1aebfbf06b6b2b1b102e0ba959501d3bcbff375be878746beead117bfce9b17acd1ad330005018901e49b8f04d5dd8907000801890155b1ef29f1e114eba109beb706f98b02e39912000a01890117d7020006018901b1010013018901ef0101000005df020003b71afc02bb13c5af90a50bdce989e308b081f4d906c1e585b702e5aba6f301d6b3cac5778eb7d147bbee9717e9a4dd17d6869b3d0005018601f2828904de819f07000801860156c9a92abc8714eba109cfa106f98b02e88f12000b01860181010006018601b7010013018601de010200000003bb1b8002bb13dc94b8b10beabfbbb708b9e4989506c9b1bdbb02e8cc888701d8add1d17899adad488f9b9b1885898917f1d48f118bfe8907fb9c8504e3c48346000501970191eee757aea52aedcb14eba109dabd06f98b02ebb315000b0197019d1a020005019701bb010013019701d3010100003f0301040b080615030909070c12000b019d01c11b8602bb13feacb4c30bff8185f506d4e491c102edbd99e501dba4dca379e9ddf7498c9ee118aedfcb189b88fd2e0005019d018982ff04ebe899070005019d0193c9c958c5df2bb7f114eba109eba706f98b02f0a902a6bf01b0d956d72a8918c7210006019d01c1010013019d01c301010000110902254d140a0103140109036c12131016000c018a0103c91b8e02bb14abf784db0c9aade99d06e3fd81c902f3fedc8d01df98eabb7bffc9af4ab2f8e918e6a8a318d2a4e5118bfe89089bb6f704f6ede102b8c8ef01969a914fca8d2c9af914eba10a81df06f98b02f6f102a6bf01a0d556d72a8916a51908b507b703c902e702bd02bb693f2d23150f09070503011105b101017e00230101000100
      (by decide) ⟨200, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block85 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,true⟩,⟨359,2,false⟩],445,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      28 310 0x5c702104e0e6704030a05080505c50203000005b502210602040c020b13060118010c0505b3020300000a0825065813011b096f120805030e0000000503052a6c1469131b0405010c49000a5901ab0201000005a70204070a00065a010f09010b0a0201021205120505a50e0008019701059f020100001d010104721306016c1c0704081306011000000008050309010208170a0c230a03130e29000901970105870200052501f9022001020601010201012802050101030907040101140504f71a00051f01f30100055901e7020603060205010d0c1502010f06040e0504e51400053a01e10207020204020202030b0d060b05020c080401120504df020300000106008104d902070102011108410748180c0305050e0504d70203000004c93b00050601c50201000004b102010900350101000100
      (by decide) ⟨222, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block86 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,true⟩,⟨359,2,false⟩],391,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_05Block85 (.nil))
      21 301 0x781020100003904010302021c06052313010b070e0000001601050221026d780d022a0724000870012402050203010301010e0f06150506030113020f010116000019000a5001ed0201000006c9022303030202011a060b0401010102090108020201140506c70203000006a3020a0407092802020b030404013300057001100182061114020c6f0f0610010c0e00094501069b0200056b01fb021905370f020612470d0606010c0505f9021c03010103090f180209010107050e050400000b0408040a340a040704060f08040e35000a5601f302040d12064a051148120202030c050200000e02030e740f73201c070a1e00083001e302010000050303010102061d2404051d0c00000036020502030201020106071610152401102600090d0105d702010400210101000100
      (by decide) ⟨195, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block87 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,true⟩,⟨359,1,true⟩],361,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_05Block84 (.nil))
      15 1571 0x101020c09020130170114044a0b07051011000602f2010c0802020101430216350e11120d000602d7011b021619040604020a010a000e08ae0108c3020004000601ac0110ab8fbecd05000501a701078098f6a105000501a20103a29cd9a905000a019d01018bb49de305001001980111bcdf81118bfe8908000801900105d9aa8303facf9703bfaccd0c000502c201e9efb5030026018001220100060180011302e001c20104a3023181aebbe702ef1ab402bb09e6d68bfb05b98594ef02aaddd28b01b39ecaed63c9f0d93bdfc3cf13f596c513e58bf306ccaed105e9caab03facf970299ba9b01958eef48aff1289acd15a6d90885a9078cf302ad875a000901e0018101000802e001ef01001302e001a10104000017061f030201533d5a12061806010e14000c05e7010601ca0110cda7badf05000501c501078eecabbb05000501c00103a987f29305000a01bb01018dd7fbb105001001b60111e1a7db118bfe8908000801ae010502f80182f3ad03c6d4df07000502f801efe4d702c4e18d02b8c8ef0b0005019601fccbc303000502f801abd18f0197c6f50191eee77acc9d6ca0af11001e0180012a01001801800108910104890231e7f6b09d02f51aba02bb09fb97d6b905c4b7e8f502afcee3e901b695d5bf659aa1a33cdcc795149eed87148ec0e106da95cb05f5e2c90482f3ad029e87990197c6f549c7ab28eedf15d3a3089693079be102b1fd5b000809b6012bdb02000802fb01f501001201fb0104880103000005021701013a1016022431030202020310000000080604020101020e090114020203090602010301142f000a02ed010601cd0110efbfb6f105000501c801079dbfe0d505000501c30103aff38afd05000a01be01018ffbd8ff05001001b9011285f0b5118bfe8908000801b1010502f4018b97c303cdfcf107000502f401f5d9f902c9fde307000505ae01a2d4970280d3cd01f38e8101aeb2c10199fefb0191eee77cc8d36dffa16898a520001e0180012b0100060180011302cf01e50103f30232cebea4d302fb1ac002bb0a8fd9a0f705cfeabcfb02b4bff5c701b98ce09166ead1ed3dd9cadb14c8c3c914b7f5cf06e7fcc50681fae7048b97c340000501cf0199fefb4adee529c2f115ffed08a6fd07aacf02b6f315000901cf01b516a51804000501cf01fb01001302ca01f2010300001d451b05470106070b010f00061001062103014f1d1d2b333a0a000000000f000a02ba01cb020003000601a8011186a4defd0a9dafd2cb07a7a284910f000501990103b4bac69905000a0194010191be97b3050010018f01129ea0f1118bfe890800080187010502ba0190daa703d2ecfd03b5ccb50b00267b01210100067b011302ca01ca0103e7023392ee9cf702ff1ac402bb05d7b6f4ff02b7e0d6db01bb86e79d67f5c7c93eacf7df14e4a7f514d3c3c306f196c1068a8afb0490daa73b000502d9019bceff4bc3e129fafd169dc908b29907b4c302ba9715000801cf012cf102000702d90102ff02001302d901e501040000260203030e0c090d0101020c0a010e14000904d60107a7020004000601c70111a8bcdb8f0ab1f19d8907b5f5b9ab0f000501b80103bba5df8305000a01b3010193e1f58105001001ae0112c2e9cb118bfe8908000801a60105d9aa830498febd03da958f03b5ccb502ffc88702d2d89d02b8c8ef02aaa9e90287b6b3240022018a0125010018018a0107a601010204070f250c080830020501070101100533f9b691ad03851aca02bb05e2e9c98502bcd1e8b901bdfdf1ef69c5f8933fa9fba5158dfeb714fcf8b106fefdbb0696a3990498febd4b00050198019e87854cdb9b2acf8f16ca9308c38307c3b102bf8d02a6bf01b0d956d72dcb16a51722000501980185010013028e01d30104000000060006019c0111d687aba70acd9e80b107c9ba80a305f282b98d03c4b4d518000b0183010196e6f1e90500107e0112f3cac3118bfe8908003276011e010018760106fb0103c10235829681f5038d1ad202bb02c393aae101c1f280876bdbe3cb40d0d5ad15c5c78f15b494990791b1b306a6c3c104a4848502b8c8ef01a1a78d4ea5932bbfa71785cb08d9bb06f98b02c5d502a6bf019c8356d72a8916a51608b507b7038d02e702bd02bb693f2d23150f09070503011103bd01037a001b0101000100
      (by decide) ⟨180, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankSevenAnchor315component_05Block88 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,2,false⟩,⟨359,1,true⟩],441,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      30 317 0x5d90204061f0d05100504080505d70f00051901c902010b193a2402300f1207020204010e0505c51400051701b502243a0c083a1b0503130101010c0505b31200051501ad020a035e10053124130a00051501ab0203000005a9021c1103072405090e01010a0505a502030000650402013904030701041a0401020e29000901be01059f02010000058902080204010111085a06362a010c0505871900052101fb020b01010301030201010f070101110302010a07010701160504f71c00051f01f30100056701e7020407020d0a026048030d01050e00051901e50100054801e102010c0d0a013c0c18301b0d0602010e0504df020300001407020d18171d03070c0a230007340104d9020201030102020202021b070c030101160102120504d70203000004c91f00050601c70201000004b102010900390101000100
      (by decide) ⟨220, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block89 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,2,false⟩,⟨359,1,true⟩],383,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_05Block88 (.nil))
      22 410 0xb040506010601020f1621030215030b1011000a4201d5020804021742040102401a060208070701100507d1020406080e034206481a07070602010e0507cb02050000011a68231206027a15020a3800095c0107af020a03010307060208070118190c0507ad020404184707024a14100401040c0507a9020500000783020100000f040204020202013e08010102110d033e000801cb01570b0405251c0805061306010c000000001100085601ef0204100101340b020106030a0506ed1000051301cb020f320e0902060102080506c70203000006a50207060b0e3e0a02043e1b010210070e050200001a01040601071c0b160c02020a120106380008019601069d0201000005fb0214184204020a0c022c120a02040a0801100505f9020108035f0102420f030c0e090c05040000050c070601030125061d01030312010a3f000616012e10010602012301080913030c12010101011213000a3701f5026704040c4a0a0f08080502000005110109029807180608000000080206275016060963320a0901010101102d00090d0105e302010400230101000100
      (by decide) ⟨191, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block90 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,2,false⟩,⟨359,2,false⟩],457,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      30 328 0x5b90200050601b10201000005ad02110e04024712070506020a0505ab1600091f01a30213030e0104020202010602380a1e0401100505a11600085f01058b0200055f01fd0201000007090f010c0901c42a019423032404030e0000002d1209360d2801170b02090305020e28000a7e01f702010300071d01eb020d04010123016b13590d18190b010e0504e9020300000106008104e51e00055701db02047e070e19530810111906010c0504d9020300002609030103013501011207060504080301010102062804031800000071040409030c0501040102020a13510e160606071447000a5901cb0100050601c90201000004b50228110103020202020221040f0e05010118030406140504b3020300000c25040204012a0c191b01041c150233000514012417020907240243030b0e1203020101101100090d0104ad02010400330101000100
      (by decide) ⟨228, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block91 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,2,false⟩,⟨359,2,false⟩],399,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_05Block90 (.nil))
      18 341 0xa050c030a030109034d1203290703021011000a6101f50206190b640811090a6c020a0c02060203100506f302060e060e03026a02180c442805071801100506f10205000006d1310005028a0101f311600f445909051612070c0d0005140115060609052f28170e091a0501010e000a01a80106a90201000006a10215061e065b0b050122024f1d0d1104031005069d0203000075040c020a0802043801080e06061102011212131436000a6901ff020100000b0302110404040902350135082402030601121800084901f9020f11070e6a0202180a3c40080802010210050200000b11050a0e0d12019e042c03076c3606012f0112000000110530010c0501940b030317041801d90e00004100083101e702510602080104040e07100f0b0a010d150201120502000009171f227e170d01a234040d1e09010e290007150105dd020100000106008105cd02010e00230101000100
      (by decide) ⟨199, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block92 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,2,false⟩,⟨359,2,false⟩],361,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_05Block91 (.nil))
      17 364 0x10c03021d01aa0e0210160e035a242607270402011416000a6b01d9020907030305182c040202160a02010e0508d5020189060607130554260b0c050302020e0508cf020500001f0b010101040502010101013004010123010804040101130c060b0402011e4b0005160102141f030201b701871d011c020333010e110009350108a5020100001b023809010401a23202383a1222350e160005160117160d040303013936190b060105040310000013000a4a01f7020101041f080364210b53390202010e0507f502580d010618151801020d070607040e0507f1020500001109110b020201010c0105570102021d110402011440000a3c01db020d0203010208030201020212131410020c0a08020201160507d702030000020204271101911132045a1717031933021032000a3501b70213060503210c1b051e0301010c0507b3020300000910072518080201a201d8020311140204040201122b00090d01078902010400190101000100
      (by decide) ⟨180, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block93 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,true⟩,⟨359,1,false⟩],361,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_05Block87 (.cons fangRankSevenAnchor315component_05Block86 (.nil)))
      16 347 0x408040604730f040204043e0a46031e0812080404011617000902aa0105018601cd025b050101112b26020a02020201011000052401c9020a3705020604030405030a0508c50205163f0504140724160e020b07020201100508c302070000101f0201018d05362b070402110b04023900054c011202050104010202210201200401031809011213000716011c050311150c0d0504020a0911010e0f000920010899020100000503010401040105110e24021c0204011017000a2601ed020a090601171b0406010505020c050200000509140a072e1606081c000901800107d3021404060402042513080202010c0507d10215020402020202131408020c01040305100507cb020500000e090502791702223622121610010e0000001a0b0103010321150501040515060901104f0007280101060081000007ad02370202040202010101280304030212030101120507a902032100170101000100
      (by decide) ⟨180, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block94 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,true⟩,⟨353,1,true⟩],465,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      23 1230 0x160b010304010105051c1b09091c0e000e04d301d31b8002bb14b8b7f3bf0ca1eeabd906e892d19502f5e3b58901e0a2869f7ccbe7834ae0d7b518f5c7e718e1b8812e000507f801a0bdab04f9f1cd02bc9fb50196f6bd51a8ff2d96e314bed70a87f306ea9d02ff8b21001204d301d3010013018801b1010100000599020003df1b8c02bb14fbd5c8fb0cca99defd06fec798a902ffb0e5ed01e683d6db7fe5cccf4cd6c7c919c7c2c319b2f0c516e7ac9108bbd09707cd8edb03d0b4d3480008018601489ef9030007018601a8ff06ea9d0388f7080012018601df0100130186019801000506f00103e71b9402bb15a8bed7a30ce58c8195078dbfc7e10385e4b18501e9efb7830181f6e5d74dfabd8119fe94ab19e9969d17988d8908cddcdf07ddaf8303d895bb40000801a80149b9b103000701a801bf8706ea9d038fbf08001201a801e701001301a801890101000009041d390e01045020050a000000025e01070a0942090f070a1e000b01a201eb1b9802bb15bef39eb70cf2c592a10794fbdfbd0388fe96d101ebe5a7970182ffb29b4eccb7dd1a99bd9f1a84a98917b0bdc508d6e38307e5bf9703dc85ef3f0005019d018fb6e14a86cd060007019d01ca8b06ea9d0392e308000c019d011a010005019d01eb010012019d010583010100001301020501800502090f019a020602020e17000c06ad0103f31ba002bb0d8db7b4b907a3f48ef5038fb1e1e901efd187bf018590cba34ff0ad951ad08f871abacee117e19ebd08e8efcb07f5dfbf03e3e6d73b000501810190e9894ba185060007018101e09306ea9d0399ab08000a02850116a5020006018101f3010013018101f5010100000003f71ba402bb0d9af0c5c507abb0a6d10392cbc7b501f1c6f7d301869997e750c2a7f11aebb7fb1ad5e1cd17f9cef908f1f5ef07fdefd303e7d78b41000501840191fdd54beea1060007018401eb9706ea9d039ccf02a1c901b0eb0e000c018401f7010013018401ef01000503a101e7020003fd1baa02bb0daf869f9707b6caca9b0397b29fe701f4b7dff10187e68acd51bd9ffb1b94b5a91afebdef189e97d308ffbfa5088a87f103edbfd901ef85f70193dcc74ce28b49000601a0010afbdd06ea9d03a1c509000c01a0011908a307b703fd07001301a001e601020000070b04030201020c0005010101080317261b06020101160b000903850104d7020004891bb602bb0dd7b1d2bb07ccff91af03a0ffd0cb01fa99b0ad018afff09953b3908f1be6b0851bcff6b32f00057d01a2b8ad03f990f50700067d019aab4ec9df0500077d019ce906ea9d03abb10800127d01890100137d01d60102000000048b1bb802bb0dde8e9b8107d0dd9d9d03a2ccc3b101fb94a8b7018bc496bb53dc8dbd1bf484bf1bddbfe910e7b5af08a6c0b703fb898f02b3ac990197e4d14ef0ad22939114bed70ba2ab06ea9d03ad8302a1c901addf56d729af18e91808a307b7048b02e102bd02bb693f2d23150f09070503011104d30101000004bd02120f010108010404080504bb0206020103010201010c020e02030503010503120504b9020b0f150101040508080504b302020303097a05040301010a0504ad021123090410230805040404050c0504a3020b000004b70211030f010d080102010402020c0504b3020c010101020a02120303010a02010e0504ad02050281002b0101000100
      (by decide) ⟨232, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block95 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,true⟩,⟨353,1,true⟩],411,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_05Block94 (.nil))
      19 1363 0xf0601020b0d0517130101010c0008059d0106bd020003a31ad002bb12abc19dcf0b80c0dec907ee89d5eb068ec0b4c503d5c09fc302cfadf1f901c99bc4af019cc08ac16fe4d0d3438996e516addcf7169bd5f107b3f1fb06d39caf04b8ddfd4e000901d0019fdb28c4b314bed70983c306ea9d02d7db11000b07dc01f501000601d001a301001301d001bc0102000011010116470102161a1d0b0803060907100000000e0719101204030504010a24000718010a0506040102010129010501040e020510000c01aa01a51ad202bb12b6dbc1990b879da78f07f2f0ae9d06929ec0b303d7df8d8502d0fae4df01ca96bcb9019d9fd9d770a8f6f543b2949316bbb1b116a99fa707b8b58d06d7a4b904bbb9bb49000801a00151d1ad28dd9514bed709898506ea9d02d9ad12000b01a001831c02000501a001a501001301a001b50101000004030302020308030f130908060402011016000a03c20103af1adc02bb12eedef38b0ba8ec91ed088af1e89706a4f4fbd902d8fba2dd01cefd94eb72feb69f44ff86f916ffd7d316ed8eb5340005018601cf84e704c982f1070009018601c9c729d8ff14bed709a4cf06ea9d02e1c711000b018601c9010006018601af01001301860191010100000003b11ade02bb12f9f996d50bafc8dab3088fd8c0c906a8d387c702dac895c301cff88cf573c2dcc145a884a7178dac8d16fad7eb3a0005019d01d3c7f904cbdeaf070008019d0153fb9929f1e114bed709aa9106ea9d02e39912000a019d0117d7020006019d01b1010012019d01068b01010000120d1d060d0401020a0205060c13000801a401f9020003b71ae402bb139bc881b30bc3deb485089e8cc9df06b3edab9102dfaeedf501d2e8f593758fcfa746a2fcb117b6a9bb17a3b48d37000501a401e191af04d3f0e907000901a401908f2abc8714bed709bad706ea9d02e88f11000b01a4018101000601a401b701001301a401f801020000030807018e0c0c4e0c211b060201010e0000000019000801a501ed020003bb1ae802bb13b1fcc8c70bd197c59108a7d9fac306bba9c2ed02e2c8d3c101d4dee5a776989beb46f4f78d17d1d2af17bec6f937000501a501ea97d304d9a7e507000501a5018fb6e155f3b32aedcb14bed709c5db06ea9d02ebb315000a01a501189d02000601a501bb01001301a501ec010200000603010203010101020101031812031303020301141a0007049a0105dd020003c11aee02bb13d3cbb3a50be5ad9ee308b68e83d906c6c3e6b702e7afabf301d7cfcdc577e58ed147efef9717facfdd17e7a39b10e7b5af07f7e18904e1ba9f02b3ac9901918def5788a92bb7f114bed709d6a106ea9d02f0a95e000c0184011a010005018401c1010013018401dc010005018401c9020003c91af602bb1480b4c1cd0c809fc0fb06d5bc95ef02ede2f78b01dbbbaded79f6a7d94993e4cf18b1a1c5189dc8f332000501840189edd104eca89702b5bccf0193d8e758cef12c9af914bed709eca906ea9d02f6f1210012018401c9010013018401c8010005018401bf020003cd1afa02bb1496e988e10c8dd8d28706dcf8adcb02f0fcdcd701ddb19e817afef49d49e5dfab18cccab918b8dbdf32000501840192f3f504f1df9302b897ab0194fea359b2952cccbd14bed709f7ad06ea9d02fa95210012018401cd010013018401be0102000005bb020003cf1afc02bb14a283acab0c94b59acd06e0d6b9b902f2c9cfbd01deac968b7bc39abf4a8edcd918da9ef318c6a59510e7b5af0897b78704f4bad102b9c4d90195d18159e3e72ce59f14bed709fcef06ea9d02fbe702a1c901addf56d729af16a51908a307b703cf02e102bd02bb693f2d23150f09070503011105ba0102018700230101000100
      (by decide) ⟨205, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankSevenAnchor315component_05Block96 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,true⟩,⟨353,1,true⟩],375,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_05Block95 (.nil))
      15 1430 0x40103010501030101021a0b0807060402090101141500051401060413010434140b0d301a0c0a010e000c05f3010897020004000601c70110cbb3d68705000501c201078e83ee8305000501bd0103a8d7919b05000a01b801018dc7db8905001001b3011285f0b510e7b5af08000801ab010502e50182b8a503cdfcf107000502e501efbabf02c9fde307000502e5019de6b10280d3cd01ef85f70b0022018b0126010018018b010896010204061001230d0c370b02010c0531e29b829502fb1aa802bb09fa85b3d105c3e6c7ad02afabfa8101b680e2e7658ed3ab3cd5cbcd149cc3ef148c99b906d9b3930681fae70482b8a54c000502eb0199fefb49bef328ea8715ffed08959b07aacf02b6f315000901eb01b501000802eb01fb01001201eb01048b01040000592149030313060d000510011a0302022e0302020c0b0a0b000c038b010601cd0110e1e89d9b05000501c8010797d19ee705000501c30103ad94ec9f05000a01be01018f86f9b505001001b901129ea0f110e7b5af08000801b10105038d0187efa103d2ecfd03aea4a302f3aaf302cdbbc702b3ac9902a0e8bd0283aea901ef85f701ada58b019bce2a000509c8017be3d16f93ed66b9b309001e0180012b0100060180011302e001f90103fd0232a5b8d7d102ff1aac02bb0a87bec4dd05cba2df8902b2c5dfcd01b7f6d2fb66979fef3da7c6a914b7ece314a7aca506e2b9b7068a8afb0487efa140000501e0019bceff4aa29729a19b169dc908a09f07b4c302ba9715000801e0012cf116a51808a307b702ff0b001302db01fc01030000020210070248140226240c010b12000512010f040202010209101401021603010e000816011b0203051d030c1408060203180a0e0f000e08f7010601a0011183b787f90a9bd49eaf07a685a7fd0f000501910103b3f1b4e505000a018c010191a5e6f705001001870112c2e9cb10e7b5af0800087f0105cd91e504002a7b011f0100067b0113029e01d10103eb02338aa597eb03851ab202bb05d6bd82d302b7acb7ff01bae7bb9967e492d53ea2beb314e0ea9114d088c706f082ed0696a399049081db3b000501a3019e87854bb78d29f3f916ca9308b0e507bda702bf8d15000801a3012dcb020008029e0185010013029e01e80103000007a3020009000601a40111b0a096a10ab6c6c0c707b9a089c50f000501950103bceceaed05000a0190010194a4a3cf050010018b0112f3cac310e7b5af08000801830105cd91e5049aefd303e3f5a70c00267b01200100067b011302af01a20103d3023490e0c2e3038d1aba02bb05e5b5b28b02bde0839701bed39bc169f5abdd3fc6b3eb1597bbf91586ae9f07828fb506a6c3c1049aefd33b000501b401a1a78d4cfdd52ae2a114bed708c6ed06ea9d02c5d515001202af018d01001302af01d1010400000c03010202010103150312010401020412011218000a04a20106019c0111c6d4ddb50ac3ffd1d307c2edbaa90f0005018d0103c1aac5f105000a0188010195e3c1fb050010018301138bfaff10e7b5af0800327b011e0100187b01078d0103c90234d3fe989f03911abe02bb05ecf1c9e702c0f9e8e301c0c98bd56afdf8a14098aec715b2e4ed15a1c18b078b95d906aed3d504a0a6cf02b3ac9901a2f7914de0f92b99b514bed708d1f106ea9d02c8f956000b019701a51702000501970191010013028801c60103000006e7020009000601980111f3bdebdd0adef1f3eb07d6889bf105fbe9f99f03caa5fbf902c7adb3fb1e00057a010198e1fed3050010750113bcdbf704003271011d010018710106e60103b70235dab9c39703991ac602bb01c4b4ebfd6d8f91a941bca3ff15e9b6d515d7e6e3079da2a106bef3fd04ab94c70294fbff018fb6e14fa7c127c8c914bed708e7f906ea9d02cfc102a1c901addf56d729af16af1508a307b7039902e102bd02bb693f2d23150f09070503011103b301047500190101000100
      (by decide) ⟨187, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block97 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,true⟩,⟨353,2,false⟩],465,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      26 329 0x5b50201020501020202010207281503020e0505b302030000059d0201000002062362010a0c1846082010122c000501b1010f04040c186b2425381005200c00000f000822018d0201000009030201010101121001060a0a05020201220301141a00075b0105870205071d48060a082c100c0d0c0c0502000004f9021501082c02050302080201020c0504f70203000004f3020100005d080102010212130d12020502210e00000005050309030b1f01320202040c030202105400050101063d01000004e9020100004d140205190a290c0b0a010101010e1700086701d90203030202020201590205041202182821100504d702031800070a01d7020100000106008104c10201000005010301040701030107011a020802010d0c0a050e060607180000000903030203020103120f5e0e247e0b060101123e00090d0104b9020104002b0101000100
      (by decide) ⟨232, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block98 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,true⟩,⟨353,2,false⟩],399,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_05Block97 (.nil))
      23 329 0x1f0804070301051209250101011e0403101100090181010793022a024818450305070c010a05078f1100053a01040c01030101810a067a162b0b0c060110000000140006019101000006ed0201000006c3021f0208020b1101170c020a020c05061a000501e4010202060214136c0b097e101002010e0f00051a014c0806070203030101010b3c01190503010101011415000901b90106bb021c5101471903100302010a0506b70202060203020101200617070201020e05040000069702080d071813030104060904030c050693380008360106910200055701fd02010202010510280105070a0505f91000053201f1021f0b061714050209040702010c0505ef02031400072101e1021b070e03011502010c0106060c0505dd0203000005cd020100000106008105c30201000005bf0205184204094b0e0c0c010a0505bd020339002b0101000100
      (by decide) ⟨199, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block99 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,true⟩,⟨353,2,false⟩],355,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_05Block98 (.nil))
      20 471 0x1011a6201090b484a0b061001010e0f000516011a0c0204040401011f0201172109050510000013000a2f01e1020602060101010316060807010e060502100509d502030000160b25220c020904040b0a2500094a01098902011701420507060c2c1c0d0407010e05098102140649150201241410020407010303030101120508ff020500001507040e1105610b20026e020f0310011041000a019401d10207031533110403124e1107010c0508cf021c010104010104140e04130504010101100508c9270005019401090902190a016a0101190b3636140204050512000501c501067a010546019f02050102072f01020a0205010202010e05089b020804032204120304060402010c0508990205000008020a02050403010102081903360c020203123c000901a7010881021e010206020708101208070d01020e0507fd0204030102110104015f57010404030e0507fb020500000106008107d90201020102020101070e0316010f040502100507d7020e030e070201420410084c0b01040601100504000016050101040524140805020d060101060404020114000000530e040102011512140706030a11090101850008180155070505040101120703081a140a060b1011000b0f0107a9020104001d0101000100
      (by decide) ⟨177, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block100 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,2,false⟩,⟨353,1,true⟩],465,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      24 386 0x5b50225430401073f140405160a0505b302030000059d02010000058f020f0903120712060c040602010c05058d2e000501840101050102060324563a6c0f11030d0006019401011d0c5c070d061b423c12010c0d00090184010587021b020109111401030207060104050e0502000004f9020409020101030201011402010b0604020101030110010301180504f70203000004f33b000901d901eb0202030101075504480f0120010c0504e9020300000c0903040101041d0e1803230c000000090304010201190a5f1f6d220e0501011037000a5b01d902100b020101010612160101050b0401010201120504d7020300002d030507010401020101011c07011f040101051d0201160000004c0602010503010101031a1002011804110201061e09020218000051000a3301d7020100000403091815482401880806120604010101100000004d0d0c0501190b1f05110d0501010e290009280104c1020100000106008104bb020203011009410203024829080c0504b902031f002b0101000100
      (by decide) ⟨232, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block101 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,2,false⟩,⟨353,1,true⟩],403,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_05Block100 (.nil))
      21 379 0x10302216901763c06070a0000000e00062101057701ef02030202010101180b0b03150101020e0506ed14000801de0106c3020c0218371001025b0302080608010e050614000502c4013306030303010102011b0a0928140202100000000727015c01040e0199120501010c22000716010b0a0525482103180202086c02230e0f000a5d01bb020c050a0e01a5030901040208010c0506b7020504010b4c06040204124a0e0202020310050400000697021b370e0302162c12091504010c050693020300000b0d070401010201010109090c21091e010612530009620106910200097f01ff02041407301305020f014d011204030e0505f91400095801f3020e070106041416020301080a02010e0505ef02030000110c07010504010112060604010114040604011405060601183100094b0105e1020805550b0102080c3024080501010e0505dd02031700070a01cd020100000106008105c30201000005bf020c03040101040334070c05010c0505bd02032400270101000100
      (by decide) ⟨201, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block102 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,2,false⟩,⟨353,1,true⟩],369,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_05Block101 (.nil))
      17 417 0x13031f01045215056b1f0607071204011011000a6a01d3020201050218484708130c04070c0508cf020301012f012907301a101e1204030e0508c9020500000d02071b0a01610a011f01046b01020c0a01020504013f000602bf011a02030501010401030101231906040101061202040301031819000c5e01a102010419160315180316018b010e00055d01089b02011801013b23022820020708011000055d0108990205000056050402050425012615010d120006019f011301180b02018509023c30090b060404031012000b01e10108830214030341050218301110090402010e0507fd023a060104031102051802070702020401100507fb020500002d0a0603053503110101081408010e3d000a4001db0205010401120601414f1a080706020e0507d7020202020f010639294803060807010e050400000b04020e11050501d21d0f180b0c36000a3b01ab020c030301010202011404010b0c110603100507a90203000057040601030301010105110f19080101031609010102163100091e01079502060101031b3a0808164008190c05078f02031500190101000100
      (by decide) ⟨184, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block103 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,2,false⟩,⟨353,2,false⟩],451,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      28 353 0x5d102080b0f0102061e2003010215010d0e0505cf0203000005c7020d2a6a026015010d0f04120404020102100505c502033200072f01c30100052f01b902010000030e040507011d12773101d7062c040201160008480105a1020104000601ff01059102010000058b021303060107020111120121020101070615031b000601c201fd020100001209061637231101010d0d0a06030802101600086f01f70201000004ed020c04180e6e01243c250b031509010201100504eb1c00056901dd0208090125600301070113621b06071602100502000008120504080901011c1505350103220b040129000618011003070202010c0c03020b2b1b251a0903050101141500095b0104d902040f020305070420160e0d0704080401100504d70203000004c3020e07030101215a15100c44131d0d15010101120502000004bd024f110802011b06101107030617050e0504bb02030000010600815200330101000100
      (by decide) ⟨225, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankSevenAnchor315component_05Block104 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,2,false⟩,⟨353,2,false⟩],391,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_05Block103 (.nil))
      22 427 0x212051f0716030201a2140e0a08683c032306040714160007500107b3020c040a02030102020125190b050e05090202120507ad02030000079d02165b160e245315040606010116010e0507970203000016090c07050a0101010102012402430325121249000a01c901f502120902060203240e09030802070d06080201120506f30208080103010301130c0620071d040101100506f10205000006c902160b010d15280204120105070c0506c70203000006c102150a0208030102250a150a1407050e0506bd020b0202100b087110123c220a06230e050400005501950c010e2602740a2403210804060110018300083e019d0201000006970202060805010203110e05220101021a040401120506930203000001340201810c1102021b05123a6c0d270333000a33010683020406080201246b1b0a57100302250e050681020300000a010112247b2736662e1711160401021000002c00083301f70201010807010a25160b03070c0d030101100505f502030000790c0c1111081c013302051e05090502102b00071e0105e7020b041305220225030411050302030e0505e302031700250101000100
      (by decide) ⟨195, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block105 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,2,false⟩,⟨353,2,false⟩],355,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_05Block104 (.nil))
      17 405 0x9f102030306010104030101250109030e0c0c0c090101140509eb020300001805019106040426000566018b130402060c180802010a000501f50106490197020a05020101010125190a010210070104020512050993020418040c036007020220730b010c0628000501f701040000060b170c0e050191420301b70b0e0404020115000601f901091c0c0201010136010f1508040401030c061804020516000019000a3b01dd02010602091d1d0708050b020604010e0508d502030000070705010c02023401017120060a013204366a041212050c1831000a4f01ab02130a21036506011d02293218100e0203100508a702090205010208131c2001050d0d020601100508a5020500001c0110042e03010190030f260c046b2d0c04200e03144500095101088d02021b010702015c050906154f280217010404020114050889020807010102195b110f15094628021e02020112050887020500001011161f01018f060d36363e2e022a020910480009240107e3021a03010701040102011312270c0c05010302120507df02031b00190101000100
      (by decide) ⟨177, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block106 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,false⟩],355,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_05Block82 (.cons fangRankSevenAnchor315component_05Block72 (.cons fangRankSevenAnchor315component_05Block63 (.cons fangRankSevenAnchor315component_05Block62 (.cons fangRankSevenAnchor315component_05Block58 (.cons fangRankSevenAnchor315component_05Block56 (.cons fangRankSevenAnchor315component_05Block93 (.cons fangRankSevenAnchor315component_05Block92 (.cons fangRankSevenAnchor315component_05Block89 (.nil))))))))))
      19 639 0x10b1708660a761b0805070609020e000604ba0101a6020123521d0c0c02020201010101011012000b019b0108cf02040417023f041c032c1c0204040403040301120508c9020b05160201360f03162e160807070603100508c5020405021502013d03010718480207010701030103140508c302070000089d02080b073618163a10100602010c05089b020b0b050110200208040406010c05089902050000050a1a6f1d4a1f0b03220a7e0006039f0115700f1509442a1c0402030c0c000d1d0107ef020a030407020e150b15040a050210001404f301040101020115043012020202140448090d0101011415000a02c2010601940111ffeeba990ae6a8d68f07dbafab9d05fffa93b303cce2f28519000a7b010199cbd0d705004276011c01000676011302c201d10103af0235ffcbaecb02ff1b9402bb02c98fe3df01c5bcd5b96ddacbf541e9c79315f8c2b115e6e6a707a2a28d068a8afb04ae94bb02b68baf019bceff4fdead2ca699169dc908ee8507b4c302ba9750000801cc012cf116a51608f107b702ff0b001302bd01a801030000060d0a020c480206581202050c0000000d0501030103230a010615010c22000716010a01031942040e0c2415110c0a010e0f000a0288010601940112a3fa9b830afbfcc3b507eaeb9def068bfe898103d3feebe702cea3dfa51e00057601019bffcecd05004271011c010018710106b50103a30236ebeed18903851b9a02bb01c8c8d2e36fb6cab742edc6a116a4c28b1692c2bd07b0ebbf0696a39904b6f3d902c9fde3019e878550fe9f2cff8316ca9308ffe707c3b102bf8d02b6f3019c8356d72dcb16a51508f107b7038502fb02bd02bb693f2d23150f090705030111039a010375001d0101000100
      (by decide) ⟨177, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block107 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,true⟩,⟨349,1,true⟩],463,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      27 1469 0x5cb020003cf1aec02bb1484d0f3ff0c82e3df9906d6f0a6d502eeb090c901dbe9d6df7a9085c349a39cf518b6b4a718a2d7c11685eaa1088bc7eb07acce8b03bbe7f743000901880184e5020007018801eeb306e0a902fbe7080012018801cf010013018801ca0102000005c1020003d31af002bb149ae4fac30c9089aff506dea1d3c102f1c5a3e501dddce2a37b978bf749f4a0e118d1b5cb18bdc2fd169e9add0894c0ff07b4de9f03bfd2db48000801850145d19103000601850109f9a706e0a902ff8b090012018501d3010013018501c001000605b701df1afc02bb14dda18e8f0cb7faa28906f4b5da8502fb84ddb901e3b684ef7eac9f934be7aca519a2b9b7198e85b116e7ac9108afacbb07cd8edb03cb93873e000801860147b6950300070186019a8306e0a90388f708000a01860116a5020006018601df010013018601a701000505b30103e71b8402bb1589c99b970cd2c5c3c1078398b3dd0381af83f101e79c9bf70180baabfb4d89b3fd19d8bbff19c3dca917988d8908c19ee307ddaf8303d2e8cf4000050189018de6dd48ceed060007018901afeb06e0a9038fbf08000603ac010c018901e701001301890197010100000591020003eb1b8802bb159fdda1db0cdfeb949d078ac9e0c90384c4978d01e98fa7bb0181c1b2af4ddab7e919f3bda319dec7e517b0bdc508ca97f707e5bf9703d6d3b3490005019f018ebff1499b99060007019f01badf06e0a90392e3029ea501accf0e000c019f01eb010013019f0190010005019f0101051701410718242a080406010d000804ae010583020003f31b9002bb15cc85aee30cfab6b5d50799acbaa1038aeebdc501ecf5bec30183cfbf974efcbfc11aa9bfeb1a949edd340005018401dc8a9f030005018401dea8fb03000501840190e9894ab3f1060007018401d0c706e0a90399ab029ea501afb70e00060184011a010005018401f301001201840105820102000004fd020003f71b9402bb0d87dc86b107a0dde78d038e83d0e101eee8ca870184d6c5cb4fcdc3ad1ac4c18f1aaf8a99350005018101e583b3030005018101e293df03000501810191fdd54b809d060007018101dbbb06e0a9039ccf080012018101f7010013018101fc010200000003fd1b9a02bb0d9bd4bfbb07abe7eaaf0392e3adcb01f1d59bad0186a18f9950c7898f1aed83851ad7abb3310005018101f2b99105c581d103e7f3f501ecab9b0193dcc74bf2df1600067d010aebe906e0a903a1c509000c7d0119089707b703fd0700137d01f3010100000004891ba602bb0dc3c5b1cf07c1fbf0f3039ca2e79f01f7aebdf90189b6a2b552ba94d31bbe86f11ba7ede731000501a201a2b8ad03f3b4a107000601a2019aab4dd7e305000701a2018cc506e0a903abb108001201a2018901001301a201e101010000010d020c01b3180401080000000302040116000602de010b0802340e0006000a029c018b1ba802bb0dca9899fd07c5d4c7a9039dedb0ed01f8a883db0189f9e5cf52e2d6c91bcbc7c31bb5a3c510cf84f308a6c0b703f5a9d302afeeb50197e4d14dfdf921e1cd14a0fb0b91ff06e0a903ad83029ea501abe356d728f318c518089707b7048b02dd02bd02bb693f2d23150f09070503011104df0101000004c9021902013010200216020204010c0504c1020a040201010f01090106020604050e0504bb0224070101020712010601030607010e0504b902132305030507092010110a0504b3020b040a080412010102020a0504ad0201043903070d2b1302010a0504a3020d0000160311060f07020308020b020c00000002010201f800064f010201010101060e0203080204020302021702011c14000901800104c1020300055f01030b01010b0102010405060201120504bb020701010201050b07080f01020c0504b90208020103010101010108030102090102010102020504010502011a0504b30201040b0523090410182402030c0504ad0209000004b7020c04040201010807010e010105040701100504b302036f00310101000100
      (by decide) ⟨231, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block108 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,true⟩,⟨349,1,true⟩],403,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_05Block107 (.nil))
      23 1455 0x781020004000601b40111d9c29be90acfa7ddbf07caf7e7ad05f39689a303c58d9f9519000a019b01019784b58705001001960113bcdbf710cf84f3080008018e010503e301a4efab03f2c5cb07000503e3018886b102e48d9102b0f6df0b0026760124010018760107800103c102358cc6d3bb03991ab602bb02c3d2cd8f01c297fb896bf0ef8540dda98315c9e38115b8acd70792e49d06bef3fd04a4efab0294fbff018de6dd4eb4bd27c8c914a0fb08db9506e0a902cfc151000b01a601af1602000501a6019901001201a60103c001040000060703020170072b0f0f02170c13000b069e01a31ac002bb1290f4ac930af0c5e7a507e2d6b7bf0685d1b9b103d097a2b702cbc7bd9501c6f7d7f3019add8bbd6ec2bf8742a7f2d1168da69b15fbb9ad07a9938f06d39caf04b2a58949000901bf01a9ef28c4b314a0fb08f6b706e0a902d7db11000b07af01f51c02000501bf01a301001301bf01d30103af02010204030201010f2a060a3708050101010112050300000003a51ac202bb129bfeafb50af798cfd307e7b694a90689aa8fe703d2b2eff102cd9286e301c7f19dd5019bbbcffb6f8682a142d0b4c7169ae6ed1688ef8b1485edab5f000501ba01adcfd906d7a4b905c581d104b4fccf048195ef03a9b4970393c6dd1b000801a60150daf928dd9514a0fb08fbf106e0a902d9ad12000b01a601832202000501a601a501001301a601cb0101000002027709110371150913070c0c12000b088c0106a7020003af1acc02bb12d3b0bfdf0b98b6d9b907ff94e4bb069be5bff503ddbcf39302d586f6e901ccd0fabf71d7d2a3449afe9516deaa8716cbfbe13d0005018b01c3fecb04c2b2ad070008018b0152d0ab29d8ff14a0fb09979306e0a902e1c712000b018b01c9010006018b01af010013018b01a6010200000003b11ace02bb12debac3810b9f89c1e70883f4c1a5069fbe96ab03dfd8c0cd02d6d1c0b701cdcac0a1729b95bd44c3c08b16ebead916d9b1bf3f0005018601c8bb9504c589f30700080186015381b529f1e114a0fb099ccd06e0a902e39912000a01860117d71b030005018601b10100130186019f01000505ea0103b71ad402bb12ffd8cce70bb381faf1089293d7e306aac899cd02dbb19da101d0b791c773e5df8b45bd85ed1794accf1781d2d9340005019e01d5f0f304cd90c5070009019e0194d32abc8714a0fb09acfb06e0a902e88f11000b019e0181010006019e01b7010012019e01068b0101000006050102020101051406110d06070e15000b03cb01bb1ad802bb1395ecd3ab0bc0a7cbcd089bd391b706b1f9c6b902dec6b0bd01d2aa9d8b74ece5bf468e89d917afadf3179cbe95330005019b01deea8704d2bfd102afeeb5018de6dd54f6e72aedcb14a0fb09b7ef06e0a902ebb321000a019b01189d020006019b01bb010013019b01ff01010000030401034d140c4c200e000902b10105ef020003c11ade02bb13b78add910bd4a084d708a9f2a7f506bd83c9db02e3a68da701d596eeb176b7af8d4787cfbb17d7efe917c4dfaf380005018401ec9fe504dac6a302b08797018fbbb3568a852bb7f114a0fb09c89d06e0a902f0a921000c0184011a010005018401c1010013018401ee0102000005d9020003c91ae602bb13e3b2ea990beeeba68f06cbe6a3b302e9d0b3df01d8fd85b978c5bbf548a9d793188df2b117fab6a710cf84f307fe928d04e5a4bb02b5bccf019282cb57cead2c9af914a0fb09de8506e0a902f6f15e001201a701c901001301a701d8010200000c0104011934080c1052031102010e0000000c06050a21090c0201010a22000a01880103cd1aea02bb13f9c6f0dd0bfc90f6eb06d397d09f02ece5c6fb01daf090fd79ccc2a948fadaff18a8f3d51895a1e310cf84f308878ba104ead3c702b897ab0193a69758b0c12cccbd14a0fb09e8f906e0a902fa95029ea501abe356d728f316a519089707b703cd02dd02bd02bb693f2d23150f09070503011105cf01017e00250101000100
      (by decide) ⟨201, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block109 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,true⟩,⟨349,1,true⟩],361,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_05Block108 (.nil))
      20 1718 0xe0602010201010313051403030a0402020202011415000905850109ab020004000601ac010ff0efd79f05000501a70106e79dc9fb05000501a2010396c9c4d305000a019d010187c396f105001001980111bcdf8110cf84f30800080190010502a801ecc0ed03bfaccd07000502a801dfe5970300260180012201001801800109aa0104d7022fd2cf85dd02ef1a8c02bb09c3dccdf905a5cff2b502a2b4c3a901ae9fc1ff60e6ebe33a8ac0d513ae95c7139ec4a106b4ec8b05e9caab03ecc0ed0291ced901958eef46adeb278b9f15a6d907e8d3078cf302ad875b000901ac018101000802ac01ef01001302ac01d50100050fc5010601b00110928de18505000501ab0106f5bce0b905000501a601039d9cad8105000a01a1010189dee4ab050010019c0111e1a7db10cf84f30800080194010502e001f4c7bf03c6d4df07000502e001e5c5ad02c4e18d070026018001230100060180011302fa01ef0104b90230b6a9a38f02f51a9202bb09d7d5878305b0d9f5d702a794a09301b18c93a562b1b5b13b8486b713d6d7bd13c6e5bb06c2a1e905f5e2c903f4c7bf40000503890197c6f547c18927dd8515d3a307f981079be102b1fd15000801fa012bdb020008038901f5010013038901b701030000030603010315051701020c0604120007039f010b1e02035411081d04420f09151b0901101100100cf2010601d90110b3abeaeb05000501d4010783dbf6f705000501cf0103a3ef95af05000a01ca01018bfab1e505001001c5011285f0b510cf84f308000801bd0105c581d103fcce9103cdfcf10c000507e701eba5c302c9fde307000507e7019ac7ed0280d3cd07000507e701a9c4db0199fefb018de6dd798cc16dffa111001e018f012a010006018f011302cd01bb01020403020101070235020309420101011005319a83c0c102fb1a9802bb09ebcdc08d05bbe3f8f902abf3fcfd01b3f8e4cb63fbfeff3bfdcc9913ff99b313ef86d506cfd7c70681fae703fcce914f000501be0199fefb48d4a728aeeb15ffed0889af07aacf02b6f315000901be01b501000802be01fb01001302be019d010300003c02030102010101180109020c030b0108031200000038060501030b0c020611011206010e2a000a02ce010601940110c9bff1af050005018f01078d9bb0cb050005018a0103a8a6b0a305000a018501018db7bae10500420180011c010018018001089b01049d0231dcbfd48d02ff1a9c02bb09f8f390e905c395a5e502af89909901b5ebf08f658385b33cced085149a9ad71489f29106d8d0db068a8afb0481fd9d41000501d4019bceff49b6bb28e5af169dc90894a307b4c302ba9715000801d4012cf102000702d40102ff02001201d401048d010300001101030203181601010c0101020404011000000002060403030e1f0e0703030126000814010a0e0501044814341a08040b0c0d000c079b010601980110eaddfb95050005019301079bbac789050005018e0103aef998d105000a018901018fd3889b05001001840112c2e9cb0400320180011d0100060180011302c601f10103fd0232c099f1bf03851aa202bb0a8cebc9f305ce9fa98702b3e8ed8301b8d8c1b566cdcf813dc895e714c2dccd14b293ab06e686b90696a399048a83ef40000502ce019e87854ac9d929b79514a0fb08a4d106e0a902bf8d15000801c6012dcb16a51805000501c6018501001302ce01f8010300000006000601d701119786889d0aa7b6ebab07aeb9bab10f000501c80103b7e7ceb905000a01c3010192cd9a9305001001be0112f3cac310cf84f308000801b60105c581d10494e28703e3f5a703a9b49702fcc68502d9d3e502afeeb502a7fdcb028cebeb01ecab9b01b1cbad01a1a78d018de6dd7eecd7739bf73a001e0188012a0100060188011302bd01bf01020406010d260605020b053f01010e0533c59298d7038d1aaa02bb05dd8282df02ba9393bb01bcbed8bd68dbdbe93eea9dbf14f8df9514e7eaa306f7f8e106a6c3c10494e28748000501b501a1a78d4c8e812aa49d14a0fb08bab906e0a902c5d515001202b0018d01001302b001df01030000071011290a01060c00070e010f011910090f0a010809000b02970107a9020004000601940111ad9a8ee10ab4dcbc8707b7f8f4850f000501850103bc9ee9ad05000a01800101948aa38f0500427b011c0100187b0107a80103df023487ceaca303911aae02bb05e4b3afcb02bda8a6d701beb1e48169e2e29d3fbba1ab1593e0b91582d5df0780f1f506aed3d5049a919302afeeb5018de6dd4cf0952adae114a0fb08c5ad06e0a902c8f9029ea501abe356d728f316a517089707b7039102dd02bd02bb693f2d23150f09070503011103d401047f001d0101000100
      (by decide) ⟨180, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block110 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,true⟩,⟨349,2,false⟩],481,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      24 285 0x59b02000562011076080a1a026c0b0712010c0c0008310195020a0706010110081601080f030c050593020300000c04020401041e36010a19030f040225000b01dc010587021103151219010b010805058302031100070a01ff020100000106008104f7020100005601020102050203010301240122011c0307122200084c01e50100054c01e302050204020f220c01030701010c050200000c05040101180204064c19012a4626081c01120000000907050403050301010b11010701120f0226123c000a4f01cb0201000004c502080201020302010202020309081008070d03080114050200000b1c06451a050201991830150607030e000000090306051e650c010513304818020a01104500090d0104b902010400270101000100
      (by decide) ⟨240, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block111 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,true⟩,⟨349,2,false⟩],423,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_05Block110 (.nil))
      23 352 0xd01040801020101051e022308180204100000000e040401140a065f042d600c1c090e00002500084501ab02060102070e043a0e18301a0a06020401100506a90203000006a502011e00063f010691020100000e0708040301020201061e1806060217050712190007620106850202030201021701110604100e0005790110050681020300000106008105f3021101184606420d0b071102010c0505ef020300001209030401011d062401030f080431000614010c01030d1765020203660c30020a06011011000a6801dd0201000005d3020c01030101010f525804110c0c050200000401020102020202010102010101170606011e0401131201183200082e01cf0201000027020b011e06012602020c070a020e000000221e02040208100c0c090f010c24000a2f01c50201000003090180020c080a6e14130f010c0000000103245510010105214a390904040e2500090d0105ab02010400250101000100
      (by decide) ⟨211, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankSevenAnchor315component_05Block112 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,true⟩,⟨349,2,false⟩],381,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_05Block111 (.nil))
      17 392 0x9022102690301170b4a15220b04020110000000100321531407012001452a15050104010425000901bd01030220020267051a0505511902031d0510000a02b90108a5021001010102010103160b0105070e0a011005020000080301180f6d20024a2719092400060195011f0507010104261217040a0e06010e0f000c6301f9023702030206000517010101011602090c01020217140507f5023908010202010106060c080e02020b0c100504000024020602040226081219040a07013300060194010c020301020101251b01081202060404020112000015000a1c01c7020100001d117711011002244a180a010c120009760107b1020b0105090f0118020f0304010c0507ad02010109090401014a1624180c02050b07100507a902052a00065f010787020100000a041c0a1c050102080b060c0c0000000d0f080b1c0e0110020309090c070e250007180104060609080120062301020b0508030810110009260106d9020701020119121201010b0a0506d5020300000106008106d102011d001b0101000100
      (by decide) ⟨190, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block113 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,true⟩,⟨349,2,false⟩],351,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_05Block112 (.nil))
      16 430 0x310c0304020212022604020402021a0604011213000a018601eb020307154602010213292402170c050ae502130a4105010160020b0c0a050add020500000b0c0d06056304050d1748240211040704010138000501dc010303190b581301660e3e02010c0d00083401011101070a58050b054848130c01050f0006160103130806056a0101021d5738020202011011000d02ad010a9502120301030101010f0718040e02070e050a91020d05030201181602010607030223000615018b021005020101010202090c07081c05010110050a89020700000c05010701061f150b02050f09040502102b00053d01010600810000000009b70204140403300f02071501014902080708100509b1020300005a020104010202010101010208090d0614122201143800051801020502041908036902672a190104010101041213000c3a01f9020100005208030401030b00053301240a18031201010a020203160c000512012c640b1f4b07010a130322010c0d000b3d0108c5020202010102010101130402060b0104010d0d120508c30206020403110501014503302d03020f010403120508bf02053200150101000100
      (by decide) ⟨175, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block114 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,2,false⟩,⟨349,1,true⟩],481,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      21 354 0x59d02010000050503061e501e061014610506042015000a01800195020303010202010103020101041201170101100303010216050593020300000e010404020504010a3d011b06022e000647010f100f0569032442340b050403040e000011000833018701000601eb010204051a0a140306070201100505830f000501b4011402040101020105100e240123020e000965010581020100001b04020402040125011c09010c0c0c1500054701060c0a02010202330f070f090603020210000b3301f701000533010402060401245d14110e018e02010e000000110e2160020826421812030f0a07010110230009730104e50201000004e30201010406193c08041445070907090e0502000004cd02010202010b0c0d050403100404010e0504cb0203000004c5023b02040301021603110a06030406010210050200000106008104bb02060101020101010c050402190b050702100504b902036a00270101000100
      (by decide) ⟨240, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block115 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,2,false⟩,⟨349,1,true⟩],423,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_05Block114 (.nil))
      23 369 0x6ad0204011a341102172a300401040c0506ab020803030a045248170407020d0c0506a9020500000106008106a502010000140b2103500d030a16018a16010c40000a300191020100000e051f08481f04010e0311026c0315060616000501b3013d01012c0f04121c08010a0b00092d01068502050426160104060102020a050681020300000b091b6c24481c030416070602010e24000a7801f30206050204040110061b0a020e0c0505ef1200051901df02080a1848121e1c130104120101010e0505dd0203000005d5023a070105011813010402070c01030e0502000006040101890201830304090202041804023f0005360116091b56140101032148150f1806030201011213000a3401cf02010000030b050f166413074e2f0103150b011400051401050405066c051f170d5714010608160f000c3001c5020100001001070205192a04031705030c0000000605062463011a0a053f2510011b0301102600090d0105ab02010400250101000100
      (by decide) ⟨211, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block116 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,2,false⟩,⟨349,1,true⟩],381,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_05Block115 (.nil))
      18 457 0x2914010513161d060e0b0202070d000503c701031f711908561c14070303010c0d000803b901080d0104030102231c230802010e0e000b03ae0108a7020e04060600052c0101010b0c140411070101120508a5021802411c01022810140104010c030e050400000105010202010201010122010113110d01120435000518010a01020319020603610b190209483d02010206130009018e010c0804041c2a01040c0213010c0d000a4301fb020604080523080f020a0201010c0507f50217010447030e0307480306070103040110050400001906072701110c0906060a0402040237000c7f01c9020616013c0607400c2202020402010e0507c7020300001506040602020202010113122202021705040201142d000a4801b10212010301025a06281c07070602070e0507ad0203030501150448021630071102140201100507a902050000040f0601060412121b07011b04050101103e000966010789020100000b040c010303260e041104150703020110170005460101060081000006db020c030401050514120414020301010e0506d90206124d0202080832140c060806010e0506d50205000015060205033012050106130902020e4100090d0106d3020104001b0101000100
      (by decide) ⟨190, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block117 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,2,false⟩,⟨349,2,false⟩],459,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      28 394 0x5d9020e0405060b3c010c0c01090e000501800105d70200056701d3021505030206060d11060523010c0101171200061801cb020f060803101424020b020f0201010102120005180105af0213020303020310300a0b0106040a0201100502000001060081059f02010000059902070a090a35130e0b07060a05059502030000058b020c290a64086b10210113020101010e050200000d091602010205091f090639031b090603041200000003090b0402112203019b07367a0413261e74000c01a1010583020d010304040723010e0e070405150701100505810203000004fb02110402010106011c081d06010d030d030203120502000006120c07050401350101051d02010b0401010c0e1c01164c00084e01e90203050206020a018304100c4e260d0209080201010114050200001f030d0901bc2e019c2403120f0c04030e00000008020c2a1d01830e0a01061e185a4d131b0301124400092e0104e50200050601cf0100050601c70201000004bd021f0b600b1459270c10060a0504bb02031800350101000100
      (by decide) ⟨229, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block118 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,2,false⟩,⟨349,2,false⟩],399,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_05Block117 (.nil))
      22 399 0x90d190502070201d602019b07040c030b081001121500082f01b9022504071b092110010a06020202010e0507b3020300000b1a1a01b622019f0507090422010c2700077c01078f020805080106010401031f0826160104081005078b1700057a01e1021a030402020a010c2801210a080310000501af01df020801020e0b096c02020c104e0b1d1a040201120506db020500007a242410063302010321010608042a00064e0101850c0105070103650203020e1403080304031200001600083301d9020a1513660c010e0a064e26230c0506d51200053501b3020100007d031b07083a18070703010333120009620106ab02510305080b1d0601190a10070d020e0506a91500051b019702040301111554182448291308020101011005069302030000068b02040d022466081703442c04150f010e050200000536018114020b082a01a402022b09010e4100083601f9020b0205276c2202471005070c0b140201100505f5020300000a050801a70b240205315a4109220309050101122e00070b0105e302010400250101000100
      (by decide) ⟨199, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block119 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,2,false⟩,⟨349,2,false⟩],361,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_05Block118 (.nil))
      16 462 0x3e0c070d04084c1e0202080b0104130103060101141500051c012605010202020101020a2c14120c030102060c1a040516000601b601172d2006011e1504080c081b0c0d000601010a4a01c502780605032e016c020c0703080e00051401c102018904031c085912010515030304010e0509bd0205000004030906056f033f2866019b14060c1a020205122d00095401098702080a01190a01610602031801080247280c0c0306010116050981020c215a0c020625540f160c0703020e0508ff0205000072020c050c010401010503011e193501021210021001164b000a019101d102020a111559082f46143402010c0508cf0203050121025a08080318010401800c01040601120508c90205000008b1020203010203240e180c0a040402030e0508ad02090204030101081e19090101020b0b020404020114050400000701360b050191111014105c1731020c061e05127100066301130c0e131f0735070c070d0a070e0e000b6901088502040a0101030102020124011909010e0b08010103140507fd02080d082c20050103080301080a020201100504000012061a09011f4b010104031e04070601104200071c0107d10209170d0348241d73040109170c0507cb02031500190101000100
      (by decide) ⟨180, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankSevenAnchor315component_05Block120 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,2,false⟩,⟨349,1,true⟩],351,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_05Block116 (.nil))
      15 418 0x9020926612e511e150304070c0d000a4401ed020e170140010202020102134b06040b0410050ae5020b060402011b0d08080b04030c050add02050000200a6206051f4b10160d0a07050239000a01a7010a9902171148162a200a020c010a050a97023612170148020804060101030c050a95020c0201030101010103010302010d0b12020204080404060118050a910201030104020220050502020e0301040310050a8b0204051901380508020118301a0403010c020112050a89020b0000050401020201040601020201010225010e0a0c020c06060204051a018a0005140113040101080337081709070402010e0f000d01b50109b902031164032e1f0906020101010c0509b102030000120e030223010e160307130601010e26000518014e0206050604010201010b0d0e22041c0601121300070101052401fd020100000f0e02020202122b0902030b03110102101600054801010600810000000008c7021c060701051404190a0c02010c0508c50209065e0212072e08141004030c0508c3020a04040301020210101002090d010101100508bf02074300150101000100
      (by decide) ⟨175, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block121 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,false⟩],351,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_05Block106 (.cons fangRankSevenAnchor315component_05Block99 (.cons fangRankSevenAnchor315component_05Block96 (.cons fangRankSevenAnchor315component_05Block105 (.cons fangRankSevenAnchor315component_05Block102 (.nil))))))
      18 1024 0xf0f01010202020201010b271302031e04011213000a7801e3020407020101010f0b180a060402030e0509e102010201184806192822070108020101010101120509d5020500001a060403010103170b0b0c0d1a040205100000000f010b01040401180b0b022e0e010e5200071a010b0e0e030401670203243c1c1301180604031200055001084c018b02130305052701010a08070a050981020c040403020316060909020c04070e0508ff020525000d05de0113023d0d0113040118320b0501010202011212000702e40109d5020004000601bc010fdbacf2a305000501b70106de80fa8f05000501b2010392a2ca8705000a01ad0101868bc3ad05001001a801118bfe8910e7b5af08000801a0010502e601e7a5b903b5ccb507000502e601dc88bb02b8c8ef02b3ac990b0005018801f38e8101ef85f70700220180012601001801800109d40104eb022f9286d6e902e71a9402bb09b6e7de95059eb9d0e1029faafe8501acb3b2835fe3d4d739bbe6811393f7ab1384bb9d06ac93df05d9aa8303e7a5b9028edbf50191eee745cebf26d6a314eba107de8706f98b02a6bf5b000801d2012a8902000802d201e701001302d201ea0104000021030601030101170c0c0108050104040201121800050f011201a6030305020807080a000902d70108ff020004000601a80110889680cb05000501a30106f19bdbd7050005019e01039b9e808f05000a01990101898a808505001001940111bcdf8110e7b5af080008018c010502da01f293b103bfaccd03aea4a30b0026018001210100060180011302f901fe0104c1023098c281e102ef1a9c02bb09d1da80ad05adb2809902a5dec99d01b09f92ab61f4eddf3adfdbb913cac99313bae0f506bea0a705e9caab03f293b10294e08d01958eef47958727c4cb15a6d907f48f078cf302ad875a000901f90181010008038401ef010013038401bf010400003e040202010a0b020215020107070a0115000616016403010103031f020904120413030e021011001002db010601d20110a9e4eba905000501cd0106ffcfe4ed05000501c80103a1fac8d505000a01c301018ba8edc705001001be0111e1a7db10e7b5af08000801b60105cd91e503faa5eb03c6d4df03aea4a302e9d1f102c4e18d02b3ac990299a39f01fccbc301ef85f701a8e1f90197c6f5018fb6e178c5fb37001e018b0129010018018b0108c701010104030102010907300c450c0530fdaec1fb02f51aa202bb09e5efd9ff05b8cca3e302aac5a1cf01b38ffac963c1e0c53bdad3c313f3c6c113e3bd9706cbe9dd05f5e2c903faa5eb02b3ac990197c6f548a9fd2897a915d3a30884d5079be102b1fd02a1c901addf56d72bdb16a51808a307b702f502e102bd02bb693f2d23150f09070503011104a30103018f00150101000100
      (by decide) ⟨175, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block122 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,true⟩,⟨347,1,true⟩],467,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      24 1438 0x3d31ae802bb148bfbbe850c8796f28306d9a994d702efb69b9301dcba90a57abcdeb149be85b718bfacbd18abc8bb169e9add088ec2e907b4de9f03bd8aad400008018501459e8703000601850109f28106dbaf02ff8b09000a01850116a5020006018501d3010013018501c901000602a501df1af402bb14ce86f0d90caeeac3cf06efacfaf302f8eed99f01e28f9bf97dcfc8b54bafded3198ff4f118fbcfe716e7ac9108a99acd07cd8edb03c8c2a13e000501a0018cfedb4781e306000701a00192c506dbaf0388f708001204d801df01001301a001af0100050898010c0b01030c01840d4d35190902020e000011000b03b701e71afc02bb14fa8ebd910cc9a2a4d706fe84e9db02ff94ada701e5f2ceb17fdc8f8d4cd0efbb19c5cfe919b0ffaf17988d8908baffe507ddaf8303d092993e00050186018daba54899cb060007018601a89d06dbaf038fbf029cd301ab9b0e000c018601e70100130186019f010006018601eb1b8002bb159092a3ad0cd6be959b0785b0e18f0382a797ab01e7e4a7cd0180e2b2b94da1b7ef19e0bda519cbd7932f0005018601c3f2b1030005018601d3fa950300050186018ebff148e5bf060007018601b38906dbaf0392e3029cd301accf0e000c018601eb0100130186019701000602b201f31b8802bb15bc99efe50cf0f5f6a3079488cff70388ccebb301ebc7da850182eef9914ec2c8d71a96989d1a8186db2f000501ac01d5d7c903000501ac01dbca8d03000501ac0190e98949fda706000701ac01c8e106dbaf0399ab029cd301afb70e000c01ac01f301001301ac01890101000010020201050104020209100b01250e00000002040515170408010c010a22000a03c90103f71b8c02bb15d29dd6810cfe91e6e7079bb4c7ab038bdfd5b701edb9b3a10183f59cbd4f93918b1ab185d91a9bdebf300005018101deca9505c0f9c703dfb28901eafded0191fdd54ac99b1600077d01d3cd06dbaf039ccf08000c7d011a0100057d01f70100127d010583010100000003fd1b9202bb0d91fbcfcd07a6b6bab90390bbf4bd01f0a3f98b0185bed1bf508bfdd91ad9a9f31ac3e295320005019c018a87f103e58e83070005019c0193dcc74bbb89060006019c010ae3ef06dbaf03a1c5090011019c0103fd020013019c01f9010100005c020601020101012402061e1604070201011218000a01ab01e9020004891b9e02bb0db9cfa19907bcbaa0d50399f4b2c901f5f984df0188d1bbc351fdd6f51ba9f2a71b93e9c12e000501a701a2b8ad03f0c5f707000601a7019aab4d9ee505000701a70184b306dbaf03abb108001201a7018901001301a701e80102000009040301011404300f0906124602041510000000203518430b120106060501010c26000a03b101048b1ba002bb0dc09d99bb07c0909caf039bbde7cb01f6f1f1ad018994cd9952a5fb8f1bb7a9851ba195b310c2ecd508a6c0b703f2b9f502ae8fc30197e4d14dc4df21c8eb14928d0b89e906dbaf03ad83029cd301aae556d728d518b318089107b7048b02db02bd02bb693f2d23150f09070503011104e50101000004cf02020f042b05490404080504cb020103102b102e0708040202019700060180012804020101030c0109020301060306010101120504bb02070101030c26020c103c2100055801b90202010301010109010301020701010102010102020604020201031a0504b30201020310250208112e0d05010c0504ad020c10290710101301080409080c0504a3020f000004c7020101014109071f0d0f0104010c0504c1020102020150250605080764000750010101102b0401040c1f0a060a07010e0504b902060701010101060a0505060f022000065201060101011008040b0103010403010e0504ad020b000004bd020910022110400701040301010c0504bb02060102030d020130060a201008010305100504b9020a0102020a07040b0108060101010e0504b3020753002d0101000100
      (by decide) ⟨233, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block123 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,true⟩,⟨347,1,true⟩],421,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_05Block122 (.nil))
      19 1234 0xe040201030a1d09020c04050c000802fa011b0b0808310a0802020103140a010102100000000015000b02e001a51aba02bb128ecfe6c30aef96a3f507e1d987af0684eff7c103cfdce1a702cb9dd7e501c6decea3019ac9cb8d6eb4c7f7429fc4e1168ac1cb15f8d6fd1485edab07a89cff06d7a4b904b1de994d0008018e01509fdf28dd9514928d08f5a706dbaf02d9ad12000b018e01831d020005018e01a5010013018e01d70103af020200000003af1ac402bb12c5d9a6890b909bfd9f07f9a6a2cd06979de28303daded4b502d38ce0ef01cbbaeda97184a0a543e8f9e316cdd3a116bbb2b742000501c901bebbbd04bf8a8b07000901c90193dd29d8ff14928d0990b506dbaf02e1c711000b01c901c901000601c901af01001301c901b1010005068401010112064303122030040909030e0000000b050101030e525e020f01091d000804db0102160243014c1a070702040101010e000c05f001b11ac602bb12d0db99970b96e9f5c107fe82c1d3069af3dddd03dcf8d1eb02d4d695f101ccb3d9f771c7b1fb44919dfd16db89ff16c8dea9380005018601c2f4e304c1dfd507000801860152c4c329f1e114928d0995eb06dbaf02e39912000a01860117d71b030005018601b1010013018601a9010006018601b71acc02bb12f1e0f2c10baad3dea7088c979ee506a5f5d0eb02d9b2b4f701cf9e9fe17390e6fd458a8acb1783ae9916f0e1ff330005018601d0a0d504c9e0b307000801860153d6f52abc8714928d09a68d06dbaf02e88f12000a0186011881020006018601b701001301860195010100000003bb1ad002bb1387e4d8dd0bb7efceeb0895cfdcf106ada1c89f02dcc59efb01d18ff8fd74978aa945dad2ff179e9bd5178bb9e33a0005019801d993a104cf8bc702ae8fc3018cfedb54b8c12aedcb14928d09b0f906dbaf02ebb3210012019801bb0100120198010689010100000d02020b09360101080f000b019c01c11ad602bb13a8eab2870bcbd9b7d108a3e4ba8306b8a3bbad02e1a1be8101d3fabee775e0bfab46d3bfcd17c6bfef17b3bdb9330005019701e6bf9304d78ca502b08797018ed29555caf32bb7f114928d09c19b06dbaf02f0a921001202c601c1010013019701f701010000340708040104120217070f040c12000b01ab01c91ade02bb13d4f1febf0be69198d906c6fbaa9502e7c7928901d7ddf19f77ed868347f4d0b517fc9ae717e8ed8110c2ecd507f8a4ab04e1e2cd02b5bccf019197bd578e8b2c9af914928d09d6f306dbaf02f6f154000c01af011901000501af01c901001301af01e101010000060d0201010c071d0103020707060e00000014010103131b01050105070504040e26000a02940103cd1ae202bb13eaf5e4db0bf3ad899d06cea7a1c902ead9fc8d01d9cfcabb78f3a9af48c598e9189788a31883c4e515f9d283088196f707a8c68103b7aeb33f0009018801ac99020007018801e1df06dbaf02fa95080012018801cd010013018801d70101000005d3020003cf1ae402bb13f5f7d7e90bf9fb81bf06d1fd9da302eca3b18f01dac8b78979b6bb8548edbd8318a4bf811890f0d71685eaa10885d09d07acce8b03b9a2b101eafded018cfedb44d29321c8eb14928d09e79506dbaf02fbe7029cd301aae556d728d516a51a089107b703cf02db02bd02bb693f2d23150f09070503011105d20102018b00210101000100
      (by decide) ⟨210, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block124 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,true⟩,⟨347,1,true⟩],375,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_05Block123 (.nil))
      19 1618 0xd010413044910060218300805010a0f00070ed6010f0518470111072e1a08060802010e0f000c04d901cf020003000601980110a7a7f59d05000501930106fec7fbb1050005018e0103a1bb97b905000a018901018b93dd930500100184011285f0b50400320180011d01000601800113029301ce0104ad0230f5f7dfd702fb1a9002bb09e4b1c6ab05b7e2d1df02aa97febb01b2f4e5bd63b2d4e93bd1ccbf13f0c49513e0bda306cae9e10681fae703f9d98740000501930199fefb489f8128919d15ffed0883b907aacf02b6f3150009019301b5010008029301fb010013029301a70104000008af020009000601940110bdabdbb9050005018f01078880b9bd050005018a0103a5ef92a505000a018501018ccfdbb70500420180011c0100060180011302c201ae01049d0231b88392ab02ff1a9402bb09f1cdb6ef05bf8ec99302adaae8bf01b4e6bed964b8f8953ca294f3148bb1d113fb958706d3dcad068a8afb03ff849b40000506cd019bceff4980cd28c7b9169dc9088ea507aec502ba9715000801c2012cf102000702c20102ff02001302c201970104000038060103010209080a150f0b01010e14000605a2010902190901870706392115250c0d000d0cc3010883020004000601940110deb1b4e3050005018f0107969596cf050005018a0103acbd8ac705000a018501018ee9d8ed0500420180011c010018018001088201048902329b949ea903851a9a02bb0a85b79fd505ca90bca102b28787c501b7d184c36682ad973d9b81c114b3d5eb14a398dd06e1889f0696a399048784f902a0adb5018cfedb4a92ff2998e314928d089ec706dbaf02bf8d5b000801d5012dcb16a51805000501d5018501001201d50104810104000003020301015f133605151611000b05860107cf020004000601cd01118ab9819b0a9fef80dd07a98692e70f000501be0103b5a5809f05000a01b9010191e1d5b505001001b40112f3cac310c2ecd508000801ac010505830191dba103e3f5a703a6fc9102faaef302d9d3e513000507bf01a6a4bd028cebeb07000507bb01b0c98b030022018801270100060188011302b601ce010204050b052b07090423150a01010e05339fab83d1038d1aa202bb05d8e8ab8902b8acdbcd01bbb4b6fb688ef3ef3ebc92a914e9b0e314d8c8a506f2edb706a6c3c10491dba102a6a4bd018cfedb4bd6972a859b14928d08b49f06dbaf02c5d562001202a9018d01001302a901e70104000004144a1506321a020a06040311000b02a90106019c0111a0bce7b70aad8af1a107b2bed0f30f0005018d0103b9d8fb8b05000a01880101939dd3d9050010018301138bfaff10c2ecd50800327b011e0100067b011302ad01b70103df0233e1b6b6a503911aa602bb05e094a2bd02bbbfc5d101bda690976995979b3f8cdadd15849e9f14f3a08906fbe08306aed3d5049786b53b0008059f014cb7e32abbb714928d08bf8b06dbaf02c8f912000b01b201a51702000501b2019101001302a801db010300000101031143030930320c0a010c12000a02b8010601a00111ccc4b3ef0ac7c2d2a907c5afcd8b05eeec91a503c2c0f0e319000a018701019695d0a105001001820113bcdbf710c2ecd50800087a0105c0f9c704002a76011f0100187601078d0103c90234e5cd9bcd03991aae02bb02c1e599d901c189c2cf6ba1ddf340adebc515b9f99715a8cfd1078dc59b06bef3fd04a1dcdd0294fbff018cfedb4dfafb27c8c914928d08d4e306dbaf02cfc151000b01fc01af1602000501fc019901001302f701c601030000201f080203060402080000001c03010102010620050201050f0303011022000a02d8010601e9011283cdf3b50ae8c8abd307dcfce8a9068199fbe703cdc2e3f102c9d4a2e301c5e5e1d50199ebcbfb28001001c10113f9d58d10c2ecd508000801b90105c0f9c704af88cf03fedde903a6fc91038faadd02ece7cb02b6cbf302ae8fc3029bdee501eafded01baadc501aa9fa3018cfedb01858e9f79cd9964dac14feef948fb8f3e8f973cb6a738dfe14d001b7b012f0100187b0106df01010204043303090301103004050403011005368ae9da9f03a31ab802bb6df1b6a141f7a0c715fd8aed15ebab8b07a3e3d906d39caf04af88cf02ae8fc3018cfedb4feef928c4b314928d08eff106dbaf02d7db029cd301aae556d728d516f514089107b703a302db02bd02bb693f2d23150f09070503011103af01037f001d0101000100
      (by decide) ⟨187, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block125 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,true⟩,⟨347,2,false⟩],469,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      23 332 0x5040701020101050103010114100c1710130102141500085d01b3010005018d01a30203070163044c0f050c0a01020c0505a102030000059b1800050291010504010405020101010f0a0a0101081603010101120c0402011c000000010a09030301032203031e02071509011000002d00081e018d0201000018032349160e061e65071002030906011016000742010587020d04560c5d0f0101020a0a0502000004fd0201000005020603010901252404140207010102100000001f1402011c0503051c0201120e050e3b000a6501eb02020e5518241b09030d0404010c0504e902031400075401e90209060204030e071b0c01050202030e050200001201050302011b065805126c290d0b081000000006010401020101010106191e0802011207050301020116400009230104d1020008100104cb0201000004bf02010000010600811000290101000100
      (by decide) ⟨234, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block126 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,true⟩,⟨347,2,false⟩],411,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_05Block125 (.nil))
      22 363 0x6e70207020118390d02021519320c04070e0502000006070b030405041f270d01020c0724000b019e01dd0201020501010101011705060d030a0805100506db021a04040218080d080702030302030e0506d9020500000e020303030102040202291709022201103e00085801b7020f0203032e0307050a0101010c0506b51200056001af020e073102080401010a010a0506ab020a0503040101012801090a0101030303010112050400001f170d711b046b01040a0e0701010e370009019e01069b02010000068f0201000005fd0209031104021b0416080505f90203000006040917740114020e01970a2b00082d01e702080b01030f070518030510010c0505e302030000070c0308054304080f06010101010e2500083f01dd021609430716480c0704020a050200004c0d0107030101010201010c16031e06020319071400000005018a071c5c011c0d0c070a350009170105d7020100000106008105cd02010e00270101000100
      (by decide) ⟨205, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block127 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,true⟩,⟨347,2,false⟩],361,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_05Block126 (.nil))
      21 414 0x90b0301010203110e111201120c020510000601f9010a01190b5f0204020202012349091d140404120005018e010118000004000a3e01cf020a070501080f181802010a0509cd02040c0261451c0303060209020c0509c70205000001020108641b097e110103170a010e34000937010991020501020103290705040402020a010e05098b0203000009080401010403021f0520020202040c0b060101142e000a4401d902180302010201010101141304040102100601120508d5021a0401020302160b031802090c0508cf020500000c1006021412140d010a0c110c3a000a2001b902010000130604011211010d140302041407030115000a018b01088b02060b0a0305025e4a0c0604030c0508890239010502010202190f0a020a0205030310050887020500000a0d1501016e1e023831190c02030e3b00084901d70201020216014b1432260404030c0507d10203000007bf02050104110701990b11010406010c0507b9020300000e070104060326051706011309070102103f00091e010795020b04080218060e0f020704010c05078f02031500210101000100
      (by decide) ⟨180, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankSevenAnchor315component_05Block128 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,true⟩,⟨347,1,true⟩],349,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_05Block124 (.nil))
      15 1303 0x1205053f04041601022a1e020a0101020405121300062c01030101010102090e010c0404040209030b11000608c9010d18390f0e070101011832080e0d000705b6010106008104000b05d10110019e0106b7e0a9d70500050199010380b5be8f05000a019401018091ea85050010018f0110cf84f310c2ecd50800340187011f0100180187010bbd0105e3022d86a2a3e102dd19f202bb0f828bb6cb0981a0baad0580d992990292cae39d01a4e088ab5bc3cbdf36f5adb912a78f931298aaf506888ea705c581d103d1d5b102afeeb5019b9cbb42c3872fa29f1696ad07b28f06e0a9068c8f029ea50284857ad939a128f316a51a6f000501db01dd01001302f301de01030000070c15034104050826300e04040313000502f3010602ff01fb020003001001d70106c198e7e305000501d2010384e9b8fb05000a01cd010181cde8a905001001c80110e7b5af10c2ecd508000801c00105039a01d780c503aea4a3070005039a01d0b79f02b3ac9902ae8fc30b000501a801ef85f701eafded019d8097018fb6e1018cfedb13001e0198012801000601980113038e01fa0112010203010202020109070201020401060a060114052dc8add6b502e119f602bb0f988f9ce7098ebcaaf105888589cd0295ddcda101a6d1e1c75cc9ef8b37c5f5ed12c1fccf12b382d9069180f305cd91e503d780c50285d5d1018fb6e143a4d325b0e714bed707bcfb06ea9d02a1c9029cd301addf56d729af7c000802fb01e101001302fb01bd01040000173c0d17012e0b011a010109011200072401031005460304114d12070a000602ff010a041604430202011830160b0f010e0f001007c4011001b80106cfadc4f505000501b301038bb7b19d05000a01ae010183e7e5df05001001a901118bfe8910c2ecd508000801a10105c0f9c703df81a303b5ccb503a6fc9102d6939902b8c8ef02ae8fc31c0005018901f38e81030022018501250100180185010aa3010593022eabbee2b302e719fc02bb0fb994f69109a2a693d7059386fcdb029ab9eca701a9bca7b15e93a48d38bee2bb12eaa0e912db86af069eace505d9aa8303df81a3028a8ef70191eee744b78526829114eba107cd9d06f98b02a6bf60000801cd012a8916a51905000501cd01e701001201cd010591010300000405150201300f04020317490206060503031219000510010c092c04070f0522030d0a0b000601010a02b901c30200030006019c010fe59cc2c905000501970106e29ec18d05000501920103949fa6f505000a018d010186dfe2a705001001880111bcdf8110c2ecd50800320180011e0100060180011302b101c20104e5022fafd5c7db02ef1a8402bb09bcddf4df05a1deebc302a0dfc0af01ad9fd9e9609feae539dff3a3139ffbe11390b5f706b091fd05e9caab03e9d7cb029085ff01958eef45fa9d26eec915a6d907e2f5078cf302ad875a000901b1018101000802b101ef01001302b101e1010400000c0601020101011204010d060202010306060605141a0009029a01098502000400060194011086a29bf3050005018f0106f0b39e9f050005018a01039aed9f9705000a0185010188f9dfdd0500420180011c01001801800109840104cb023092e6d3d902f51a8a02bb09d0c7ddc505ace0ded102a5bbdfb501b08a9fd361e99fe73ad8dff113c89ffb13b8b9cd06bdbdef05f5e2c903f1d8a902ae8fc30197c6f5478ccf27bff315d3a307f397079be102b1fd029cd301aae556d72bdb16a518089107b702f502db02bd02bb693f2d23150f09070503011104c20104018400130101000100
      (by decide) ⟨174, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block129 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,2,false⟩,⟨347,1,true⟩],489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      24 346 0x59d02010000058f024203130206310605058d02030000060405010202060701010c182b1c010310000000040f25650106244d100f0618050239000a018d010587023b0305020101011e1202070a01050e0502000004fd02010000080b0227501c0c183c2e05200129000547010607040203060505012417050d06130302021213000a4301eb0204080803310506010404010201010e0504e902030000010a01090876022b422a05130c250005120159010d020221040819031f0203010e0f000a4401e902230801020101180a09050207070404011005020000021c71061707066c020d090309010e0000000b02010302030608021e06250910050739000b5201d1020100000106008104cb0201000004bf0201000033040501051a00050101011d0203010113050603010101050c07060501011e00000006030303013655434d062a1204010602102900090d0104b902010400270101000100
      (by decide) ⟨244, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block130 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,2,false⟩,⟨347,1,true⟩],433,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_05Block129 (.nil))
      21 347 0x6b10204150646040c3a2804050a0506ab024302030212040d0605080c0103010e05040000100c0804050f1804022002140a0333000801d701069d02000501bb018f0201000005fd020b1b03520e480905060201020c0505f91800053f01040101244d18200306650b090d0607100000000615700304140458291906010c20000a6e01e70207030e230705070304020a0505e3020300000513290201fe0a030906070a2000084601dd020d01010101070f0518030607040102021005020000120403060902150f2205100a07010e000000320202010603020203110c08271502060302123c000a5301d70201000006051863080408010543480617080e1400083701cf020100000f040c2469018b0b0d030f01020c0000001003050103010103021307050302120d030201032101162d0009280105b3020100000106008105a3020b01010118604102010403160c0505a102031f00250101000100
      (by decide) ⟨216, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block131 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,2,false⟩,⟨347,1,true⟩],373,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_05Block130 (.nil))
      23 499 0x9060b03040101012302051506020a05140412000803cf010993020e0405160205060e050b020202030e05098b0203000012236a041a0902680b11020b0c26000903a401054c01db020c020103010203090005019f010511030b0204030202021007180508d502040557040513370f0b070e020c0508cf020500000c0402020712032c0101020c1632000c1e01b90201000002060a25612b4c260412060204010e140009018d01088d020a0205040601300204040c0101010e0508890210070a111607090602030a0508872400053001d9020604020118010b18070402010c0507d7020201020101020201180110040201010902050603140507d10205000007c10212010203420711072f0d0e0702050801100507b9020300000a010a21044d1b121006422c07021901105b000901c7010795021105011a110106020702050301050e05078f0203000006e7020f08030416040808031702010c05020000080d0304020103011f040119060401040b0211010102164400075a0106df020b040204010a130d090201020e040401100506db02050603040106180f0809010407030101100506d90205000011050302081b01160b0a1d010c000000070d0501010301030207211a0403051e010112530007200101060081000006b702150102031108070c07170a0506b502031900250101000100
      (by decide) ⟨186, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block132 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,2,false⟩,⟨347,2,false⟩],457,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      31 456 0x5eb020315018b0501021a063e300e070d030e0502150007019901e102050403031c075939791601010c0505dd020300000d0c0606060506362b0203061c08010207091229000801be01dd02570a010502270b1104040202090f0801101300053301d302330e010201030c071124051b04010e0505cf0203000005b702330c020202071c031c0801020b0b04050301120502000005a7020701020101012d020116050120010e0505a502034900070a019f0201000001060081059102010000058b020d0304010808030416082606070a0b0310050200001205040b010501070102072401142d2d0802120000001c0305310184242701a506270f010c4c000901c80105810201000004ef020c1301092717030b050b030202011700064001ed02170402018d283c180f2207020101010e0504eb02250217151a04060e0904060103010e0504000004d5021e0203020b191d04050b0c0901020e0502000004cd02100503030202010201011c0809120701061b0401140504cb5a00051b01c3020208040202271d04030f090701020102100504c10203000004bd020119125c060a01246c18030104030101100504bb0204060f01840801900d0a010b01010c050443003b0101000100
      (by decide) ⟨228, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block133 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,2,false⟩,⟨347,2,false⟩],391,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_05Block132 (.nil))
      20 390 0x420b0e06050204120321330326060a011011000a2f01e102011a0c036204046f320b0b010c050711000501900124130204091026020518180102350e0f000902ca0107c90254020a06020201251902070614010b01100507c71700055d019d0261010429010e0c0a07060601040d0e05079702030000019508010202362502080614110101070102040201142e00053f0101050081000006ed0201000006e5020a010401331803390f261808024226121601120506df02030000070a051f03170701d901a52e010301010e3a00084701bd0204030a177002243c270902140a020201100506bb020404036b03090314023c230d02051704020112050400001c0a0402390206042f02031a03051201103f0007710106b702040202012401060f0403081808050e0506b51500051f01a1020a020501010101100c040423010e010a080301011405069d1a0005190195020b0c0406120e66040220403024010e0506930203000006830210020a02060201010907340301041e031005068102033100270101000100
      (by decide) ⟨195, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block134 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,2,false⟩,⟨347,2,false⟩],355,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_05Block133 (.nil))
      18 382 0xac3020100003102027f03210b0d196f38070227040101011219000a4d01df02070d2d03670227790a030a010c0509d5020300001a1304070103022d2606040c011202180404280008028f01060704241101922a01b10e02240c04010e11000b01b501099d020f040206080103192209020e0a0b01011005099302030000020c0f023101782c02266a1e0624022e0403122e000a018001e5021d08010502240201190b0c030f040201100508e3020d180b04036504021210034435130401100508dd0205000006220401071f381003110708020210013f0006018c010e0c0b0c010801242712020c02070419121100071a0107230111081c0101a001da02120611050202020112000017000c5801c302050307010104020201070f0d01190701020101021c07160508bf020300000d0202310301010191060a0e2401701a1e2a080201143600051601100a0c0c04070c5502010a0c0c1005021011000b22010895020b01020f0b03680b166e190d0a010e05088f02031700190101000100
      (by decide) ⟨177, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block135 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,2,false⟩,⟨347,1,true⟩],349,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_05Block131 (.nil))
      12 419 0x6060605010608180a060b05020202020a021205141500061b0108018d01061e6e0d031402010c0d000e01d501d302170130110103020e430e021008010e050bd1020c0b0b0d03070f040e090a050bcf02372500051f010302130612080e090e050bcb020502010301020401060d040d0104020103010402020d080218050bc9020109030101190304121701010c050bbf020b00000b7d0c0202110a0b6a03020b090a0401104f000601c20103070102240e08020a02080501160110100005220101030105010401020201010404250108060501050d070f04020202031c1d000512015b010508081d021d09180a010c0d001101ba010b8f021f0502040602080b0320060404030e050b81020300000ab50206040102020a220204020f080c050aaf0208100412040e04040206040806010e050aa9021f360f031203331a0701060403020e050aa702070000264c1b0424551c0312030c010c630009460109d102254007162f0a120e040402010c0509cf02060407010201011a0701080802170e0509cd02090301010201010a1012040b010d0101100509c702073d00110101000100
      (by decide) ⟨174, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankSevenAnchor315component_05Block136 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,true⟩,⟨347,1,false⟩],349,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_05Block128 (.cons fangRankSevenAnchor315component_05Block127 (.nil)))
      14 381 0x245b08020402021a01542a0a020d03011000000070050601274210290309030303010e230007470102033669031014461c0a021101050a0210000601ea01030d15010101905913130d04010d000601c10105040606010103010503101e0c0204070510020e02011617001201bd01cf020502060206020218060807010101020a0204040314050bcb020804040101010102010101190606020a020202080a0116050bc90209060e4d02010101164a020a0105060110050bbf0207000013190b61060401190b57011301080b0106040601146300051e011704040104030102010102020202120b0702080c0e042003181900051201112f612f53061104120509030c0d000516011f010703190803120c040f01080403081011000501010e64010b8b020302021106013a0b0201020f5d06020310050b81020300000ab1021302040212071206040206020601010310050aaf023712182c0c0e050312010a050aa902480a050202020c0e45040a030b010e050aa7020756000d0101000100
      (by decide) ⟨174, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block137 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,false⟩],349,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_05Block121 (.cons fangRankSevenAnchor315component_05Block113 (.cons fangRankSevenAnchor315component_05Block109 (.cons fangRankSevenAnchor315component_05Block120 (.cons fangRankSevenAnchor315component_05Block119 (.nil))))))
      15 769 0x290202102202010101970a012b0b36740b01031d031416000a7501fd02051711015a08020207180203074428021a02060114050af7020300003b01a20604020203257c240d08060a010112060a01143400063b01100b01050902240a08141e020c09012201121200064a014201741f0804360201a3022202060501020101011415000e5301a7020206020b030204022301040e1f0f0202040112050a9b021900080692010602e0010201010204160e09090606040c000702cc0107036114054406060a070a0b000d02e6010adb0200040010019c0106c5ffc095050005019701038788a6bd05000a0192010182adb7bf050010018d0110e7b5af10cf84f30800320185011e01000601850113039f01da0105b3022de9fcc19302e119fe02bb0fa3a9c0b1099598f3b7058be395bb0297aac08701a7ccd9d15d8e95ad37eef39b12cfd18912c0cc8f0695c48505cd91e503d9dc83028796d7018fb6e143d6a525ccb114bed707c2bd06ea9d02a1c9029ea501addf56d729af69000803bc01e101001303bc01ad010400001841040201172b0e120b080102011300062a011006040202160208060602020d010605101100051401080604020101012d02040a0603040e0f00100381011001f30106d49ed6d305000501ee01038ddb8eeb05000a01e9010184c984f905001001e401118bfe8910cf84f308000801dc0105c581d103e1e2d503b5ccb503a9b49702d88fcf02b8c8ef02afeeb51c000501c401f38e8101ecab9b01a0cbc70191eee7018de6dd72dac56898a565a4e744e9c33ec1e33ce2f135c3ed28001b01a2012e01001801a2010a87020005070102010102010202010203010702010204020202010205060102011e052ecdd6dec502e71a8402bb0fc4c7ca9709a991acc10596ed98dd029c8a9cf101aab9aaf75ed8defb38e8b8fd12f892ff12e8eda906a2f9e305d9aa8303e1e2d5028bd3a10191eee744e9c3269e9714eba107d2eb06f98b02a6bf029ea501abe356d72a8916a519089707b702e702dd02bd02bb693f2d23150f09070503011105830103019f000f0101000100
      (by decide) ⟨174, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_05Block138 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,false⟩],339,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_05Block137 (.cons fangRankSevenAnchor315component_05Block136 (.cons fangRankSevenAnchor315component_05Block135 (.cons fangRankSevenAnchor315component_05Block134 (.nil)))))
      16 327 0x60b451d0a4a1f0301a4312714060c1804021200071a01031a2f01960c0a04020e018f3b01020d1d0204051215000e01b001e50204047d040708292242040121120802061200051701db020d0d04000501dd0101050903162103021c060112050bd5020500001a0c02040b01050604031e050e0102250b040202060c1204040404011c30000520010f04070104010b010403010402011a0b4202020412060c0606051a1b00051901120703017d080c060a0101901e1814180c0c051214000515010e457d2136030101a21f010c0901010e0011001078010b9f02080a4941020202012d1841032d160206020312050b99021f0b065f0707025e300216010b010e050b95022a08020d011f090219030202020206070111050114050b9302104700051601010202020201010220020e140101020f0902020402011c050b8f02091c000f0101000100
      (by decide) ⟨169, rfl⟩ (by decide +kernel)
end

theorem fangRankSevenAnchor315component_05_closed : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,false⟩],339,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  fangRankSevenAnchor315component_05Block138

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem proofOfStep : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H1_R1_H2_R1.H3 := by
  change rawFangClosedBelow [(3, 2, true), (5, 1, true), (7, 1, true), (317, 1, false)] 339 3 (10 ^ 21)
  exact box_closedBelow_iff_raw.mp fangRankSevenAnchor315component_05_closed

end FangRankSevenLeafE4D8E1DB88774BD3

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H1_R1_H2_R1.H3 :=
  FangRankSevenLeafE4D8E1DB88774BD3.proofOfStep
