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

namespace FangRankSevenLeaf6C0C290AB2876AF9

open FangRankSevenSharedAF064F3CEFE1B891.OddWeirdSubproblems

namespace OddWeirdSubproblems

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankSevenAnchor315component_07Block0 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,false⟩],459,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      10 230 0x50a01eb020100000106008103e702010d000b2401020403500f0108103711090e01010e0f00051e01e5020103000b019701e90203051d170e0402080805020d000e019101080402193902010b193b0d0b010a01021000000006030204020302181101011f000528010c010402010202021809000a4501e7020e0401020b011c0207030a0503df1000055701350206020643050101020e0503d302051000051d010302133502310f0a0809000b4501080a01091601e3020100000500090a01010100061f0103e102020400050101010d30010129170e0301100503df020310000f0101000100
      (by decide) ⟨229, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block1 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,2,false⟩,⟨449,1,false⟩],451,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      15 314 0x481020104000501a40101000003f9020d090807192202010f06060807030101160005019e0103f502090406020201210351021801157704190b0112050200000c01060b330188361d5a36120c0112040d062c000501f7014f06010302030102010101010201022711250604013d1617001801dd010a6901ff021a01010d0209110501010503050304020201120503fd0203000003fb0202010204020203184807292e0209030d10050200004301020109020e0c1f03010409190e00000004020302040203040201020303011801010b1a07020d1504185f000a3801f7020100004d070d0104030101251e040101091b01100000000f01020202010201012003010121020113100101142e000a2401f302010000170b02020101170917018e120201a12314350101121a00090d0103e702010400150101000100
      (by decide) ⟨225, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block2 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,false⟩],451,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_07Block0 (.nil))
      14 430 0x3f102010400085a010106008103eb020108000d4001f102010300053a0104010b0d5d04381002070f010c0d000742010202020005420112020711040c0404040202120502000010000d4201ef02010300053c0102030201021e01454b24020602030e0502000003e9023e17000501e701020313040111020201011002060214050200000014000a019c01ed02080300050c010208030102030402010301020b010101020201011a0503eb02081308020201080501030a0503e7020804010101060a010902020308010404100503df023a0103133801030202010a0503d30202011129040c072f060407010c050a5b00051a01030103011447010201010c08052f19160101011600000003020102020402031c0f0203040b08010501122a000a7901eb0201010101300d03050a2e030503050301100503e702260103010201010110090501010302042700062401160503df02080503250803062f0b0907010c0503d3020700003603010101031f00070101010d09020111010301011a180000000201070101601701520c02010c1c00091c0103e7022602070a0708080907010a0503df02031300130101000100
      (by decide) ⟨225, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block3 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,true⟩,⟨443,1,false⟩],445,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      17 750 0x491020104000501d80101000004810500051b01ff020f0219470201123630010a0503fd020312000504d60101000003ed020901271403010e0101010711000503f6011a05d701048f020003c1139702b90ecea2fbdd088f859a8903bda6e6cd028b97a3fb0194b7ccef5987e1a91df099d91dd7f5e3158dfce309faddf30784d4a104a2a89f02ac9c8b01b1dcdf54fddd2af1dd19ddeb0c91fb0682a302f0a90280e1019ded55cb34cf18c70c9d1a07ab03c16c00137f018e010200000485020003c9139f02b908a1c6eed103c59eafb5028ff8cfd301978a8fe75ad2eff11eb4aba11e9bcffb15be8efb0a91b98b0794daa904ac869702b1c8e301b1dcdf56bfc52bd3c519b1e90cadd30682a302f6f10280e101a0d555cb35c718ff6500067c01c90100127c010484010200000003cd13a302b908aae7d8f503c99a93e90292a9a5bf0198b3b1a35bb8b7951ed6b4851ebdbd8715d698870a9ce6d7079cddad04b0f59302b49f8f01b1dcdf57a0b92c84b919b1e90cbbbf0682a302fa950280e101a28955cb3683199b0c9d1907ab03cd03bb02bb02b9693f2d23150f09070503011003ff010100000b08040185000501ef0143040b0304010706010101031400000033500d1e04412b050a070a00001d000a01ff01fd0236091f1602030d01080503f702010203050632033018090a0503f302060c072811340b0101052800056b01eb020f01250b061a250407010c000501d20122020201030500050183010e0e0202010c01010102140503df020c010101031400053f010c0409020201010105020208160503d3020d000003f9020201011b051d0221201c02030c0503f70202112805020a3708040301010c0503f3020b3a000529010d0c0601030204040103100503eb0208030203091001010208030401040e0503e7020a01010201010101010a060105040501040204040301160503df020b00000103020101011d065a0212110b47370809040402145500091c0103eb02170122030403010101020a0503e702031300190101000100
      (by decide) ⟨222, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block4 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,false⟩],445,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_07Block2 (.cons fangRankSevenAnchor315component_07Block1 (.nil)))
      13 605 0x100307040102010125021404010803022201120000000203010101030301090670070605245733030202142b000b5201052001f9020501021f30070a0403183c0420010e050200000106008103f702011d000503dd01010100100492010204020701010603032f091f0f090e000b01ad01fd020003c913a502b908aff0a3a303cbb08f8f0293d0898901999085855bf083831ee987931ed0818115be8efb0aa382b10794daa904b3ca9502b1c8e301b7abd557d5bf2bd3c51a98c30cc3890682a302f6f10280e101a0d555cb35c718ff0c9d1907ab03c903c102bb02b9693f2d23150f09070503011003fc01020000030105010404012f012b01030118182b053112000000060305163e0a154d0a01070501010e01a3000902c60103f7020e010500064d011b01000501cd010302020005160104160503f3020407000501a4010b0201020a0201010202010502020404160503eb02241600050b01020c020203070201010201090901140503e71200072a0108082508020109340c08100503df0206200904020110290601050301081d00050187010d02030102010101070108090401010105040401020116050c000003f5021b010101010905030b020101010503050301120503f3020703010202010d0309020203070701024500055801010301020c0402611903010101020e0f00055601061d0110012502080602250c0811120503df02050b0516020308031800050101010e0503d3020b000003f1020903010101010603050e010101011101100503eb020d0b28080f011e17020801010c0503e702010a05260b011010131e0a0503df02074200170101000100
      (by decide) ⟨222, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block5 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,true⟩,⟨439,1,true⟩],441,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      16 898 0x1040515033e070b033d0c250c0000000a02011504300c0a0101183e0a190e1f000b02c201bb1db202b90ea4cf9dbb07f7f390af03b3b1abcb02859dcdad019190b9995789ef8f1d9b83df1d83a58514e9ef9109deabf506f8cfdb049692e902a89ac97ef98d538bbb2aa8af1994bd0befad0682a302ebb30280e1019bdf55cb24d7189d5f0006018401bb0100130184019d01000502c30195020003c11db802b90ebdb1b1c10885d4a9dd03b9a491f10288e2bdf701938c85fb58a0e9fd1dcdd5ed1db5cdff158dfce309ef9ccf0784d4a1049db0eb02ac9c8b01b08fab549bc12af1dd1994bd0c83f70682a302f0a90280e1019ded5e000501bf01c701000601bf01c101001301bf0194010200000318380d0216033c130309060c0000000402030302173415066d04020c2200071601040c02010f05106b493b0c0114110e00000012000a03c001c91dc002b90edeb4a1c9089880cbc503c192c4f9028dbea9af0195dbc1d359ea8de51e9198d51df8d9f715be8efb0a85ddc70794daa904a783c302b1c8e301b08fab55dbc92bd3c51994bd0c9faf0682a302f6f10280e101a0d555cb33b918ff196100057f01c90100137f0189010100000485020003cd1dc402b908a196dcb903c589debd028fec9f8b0197839fbf5acedfd91eb2fa891e9a9ff315d698870a90fe83079cddad04abecef02b49f8f01b08fab56bbcd2c84b91994bd0cad8b0682a302fa950280e101a28955cb33b9199b180aa507ab03cd03b702bb02b9693f2d23150f0907050301110484010200000483020e0801030616010903020191000501e101fd021001010d0c040201050901020c0503f70227030102020614020202010705020102100503f30227010201012d00050b0105010105040500050e010909160503eb02010102010b00057a010f260207010110101519010101160503e70206010104082e470806011c0007019a01020e022604040a080135030103050e0503d3020f000006040301193c09451911060302020e00000014020303010114071005120501010e370009018c0103fd024906032313010908080503f702180201010101010e0c06010f01010e0503f302020303320e10280f0105032e00063d011201020c070306020202010407020103100503e7020b070102030815030d0201010c0503df020b000003ef021502050b0e050102040304010c0503eb0203010202040804012f010c450c0503e702054f001b0101000100
      (by decide) ⟨220, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block6 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,2,false⟩,⟨439,2,false⟩],441,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      20 187 0x106008104a106000506019901000524018d020100001b010f090101240105422005020d0201101600074901048902000506018702010000048102010000010f040a01011130030301a21b1b5a3f2e111d00053f01080203030402030b010b0301012a010b31030206200b03041819000a4101f30201000009010c05090627018f0a092f06015a690f06011200000022090b01030301020201020211140d030101052b0301010124131a3700090d0103eb020104001f0101000100
      (by decide) ⟨220, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block7 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,2,false⟩,⟨439,1,false⟩],441,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_07Block6 (.nil))
      21 176 0x4a1020a0101020102040501010a06051b0801010a0401170005530104970200052b018d020504050c0e4848180a0d01010c05048b02150a01111d010604070204030c0504000004870201000004850201000003ff0202010301020301030101010c2102010a0c01010214050200000d01010a053701881b2213010189191c0712015f000c2201f30201000047011f0201010114221b1a011f050a050301121800090d0103eb02010400210101000100
      (by decide) ⟨220, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankSevenAnchor315component_07Block8 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,false⟩],441,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_07Block4 (.cons fangRankSevenAnchor315component_07Block3 (.nil)))
      17 113 0x4930200081601048902000506018301000a3801010600810400074d01ef02010300185c0104910200050601870201000004810700051f01ff020902070e03150a020601040202010e0503fd0203000003fb0201000003ed020b0e250d0108010c03010a0503eb020331001f0101000100
      (by decide) ⟨220, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block9 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,true⟩,⟨433,1,true⟩],435,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      20 1060 0x90202020104050c2f0b02010c0d000805db01ad020003b71d9602b90dfbabd1b107e0fbe68d03a9c7abe101ffaae787018ded8ecb558ea2ad1cc6d09d1cafb68f14d1e68509c29adf06f0ccd70490ae8102a5c49d7de6b1519bb129f7bb18e8bb0bcd870682a302e88f0280e1019aab5d000501840181010006018401b7010013018401ac01000505d701a7020003bb1d9a02b90e8bd0988d07ea81f0f903adb7d4fd0281d4cccb018f92c6ff55f1c4991ce7f6c91cd0c1b314e9ef9109cda7c306f8cfdb0495969d02a89ac901addb9d51fa8d2aa8af18e8bb0bdacb0682a302ebb30280e1019bdf55cb32df189d64000601af01bb01001301af01a601020000030504020d3c6a040a0216010c00000003020402030202010c0c1302010111040201010114002b000a05bf01c11da002b90ea487829707f7cb819b03b3a092e7028593a4f101918adbcd5786b6fb1d99f08b1d8292a9158dfce309ddfad90784d4a1049cb2c702ac9c8b01addb9d5388972af1dd18e8bb0beef10682a302f0a90280e1019ded5a0005018401c7010006018401c10100130184019d010100000493020003c91da802b90ec4d08fcf0889d796f303bb80e59f0289e6eff90193d5ccb558ccfad31ddcbce31dc4a8f115be8efb09f494a10794daa904a682ff02b1c8e301addb9d54c5cf2bd3c518e8bb0c89f90682a302f6f10280e101a0d555cb33ad18ff6a0006018101c901001301810192010200000003cd1dac02b90ed4f4d6ab0892dda1df03bef18ebb028c90d5bd0194fb84e959b09cbf1dfde38f1de5b49515d6988709ffa185079cddad04aaeb9b02b49f8f450005019f01a4ab2c84b918e8bb0c97bd0682a302fa95110005019f0189010005019f019b19020005019f01cd010013019f018d010100001202070204020201250d0c0102060101021009060202161c0009029a01048b020003cf1dae02b90897a0a79503c0e9a389028da5c89f0195cde18359e1edb51e8eb6a51df5f9e715e29ccd0a84e7b707a0deef04ad9fa902b5caa501addb9d55d3d92c9cf318e8bb0c9e9f0682a302fbe70280e101a2e355cb33ad19a9180a9307ab03cf03b102bb02b9693f2d23150f090705030111048a0102000004850201060a050802030f080503fd02020c072602341408010501020c0503f7020c01a1000601a101080105040601060306090005018c01f30210250b0f190b0d0609020a0d000501ab013906040a3f010101020a0503e702060a0107090209020101010709010e0503df020d00000105010101020101031305019b190601061000000004020102010202173b0c164c0c070204104a0009610103f7020b320201050a3103010d0a0503f3021200052f0109072701080d23100c0201010c00062e01010301020a02360a071c24010c0503e70207000003ef020401010101011024080301050b10200d0301120503eb02032f00230101000100
      (by decide) ⟨217, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block10 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,2,false⟩,⟨433,2,false⟩],435,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      21 143 0x51001b10100051001ab02010300064c0104a302000506019701000506019102010000048f0201000026480a1b180905100c0301020c0000003b030201020702030209010606010337081d111212030c04183400072e0101060081000004890201000003fb02010000121a020201010101030b2828060b0d180c030201142700070b0103f302010400230101000100
      (by decide) ⟨217, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block11 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,2,false⟩,⟨433,1,false⟩],435,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_07Block10 (.nil))
      20 169 0x4af0237060206000801010110060111020202010109080403011a0504ad0203000004a91900051e01a1020e0101020102130812030803010b04011005020000049519000506018f02010000048d021e4002061051050c030201020c05048b0203000007020604050606044702040f0f011b170204122f00092f0104890201000003fb0207030102020108100b060501010503010d010101140502000003f102012600250101000100
      (by decide) ⟨217, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block12 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,false⟩],435,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_07Block8 (.cons fangRankSevenAnchor315component_07Block7 (.cons fangRankSevenAnchor315component_07Block5 (.nil))))
      19 155 0x49f020102040216034104010c0e3e0a0c0a03101400055201950100055201040602020116560d05120d160169032401120000000201050102122b0b0f0a060301020e2400095501048b020a0201050101010202190e020102020305070802021800062a0104870201000004830201000003ff0202010203020102130302100501020711010102020101160502000003f102012e00230101000100
      (by decide) ⟨217, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block13 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,true⟩,⟨431,2,false⟩],433,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      23 218 0x1d0401020401030103090005190124081304010301130b0401021a00000018030302010201010101090603121909020210131425000901a40104bb0200090a01b10100090a01ab0201030006460104a302000506019701000506019102010000048f020100002d020707020404111421030704070d0301021200000002030f621e040220700420010c2e0007420101060081000004890201000003fb02010000060428490b19244d1f0c0605070301010123000516010706050303010123016b0e1601480b2b1201121300090d0103f302010400250101000100
      (by decide) ⟨216, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block14 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,2,false⟩,⟨431,1,true⟩],433,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      21 313 0x4bd02220601040a111203010205030c020201100504bb020300000b0c080201010101010c1623030217060402120000001306010501022303091009020e090c021042000a5c01b3020100000a01010701010c19690308045a1e240d101600083e01ad020100005308050201040401200c1a0207050415100000001103020402030501030201020201180a02130b010202010b16041a34000a4301a3010005060199010005060193020100000491020100000e01040608010209181c0b1602070303100000000503082453051503018d180c010c2d00093f01048b0203084f650c05080901020a0504890203000021020202040524370702050101020e000000080301011f05600b010b195b05310e360009260103fd0201000003f50209040313350d03080b0d400818010e0503f302031d00250101000100
      (by decide) ⟨216, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block15 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,true⟩,⟨431,1,false⟩],433,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_07Block13 (.nil))
      21 1145 0x22030d07220f02020102101002010e0f000a07c001bb020003b11d8802b916eccef19f0ddae2c3f907ceefd0b503a1e6d9a901fad79bff018ba29de353c7ded51c8483c51bed9fc714add8b309ac819706e4c891048991d702a1c2db7c8aa74fddf929ae8d18d9e50bb1ff0682a302e3995c00050183018755cb24d717d71a080005018301b1010013018301ba0102000004b1020003b71d8e02b90df38af5af07dcb0ddd303a7cbdeff01fe93ec99018d999fd554dbf9b31cb5dfc31c9ed39114d1e68509bccac106f0ccd70490ae8102a5c49d7de6b150ebaf29f7bb18d9e50bc6990682a302e88f0280e1019aab63000501810181010006018101b7010013018101b0010006028501bb1d9202b90e83a5ebd307e5b1bbe703abb9e2e30280bca1d5018ebdf6a155bee0c71cd6f2971cbfcaed14e9ef9109c7d0dd06f8cfdb0495969d02a89ac901acf4c351c9d32aa8af18d9e50bd3d50682a302ebb30280e1019bdf5a00050184019d010006018401bb010013018401a9010005028501a1020003c11d9802b90e9bce9d8907f2f2c98503b19ee8b90283f8f1ef0190b4f89356d2fba51d88ce951cf0feb7158dfce309d89a870784d4a1049cb2c702ac9c8b01acf4c352d7892af1dd18d9e50be7ef0682a302f0a90280e1019ded55cb32c118c7640006018101c1010013018101a0010006028501c91da002b90ebc8489d10884f485ad03b8faf0810288c9dce70192fea5ab5898c9cd1dcaf3bd1db2edef15be8efb09eea6bf0794daa904a682ff02b1c8e33e000501840193d12bd3c518d9e50c82e70682a302f6f10280e101a0d555cb33ad18ff1d0006018401c901001301840195010100000491020003cd1da402b90ecc9efff5088df4e3c103bce8f3e5028af292a30194a2fbf758fbb0e11dec86911dd3e5cb15d6988709f9acdb079cddad04aaeb9b02b49f8f01acf4c354f1f52c84b918d9e50c90a30682a302fa955e0005018101890100050181019b010006018101cd01001301810190010200000003cf1da602b90ed4acbb870892b592cb03bedff5d7028c86ad810194f5a79d59ace4ab1dfccfbb1de4a1b915e29ccd09feefe907a0deef04ad9fa902b5caa501acf4c355a1872c9cf318d9e50c97810682a302fbe70280e101a2e355cb33ad19a9190a8d07ab03cf03af02bb02b9693f2d23150f090705030111048d010100000302020402020203018e00050190010102020202180413090206040202120d0401012014000901f0010489022607030f01290c0505020a0503fd02071300055c01010111050301070b0204100503f702040101010404070205040201010101011001120503f30204040302010101090a02040f05020101100503eb020104010101010f250510370801084900056701061001020502010102010203040101010301020c02010103011c0503df020d000003fb0203043908073e040601010a0503f702020102030d03402305190a0503f302070e14020301060702030a0503eb0206030d03230d07080130050109020e0503e70209000003f1021803020101080801030a030808010e0503eb02037b00270101000100
      (by decide) ⟨216, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankSevenAnchor315component_07Block16 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,false⟩,⟨431,1,false⟩],433,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_07Block15 (.cons fangRankSevenAnchor315component_07Block14 (.nil)))
      22 163 0x106008104bf0600054f01b502170701820e235a1302080409010c010e1200053201af02100201020808030c17011108041011030701120504ad0203000004a502050908180c024e01a40f0519022c00054401049902000506019501000506019102010000048d0201020501020701040101022710090814070404010202161f00051401ff021005062463091102103d391c0c0502000003f502011700290101000100
      (by decide) ⟨216, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block17 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,true⟩,⟨421,1,true⟩],433,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      22 1409 0x4cd020003b11ce002b916a8e19ff50db287939307b8a0b5a703988df2a301f4eede95018884d0e151cfca871bb0e3d71b9ac3ad14add8b30990a19d06e4c891048991d702a1c2db01a6f2bb4df19329ae8d1890b70b90950682a302e3995e000501cc018755cb31ab17d707000601cc01b101001301cc01cc0102000018020103090005098301130401010c060202010805070203011800000003020302020202010201020106030202020101030802030204020303100406012034000b01ba01b71ce602b916d0ac9a930dc9e7a9a507c5b9b3b1039de1df9501f8a185f30189f5f58752e0acd11be1ac811bcae49b14d1e68509a0b9ab06f0ccd70490ae8102a5c49d01a99abd4efba529f7bb1890b70ba3f30682a302e88f0280e1019aab5f000501ba018101000601ba01b701001301ba01c101010000050103010501030c000507b20113050e010201010301010804030405011c000000240705180315031202020a1f000b01a301bb1cea02b916eade96a70dd9d28db107ce9fb28d03a1c4a7e101fac2cb87018b96e2cb53c0eead1c81dc9d1beafa8f14e9ef9109ab9edf06f8cfdb0495969d02a89ac901aadfe94fd7b12aa8af1890b70bb1870682a302ebb30280e1019bdf5f0005019e019d1a020005019e01bb010013019e01bb0101000004010501020201820d01093f412802010110000019000b03ab01c11cf002b90df1b2a3c307dbb8b09703a79894d301fdf4f2e5018d8886f154d1d0f71cb2a4c71c9b9afd158dfce309bbb6ed0784d4a1049cb2c702ac9c8b01a8f38150e1c32af1dd1890b70bc4e50682a302f0a90280e1019ded55cb31ab18c7600006018101c1010013018101b1010006018101c91cf802b90e9187ebdb07ed84adcf03aedda5eb0282b7fd8d018fc9e1f95692d4af1cf384ff1cdbc6e515be8efb09d181d50794daa904a682ff02b1c8e301b092c35299db2bd3c51a98c30bdf8d088c8702f6f102d9ad01a0d555cb33ad18ff600006018101c9010013018101a501000602aa01cd1cfc02b90ea0f2cfe707f5eaacab03b2bfeeb70284d9c2a10190eacfbd56f3968b1d93b59b1cfbdcd915d6988709dbe789079cddad04aaeb9b02b49f8f01b1d7ef52f5e72c84b91ab5ef0beca1088c8702fa9554000501a9018901000501a9019b01000601a901cd01001301a9019f01010000060405010434010b0403010301020e000000040c184407153024080301010c24000a04940103cf1cfe02b90ea8e881ed07fa9dabd903b4b192dd0285eaa4eb0191bb869f57a3b6f91da3cda91d8be7d315e29ccd09e199e307a0deef04ad9fa902b5caa501b2bac553a3ed2c9cf31ac4c50bf2eb088c8702fbe702d9ad01a2e35b00057d01a9190200057d01cf0100137d019d010100000003d31d8202b90eb8d2e5f9088383aab503b893dba902888be9ff0192dbf3e35883f8d51dc3fdc51dabfdc713e5bd8f09ebff9704b287c502e9f6b901b3fff153fff92ccde71ae1f10bffff088c8702ff8b02d9ad01a49755cb33ad19c51809ef07ab03d303a502bb02b9693f2d23150f09070503011104970101000010070501030101010d050715010101160201120195000701fa010489022804010101090402010504010302110005250101140503fd02060208000911010601030102020501010102010c0005170109060102200503f702160103010206120402010101010107180005018901140503f30206030b040129060d042017021100057801eb020304030102030a05010e010103020408100503e7020b000003ff020103010211020b05060307010c0503fd02010101040a033010281008010c0503f702040601010907300f011e091a0c0503f3020b340507010305240b0910010c0503eb0209000003fb020b030102070c0f010302030107010e0503f70203030a28052b2801080503f30205018800290101000100
      (by decide) ⟨216, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block18 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,2,false⟩,⟨421,2,false⟩],423,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      29 219 0x56c01d50100053d01d302090e0c01062813060a0d020804010e0504d10203000004c71a00057a010105050c0921018a4e01c4020c04030e10000701950104c10200050601b70100050601ab0100052d01a502080901012448071706150f6c0e170e0504a302031600070a01a10201000001060081049d02010000048d02030413011e066c040c0185130802030e0502000004830201000003ff020100001c0a020405063f1406020e03060c060c07050401010116000000150a01300601a1171907691a041b0b2804105e00090d0103f702010400310101000100
      (by decide) ⟨211, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block19 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,2,false⟩,⟨421,1,false⟩],423,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_07Block18 (.nil))
      25 300 0x4d3020719410715034806030708010c0504d1020300002104030101101c191902060301030e2600087f01d10100057f01c5021101020107180d050402050405090101101300051c01bf020502010301010104071602061001070305090101141700056501b5020a010102060005310107018f0110080d012201160504b30a0005019001a9020100003705010203030101061d01011e0301011f0102010102161c00085101a30201000004a1023703010204041b060b0401010a05020701011205020000049b02010000020505120191103d3216020a010c000000090302010402020211080304716c4801104700093d01048b020f06050006010101071014040a0f01100504890203000004830201000003ff02015502080e53070809010a0503fd020329002f0101000100
      (by decide) ⟨211, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block20 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,false⟩,⟨421,1,false⟩],423,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_07Block19 (.cons fangRankSevenAnchor315component_07Block17 (.nil)))
      26 393 0x4d30207020201011207470b5616030c0504d113000501bd01cf0100056e01c302010a01010c0c41074804140d0b011000067a01bd021205010406000601830117010112020500057a010a0503051805020000060103010407010402041712140104081305040603031600000007010604180c501c08120a7e11020e0000340008019f01b30100050601a70100050601a102010000049f02030201010102021b481304300f230e0502000004991d00082701048b0201020102010101010102031f19040803010112050489020300000481020100000106008103fd02012b002401010a01a5010b04183a0e0a3e090d0c0c030c0d0007018e0104d1020003af1cde02b9169bc8a1eb0daa91e18d07b3edb5f903969ccdfd01f3ddfbcb0187b499ff519fa9991ba0cbc91b8ab8b314a1d3ed098aeec306e0c6cf0486ddc902a097c501a68fe54dc38d2995d31890b70b89cb0682a302e1c70280e1019a8755cb31ab17c91a09ef07ab03af03a502bb02b9693f2d23150f09070503011104d00102018700090101000100
      (by decide) ⟨211, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block21 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,true⟩,⟨419,1,true⟩],431,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      28 1474 0x4d5020003af1cd602b9168e8794cd0da284a5fb07afad86ef0394a5cc8b01f2c9e0ed0186e1eed950edf5cf1b90829f1af9fcc514a1d3ed0985abb506e0c6cf0486ddc902a097c501a5aae34d93fb2995d31881e10b82ed0682a302e1c75e000b019d01c9010006019d01af010013019d01d4010200000604030101090f17130204010c12000808f601d1020003b11cd802b9169b988fd30da9f4efe507b3ddaff1039695ddd501f3d9ebb30187b1f4c7519df9911ba090c11b89fddb14add8b3098adaeb06e4c891048991d702a1c2db01a68cfd4dc1e529ae8d1881e10b89b30682a302e3995d00050186018755cb318d17d7070006018601b1010013018601d0010006028f01b71cde02b916c2cb80e50dc1c6cda307c0eeaaf7039be692b301f78a8b850189a2869152ae83d71bd0bba71bba819d14d1e685099ae98d06f0ccd70490ae8102a5c49d01a8b3cb4ecba329f7bb1881e10b9d850682a302e88f0280e1019aab5f000501890181010006018901b7010013018901c5010005028a01bf020003bb1ce202b916dcecf6f10dd1a7e0f707c9cefcfb039fc6b5c701f9aaa091018ac291ed538e8adb1bf0d7eb1bda83c914e9ef9109a5c7f906f8cfdb0495969d02a89ac901a9f7ff4fa6f72aa8af1881e10baa910682a302ebb30280e1019bdf6300050181019d1a020005018101bb010013018101be01000604b501c11ce802b90de8f9beb507d6dff88103a596eaa501fcdabfe3018cb2a3b7549e95a11ca182d11c8a878b158dfce309b5d69b0784d4a1049cb2c702ac9c8b01ac9ecd50b0b52af1dd1881e10bbde30682a302f0a90280e1019ded55cb318d18c7600006018401c1010013018401b501000502b001a9020003c91cf002b90e88bbe5dd07e8a19c8903acd7b0cd02819ae9fb018ef2baef55dea3a91ce1bbd91cca8be315be8efb09cb93f30794daa904a682ff02b1c8e301afa7b551e7dd2bd3c51a98c30bd7fb08879102f6f102d7db01a0d555cb33ad18ff64000601ac01c901001301ac01a80102000003010402160401019a180206010513000505d70102010101010157090b40270302020e0010000a05c401cd1cf402b90e989cf9b107f181ee8d03b0b7d3e10283baff87019092c6cb56beaaad1d81d89d1cea8e8f15d6988709d5f2df079cddad04aaeb9b02b49f8f01b0ebe952c3b12c84b91ab5ef0be58708879102fa95540005018401890100050184019b010006018401cd010013018401a30101000004a1020003cf1cf602b90ea08dc39b07f5b2978f03b2a7e5ab0284cb89cd0190e2ccb956eeadef1d91e6bf1cfa8fa515e29ccd09dba29507a0deef04ad9fa902b5caa501b1ce8352f19b2c9cf31ac4c50bebcd08879102fbe702d7db01a2e36400057d01a9190200057d01cf0100137d01a0010200000003d31cfa02b90eafeed6ef07fe92e99303b68888bf0286eb9ed9019282d89557ceb4f31db283831d9a91d113d9b8c909e6818104b287c502e89aaf01b392b753ccef2ccde71ae1f10bf8d908879102ff8b02d7db01a49755cb33ad19c51809e907ab03d303a302bb02b9693f2d23150f090705030111049b0101000022050302010101190810070506040201100000001d010202020810100102090b030701a4000a029701048b020c0201030102021902010201010a07011005048902090c09040906080a080503fd020401010101042f090102014009080e0503f702030401040b26100b3008060101010e0503f3020601023c0d030738060155000763010201060a01290403101e0f030c020102100503e7020d000004830201020102020e032d03090720100805020101120503fd0202013705080c29103a00055f01f70208020101093601053a0110010c0503f3020304360b03010b19180f01010c0503eb0209000003ff020f03010202011014070101040c0503fd0214020103010101030d030307010203070109120503f702141004090202030907010a0503f3020700000201245503011b050d4f15191d010e7300090d0103f7020104002f0101000100
      (by decide) ⟨215, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block22 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,true⟩,⟨419,2,false⟩],423,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      29 259 0xf02020604000503010201010320041b040201012006160e00083b01d70100053b01d3020502051a464e200902020a0504d10203000004c7020100003108040602011010060d0c020401010b1805122d00084801c10100050601b70100050601ab0100053c01a5020a0101010101193c03091848020f050310050200000106008104a302010000070d22024d435f0d120b07010c2e00076001049d02010000048d0208090401100a180c0108010101010e0502000004850201000003ff020100000904050201020201010202030101210201090c040b0b070d05011a0000005202010702030616130d0c080201060c0c07125900090d0103f702010400310101000100
      (by decide) ⟨211, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block23 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,2,false⟩,⟨419,1,true⟩],433,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      24 270 0x4d5020b4f110657010209050901010c0504d113000501c201c90100055901c302180104020f0901110409080307010e0504c1020300001a0a01060301031a0b030f36022212011029000a2001b901000501a3010647019707031d1a0190122d0108010e10000a4c01ad0100054c01a702340201030102020203032a070603070203041205020000110706010201012203041d01010316020a0112000000010a06296b09402a170106250c3c00095f0104a302000531019f0210010102010223020b1308010c05049d02030000048f020d300f0801030f05015c04010c0502000004850201000004810201000003f90205010404010101114707090f012e3003100503f702034f002d0101000100
      (by decide) ⟨216, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankSevenAnchor315component_07Block24 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,2,false⟩,⟨419,2,false⟩],421,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      27 312 0x4ef020005018801db020f2448180b0101830d0c190a0504d9020f07080e155419185032020117010e050400000a02300101b10e01952202241b0a0c3400084601d7020100000b04040701040603020107031100050101011323012b0901092c02011c0000000d0d0e03010502020124120e2301040f0a01190102011626000a6d01cb0100056d01c5020100000106008104bb02090f151248180c7020140f020c0504b9020300002a010902070203010301013004010114060a0c0401010709041c030201011e00000009050202010502020303090102030503022547010b1c040803011a5d00094f0104ad0200050601a90100052401a502060602020117020802010f0a010702010105021904011605020000049f1f00050601910100050601870201000004830201000003fb02010f00330101000100
      (by decide) ⟨210, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block25 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,false⟩],421,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_07Block20 (.cons fangRankSevenAnchor315component_07Block16 (.cons fangRankSevenAnchor315component_07Block12 (.cons fangRankSevenAnchor315component_07Block11 (.cons fangRankSevenAnchor315component_07Block9 (.nil))))))
      25 130 0x4af02020302010c5202120746020606080401100504ad1700054101a901000520019f0217070400050101010c150602050106070c011205020000049312000506018f02010000048d020119390c1a013a1f05030a05048b0203000004870201000003f902021a380a020517311d05020d0c0502000003f1020138002f0101000100
      (by decide) ⟨210, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block26 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,true⟩,⟨409,1,true⟩],435,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      25 1434 0x4db020003b71cb602b915fde581ff0d98a3819907a9f780d50391fc92c901f197a4df0185fedbc350b2b6f51afc87e51ae692a714d1e68508fed7f706f0ccd70490ae8102a5c49d01a4b1914cdb9929f7bb1994bd0afadf07eec302e88f02cfc1019aab64000501890181010006018901b7010013018901da010005018901d3020003bb1cba02b91697b6d9e30da7d482d507b2bcf3a10395d0fac501f3b0c9c301879afe97519098c11b9bc1f11b85b2eb14e9ef91098995fb06f8cfdb0495969d02a89ac901a5f0ed4db4d52aa8af19b1e90b87c307eec302ebb302cfc1019bdf6300050189019d010006018901bb010013018901d20102000004c9020003c11cc002b916bdf19db90dbeddc4ef07bfa5df93039b9096bf01f6d6c0d9018985b295529ceaf31bcad9831bb4a3d1158dfce30998f3810784d4a1049cb2c702ac9c8b01a890b74ebaef2af1dd19ddeb0b9ad907eec302f0a902cfc1019ded69000501bd01c71a02000501bd01c101001301bd01c80102000034010301010a0006068c0106079a010f01040505030103020104020311040301220000001603031a0c02050401090a060c22000a089e0103c91cc802b90dddbfc7e707d0b1c4ab03a2b9e6b701fb898aa1018bbdf7bd53d8ae8b1c89cd9b1bf2e4d915be8efb09adef890794daa904a682ff02b1c8e301ab8fef4fede72bd3c51a98c30bb4a107eec302f6f102cfc101a0d555cb2ff718ff610006018101c9010013018101bb010100000003cd1ccc02b90decf0c9a307d8f7b6f703a68eceb301fda2af85018cda9a9154b68fd71ca987a71c92859d15d6988709b8ad8d079cddad04aaeb9b02b49f8f01accfcb50c7a32c84b91ab5ef0bc18507eec302fa955b000501a0018901000501a0019b1902000501a001cd01001301a001b501010000020103020401020203010f000505d101021407250824011608000a019601b3020003cf1cce02b90df4c98a8107dd9ab09d03a7f982b101feaf81b7018da8abbb54e580bd1cb8e4ad1ca1d5bf2e0005019601bdcc8f04ad9fa9070005019601adafb950f4812c9cf31ac4c50bc7b707eec302fbe702cfc101a2e31b0005019601a9010006019601cf010013019601b20102000010301a0201020c0c010602020c12000a01a401ad020003d31cd202b90e83fa8bbd07e5e0a2e903abcdeaad0280c8a69b018ec4ce8f55c2e2891cd89eb91cc0f683139da1eb09c88a9304b287c502dfcdfd01aeef9551cdbd2ccde71ae1f10bd49b07eec302ff8b02cfc101a49755cb33ad19c51809cb07ab03d3039902bb02b9693f2d23150f09070503011104ac0102000027020204020502020203010502010f3404010e080501030203011a019a000903c201049d020c072f01050a310b04020a05048b11000613013215091c2201020700050197010401000701e701110c040c040500060295012301060101010201031d070105020101100503f702030101013a02122e0f0106022100050197012601000801c5010e010d0201010503040302140503eb02050201130007028a0105060f03000501a10108070101160503e7020f00000493020101013c010f05230d08040301010e05048b0210040201080e030502060b010c050489020301020210240804010d031e1a01030301011246000501e70103010238031104021f1e050b00057a011027010107072118050407010c0503f302030d0329040201101c0d100205010e0503eb020d0000048d022a00091801040d1b1809050101011205048b020e00086101102c0108063d0603100504890201020309072d030508032c080c010e0503fd0201010e05250b400c010102010c0503f702010201010d0424010f05071020110e0503f3020b00000485020b2c0c330d050b01080503fd02020101025b000501010133010923300c0401120503f70205000004810202010301020101010c01030a0102020604020204140503fd02032e002f0101000100
      (by decide) ⟨217, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block27 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,true⟩,⟨409,2,false⟩],421,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      29 305 0xe022751110901245a0e170f02010e00000002020203020303010101018f0e4d2101260c07122600071401061402246a2549040c2315010c0d000901f50105810200054701ed0209020116023b225c07010a0504eb020b0901010101190f0203030e0602030110050400000106008104e70248062502020106040307010201010e3c00054601dd0100052801d5020100000f0107030102020203180c150a03140904030201141a000701840104cb0200051e01bd0220020105020102010101120616020514100502000004b71900054901b5023f061b060d04090408050a0504b31000051701af02041b4107093f0c0610020c010c0504ad12000517019f020b0401193018090f38040c190c05049d02030000049518000506018f01000506018702010000048302010900370101000100
      (by decide) ⟨210, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block28 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,2,false⟩,⟨409,1,true⟩],441,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      23 261 0x19030b022103150e0101041004010b01101100082c01d7020100000c040201010123220a0d050c0c0000000b060b160e5f151b016f150d0c22000a5f01cb0100055f01bf0210012b0805020705010101010c05020000190116160101036501051d0a0a010222000614010207052c04141c0e08030b060501011000000001830607590202030d0f04060302060e23000d780104b90200055501b5021904020111070e0304010106030c02010101120504b31800051701af02140216080c010407090209050c0504ad1200051b019f02070a010102010101131a01070b0107011005049d0203000004951c0005060191010005060187020100000483020109002b0101000100
      (by decide) ⟨220, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block29 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,2,false⟩,⟨409,2,false⟩],435,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      26 284 0xc0c02031f131118031203230a030e000000080203050202030606020d0a06042435040f120c06011629000a01e901df010005730180110602040301010e230138020d1c0c10000b5201d90215080403010403020101160c0101180802010108100a0102180504d71e00055101cd0224570c05011f086c0d0e07030c05020000171001010801c5020933695907020a04010101122700087601c1020100000106008104bb020d2508025714010188160a0b020c0504b90203000004b72300050601b10100050601a10100050601970100054201930201000007020a06070103181e01810f110a2d018a090f0e260314000000140201020c060405561002060b07071c0101123200091301048902010000048502010a002f0101000100
      (by decide) ⟨217, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block30 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,2,false⟩,⟨409,1,false⟩],411,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_07Block28 (.cons fangRankSevenAnchor315component_07Block29 (.nil)))
      15 389 0x1060081058b020100004b0f010b02020101270e01121207090101140c110501162100087501870203092601d8090d05070707160e0006540104ef0201000043110106040b0a0f0d123508010a0b070d06120000000d0309030b010605010101020b0206230122060b0201240c03041a37000a01eb01eb020a1002010a1104100e1b1d030c050211000501010a470189020102010102090908110106090f020e050587020300001404010221593a42250507010e0d0127000514010a090605030101200513110a0e0903011011000901820105830206031807080c0a03020202030c0505810203000004ed021001040b1e080f0202010a0504eb020a0401021107380e042e28080e0b0e05040000020d2451073503730c050c010c0000001009030201040302021c1202160a1c01105d00071c01170603060e02010d021d0a220c0b06051f0602021415000c3201e90205020762162817090709020204010e0502000010090a1801b5081c0b01854c0e0f03010e26000b0f0104dd02010400130101000100
      (by decide) ⟨205, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block31 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,false⟩,⟨409,1,false⟩],411,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_07Block30 (.cons fangRankSevenAnchor315component_07Block26 (.cons fangRankSevenAnchor315component_07Block27 (.nil))))
      13 659 0x40405020105000601010201121f0e020202030f01090506011a001100070a01870202000705b0010585020003a31ca202b914fdcccb8b0ccbadf9ed06ff99c3d902ffd48add01e698eceb7ff1ae9f4cddcef919dee5a919c9efd313d9b8c908caa1e306c8bdc303f8a4f5029894c1019cf2c5499bed2882f71881e10abaeb07eec302d7db5d000a01a20116f502000601a201a301001201a2010584010200000402030605010502061d14120c060d0616000e01d201a51ca402b9158ab5b6fd0cd386bacb0783bcbcff0381bebedb01e7a5bf9d0180bfbfc94d8cbfdf19eec2af19d9bff513e5bd8f08cfc0e506ccbf8503fad9830299bfd701a48ae549c8cb289bb11890b70ac19d07eec302d9ad59000b01d2018301000601d201a501001301d201ff010100000302020101183c155e0f01020c000000060301180007040102010101010415180c0602010202180f000718010b020408160e481011030f080d69062210000013000b01b001af1cae02b915cac1d2b70cf9c0fea10798eb9bbd038ad2c2d101ece4db970183c6969b4ef6f3dd1abd93cd1aa7d19f14a1d3ed08e9dbef06e0c6cf0486ddc902a097c543000501b001a8a12995d318d9e50ae19707eec302e1c711000b01b001c901000601b001af01001301b001e9010100003a010602020219090307040107030b020101120000000d03050b0706450813610a26000a018d0103b11cb002b915d7aabea90d8199beff079d8e94e3038cbcf6cf01edf1adc9018494a7c54fa5e4c31accf0d31ab7a1c114add8b308eefaf106e4c891048991d702a1c2db01a48ae54bd4ff29ae8d18e8bb0ae7c907eec302e39902cfc1019a8755cb2ff717d71a09cb07ab03b1039902bb02b9693f2d23150f09070503011104e50101018300110101000100
      (by decide) ⟨205, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankSevenAnchor315component_07Block32 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,true⟩,⟨401,1,true⟩],435,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      25 1511 0x4ed020003b71c9602b915c6e09cc70cf7a091910797cadeed038a8ddfc101ecbbb9a70183af9feb4ee9938d1ab8c4fd1aa386af14d1e68508e896ff06f0ccd70490ae8102a5c49d01a195c94bbdb729f7bb1994bd0adfa707daeb02e88f02c8f9019aab640005019b0181010006019b01b7010013019b01ec010200000101113a0c1c500c0c010f0008068e0104e5020003bb1c9a02b915dff1dc8b0d86aad0ed079ffb9ed9038dd9b1dd01eecf9deb0184c8bb9f4fc589f91ad7b0a91ac1d8d314e9ef9108f2bae306f8cfdb0495969d02a89ac901a2d1c54c95bb2aa8af19b1e90aebeb07daeb02ebb302c8f9019bdf64000501b2019d01000601b201bb01001301b201e4010200000c0702020111021f100e000507b5010e0000003907010201021709020b0202011503011015000b01b601c11ca002b91685cbfbb10d9cfab0b707acc3febb03938aed8701f1ecf4d10186aea4ad50cefc9b1b85d1ab1aefd489158dfce30981f0b90784d4a1049cb2c702ac9c8b01a4ebbf4d99c12af1dd19ddeb0afed107daeb02f0a902c8f9019ded5f000501b601c701000601b601c101001301b601d901000502b30102281801010307050402040c0000000b02020202010116000606b7012101090202010c0c01160a000b03a501c91ca802b916b7eefab90dbb8fafef07bda4fe93039aa291bf01f694bdd90188e0db955286e9f31bc3a8831bacf8d115be8efb0996b8810794daa904a682ff02b1c8e301a7e3b74ec9c92bd3c51a98c30b97d907daeb02f6f102c8f901a0d555cb2eff18ff1a6600057d01c90100137d01cb010100000003cd1cac02b90dca99efcb07c5d5bdff039dede3db01f8a8a29d0189f9f6c952e2e0df1be293af1bcbcaf5310005018001a0dbe505c6eaa3070005018001b8f98965c68535cfff1ab5ef0ba49d07daeb02fa95150005018001890100050180019b010006018001cd010013018001c5010005029f01c3020003cf1cae02b90dd1df8fb907c9edddf5039fd3cce901f9b294bf018ac6c4a35390dc951bf1c9851bdaf4872e0005019f01a5edd705c9f581070005019f01b9dfe365feb735cfff1ac4c50baabf07daeb02fbe702c8f901a2e355cb2eff19a9210006019f01cf010013019f01c2010200001f1a0217010107050c010a00000006112c0403030c0202040a1e000a05970103d31cb202b90de0e9cf9507d29e9de103a39f9f8501fbc5f983018bdfdfd753ecd3811c90b4b11bf9c6ab2b0005018001b091bb05d08abd070005018001bbad9766ef9b35cfff1ae1f10bb78307daeb02ff8b02c8f901a49755cb33ad19c5210006018001d3010013018001bb0101000004ab020003df1cbe02b90e8e898ea907ebafdda503ae8295d9028281a6cf018fabb1f35680b7c51cecf6b51cd5bd9712ed8fd309cefce705e2caf102d8ddd501c095b369c1c735cfff1bb9f50bdccf07daeb0388f702c8f901a8b355cb2eff16811809b307ab03df039102bb02b9693f2d23150f09070503011104aa0102000004a1020504040101010f010108040201040501019800056801021605049d0228054d080301060d00050180010b070605040f0402030a05048902050310000502bd010201100b020803010202010201140503fd0204010101060b24050402012e1209030201022400057a0101090728010403050209300e01020e0503f30202011500055b010b05250406012818090602120503eb020f0000049b020b080206343d0804010102010c05048b0201020c072b0509171f0902073300055d0112060306070504050101030e0c0503fd02060102020107082a06310315041e000501a101120503f7021134032c1804040103050a0503f3020b0000049302030f01261208180b110d0a05048b02050203033530180b010301010c05048902030111230c010709280b060601010e0503fd02170301010103090c0404030503010701100503f702090000048f02240201030102030d0102077300050e01080204041405048b02030102010101102803040104013b0c03010112050489020c02010301010101010e060601010203080302010201160503fd02073c002f0101000100
      (by decide) ⟨217, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block33 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,true⟩,⟨401,2,false⟩],433,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      31 268 0x4fb0200050601ef0100054301e70209025a0d083e090f061202010c0504e50203000004db020504030b0d1d070506020a2400051401cd020802020512471659010a01010c0502000004c71500050601c50100057401bd020402011008360f0201303c01040302010101120502000007216e03062459170e0c04030c2600084001ad020100000106008104a3020100000701040b127e2459230707070c0000000b030702030503020134060305020101010a04050f0435000b4c019d01000506019502010000048f020100000301040301020101010201150d0515041410041e00071a011f03060102010203020213030f1f010101011e010601161700090d01048902010400350101000100
      (by decide) ⟨216, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block34 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,2,false⟩,⟨401,1,true⟩],433,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      31 293 0x4fd0200056701f1020100005b0804051f03020815050101160c020110160008019e01e9020f0a0204013009040304010101020e0504e514000501ac01dd020e05041b0d0901010207050201080e1100051401cf02080d03051b050202070503010e00062001c90100050601c50100055501bf020601060b50080a34180814050c0502000004af021102010f08480c6c01010a0504ad02030000110329572410046d02230a0000000704060503026d35670c0c0e16010e45000a5101a301000527019f023402010102010203010201010101011705040f0118011605049d0203000004950201000004910201000005130f01011619019b053e019013161204070301124100091e01048b020c01160953391c070f0101010c05048902031500350101000100
      (by decide) ⟨216, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block35 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,2,false⟩,⟨401,2,false⟩],445,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      23 257 0xc5a0101a101110a1b7e2402032f030e0000000a12090303650d02021f0b020b010e22000a3801df01000556011125752c016c55050e04020c171101100000000e12060a0502030b0424201302010618120501011428000a5a01d10201000029020c060302060c08223105171c0103101600083c01cb0100050601c701000536010c100115019b2003041301903412270e0000001c0803010b02010101015809081a021a010312260009560104c10200050601b10100051c01a5025b01100a02180f190913020101010e0502000004a117000506019701000506019302010000048d0210020402012301590e041e044f2024011005048b02031e002b0101000100
      (by decide) ⟨222, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block36 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,2,false⟩,⟨401,1,false⟩],403,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_07Block34 (.cons fangRankSevenAnchor315component_07Block35 (.nil)))
      17 316 0x21701010201d601b115022d09130c0f000a5901bb020100000a11040309010d442802151a02050101101600083b01a101000501c0019b020100004a0b08040a24121009190401071d0110010112000000130e0101bd030d3c066a3916061a010e2b000a710183020901ad5c021b041d0508050581020300000106008104ff0201000004f30201000016040c050703020d0d562c070c300007260104eb0257020202030102020301010101191d07030502012302160504e902031f000f01010c7601b9020e08050728020504090402010c05020000059d0201000005990202010114043d0b301c0410090f010e05059502080701020101020201060d0401140306041012050400000f11040c18061e020c0a0c010c5300061d01021f05072c03019f112869261312190c1011000b0f01058102010400110101000100
      (by decide) ⟨201, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block37 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,false⟩,⟨401,1,false⟩],403,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_07Block36 (.cons fangRankSevenAnchor315component_07Block32 (.cons fangRankSevenAnchor315component_07Block33 (.nil))))
      12 806 0x5b7020f0304010201022807010c01040502011005020000059b02010000059702040105030101011649560c1103050e05059502160502050118010e09010b010107010410050400000106008104ff020151001006a5010d0501030102091b0a0101010d0803011000000001030701044b24093c0c0312030122000c02d401991bf802b9148a9d80890c8691b39f08cdc3a4cd06d8df808302ef96b6ef01dca787a97ab292a549b7d7e318d19ff318bd9da1139da1eb089b8ad106b4b5f903eca0af0291bcd3019693e746a9992788d517b8b30a81a907daeb02cfc15d000b018801af1b02000501880199010013018801b3010100000599020003a31c8202b914c988def30cabebd2c506edd89fd102f893c4b501e1d8c2d37db196e74b9dc0f1199eaca11989eafb13d9b8c908b4e48b06c8bdc303f8a4f5029894c14c000501c70185a32882f71881e10aa0d307daeb02d7db11000a01c70116f502000601c701a301001301c70198010200000c0e0a43051701182312080c0c000000090203010104020302021910080b01060601122800071601070602010102253901323c17010d0e0f000a039e0103a51c8402b914d5d1bed50cb3b0f2b306f1f0bfc702f9f9adc301e2e2b4f57dfde4c14bcbbca719ade1f71999948d13e5bd8f08b9f5fd06ccbf8503fad9830299bfd701a0effd48b1a5289bb11890b70aa6f507daeb02d9ad59000b01890183010006018901a501001201890105930101000004fd020003af1c8e02b91594bd9dbf0cd98b91d90786e9df950382f6bb8901e893f09f0180fce9834db1a5b519faeea519e5e1e714a1d3ed08d3cfb706e0c6cf0486ddc902a097c54e00050189018daf2995d318d9e50ac69f07daeb02e1c711000b018901c9010006018901af010013018901fc0102000004f9020003b11c9002b915a185fda10ce0d0b1c7078b81ff8b0384dca49701e99de2c10181c9b6dd4ddfa0eb1a8aa3fb19f58af914add8b308d8e1a906e4c891048991d702a1c2db01a0effd4ab9b129ae8d18e8bb0accc107daeb02e39902c8f9019a8755cb2eff17d71a09b307ab03b1039102bb02b9693f2d23150f09070503011104f80102018c00150101000100
      (by decide) ⟨201, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block38 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,true⟩,⟨397,1,true⟩],435,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      27 1484 0x110402000509e60114040d0c010c06000a0ca40103b71c8602b915ab9de9eb0ce6ded98d078eb4cdf9038696c5fd01ea8dc3cb018287c1ff4e84c1991a96e3c91a81c0b314d1e68508dcf6c306f0ccd70490ae8102a5c49d019fc7e54bbdb729f7bb1994bd0ad1cb07d0ff02e88f02c5d5019aab60000501860181010006018601b7010013018601f5010100000003bb1c8a02b915c48f9d9f0cf5d5f7f90796dab4b50389ddcda901ec9ec7ff01839f99e34edfc2d51ab5a7c51a9febc714e9ef9108e78d9706f8cfdb0495969d02a89ac901a181f14c95bb2aa8af19b1e90addff07d0ff02ebb302c5d5019bdf6600050189019d010006018901bb010013018901ed0101000004e3020003c11c9002b915e9b9aaad0d8c88e69b07a3938e8f038f8898ab01efb88ecd018582ddb94fe884ef1ae38dbf1acdaca5158dfce308f6af950784d4a1049cb2c702ac9c8b01a399834d99c12af1dd19ddeb0af0cd07d0ff02f0a902c5d5019ded690005018501c71a020005018501c1010013018501e2010005039f01d5020003c91c9802b9169b9c91950da9f7a3f307b3dedb87039696a78301f3da97b50187b28d81519e87e71ba095b71b8a82cd3300050182018adcbd04a682ff07000504b001a68d9b4ec9c92bd3c51a98c30b89b507d0ff02f6f102c5d501a0d555cb2ec318ff210006018201c9010013018201d4010200000003cd1c9c02b916b48dc4c90db8eec2df07bc84c1c30399ddaeaf01f5eb9be90188c9e4e551f989a31bbed9b31ba8ade136000501980194f39105bfded70386fbdb01b8f98964c4b1358bc31ab5ef0b95e907d0ff02fa95210005019801890100050198019b19020005019801cd010013019801cd0101000022010302010301020f0a180c0604020110160008029601cb020003cf1c9e02b90dc0aa929507c097b4e1039bc0f28501f6f3de83018995d0d752a6ca811bcdfbb11bb7c3ab2e000501800199febb05c2e5bd0388d4e901b9dfe364fc9b358bc31ac4c50b9c8307d0ff02fbe702c5d501a2e355cb2ec319a92d0006018001cf010013018001ca010005029601c5020003d31ca202b90dcfa1b18107c8bd9b9d039f87f9b101f984e2b7018aada8bb5381cbbd1becbfad1bd5eebf2e0005019601a4958f05c8f389038c878501bbad9765ebef358bc31ae1f10ba8b707d0ff02ff8b02c5d501a49755cb33ad19c52d0006019601d3010013019601c401020000010e17014701084018140f000502da010802ae01b3020003df1cae02b90dfc878dc507e1aeced103a9dd8fb501ffb7efd3018df4afe75592cff11cc88ba11cb0effb2e0005018001c2d98b05db9bed070005018001c095b368baeb358bc31bb9f50bcdd307d0ff0388f702c5d501a8b31b000c018001df010013018001b20102000004a9020003e71cb602b90e99f5cb9d07f1fa9bc903b0eb9e8d0283d9f8bb0190a3dfaf56c8d2e91d8593991cedc6a312d586c709d786b304ca90d102d5a5c101b180f553dde72ec2ab16e0af0be6bb07d0ff038fbf02c5d501ab9b55cb2ec316811809a707ab03e7038d02bb02b9693f2d23150f09070503011104a8010200000c0602010301018b00052c010a0d010909010301010c0d160000000e01550b01030f4a04190a1a000902ac0104a3020201010101010e032811062120010e05049d020101102103040d013b1f000a6101012506050a062015030404010c050489020111280102050b240412070201020e20000501af0101010904032801064609030c0503f702020109010729020e021d180903050e0503f3020d0000049902030102020a37102d030c020101010e05048b020c090730030c250c060b0a470005520102092804010a010902350c04010e0503fd02010201010e0329040102092522010e0503f7020900000495020201030c300829130507013600063d01080105020930102010030504020101011005048902020c0525030701040b2110110c0503fd02070000048f020101010f30010c24130607010c05048b02090603030d0f010a05020a05048902054d00330101000100
      (by decide) ⟨217, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block39 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,true⟩,⟨397,2,false⟩],423,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      30 265 0x58902020b5a07090d022c0e1313010c05021200067801058502030c090f3a0e1847030d030501010e0505831500051d01f902150602030101010711011304010606080203120504f71800056301f10201000010040402010127560e060a1c66062005101600081a01e502010000060d082755052f7c091001020c12000701870104d7020100000106008104cf0c00052101cd0208030205010101020201061c10140302100504cb1600052701c70100052701b50204020102050102010102220206020401010108040b02160504b30203000004ab2200051e01a50203010118013f080104143008100315011005020000049b19000506019702010000049102010900390101000100
      (by decide) ⟨211, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankSevenAnchor315component_07Block40 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,2,false⟩,⟨397,1,true⟩],435,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      27 274 0x4fb0214050318130d0108030301010c0504f7130005019601f10100057701e702060101034c5c0f01160802010c0504e5020300000d0106020603060306030101030c190803062f072215162d000a3a01d90206120946570b0c0406030a0504d7020300000a7b131001870210060a030a000000020e0322627d220e040c02020c30000a7b01d10100051f01cf02040d1708160101090206020104010e0504cb1400051f01c70100051f01b7021e070401010209120f06030907090e0504b30203000004ab1a00053d01a7020103010202070007010101111707010a0f011405020000010d010901b3200d20197f29240b060101101f00091901049d02000506019702010000049102010900330101000100
      (by decide) ⟨217, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block41 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,2,false⟩,⟨397,2,false⟩],421,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      31 294 0x5a7021d0404030404240e05111e0204010e0505a515000519018f021a0705010204010d160201211c0c0e05058d020300000589020a022217070802010315080202010e0505872d00054901fd0100052a01f502010000740d040c0208020101020b5d02010101190b0b020402161c0008018501e9010005018501db02030a0502020202032424170a01030e0504d9140005018a01d3020709030206020502061b0b1809120d011005021500070a01d10100090a01c9020100000106008104b9020100000d0804020a06020301030116031b34291003120000000c0d3d7130280f363f2d24010803030410360009370104ad0200050601a90100051e019f02010803081c59030701a00517020c05049d020300000499020100000493020121003b0101000100
      (by decide) ⟨210, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block42 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,true⟩,⟨397,1,false⟩],399,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_07Block38 (.cons fangRankSevenAnchor315component_07Block39 (.nil)))
      15 981 0x160103010f02145702354413170210020e0312000903a601dd020100000106008105c30201000005a7020701020216000502f801020d0d10020402010c0c01140505a5020300000e170202133104010e05010a03040e0000001c03070101030603010123010804090d01041b030202163c000a1401a1020103000501010c03cd01d9020003911be002b913bee8c1bd0bd8f1f48b08ad9ac0d106bfcdc0bf02e4b3c09b01d5ebd9dd76e6c08947a3f39f17f4ddef17e1a6b512ed8fd307fc9fa506a4aff103e2cff7028c8ffb0191dff344f99126a6ed16fddb09dbdd07daeb02c8f9610009018a01ff1681030006018a0191010013018a01d8010005069c0103991be802b913f0cba8a50bf6e0b1e308c2c4ecd906d0998db702ebc1cef301da8de2c57995efd148d9f69718b1e5e7189dfcdd139da1eb0890cccd06b4b5f903eca0af0291bcd30194d48b46a9992788d517b8b309f4c507d0ff02cfc15e000b01a201af1b02000501a2019901001301a201bf0101000007040608000503f101090906010c0b09040c01120b0008019c01a5020003a31bf202b914aee6e8e70c9c8abef106e4f7cdcd02f4b3a1a101dfb8adc77c918b8b4abdb9ed18fe8fdd18e9e8cf13d9b8c908aa859f06c8bdc303f8a4f5029894c1460005019c0185a32882f71881e10a93c707d0ff02d7db11000a019c0116f5020006019c01a3010013019c01a4010200000c0b2c7d78121208080000000012000802d3019f020003a51bf402b914bb9fc2c10ca3c68ea706e98ac0eb02f696e4f701e0c0efe17cdcf6fd4aeafacb198db1db18f8fe9913e5bd8f08af90c906ccbf8503fad9830299bfd7019fa2c948b1a5289bb11890b70a99e107d0ff02d9ad5c000b01b3018301000601b301a501001301b3019e0102000023010302010102010101181503020a03040612000000100a0108060d1601010c060303010e2a000a02ad0103af1bfe02b914f9bb83830cc8f09bb506fde9818102ff88b7a501e5ebbae37fd892b74ccebea119d9dbd119c4ea8b14a1d3ed08c8c99b06e0c6cf0486ddc902a097c543000501a1018daf2995d318d9e50ab8e307d0ff02e1c711000b01a101c901000601a101af01001301a101870101000001020303010201010f0208485f17010210160007018e010583020003b11c8002b91585f3dcdd0cd0abeaeb0781fbf49f0380ebfafb01e6f3fcfd0180a3fea94cfbfeff19e8fdcf19d3ffd514add8b308cdd4c506e4c891048991d702a1c2db019fa2c94ab9b129ae8d18e8bb0abefd07d0ff02e39902c5d5019a8755cb2ec317d71a09a707ab03b1038d02bb02b9693f2d23150f09070503011105820102018700170101000100
      (by decide) ⟨199, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block43 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,false⟩,⟨397,1,false⟩],399,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_07Block42 (.cons fangRankSevenAnchor315component_07Block40 (.cons fangRankSevenAnchor315component_07Block41 (.nil))))
      17 330 0x140104080101020a020201010126440a280712000b4f01e10201000005c9021302060207390a0301060d06010c0e0505c51a00055b010b3501832d01950c260e090f02120e000559013913030705101f160215031b020105041b131213000a1201ab020100000006000c01a301df0202050112040237110a26440202010e0505dd0203000008090a236a04130f263a10081a25000a019c01c5020100000106008105a9021f0901040219070d0b0209070c0505a5020300001e01255e12681a091f070a2b000a3f01a302250402020119010f02070206080103020201120505a1020300000b010a060801070101040101010c072226110103052f160000000037000828018b020a03184a0c3a042b01010a050200000c050206040148030609080902010e2000072001058702080104020402020201390402070101011005058302031900190101000100
      (by decide) ⟨199, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block44 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,true⟩,⟨389,1,true⟩],459,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      22 1118 0x4e1020003cd1bfc02b915faa7d9e10d9697e98707a8e2c8cb0391bcc3d701f0f18f810185e9c19d50a5daab1af7e5bb1ae1f3b912a4f4af08fda1e905b1c7bf02ff8ba301b8f98962c1893482cb1ab5ef0af98107bda702fa955a0005018501890100050185019b010006018501cd010013018501e00102000004dd020003cf1bfe02b91686c0a7ab0d9dc097cd07aceae2b903939bbcbd01f1f6f18b0186b3e9bf50d2a5d91b86e0891af0e1f339000501a50182a08305b4c6b50380e08101b9dfe362f7e33482cb1ac4c50aff8b07bda702fbe702bf8d01a2e327000501a501a901000601a501cf01001301a501dc0102000008020402020104020603020201060328171209060301161c000a029e01d7020003d31c8202b9169ef1c2bf0dac90f4d907b4fb96950396d9ae8901f482b59f0187c8ba8351abbcb51ba4d5a51b8ebee73300057d018c9cb704b287c50700057d01a6a8d150a5d32ccde716a5d70b8b9f07bda702ff8b02bf8d01a49755cb2dcb19c5192200057d01d30100137d01d6010200000003df1c8e02b90dd8838bfd07cdacb1a903a19382ed01faa581db018b86abcf53b780c91bfeb4f91be7d5c3310005019c01aa91d304c0c099070005019c01aacbd552addf2de0c316a5d70bafdb07bda70388f702bf8d01a8b31b000c019c01df010013019c01c3010100000502010504020118046532023636120a08011218000a04a601b9020003e71c9602b90df5a4c69507ddcd98e103a88ee68501febc8a83018dafccd754e9ae811cba9fb11ca38fab2e000501a901be8abb04ca90d107000501a901adb8ad53dde72ec2ab16a5d70bc88307bda7038fbf02bf8d01ab9b1b000c01a901e701001301a901b8010200000101020105021140080118481601010115000502fc01030201104f122b2408040902020e0e000a03bf0103eb1c9a02b90e83f5a3a107e5ddccbd03abccd7d10280c7ce97018ec49d9b55c2c4dd1cd894cd1cc0ec9f12a4f4af09c886ef04cef8ed02ceb59901aeeed954b5eb2ef39f16a5d70bd49707bda70392e302bf8d01accf55cb2dcb168118098f07ab03eb038502bb02b9693f2d23150f09070503011104b30101000004a9020f080103010a020f050d0a0504a3020c03021a0204030404019700050b010e05049d02050402010101010105050c04070504031500050183018b020510240503040a4401020a05048902070802050a020e010104010407010e0503fd022506090c05090106020801010c0503f7020d000004a502080719090603060504a302020101102f01040c1c060e0c5200070187019d02170103070b0404030503040201021000056b01040201030102020109010b040501010c0302120504890223040602010801070e010c060c0503fd020b0000050101030101020101020d040815031910000000070102020c0e4434301502020c4c00094501049d022408020101080803060501040a040e05048b0202011800050c0106010305030103010110050489020500000491020a030d100c0201020805021f00270101000100
      (by decide) ⟨229, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block45 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,true⟩,⟨389,1,true⟩],403,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_07Block44 (.nil))
      22 1246 0x1006040202010101010e211a01210e000705e4010801a301db020003991bc802b913bda7f8dd0bd7feaeeb08acc7fcf106bf8da89f02e497fefb01d5db98fd76ddaaa9479eb2ff17f2f1cf17dfbbd507fbd0c506b4b5f904e3e3c302ceb59901a48ae557b2e52788d517b8b309dafd07bda702cfc15d000b01a701af01000603b6019901001301a701da010200001206010301010a0d01150101010207030b021218000805de01bd020003a31bd202b913faa2fccf0bfcc897c908c6d890eb06d3b6a9c502ecf2daf901daf883af79d0f3d348fdabe518bdd6d518a9e3f713d9b8c90894c7c706c8bdc303f8a4f5029894c14b0005018a0185a32882f71881e109f9af07bda702d7db11000a018a0116f5020006018a01a3010013018a01bc010200000003a51bd402b91486bbca990c83f0c68f08cbf4fb9d06d7bec3b302eed1d3df01dbfde5b97a9b9bf549a9f79318ccd1a318b8d2b113e5bd8f0899c5e106ccbf8503fad9830299bfd7019c87e148b1a5289bb11890b709ffb907bda702d9ad64000b018501831b020005018501a5010013018501b7010005078d0103af1bde02b914c3b6ce8b0ca8baaeed06ebe7c4d902f7acafdd01e19acfeb7d8ee59f4b88eff91997b6a91982fad314a1d3ed08b2bce306e0c6cf0486ddc902a097c54300050188018daf2995d318d9e50a9deb07bda702e1c711000b018801c9010006018801af0100130188019d010100000599020003b11be002b914cfcf9bd50cafe2ddb306efefdec702f98ba8c301e2a0b1f57dd98dc14bb5bba719a6b0f71991e98d14add8b308b7bafd06e4c891048991d702a1c2db019c87e14ab9b129ae8d18e8bb0aa3f507bda702e39962000501a2018755cb2dcb17d707000601a201b101001301a2019801020000030b05010101890503444504033a0b0315000f03e101b71be602b914f49984b30cc5dbe98506fc88ac9102fea892f501e5b1d8937fb886a74cbb9db119d3a0e119beb4bb14d1e68508c6b5cb06f0ccd70490ae8102a5c49d019cac9d4bbdb729f7bb1994bd0ab69307bda702e88f02bf8d019aab5e000501a1018101000601a101b701001301a1018b010100000203040201010105050e48183c0c1814000902c0010583020003bb1bea02b9158cca9fc70cd4acc691078498dfed0381e684c101e7bd9ca70180ccd6eb4d94b48d19f195fd19dc91af14e9ef9108d0b1ff06f8cfdb0495969d02a89ac9019de2c94c95bb2aa8af19b1e90ac2a707bda702ebb302bf8d019bdf640005019f019d010006019f01bb010012019f010582010200002205040401170a0905010c0903010e15000701a10104f7020003c11bf002b915b19488a50ceaa5d1e30790b1adb7038782eef301eacec2c50182abcfd14e9a96971a9e85e71a88dcdd158dfce308dfaccd0784d4a1049cb2c702ac9c8b019ff48b4d99c12af1dd19ddeb0ad4c507bda702f0a902bf8d019ded640005019e01c71a020005019e01c1010013019e01f601020000090c09256c1a0a481f1304040b0201011016000c018b0103c91bf802b915e1f6becd0d87c78bfb07a0d294ef038dfed28b01eee5caed0184d4f0d94fccc3cf1ad9f09f1ac496c512a4f4af08f3a5b505abc9d302fbe1e701b7abd561d3d53482cb1a98c30aeced07bda702f6f102bf8d01a0d555cb2dcb18ff19098f07ab03c9038502bb02b9693f2d23150f09070503011104e701017f00210101000100
      (by decide) ⟨201, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block46 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,true⟩,⟨389,2,false⟩],441,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      27 314 0x10600810585021008052f0a020404080202010c05058317000501bd01f9020b01011947010b41120416010c0504f702030000010301010c6e070c020108018707011c02100000000c01020501050d08096e1c5445040e3a0005010106018101000004e904000501ae01e30100056f01030701040b42063d0803301833060f2214120114000000100a6c11127a1106090318010c00002600082201df02010000350403080005610101010113120c010e06021313140d00077f0104d90204060403044c0f19480c070401010e0504d71500052101c5020100000106008104bb0205010201050c1113010c0c010c0504b90203000004b5020b0c04012f0103010404050301010201103400052201ab0100050601a702010000049f0213072102060501040603040107010e05020000049302011f00330101000100
      (by decide) ⟨220, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block47 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,2,false⟩,⟨389,1,true⟩],459,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      21 285 0xd0106020609060205010101070c231d0413010101071d131819000a4501e501000501df01e10202091f47011828120e0c08050c0504df020300001204090519380205140402010c0000000e0606295906170d0d6c0c080a070e35000a5101d902370703030101010c010c160712020e0504d71400054d01c70201000015010e0301010a3e01021f0102010e0000002e040203010104010203050e033402010c0c09010201162e000a4901bb02140a0d042109070404010a0504b90203000004b702040257020408064221070301040125000540010d1701090701060c2428030902160e0504060202141500092f0104ad0200050601a70201000004a1020e01030102040407120e0c09030d0e05020000049302011f00270101000100
      (by decide) ⟨229, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankSevenAnchor315component_07Block48 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,2,false⟩,⟨389,2,false⟩],433,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      30 252 0x79010b0408050b01122435011410010601040601141500082101a10201000006060202012b0b0185100b021d0d785a1101011219000701c6010593020100000589020f0a1a0d4c3a6a0c031b06010c0505871900053501fd0100053501ed0242640404244824050211040403021000063501e702070a01042059131410243c141c010e0504e51400055901e30100051c01dd0206091d6d0a1f0544280d0c09020f00061c0104c90200052001bd0219295a0e04120502770d130301010e05021300072701b90100052701af02265102196c170904090219010c0504ad0203000004a9020100000106008104a302010000049502012a00390101000100
      (by decide) ⟨216, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block49 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,2,false⟩,⟨389,1,true⟩],391,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_07Block47 (.nil))
      25 339 0x689020604000501c40101260701010a010802020201120506851000054001fb020a0401193514125e020202030c0505f90205143d0d461a0e0701010a050400000106008105df020e01030707010e021703040210010e0505dd3b00054b01c102060c06124a164609080702010c0505bd020300000602030901018f263c11100b190f010e00002800085401bb0100051b01a3020c0e031b1205010c04090a0505a102030000059d02010000058f020a030501040a0d1e0d0a0a05058d020300004d04060402040202010103010a0d050801191518020116460007590105870207020401020103181809070102040101100505830203000004fb02011f3f090c050730160209100c0504f7020300004814101904050103040c01050b020e0000000f02041f018d09420f1b1e06010c520009200104eb02190401010115031701020d0104050e0504e902031700290101000100
      (by decide) ⟨195, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block50 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,true⟩,⟨389,1,false⟩],391,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_07Block45 (.cons fangRankSevenAnchor315component_07Block46 (.nil)))
      20 564 0x6870207030201011655550204060803020e0506850203000037530e0914070b591a0a13010c2600083b01f9021603090f180c010307020a0502000009041c0b63071a018b0b070a00000001010a0a010e164824160e69031a010a1031000a018101dd0100054301bf0215020402060f1b070212010201010e0505bd020300000106008105bb0201000007060407010201160e6606150b4c36100201123500083e01a102010000059b020100000a070103040b1014190b070e020701030102120000001505020307020305040a2b080b02030f1201123400090d01058d020104001201010c02e8010c010105020101020b0e1305020a0601030101011415000b01b5018d1bbc02b912f494a7a10bac8c97c7088d9afec506a6dc8d8b03e48487ed02d9deaa9701cfb8ccc1739fb8dd4592eeeb179991fb1786a4f907dddba9069caced04d1e9ff44000501b5019fa2c954eac92f90c516e0af09b6c107d0ff02c5d515000901b501c301000801b5018d01001201b5010683010100000e040601020101012e02070209030301100000000116010243020318540308020c27000a01920103911bc002b9138cc5c2b50bbadcf4d30897d4d3a906aeecc0e703e8f4a6f102dd9c9be301d1c490d574b489a145ec85c717b7879717a481ed07e7d7dd06a4aff104d7e7eb02ceb59901a0effd55d7fd2fcda916fddb09c2d507d4c902c8f902bf8d019a8755cb2eff16811b098f07ab0391038502bb02b9693f2d23150f09070503011105f501010188000b0101000100
      (by decide) ⟨195, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block51 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,false⟩],391,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_07Block43 (.cons fangRankSevenAnchor315component_07Block37 (.cons fangRankSevenAnchor315component_07Block31 (.cons fangRankSevenAnchor315component_07Block25 (.cons fangRankSevenAnchor315component_07Block21 (.cons fangRankSevenAnchor315component_07Block22 (.cons fangRankSevenAnchor315component_07Block24 (.cons fangRankSevenAnchor315component_07Block23 (.nil)))))))))
      19 336 0x4ed0203000501010102121f1109010c0504eb021502010102020201072204030905020401010102140504e902050000390e012c0d02020b0805030f0301010110000000040203020406053a0b0327212409177c1504124f000716010d0201080907220c01e10191291f0c000000001300082a01d7020103000a01d80102020103040204046d102d720511010c01030201141500082b01eb0201020204020d1220010a020201010e0504e9020300000000050455190f2a330408230007018e0104e9020003a51ccc02b915ccb2adaf0cfad1b4e90799bbb9e5038af4f49901ecf9ac8f0183d1d1b34efde4851abfbaf51aa9f6d713e5bd8f08eabea706ccbf8503fad9830299bfd701a1bfe14baee9289bb11881e10ae28f0682a302d9ad0280e1019a8755cb318d17831a09e907ab03a503a302bb02b9693f2d23150f09070503011104e80102018700190101000100
      (by decide) ⟨195, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block52 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,true⟩,⟨383,1,true⟩],451,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      23 1308 0x702020201010108020e3c09033048011011000803cf01f7020003c91be002b915b6faa0d70cede2fa810792a8e09d0387ecf2b101eb8e91b70182cefbbb4eafb0bd1aa594ad1a8fe5bf330005018201e1dc8f04a682ff070005018201a09fb94ec9c92bd3c515f9d50ad7b707aec502f6f102ba9701a0d555cb2cf118ff210006018201c9010013018201f6010006078f01cd1be402b915cefba9d30cfc96e5e5079aa98df1038ba3f3d501ed95c5b30183e1a6c74f8797911ac2cec11aad87db2f000501ac01ebc4eb04aaeb9b07000501ac01a1d2fd4fa1cd2c84b915f9d50ae3b307aec502fa9515000501ac018901000501ac019b01000601ac01cd01001301ac01ef010100000214053015020115490207120c0000000f0203020402030202040f1603010c111026000b02cf01cf1be602b915dafbee910d83b0dbd7079ea9a4db038cffb4a701ee999fb10184aabc8d4fb38abb1ad1abcb1abbd8e92f000501a101f0b99904ad9fa907000501a101a2acdf4fcdcf2c9cf315f9d50ae9b107aec502fbe702ba9701a2e355cb2cf119a921000601a101cf01001301a101eb0101000039010103010202010102010b080516010d060601141a000803c501e5020003d31bea02b915f2fcf78d0d91e4c7bb07a6a9d2af0390b6b5cb01f0a0d3ad0185bce799508af18f1aeee5df1ad8fb851280e6dd08faa1f504b287c53f000501a901a3e0a350a5d32ccde715f9d50af5ad07aec502ff8b02ba9701a4971b000601a9011901000501a901d301001301a901e4010200003c060401191501010102060409020114000502a6010a020105280830600c11010606070e0f000a05fc0103df1bf602b90dbd808ae707beaadbab039adbb9b701f6b6efa10188f3e8bd5292a58b1bc7949b1bb0e1d92b00057d0197dc8904c0c0990700057d01a7faef52addf2de0c315f9d50b99a107aec50388f702ba9701a8b31b000c7d01df0100137d01d1010100000003e71bfe02b90dd9e7e2af07ceabb6d303a1c9bbff01fac5d799018b98bed553c1f2b31c8288c31beba691310005019a01abadc104ca90d1070005019a01aae1f753dde72ec2ab15f9d50bb19907aec5038fbf02ba9701ab9b1b000c019a01e7010013019a01c5010100001402060301023b071a040203060102011016000903e80104c1020003eb1c8202b90de89bce9307d6abe4a703a580bda301fccd8b95018caae9e15499d9871c9fc2d71c88c8ad2f00057d01b5969d04cef8ed02c9a0fb01ac95bb54b5eb2ef39f15f9d50bbd9507aec50392e302ba9701accf27000c7d01eb0100137d01c0010200000003f31c8a02b90e8583a5db07e6acbfcf03abeebfeb0280dbf38d018ecfbff955c9a6af1cdab6ff1cc38ce51280e6dd09c8e7d504d8c9a502cdd3b101aefcc355e5f32fd58715f9d50bd58d07aec50399ab02ba9701afb755cb2cf116811808fd07ab03f302ff02bb02b9693f2d23150f09070503011104b50101000004b1018400054c014001102d0b01030202010e0504ad0e000526010515050106030807000675010504040201100406050101020d020e05049d020402150005010101102910061d0b11091005048b0203010202112903011201230a030e020110050489022300080f0102010301020304010101030101010706010202021c0503fd020d000004a90207020210310903042a0610010c0504a3020b20080810240c0804050a05049d020613250a06050618240301010c05048b0201011328010215300c050a05048902090000049b020f050102040d07020606030404010e050276002b0101000100
      (by decide) ⟨225, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block53 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,true⟩,⟨383,2,false⟩],433,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      33 319 0x5af020a010404020101191805060607010e0505ab02030000010500811d0006029301059f0201000005970207050302030201011601010c0802010a08030201010116050595020a0b0402011806120c01050501010e050400000589020a5a104115061501080505874600051d01f902120201050005240104010203100101010201120504f70e00053d01f30100054b01ef02030302030101010129070607040301041005021500075001e7020201183b06071818260a030801080203100504e51600052b01d302035f501e0b01060502000004c70f00052701c302040101600115033c021e04010c0504c10203000004b7020100000106008104b32200050601ab020100000408020202040301012465010506150a591324011400000007090301840413160e6c1a040402010e2d00090d01049d02010400390101000100
      (by decide) ⟨216, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block54 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,true⟩,⟨383,1,true⟩],385,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_07Block52 (.nil))
      24 1579 0x6bf0200040006019801129ee8889b0af8f1d1dd07e8d195e7068aa2d88903d2fb9b9f02cdc5dccd1e00057a01019bd3deb5050010750112a4f4af04003271011d01000671011302be01be0103a30236dcb898d103851b9c02b901c8909dfb6f979eef42dadfa916b0b7d9169e9fe307bae7f3068ca6e504bcf1c531000502e0019c87e151ebd32dbbe716a5d7098bfb07bda702bf8d15000801cd012dcb16811505000501cd018501001201cd01039f010400001d04050104010201190803010b01020907071219000706ff01069d0200038d1ba402b912ceea9a930b95d9a9a507fd9b9dbf069aa3b3b103dcc8b8b702d4b3df9501cc9f85f3019eedbdbd71bbf587448aacd116ebac8116d8e49b12d586c71280e6dd07ceb9ab069caced0680a29f04c8d5cd03dde7db03ccfaf903a1cfb702d5a5c102c9a0fb02c4e8b9019fa2c953c38b2eb3bf16e0af09a3f307cae502c5d5018800080193012ec31681240500050193018d0100130193010507d401068d020003911ba802b912e6eba38f0ba48d95890887c0a1ab06a2a3e18503e1af878302d7eae0b901cea6b9ef01a0baad8172cea09344e293a51788e69516f686b707d8a28706a4aff104cec7d102c9a0fb01a0effd54aee72eefab16fddb09afef07aec502c8f968000b018e01811c020005018e0191010012018e01068c020005018e01f1020003991bb002b91396edb5870bc0f4ecd1089c8aa98306b2a4bcad03eafca49b02ded8e38101d2b5a1e774f2f6ab4691e0cd17c3dabd17b0caef07ebf3bf06b4b5f904daabd902ced19501a48ae556869f2fe78317b8b309c7e707aec502cfc162000b018901af1b02000501890199010013018901f0010005018901d1020003a31bba02b913d2f08bbd0be4f6ba8b08b5e6f2d106c6a5aebf02e7a2a69b01d7c7e3dd77e0e28947eda19f188dabef17f9e0b537000501890184b9a504e988e302d6e8b701a88ca75893c52882f71881e109e5dd07aec502d7db21000a01890116f5020006018901a3010013018901d001000503a601cb020003a51bbc02b913def0cffb0bec90affd08baf9b4c706caa5c5a902e8fde6ed01d8cbbddb78a9f7cf489994c9189c88f91888b1c337000501810189add304ec81e502d8b9f101a8f38158c9b3289bb11890b709ebdb07aec502d9ad21000b018101831a020005018101a5010013018101ca01000505f90103af1bc602b9149af3a6b10c9091fdb706dea6b7bb02f1c7aa8701ddddffd17b97e3ad49f4d59b18e5daab18d1c7892f0005019c01a1f3b904fadeef02e0d19301acf4c35ad6d92995d318d9e50a89d107aec502e1c721000b019c01c9010006019c01af010013019c01af010100000303010119450201093f0a0d01020a0d1016000803db01ab020003b11bc802b914a6f3eaef0c97abf3a906e2a6cea502f3a2ead901dee1d9cf7be0f8f34aa0c8c518f4b7b518e09897320005018401a6e7e704fdd7f102e2a2cd01addb9d5b8cc729ae8d18e8bb0a8fcf07aec502e3992100050184018755cb2cf117d7070006018401b1010013018401aa01020000059d020003b71bce02b914caf5b8a90cacf9d4ff06eea792e302f8b5accf01e1ece7c97dbcb9c54ba4a2c319a0ced3198c8bc138000501bf01b5c4f10586c2f702e796fb01b08fab5cae9129f7bb1994bd0aa1c907aec502e88f02ba97019aab27000501bf018101000601bf01b701001301bf019c010200000a1830110704144803070e010c0000000b130601480318530d010a20000718010d060501200c6c246c0f01020f0201011011000c02a30103bb1bd202b914e2f6c1a50cbbadc0e306f6a7c0b702fbecadf301e3f49bc57ecee4d14bfc899719be88e719a9addd2f0005019901bfadcd058cb4fb02eab9ef01b1dcdf5d99ed2aa8af19b1e90aadc507aec502ebb302ba97019bdf2700050199019d010006019901bb01001301990193010100000701010202010118543d240d0c120007018a010587020003c11bd802b91586f88edf0cd0fba2b90782a884f50380feefe901e6ffa9bf0180aaa5a34cffe39519eaa08519d5a1871280e6dd08ce8ad70595a08102efae9d01b490ed5ebbb7339bf119ddeb0abfbf07aec502f0a902ba97019ded55cb2cf118c71908fd07ab03c102ff02bb02b9693f2d23150f09070503011105860102018300290101000100
      (by decide) ⟨192, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block55 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,2,false⟩,⟨383,1,true⟩],457,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      26 299 0x4fb02060104040101010c5301162a0f1a0709100504f71700054901f30100055901ef0204061801300b0d021652090401010e050200001902030104121913151a03040c2200085c01e9020301071837070a303009030a02010e0504e50203000004d5021e56090d4e100102080502000004c92a00053301c30202040101011504110c0808040c0504c10203000002010301010201010a1826190b010e2500083401b9010005560104020501111701480f150a1a4d31060a0312000000090201020604030201012e0e052c0e24000a2201b302010000070a060404010806020a210b350a0504240217000b3701ad02010000049f0207040715035a5b0702030a05049d020300001a05070204020801070602261e1018270c06122d00090d01049d020104002b0101000100
      (by decide) ⟨228, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankSevenAnchor315component_07Block56 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,2,false⟩,⟨383,2,false⟩],451,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      24 349 0x4fd020100000105008104f70c000501c501f30201000013070d05060b081d01a204326c38320215000546010e1d1901b00436741a1d2e0a0c000a018f01eb020409050601081c6705173135152010000501ea01e9020300000f081a060e01aa150f01b5021e040c0501011000000017140303060603010103020f28221112272c0009420101060081000004d702010000750403040104010b0605010301013204250f0f1c02050601180000001a060602040704141209012b100a09150f011200003d00082601cb0100057601c502010000250501090601071d2c14130f03080c05010112180007720104bb02140d010401020101020b3f010215010107020201140504b91b00053101b50215010a0106011107300d0e0603010e0502000004af02050105080a0d17230101041502070201100504ad0203000004a102010000049f0251060208080b041809142b010c05049d02034b002d0101000100
      (by decide) ⟨225, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block57 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,2,false⟩,⟨383,1,true⟩],385,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_07Block55 (.nil))
      22 353 0xd01070418600d771b0b160804010e0f000a4701c50201000006a3020a050c0e301802021443011d0c05069d0203000016040101040101030a0c170f0903071e100000000d0d01011c3f0401060302020c3d000901bc010693020104000701e301f7020e0c0202010504101005021702010e0505f5020300000d060a017b080d081c3c220e140a04010101122b00087f01d70100057f01d10209070206065202162e1c100404010e0505cf1400051901b5020b0102040601080f18010d0901020e0505b31400051701af020109250903030205070503010c0505ab02030000050403026f0e111b6a040c0222010e0000000a0c0109010101010a0d0c012301031b03020101143d0009570105a10201000005990210030a02091612050f0201020c0505950202021f47010216300d0a130402010e0504000001060081058b02070301020202020201020f0207210304040202011405058702034e002b0101000100
      (by decide) ⟨192, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block58 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,2,false⟩,⟨383,1,false⟩],385,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_07Block57 (.cons fangRankSevenAnchor315component_07Block56 (.nil)))
      26 289 0x6cb02570208020201041b0a0112040e02100606020203140506c7020300001136027e07060114021401c609092001021031000901e70106a702010000069702160c5b0d234f042d09020c010c160005019001fb020320081506181405080505f90e00051d01d9020208010101246b010b06136c021e02010101120505d70203000005d30201000005b9020100001a0708010102042f000555010729071c1a0222010b07160b00082001b3020100000910040808020204010417050f0502363007121800085301a502120101010f7808011371070a130d0e05020000059b020100000187020204010102040901091302070642070f0e1314000000010b10230d0701851c0110018c441c0507030202124900090d01058d020104002b0101000100
      (by decide) ⟨192, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block59 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,false⟩,⟨383,1,false⟩],385,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_07Block58 (.cons fangRankSevenAnchor315component_07Block54 (.cons fangRankSevenAnchor315component_07Block53 (.nil))))
      20 172 0x106008106c30201000006a102062207011508020a050101010c05069d020300001305030103092a1519040c0501010e300009750106910200051b01390101806e060a120a0501010c0d00082601f5020100000106008105d502010000020804012559110a0306017d03230e1e00083401cf02010000180b01030101071d1210061204090114000514011204050701012424030d010107050502101100090d0105b3020104001f0101000100
      (by decide) ⟨192, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block60 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,true⟩,⟨379,1,true⟩],451,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      26 1356 0xa09060301037b011505011277011b0a10000a08ca010583020003c91bd002b9159aa7b7b30cdccaee850788e2bd910383e187f501e8d3eb930181a0ada74dc6ceb11a8281e119ecefbb340005018501d680cb04a682ff0700050185019ec99d4ec9c92bd3c515dca90ac99307a4d902f6f102b6f301a0d555cb2cb518ff210006018501c90100120185010582020005079901fb020003cd1bd402b915b288b49f0ceaebb8f90790d891b5038793bea901ead8beff0182b194e34e9dbfd51a9f94c51a89eac7330005019b01dfdc9704aaeb9b070005019b019ffaf14fa1cd2c84b915dca90ad4ff07a4d902fa95150005019b018955cb2cb5199b070006019b01cd010013019b01fa0102000001010700060898014609181848010e07000806aa01f7020003cf1bd602b915bdf8f2d50cf1fbdeb30794d2fbc70388ecd9c301ebdae8f50182f9c8c14ec8f8a71aadddf71a98a88d330005018201e4c9fd04ad9fa9070005018201a0d3db4fcdcf2c9cf315dca90adaf507a4d902fbe702b6f301a2e31b000c018201cf010013018201f6010200000003d31bda02b915d5d9efc10d809ca9a7079cc8cfeb038c9f8ff701eddfbce101848aaffd4f9fe9cb1acaf0db1ab5a39911e8ddd108eea5c904b287c54200057d01a285af50a5d32ccde715dca90ae6e107a4d902ff8b02b6f301a4971b00067d01190100057d01d30100137d01ef0100067d01df1be602b90daafe8a8307b4a9ccd70396b6b39301f3edb8a50187bce6b151a4bdb71ba2a9871b8c94bd2a00057d018bb8ad04c0c0990700057d01a69aab52addf2de0c315dca90b8aa507a4d90388f702b6f301a8b31b000c7d01df0100137d01db0100067d01e71bee02b90dc7bf9feb07c494f59f039d9b9ffb01f7f6dffd0189deb5a952d29fff1bdccecf1bc68ad52a00057d019eefc504ca90d102c5e8e701a8fdd353dde72ec2ab15dca90ba1fd07a4d9038fbf02b6f301ab9b27000c7d01e70100137d01cf010100000003eb1bf202b90dd5dfeadf07cc8ac9c303a0cdd6af01f9fbb3e9018aef9ce553a991a31bf9e1b31be385e1310005018001a8cb9104cef8ed02c8a6d901aaafa754b5eb2ef39f15dca90bade907a4d90392e302b6f301accf27000c018001eb010013018001c90101000004bf020003f31bfa02b90df2a180c707dbf5f28b03a7b2c39701fe84dbc1018d90ebdd54d6f3eb1cb486fb1c9cfbf911e8ddd109bc82a904d8c9a502cdd3b101ad92cf55e5f32fd58715dca90bc5c107a4d90399ab02b6f301afb755cb2cb516811808f107ab03f302fb02bb02b9693f2d23150f09070503011104be010200000401860007029301165f3b2206010e0000000c050402020102010622091203020101101b000a02a601b902120204031b07000502b5010a0504b302060101010101140904340c2018010503101600056e011323080104042410190a0504a3020b010202010d0602040402010c031c00055f019d020503070117090404010302010e000537018b021515060e01040204030201020e000574010c112d020d2b1208080503fd020f000004b102060102010240031d1b050c0301010e0504ad0202080a012d0201102b05080105010101100504a302010c05220e102f0409054500057f01070504010101040b0109040201010309020101011405048b02030404020c01160c020101010c050489020b0000160105010102010101010f1e060e04010102120000001b02450005090102010106030204020305030203020202020304010606070303201a0009410104a3023b010d2d0a05070202010a05049d02150d050202060405030104010c0504000004a102100708010e010103020403050c05049d020338002d0101000100
      (by decide) ⟨225, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block61 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,true⟩,⟨379,1,true⟩],391,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_07Block60 (.nil))
      22 1444 0x6af020004000601a00112b5f8e6df0b86e28ab907f2c687bb0691fdccf503d7cbae9302d0ecd7e901ca8e81bf019d998fb170a49da32c000c740112d586c711e8ddd10800086c0105f89f9b04002a68011f01000668011302a801ae0103990237a1eab49d038d1b9402b943afab9516cce88516bab98707c4a2d7069caced04c2c88128000501c0019fa2c952d3b72df5bb16e0af0997bf07a4d902c5d515000801c0012ec316811305000501c0018d01001201c0010397010400000804030202010101023a030104050115000507a0010d010302030202010b0d0e0a0c03030501011213000b04e601911b9802b912cdd9e3cb0b9582d5ad07fcddaad70699f3a19903dcabc78f02d49f8e9d01cc92d5ab019ee3ed8571b584df44869cb916e9fae916d7b49307cdfea306a4aff104c8b29502c5e8e701a0effd53be832eb0d716fddb09a3ab07a4d902c8f963000b01a401811c02000501a4019101001301a4019d010100000903070301010b0d1a11010311000a088e010681020003991ba002b912fd9bdda30bb1c3eb9508918bf18f06a9dec9e103e5ebf98702db83fb8501d09bfd8373d6d3d745b3ff8117a4a0b11791aaab07e1b5bb06b4b5f904d486bd02cb91e901a48ae555939b2fa78f17b8b309bb8307a4d902cfc163000b018601af1b02000501860199010012018601068002000508880103a31baa02b913b8ce95b10bd595a6b708aac6899506bdc4dcbb02e3c2838701d5a7ced176c0d6ad478d9a9b17ed8fab17d9de89340005018601f9dab904e2cfef02d39e9301a88ca7579dd930bb951881e109d8d107a4d902d7db21000a01860116f5020006018601a3010013018601df010100000003a51bac02b913c4bed3e70bdca5cbf108afd1dae306c1bfc6cd02e59b9ea101d6a9f8c777898a8b47b8d2ed17fbd8dd17e89bcf11e8ddd107fec89f04e5c4f902d4edb501a8f38157d2ff30d8e31890b709dec707a4d902d9ad60000b01ac018301000601ac01a501001301ac01d901010000450317010a0902020407020d0c0000004002040106040f180c0606010c22000b02a601af1bb602b913fff18bf50bfff7879308c98bf2e906d5a5d9a702edd9a6a301dbb5ca9579f38ce14991ee8718c4c7d718b0cfad33000501840196ed9d04f48eab02dcf9df01acf4c359ddbd2995d318d9e509fc9507a4d902e1c721000b018401c901000604d001af010013018401bd0101000005b9020002fb1bb802b9148be1caab0c8787accd06d9a0c3b902efb2c1bd01dcb7f48b7abbc0bf49bda6d918d3918918bf8cf3380005019d019bdb8304f783b502dec98101addb9d5a92e329ae8d18e8bb0a828b07a4d902e399210005019d018755cb2cb517d7070006019d01b1010013019d01b80102000008100105010803150c22020b0a06090110000018000b019101b71bbe02b914afb385cd0c9cb89cfb06e59181ef02f4be938b01dfbef1ed7c94dbd94abfd0cf18feed9f18eac5c52e0005019101aaa4b504ffe2d302e3b6e701b08fab5bb2d529f7bb1994bd0a93ed07a4d902e88f02b6f3019aab27000501910181010006019101b7010013019101a9010100000b040c010e31060c000a02a60103bb1bc202b914c79482b90caad8e7ef06ed86d69302f7f0c9bf01e1c3c5d97da5c3954b96c1f3199c80831987c0d111e8ddd108b480810585cce702e6d5ab01b1dcdf5c9da132d7b519b1e90a9fd907a4d902ebb302b6f3019bdf5b0005019e019d19020005019e01bb010013019e019f010100003906030105090f130d04090201010e140007018d010593020003c11bc802b914eae5bddb0cc089d89d06f8f794c902fcfc9b8d01e4cac3bb7efedeaf4c98ebe919c7dc9919b2f9a3158dfce308c2c9b30784d4a1049cb2c702ac9c8b019be5f54d99c12af1dd15dca90ab1bb07a4d902f0a902b6f3019ded55cb2cb518c71a08f107ab03c102fb02bb02b9693f2d23150f09070503011105920102018600250101000100
      (by decide) ⟨195, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block62 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,true⟩,⟨379,2,false⟩],461,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      24 359 0x4fd02000502a301f90206193018084c0c02040e04010c0504f70203000004f31800097c01dd020100000615040101031007020b21010103101002011200000009070306030121000579012f0f09010c070c03020101160c000a3601d10201000002020f0413166a020d592c1b01070e0000000107020a060301256b01091407451710120c06012b000b4201cb020100000106008104c1020100000705030201042562161701361b390106100000000d030603020202010202190b22021209060101021438000a4801bb024f0f070458050f0508050200000b0f0227660624480e19090d09010101100000000203020302050203070202190a010d07020308020116060501031a3e000a5401b30201000004a5020a01010401010101020313160301100c100502000004010301040701040a010c170108050c08010101060c0d061800000009032e5f010c060601184525070d1102104a00090d0104a302010400270101000100
      (by decide) ⟨230, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block63 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,true⟩,⟨379,2,false⟩],399,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_07Block62 (.nil))
      21 360 0x6a3020803020303020900050190010b0c011601010d010801021605020000140304010402010101010b26050708051f04122300073f010685020c08020102230c0103090a0e0005760106810203000038060f0713171101031f0211000541011a120302010201101808182202020e0f000a2f01e302010000060c03010225220101031b0105010e00000009011d076901931e01020201010c25000a019c01dd0100052601c1020a382f0130301f010507020101010e05020000010500811900077601bb0201000005ad02360b041b130c040105080a0505ab1600051d0106008105a30237020501020401011007170318010e0505a1020300000105020202010a1a501606051f4824031b04020114000000040c0303010303020102020112020a030201120c03020718030201011c51000935010595020d04020401020b04210206040a010101100505930203000005850208026619470d030a0805058302032c00270101000100
      (by decide) ⟨199, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankSevenAnchor315component_07Block64 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,2,false⟩,⟨379,1,true⟩],443,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      27 406 0x1501030604040211060d220205150a02101100085501a502140e4614460808010f010a0505a1020300000597020407183f08011838090716030c05059502230202020202010208030c01210704051005059302050000162359110201482c1c1408090c4d000752010587022205210e0a09040901020a0505831100051f01ff0100053d01fb020f0204030101010d1903050c020e0e0504f71400053901f3020100000113040b120c026c243c1c1907120403101600085c01df0100055c01d302060203097143120704010a0504d1100005019101cd0209040501193e080e0c3b25010c0504cb02030000100306070b2d0c0902080c020a030e000000030701030203060b450210010e070e37000901860104c10201000004bd020c01020408500948280602010c0504bb02050201030101010301030201010c0b0c090201010405070404011a0504000004b5020301074910303202100301010c0504b30203000004a7021101010156090103151825070f0e0e0502000004a502090402140947193710010f0106030e0504a302037d00330101000100
      (by decide) ⟨221, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block65 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,2,false⟩,⟨379,1,true⟩],385,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_07Block64 (.nil))
      18 366 0x2f0e04020203240b080915180c0000001f0104030501121d1507180605021e00095f01010319070448111102246c020c0907040101011414000a5b01d9021f010d0102140e0e051003010c0506d50203000019020203010123030811050d0513052500052a015f03090b0c0d1c0801080c0a03040e0f00071801070f01050405460202080e010504020110110009600106b50201000006a502360901020d000501010102060c020101100402011106020118050200000687020a08064a740c060101010a050685020207643e0f051606060101010c0506810205000017140401080937160b040a00004700085e01e502040304144e010a0204690a0505e31000051701df0206193f0203041503530504050c0505dd0203000005c302070404011a1005020307050208010e05020000510b010301023200052101010a1a041f01022201140a0007240105bd0201000005ad02020303010201010c0c18040d07020e0505ab02031d00230101000100
      (by decide) ⟨192, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block66 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,2,false⟩,⟨379,2,false⟩],433,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      31 251 0x5c102120708010101081c092012010a010101100505bd0203190006700105b10200052301a7020402030102010106011b012c020e10030101120505a50203000005990201000005890211010c4a0509080105070a050587020300000a0312080402040101030806104903042b080101140000001f04050e010219231712360103040e5e00050101061201000005810400051001fd020100000106008104f70b00051e01e1020b010b040807156c01931c04020c0504df0203000004d51900050601cf0100051c01c50206020501020343050705010b08050e0502000004bf1700050601b70100050601a90201000004a7020109003b0101000100
      (by decide) ⟨216, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block67 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,2,false⟩,⟨379,2,false⟩],381,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_07Block66 (.nil))
      20 369 0x6fd02320102070108000501df010b0c0f1e060d010a06071405020000791708040401013102033d180d0404010101122200086401df0207042d025402041002246c020901020a08020102140506db021510060203091b0c1104010f010f060210050400000806060e1c05170111091905181b013f000701f8010901013402741e0608130e15019d07340310000014000a6501b90215040504010c01053702160a02010e0506b7020c03070e12046208021a0a48170d0a03170112050400000c0d0b0b0401021224140b1403040314190101014000061a010d04010a010602020103010101402a0101241003141500097a0106a902010000068b0201000005e9020e03020501050202010d160119080201011901030602160505e7020300000191011d280120050e0520090506010e3d00083601e30201000014110501023601930d161201990513082e02100000000d0c020a050804300536071f07030701102c00090d0105c5020104001f0101000100
      (by decide) ⟨190, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block68 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,false⟩,⟨379,1,false⟩],381,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_07Block61 (.cons fangRankSevenAnchor315component_07Block63 (.cons fangRankSevenAnchor315component_07Block67 (.cons fangRankSevenAnchor315component_07Block65 (.nil)))))
      13 785 0x1104040607271a07040a020101140e000605a6010601070219080d100b0a110a0c0d000a4a01f702050204210a0d090703010a0506f302071802410502020c3a1a051001010e20000550010901e101030706011d070468041a08700f030a0610000701c201054a01f50202040400050196010131220e510f2402080102120506f302170b02121403060105090a010c0506f1020500000e09080103043603140b0d03073100103601d702030613063e044212120b010803020e0506d502030000020207240201827c0f01040a052500082e01010600810000000006b302010c000e05cc012e020b0d0e0802030f02020101010e0f000518010f050104010101010c2003020c02080101011213000c0597010601f70111e2e5b1e50ad4f084a307cef4cc990f000501e80103c6fad6e105000a01e3010197d3c7cb05001001de011280e6dd11e8ddd108000801d60105f89f9b04ae94bb03ccfaf903c892dd038ed7e102c9a0fb02c5e8e702b68baf02808bb501fdb58901ba86e90199d3d30198869f0184f2cb6de0a96ccdcd4fdead41ecff4194fb3e82a3339bf132d7b52ca69924cae32499ef1aca8f15f9d515dca962000601890107a8c703000f018601350100060186011302b001ef01010204010f2f0809013f07010c0535a8b095af02ff1b8602b905f6a1e5f702c4fc99b301c2fddc856ca9b39140ff9ed715e6e6a715d58a9d07a2a28d0680a29f04ae94bb02b68baf0199d3d34fdead2ca69915f9d508ee8507aec502ba9760000801aa012cf116811708f107ab02ff0b001302a001b7010300000c040403021813010201010c020802011016000a028d01060194011286b6ed870aeaa0f4d107de97c183068292a4ad03ce8afc9b19000a7b01019a83d48905004276011c010018760106d10103af023693a4c79503851b8c02b902ca87eb8101c684d9e76e82ceab4281c8cd1692c2bd1680c2ef07b0ebbf068ca6e504b6f3d902c5e8e7019c87e150fe9f2cff8316a5d708ffe707bda702bf8d02b6f3019a8755cb2dcb16811608f107ab038502fb02bb02b9693f2d23150f09070503011103a801037a000d0101000100
      (by decide) ⟨190, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block69 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,true⟩,⟨373,1,true⟩],463,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      20 1175 0x1b34120e5807050606010a000000080304540a0315300b100c0d0c1b000b02c501cf1bbe02b91592b4b9bb0cd7eca2bd078691bde90382d0d1ad01e7fd979b0180f09b8f4da9dd8919f8a9b919e39f832f0005019901d2e39304ad9fa90700050199019e8e954fcdcf2c9cf315b0a70ac59b0795f702fbe702b1fd01a2e31b000c019901cf01001301990187010100000a020b010a1d0411030305020c12000701ad010581020003d31bc202b915a9e5a48f0ce5effc89078df78c850385fc97b901e9fddaef0181fedd934dff9ea51a95819519ffdfb734000501ac01dcab8704b287c507000501ac019fbd8150a5d32ccde715b0a70ad0ef0795f702ff8b02b1fd01a4971b000c01ac01d301001201ac01058001020000050405010202020101012308041304010101120000000102184101361d1315040a27000a07c10103df1bce02b915eff7e48b0d8ffb88ed07a5a7f6d9038ffee9dd01efffa5eb0185aaa39f4fffe1f91aeb88a91ad5a0d311c4cfff08f982e304c0c09902c0d4c901a3c9c552addf2de0c315b0a70af3eb0795f70388f702b1fd01a8b35c000601980119010005019801df010013019801eb010100000b06040201017c0a0a101424383513000b019901df020003e71bd602b90dac82bc8507b4f393910396d5f5f501f480ad930187c7a7a751aae4b11ba4b7e11b8ea1bb2e00050199018c92cb04ca90d102c5d0ad01a6a79d53dde72ec2ab15b0a70b8b930795f7038fbf02b1fd01ab9b27000c019901e7010013019901de010200000107062b5f0d010e01821b050301010e150009058e0104d9020003eb1bda02b90dba8695d107bcd8e1ad039a81bc8101f680f0e70188d5e9ab5280a5cd1bc18fbd1baae1ef2f000501800195dabf04cef8ed02c8a6d901a7d68954b5eb2ef39f15b0a70b96e70795f70392e302b1fd01accf27000c018001eb010013018001d80102000004cd020003f31be202b90dd68dc8e907cca3fde503a0d8c89901fa81f88f018af2edb353aba8851bfabef51be3e2d73400057d01a8eaa704d8c9a502cdd3b101aab3e155e5f32fd58715b0a70bae8f0795f70399ab02b1fd01afb727000c7d01f30100137d01cc010200000003f71be602b90de491a2b507d489cc8103a4848ea501fc82bbe3018c81afb75480e9a11c9796d11c80a38b11c4cfff09b2b29b04ddb1c102d0a9dd01abe2cd56bdf73085fb15b0a70bb9e30795f7039ccf5700127c01f70100137c01c7010100000003fd1bec02b907dfe281ab03a985b7b701ff83a1a1018dd792bd55818b8b1cc29a9b1cab83d917f7859709c0de8907fd81dd0489bacd01f9b3c70195d291518ee723d0c115b0a70bcba10795f703a1c502b1fd019a8755cb2bdb16811808df07ab03fd02f502bb02b9693f2d23150f09070503011104bf0101000004b1020c0101010117080104060602019000054d011201010102080909060a03050c0504a3020c10220e060a3008040201020c05049d0203010e020129060109072010030504020201120508000004af0206033e00051001010f071a010c0504ad0228030102010107080105090101050a02100504a3020d0203030706090401010103050701011005049d02073500250101000100
      (by decide) ⟨231, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block70 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,true⟩,⟨373,1,true⟩],421,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_07Block69 (.nil))
      20 1172 0x5f1020003a51b9402b9139cf3d9c90bc4c5b5df089ed6948d06b4a6c8c302dfc7b1af01d2f7d0e97597e5e546a7f0a317cb90b317b7fae111c4cfff07eeb09104dbe9d702cfbadb01a8f38156a1b12ff68d1890b709cae90795f702d9ad5e000b01890183010006018901a5010013018901f00102000005d3020003af1b9e02b913d7ade49b0be7ced5dd08b7dce1e706c7e4cc8902e7f4a0cd01d7f8f9fb77fc8aef47fdd3a91892ebd917ff9be33d000506de0186a3f304ea95c502d7b6d101acf4c358a7d33187e718d9e509e7fb0795f702e1c721000b01a001c901000602d301af01001301a001d201020000062c5f22073e2d0920050a10000d06e401b11ba002b913e38699c50beed0c2c308bcde8af906cbd7b39702e9ca83d301d8f99be578c3abf148a8b3f718a197c7188dbbfd14add8b3088b87ed06e4c891048991d702a1c2db0195d2914ab9b129ae8d15b0a709ede50795f702e3995d000501b3018755cb2bdb17d71b08000501b301b101001301b301cd0101000006181301010303010806010302010e0000000f030301020201170a0a0202010c06010204122a000b01a901b71ba602b914868fb9c30c83d688f506d7afe8c102eecbace501dbfa81a37a998ef749a8d5e118cc9b9118b89ccb14d1e6850899b3db06f0ccd70490ae8102a5c49d0195f58d4bbdb729f7bb15b0a709ffa30795f702e88f02b1fd019aab5e000501a9018101000601a901b701001301a901bd010005048b0101011938090605124a03160c000000050766043323010c0c0119000c02e601bb1baa02b9149dc0a4970c91d9e2c106df95b6dd02f1f6f2f101ddfac4f77ba7d0fb49fe96fd18e8f2ed18d4dcff14e9ef9108a2fbcf06f8cfdb0495969d02a89ac90197a3f94c95bb2aa8af15b0a70a8af70795f702ebb302b1fd019bdf5e000501a7019d01000601a701bb01001301a701b301010000080518351217024a0a0403060c000000681e2a111f010402081e000b01bf01c11bb002b914c0c9c4950ca6dfa8f306eaedec8702f6f89c8301e0fbaab57cfdb4814afeb8e71993f6b718ffbdcd158dfce308b1a7bd0784d4a1049cb2c702ac9c8b0199aa9b4d99c12af1dd15b0a70a9cb50795f702f0a902b1fd019ded5e000501bb01c71a02000501bb01c101001301bb01a501010000020c04010118420648180403050604031000000002031351124e0105070d230008120145011a1104020f0207020a0b000b019d01c91bb802b914efab99bd0cc2e6dc8b06fab988bf02fdcfa89b01e4fcb1dd7f9ab8894ca9bb9f19cda5ef19b8beb52e0005019e01c4b7a504a682ff070005019e019c87f34ec9c92bd3c515b0a70ab3dd0795f702f6f102b1fd01a0d555cb2bdb18ff210006019e01c9010013019e01930101000003030d06081b741d08450b1f170703011016000c018b0103cd1bbc02b91586dc84910cd0eab5d707829ed6db0380faeea701e6fcf5b10180a8fa8d4cfefcbb19e9fdcb19d4fee911c4cfff08cdff9904aaeb9b02c0d4c9019db6df4fa1cd2c84b915b0a70abfb10795f702fa9502b1fd01a28955cb2bdb16811908df07ab03cd02f502bb02b9693f2d23150f090705030111058b01017f001d0101000100
      (by decide) ⟨210, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block71 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,true⟩,⟨373,1,true⟩],381,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_07Block70 (.nil))
      17 1343 0x5030801060d1007591e07030c036c1113011213000c08b0010601ef0111bee3e4ab0abfa2a2cd07bfbd86b70f000501e00103bfe0e0ef05000a01db010195a0a0a505001001d6011280e6dd11c4cfff08000801ce010503aa01a5a9b503ccfaf907000505bc0188afef02c9a0fb07000505bc01b1978102808bb507000505bc01b78de70199d3d307000505bc0182e5a56de0a96af1c34ebce341ecff4090f53d84cd339bf131f0db2bccb724cae323d0c11a94a115f9d515b0a72d000601810107a8c70795f706000f7b01360100187b0107910103c90234bcabad8102ff1aee02b905eaa1a1b902bfe9d7bd01bff2ce8b6acdf2bf3ffbc4d915bacf8915a996f30793c5830680a29f04a5a9b53c000501e00199d3d34ebce32bccb715f9d508dc8b07aec502ba9715000801e0012cf116811708df07ab02ff0b001302d601c80103000003042b0501010d02010a01010c0000001703050301010a0e13021101050301011026000808db01040603010301190c0305030102120202011212000a0584010601a00111e1ed84a90ad4a7e8ff07cec181ed05f5f9d6e303c6e2cdd519000a0187010197cbc4c705001001820112a4f4af11c4cfff0800087a0105ec9ad504002a76011f01000676011302ba01f10103bb0235a5c78cfb03851af402b902c4eb80cf01c2f3b3c96ca3d5c540fbe6c315e5d2d315d3f7c107a1f0f1068ca6e504adf6f736000502c4019c87e14fda912ca3ed16a5d708edc907b79d02bf8d15000801c4012dcb16811605000501c4018501001302c401b8010300000006000601d7011290ced9d10af0af9c9707e2c6a6b50685c4f39b03d08fdedd02cbc28ce71e000501b901019adaca9f05001001b40112d58603000506a2010801ac0105ec9ad504b9b3cf03dde7db03c0f6b30396dbdd02d5a5c102c0d4c902bcaaf30289b9cf01f9b3c701bde6c5019fa2c90195d2910187c99f38001e018001290100060180011302c001cb010102020201010202010e02290e192011100536b1ec8cf3038d1afc02b901c6f4baf16ec0d9cd42a6e8fb169f828b168cf8a907b580d9069caced04b9b3cf40000501c0019fa2c951abf92d98b516e0af0984f10795f702c5d515000801c0012ec316811505000501c0018d01001302ac01a501030000140403020101020101090f0111060314020112180005120118060301011602090b0418020c0d000c0296010601940112a7ffc4a50afeb2f5e307ecc8f8d9068daac1b703d4e6a7a102ceedd2f301c8f4fec5019ca28d8b2800426c011c0100066c0113029101b90103a30236f7feccef03911b8002b96fcf9bd142fcaa9716bbd9e716a9b8dd07bec8cd06a4aff104bf91fb02c0d4c901a0effd5294ed2dd2d916fddb0990c50795f702c8f946000b01a501811402000501a5019101001201a501039c0103000013020206020d09014603090206020e15000c02b50103991b8802b912d6e199cd0b9abaa8fb0880ce9da1069cf5ddef03de93b8a902d5c4df8b01ccf685ed71ec9fd944a7accf16f5899f16e2b9c507d1d8b506b4b5f904caced302c5f2e701a48ae553e6d52ec7a117b8b309a7ed0795f702cfc15f000b01a101af1b02000501a1019901001201a101069901010000030206010302011c1412020202010e15000901900105f7020003a31b9202b913919ba49f0bbdc3c8f90899d4eafb06b0b3e1b502ddf1cea901d1f7aeff74d0c4e345fd8fd517bce4c517a9dac711c4cfff07e9cc9704d8fac102cdeedd01a88ca755ecf72fd8fb1881e109c4ff0795f702d7db02b1fd019a8755cb2bdb16f51a08df07ab03a302f502bb02b9693f2d23150f09070503011105f60102018700190101000100
      (by decide) ⟨190, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankSevenAnchor315component_07Block72 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,true⟩,⟨373,2,false⟩],443,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      29 381 0x5b7020502010c0d47010e2e240c0107030101101400051401a9020602010712451b54010901020e000501a70105970206020402120743010f010c2f31010e0505950205080319035f4904090506010c05040000058f02090203020102020515140e0b05020e05058d02030000058b020805024e0c02040a0c024804090704011005020000021224621b5b0422041c02010c000000140b0b13010f131115010a730009019b01058302040401011816040c030201050c0505811300052b01ed021f05090912130505030f01010c0502000004e10202040203640f0405540803020c0504df2600051b01db0205070104011802480b0d300f09140401100504d90203000004cf1c00057101c90201000003090c040101240a0611051309070e0000004e0202030702030404010101240b010d1d0205050304162e000a3301c1020100000701130101040301011602141c1e04010101120000000f040301870b03061e542a0c070c290009130104b30201000004b102010a00330101000100
      (by decide) ⟨221, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block73 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,true⟩,⟨373,2,false⟩],375,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_07Block72 (.nil))
      22 365 0xc0424551401264814121d0203010e000a700107af020801160201591f230d020a0204070e0507ad0208030104170346020210360e0a0c0c012600056e0107990204020b01090201301602184812070e0507970203000012080801021d140e070101090a0b06011000000057010437080e08031202070503020e3c000901f30106f702060e07014a0605013a1a03160c0506f302210501020101020102120611060e0408100504000006d10201000006bf020105010b460e0d3024190a0506bd020f0801010101180f07060b0604010e0506bb02050000069f02075c06070907012c34010a05069d6800056e01fb020a010206020403060d0515010a040805100505f90203000001030402255c020a0217334602021e05102b00081c01f5020100000901020c740f0122610d022002010e140007360105d70201000005d1020a0502183012040218370512050e0e0505cf0203000005c102010d03185a3a130e03090a05022f002b0101000100
      (by decide) ⟨187, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block74 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,2,false⟩,⟨373,1,true⟩],435,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      30 392 0x5c302040401010106104903104e1602010e1200053a01b9020104075f0102143c041e040d00060188011d08130c0f012317020a01020c00000f00085e01a9020f31030609040201080b00056201990208090310085b052f22100a0505950203010325010a05040b0201020c05040000059102110101010102070b09110c0b04050e05058d02030000320901091b0c111321040a46000701ae01058d02030103070e510346071910010c050200000585020302030201184813041923260c0505830229010102020104250304090a05010e0505810205000004ef02040201030102030102010101012601070101010907060201180502000004e1021d37293c0c09040304050a0504df6f00055a01db02040107010711480f5105060504050e0504d9020300000106008104d1020100001d010606040101321401061a0202010110330007410104cb0201000004c3020401030308400d03070e531404010e0504c11b00051701b50207010101010d1606071504010c0504b30203000004b102011a00390101000100
      (by decide) ⟨217, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block75 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,2,false⟩,⟨373,2,false⟩],449,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      28 332 0x5ad02040b06010b0d6a0c020e164628230e0505ab02030000059b02010000140b0506080703100e183812060a01100101120000001f010101bd0613030a2a015b6712064400067a01060180010000059302010000058f02019f020b167a020807070a01020c05058d0203000040140102040602030102020e055a021f0a0504010101160000000b04170701080d060321392d03020101104b000901a80105870200052c01f1020100007c0906040404061e02010e3012370e140008018601e5020100000106008104df0b00054401d30205050602080103010a00051d011c2103180801010102160504d10d00051d01cd022c040b070102010109350b03011506040101120504cb0203000004c50201000004b7020100001518367b25021d156a3f12200135000514010d01bc28082e018f17021c020c0303010e1100090d0104b3020104002f0101000100
      (by decide) ⟨224, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block76 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,2,false⟩,⟨373,2,false⟩],397,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_07Block75 (.nil))
      20 327 0xe03090c0b0102010120450703061c0c060112000653010b120302290904713122146c0b2b2c040401010114000017000a3701d7021901030202011e06022103020c0f0701100506d502030000741106060402020428131a0e0d03200e05021200002f000826010501d20106a502010000010337018401011a360201a20306270202170009720106810201000005fb0206140102020102100008050118080201011510160505f902030000030410257e0b0228011a140801a21125011021000a6a01db02060d0273050d0c0209035c0e3c010e05020000060a060307013601901201d3010e1a0c0403102800083a01d702010000190502370189182b010b01a91d010b04010210000000760b01030b010a010102021b1b01032e020231071430000a1c01c502010000770a1f010d060321240d04380c1200090d0105bb02010400210101000100
      (by decide) ⟨198, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block77 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,2,false⟩,⟨373,1,true⟩],375,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_07Block74 (.nil))
      22 364 0xa1907010267265516050c01170d000901900107b302130603180c15010604050a0507ad020818371102102e12130d04030c05040000079b021203010201051a0a1008050107020e0507970203000006f90209020201072704080605010101010e0506f7020c040502010112071a07070202030101100506f302030d0b0330180214024d050501090e05060000030b07120b075c1268360c0b01010e0189000901a90106d30201000006c10226023a0e1848030e010402010c0506bd02050119370b020402040c064812040201100506bb0205000006a1020607680206083f0902080e010c05069d0203000005fd02280102010101010c0b02080f01051301100505f9020300000106008105f7020e09020a020c160210090a0505f5020300000b030706040313290e0d0506010c0e0000000a0501030602080b3b020611050306011001a00009240105d70201000005d3020a060814040a0407070113010c0505cf02031b00250101000100
      (by decide) ⟨187, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block78 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,false⟩],375,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_07Block68 (.cons fangRankSevenAnchor315component_07Block59 (.cons fangRankSevenAnchor315component_07Block51 (.cons fangRankSevenAnchor315component_07Block50 (.cons fangRankSevenAnchor315component_07Block49 (.cons fangRankSevenAnchor315component_07Block48 (.nil)))))))
      24 183 0x68d02010000150702020204040201010201260f012312320402141b000a019501ff020100002a0705010204084e091503071d0705050101121800082301e302010000040d0102370180071902366c21120203171a010201141b00085201c50201000005bf02040e751a0106184a0f19020915030101100505bd0203000006130c0a040101012f070c2503010302160b110114000000040e06030124127d033b019b1644010e4800090d0105a502010400270101000100
      (by decide) ⟨187, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block79 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,true⟩,⟨367,1,true⟩],445,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      28 1627 0x3c11b9802b91496adcacf0c8db4f9c906dce4c3c502f0f49cf901ddac91af7afc89d349e485e518e090d518cc81f7300005018101a085c7049cb2c707000501810196eec14d99c12af1dd1584a50a87af07879502f0a902ad87019ded55cb2b8118c7210006018101c1010013018101b9010100000003c91ba002b914c4aefbc70ca982ca9106ec8fd3ed02f7bdc8c101e1a4f8a77d94c2eb4b8ca88d1998c9fd19848daf350005018401b2edff04a682ff07000501840199c6c94ec9c92bd3c51584a50a9ea707879502f6f102ad8701a0d51b000c018401c9010013018401a701010000059f020003cd1ba402b914dbafd4830cb6e9b2b506f3e59c8102fae29ea501e3a1abe37ea0dfb74be0b9a119b4e6d119a0938b380005018401bca29b04aaeb9b0700050184019af2cd4fa1cd2c84b91584a50aa9e307879502fa951500050184018901000c018401cd0100130184019e01020000059b020003cf1ba602b914e6f080a10cbddce6c706f7d0808b02fcb4c99701e49fc5c17ee6eddd4c8ac1eb19c2f4fb19ae95f9380005019a01c0fca904ad9fa9070005019a019bc8cf4fcdcf2c9cf31584a50aafc107879502fbe702ad8701a2e31b000c019a01cf010013019a019a01020000010504050f0801060d040a030c010e14000703a8010593020003d31baa02b914fdf0d8dd0ccbc3ceeb06ffa5c89f02ffd99efb01e69bf8fd7ff38aa94cded2ff19df91cf19ca9bd5330005018501cab0c504b287c502bbc0ab019cf4d350a5d32ccde71584a50abafd07879502ff8b02ad8701a49727000c018501d30100120185010592020005018501fd020003df1bb602b915c2f2e2910cf4f887d70796a6a0db0389c7a0a701ec9193b1018397e08d4edb86bb1ab3e7cb1a9eace9330005018501e6cd9904c0c09902c0a3d501a0f8df52addf2de0c31584a50addb10787950388f702ad8701a8b327000c018501df010013018501fc01000502a101ef020003e71bbe02b915f0f493890d90c5d89f07a5d1b183039090cbef01f089faa90185b099a55083a8e31aeca0f31ad6b8a111a0c2ad08f9b5d104ca90d102c5d0ad01a3d0e753dde72ec2ab1584a50af4a9078795038fbf02ad8701ab9b5f000c02a001e7010013019c01ee01020000090507000505ec011e04521b22700318060301120c000a029e01e9020003eb1bc202b90d9eacc0c307ada6f9970393b5a1d301f286ade50186bcb5f150d7b9f71b88bdc71af2bdfd11a0c2ad0982e9ed04cef8ed02c8a6d901a4fceb54b5eb2ef39f1584a50affe50787950392e302ad8701accf5a000601840118010005018401eb010013018401e8010005018401dd020003f31bca02b90db9fa918b07bcd289bf0399fecd9b01f5ff94dd0188d4ef8951ffdc9f1bc0f6ef1baac9b517baeeb90995d2a507e8fa9303f6fed93e0009019e019f8b020007019e0196dd0787950399ab02ad8701afb70e000c019e01f3010013019e01dc010005019e0101080608071c5f0d01243f2d1d07011010000904a60104d7020003f71bce02b90dc7e0f9af07c4a7d1d3039da3a2ff01f7fbc8990189e18bd552d3edb31bdd93c31bc6cf9117d2f7c5099f86c107f0fd9703fb82e53f00080184014eefaf030007018401a299078795039ccf080012018401f7010013018401d6010005018401cf020003fd1bd402b90ddcbb95e507cfe7fdf103a29aa3d501faf695b3018bb3b6c753d287911c87bec11bf0d7db17f7859709ad94eb07fd81dd048188f701f5b28501939e834fe7e52387931584a50bb3b307879503a1c502ad87019a8755cb2b8116811908cd07ab03fd02ef02bb02b9693f2d23150f09070503011104ce0102000004bf02080e0531020e340803020a0504bb020d0203020416011408019e000601980107092b0510250b030b030c0504b3022410000574010201030a0309060508030101120504ad0202240c010b03250d070a1b00050192010d010d1101030605010101010c05049d02070201010109072907080107300b050110050e000004bd020b2a00051a01010110010e01010b01020201120504bb02020101020102010101060103010207200005440103080104010101011c0504b902010101030a3f051828010a0504b30206010101063307053c08010304010e0504ad0214040d080403060304080a0504a30214020103010201010505040804020101030907011405049d020d000004a90203020c080503070a080504a302036b00350101000100
      (by decide) ⟨222, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankSevenAnchor315component_07Block80 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,true⟩,⟨367,1,true⟩],385,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_07Block79 (.nil))
      20 1610 0x50102190145110a42080c0b0c000a02ac0107950200040006019c0111bda39bcb0abeaeddad07beeac2d70f0005018d0103bfba9f8f05000a018801019593b58505001001830112a4f4af11a0c2ad0800327b011e0100187b0107940103cd0234b7e9d2e103851adc02b905e9e1899902bfce969d01bfe28dab6ac4dcdf3ff684b915b8e2e915a7ac930792f6a3068ca6e504a4fa953c000501be019c87e14eb6832bc8d716a5d708dbab07b79d02bf8d15000801be012dcb16811705000501be018501001302b401ca010400000505080e0246020a4a0e16010c12000a09d5010601ac0111eba4ccc30ad9fcadf507d2c6c5af05f98c99c103c8d48fa719000a01930101989c858d050010018e0112d586c711a0c2ad08000801860105e0968f04b09f9d03dde7db03b9da89039096a714002676012201000676011302bb01eb0103b70235c1ede5c9038d1ae402b902c697c1e501c3daf4a36cdd95f7419ea6e115f19c9115dfb7cb07a5dedb069caced04b09f9d36000501c5019fa2c95084bb2cbbaf16e0af08f2a307879502c5d515000c01c5011601000501c5018d01001302b601b5010300000615054d0f04301f040b02010c12000514010403030401030c201305010201020e0f000a03ca01d90200030006019c011282a5a4ff0ae7e3969907dcb4c6db0680e1e1d503cda187b302c9bc97c91e00057e010199e0ad91050010790112ed8fd311a0c2ad08003271011e010006710113029a01d80103af023686efeefd03911ae802b901c5d7a7df6de9b2c341f2b7f5168db8e515fbbda707af92f706a4aff104b5f1e102bbc0ab01a0effd50ebd72cf4db16fddb08fddf07879502c8f94b000b01a901811502000501a9019101001201a90103ac01040000040203560207010e3a1a0f0502010e15000801a801b7020003991af002b912b0a6d5f70b83b0e6e107f090c9b306908cf1fd03d6baf7cb02d085c39101c9d08ed7019ce8fd997081ebdb439ada9d16c5f28d16b3c8df07c1fbaf06b4b5f904c196e902c0d3e501a48ae552ba8f2de7b317b8b30994d707879502cfc167000b01a301af1c02000501a3019901001301a301b60103a302030000030502091a040c190811000903c3010691020003a31afa02b912e9e8b38d0ba5f1ebbb0888e3cce106a3a2e6af03e1fba3e902d8a199cb01cec78fad72e0b39944ed858f178cb9df16f9d7853d0005018e01d9bdf504cfa59302c8bfa701a88ca754bc952ef6e11881e109b1ad07879502d7db21000a018e0116f5020006018e01a3010013018e019001020000068b020003a51afc02b912f5a8dfab0bace59fcd088ddacdb706a78dcab903e4a1dfef02d9f3c4bd01cfc5a98b73a6c1bf45978dd9179ac8891787d9f311a0c2ad07de988304d28eb502ca888101a8f38154efe3289bb11584a509b78b07879502d9ad68000b018d0183010006018d01a5010012018d01068a0102000005eb020003af1b8602b913aeeabcc10bcfa6a4a708a6add0e506baa3beeb02e28f9af701d4bca9e1768588fd46e9b8cb17e18fdb17cde89914a1d3ed07f5dac906e0c6cf0486ddc902a097c552000501a9018daf2995d31584a509d3e107879502e1c711000b01a901c901000601a901af01001301a901ea010200000112010202061c0b18020109040512011016000b03a80105e5020003b11b8802b913baaae8df0bd699d8b908aba4d1bb06be8ea2f502e3e1c5e901d5bac3bf76cb97a34793c19517ef9e8517dbeb8714add8b307fab4d706e4c891048991d702a1c2db01939e834ab9b129ae8d1584a509d9bf07879502e399620005018a018755cb2b8117d7070006018a01b1010013018a01e401000502920103b71b8e02b913dcebedb90beaf3f4ef08ba89d3bd06c9cecf9302e8d8c6bf01d8b590d9789dc2954891daf31899c9831885f3d114d1e6850888c38106f0ccd70490ae8102a5c49d0193c0b74bbdb729f7bb1584a509ead907879502e88f02ad87019aab640005018801811b020005018801b7010013018801d30101000005c9020003bb1b9202b913f3ecc5f50bf8dadd9306d1a497a702ebfd9ca301dab1c49579a9dee148e5ec8718b5e5d718a1f9ad14e9ef910891f79d06f8cfdb0495969d02a89ac90194ecbb4c95bb2aa8af1584a509f69507879502ebb302ad87019bdf55cb2b81189d1a08cd07ab03bb02ef02bb02b9693f2d23150f09070503011105c80102018b00250101000100
      (by decide) ⟨192, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block81 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,true⟩,⟨367,2,false⟩],465,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      21 331 0xc0603050505000501bb01010101061c02240316040701160000000c0501010424550b0c051e4917321e000a01b80105950203030301181b0608030101030c050593020300000106008104ff1d000501fc01f10201000005040404040201010301091e10021b100b16000516010b0b08020203010201011006200f022302011213000a5f01eb020a040801010828020a0a02010c0504e902030000070b087b31700e08040204010c2300083401df02010000130803010202020101031e0605140215061312000000170a100a2a180a090c02010201010e2a000a5f01d9021f0904121e040209090103010c0504d702030000061114560b05061557360d0301020e2500083201d1020100000701040a01211c0602090c020504010105011200000003030202722a193624092d010c280009190104c10200050601bf0201000004ab02010900270101000100
      (by decide) ⟨232, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block82 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,true⟩,⟨367,2,false⟩],403,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_07Block81 (.nil))
      21 317 0x1804430302090a0a02060a0000001a050105010310070e241203090302021e000801a5012706020203022418070710130c0d000901910106bb022301070203150311070d0b010c0506b713000515019502170404010109240602170a05069302030000068f020100000c080702040b08132502100d0402280009019f01ef010005019f01e90206053101602b011015100a0505e702030000120201790f080b020314244b0f0c0502100000000d03245c0808244803090b0b071c03011039000a3a01d7020100000106008105cd020100001807100202022203140d061801090e000000090d0109255613151277090907010e00003200081c01bd02010000040a07011a0208501c5a38071b010e1400072a0105ab0201000005a302110712380e1a24240410020101010e0505a102030000059d02012300270101000100
      (by decide) ⟨201, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block83 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,true⟩,⟨367,2,false⟩],369,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_07Block82 (.nil))
      16 348 0x50601011c01030748220212080a6c022211000701e8010e07040105020211141e06080c0605061011000b02b80108830204020b3d18120641070d070202010e0507fd0207030c050103014a0a040a2c1e0b010b10050400000106008107d9020404104b0403541e06010a0507d7020a04011206550a2e0d110b0506010e0504000007bf026b02123413070c01030206010c0507b902030000079b02020203010206010425010402020a0a03100507970203000011090702020201010124140c021401010a010102019a000661010222035e040a7d130d080f010c0d00071a010104010301012202593304550e0b1c0402011200001500083501f1020c1103014b113614050315010c0506ed020300002d0405020104040301010e181f050210020506030201162d00072f0106df020102020c0b0339250224260a0c010e0506db020b06010101010923070b020c0c0506d902052800190101000100
      (by decide) ⟨184, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block84 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,2,false⟩,⟨367,1,true⟩],445,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      28 386 0x5bf0204010107070d0460450318010c0505bd0203000005ad020c0201090901951b1504010a0505ab2900091d01a3020a040304020107250402120103010e0505a114000802b301059f020100000597021e010102010203010302010117010d0703010d07010416050595020f0401010405021205011110010204091005059302050000100f01030201051f1e01022005030e4b0007600105810200050601f30100055c01ed020f03080c06200f0a080504eb020c010204021b0b160605020101010e0504e90205000004060201010201290d1101031803060110000000090204020b246626044711200c0601020202124c000a6001df0100056001db020101530a02010c52020412030c0504d9020c5f1a360612030e1b00054f01d7020500000603090602010101010c0c0a010f0a06040103021b06160000000401010306070a0f040b24061209020210300009320104d10200051f01c3020c0d3403040c050201010a0504c1020300000106008104bf0201000004ab02012200350101000100
      (by decide) ⟨222, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block85 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,2,false⟩,⟨367,1,true⟩],385,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_07Block84 (.nil))
      22 460 0xb0a06010104010101021a2a02180e01101100096101079d023706010301031b0a16010b0202010e05079702030000150502020c2e1a0d0108080401020e000000110107020403020f090c2301010f090603043d00081a0109010d080202011c080e140101180703010212000015000a019101f3020a06010a019610080e12010a0506f10207070b0a014a021450020e030c0506ed220005019601e1020a020602010101010107230502150103100506df020f020301010101170e0b090d02010e0506db020f0204010201011e0e08070607010101100506d9020700000708019004195f0e170b0605020c0000000c052105035211140d3048250c6000097b0106bd021306031404060803091006010c0506bb020f0a0501011813030103020509040201100506b7020500000697020c0e0303181701090601040201020e050693020300000106008106910201000003140f106a02602a060d10080c0000000f010306020303020d28011305060d0b01011200007400084a01ef0201000005e90202580b100604480216010a0505e71600051701d9020205041106044f11540a02010c0505d702030000050e0603050102241a08010108100409102700070b0105cf02010400250101000100
      (by decide) ⟨192, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block86 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,2,false⟩,⟨367,2,false⟩],441,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      33 339 0x5d1025317131201230407040f010501010e0505cf15000801920105c30200050601af0201000005a7021506020404040103010101041010121123010101140505a52000051701a3020605040d135729166b2103020c0505a102030000059b02010000030205310190010a734c1709020a2b0e000000050d090231056c33031e18761517092e1040000901be010583020307245e0d17034f2404031011010e050581020300000106008104f51f00050601ef0100052401e3020506020701070201051f1c04030107070b0205040101161900051e01dd0100051e01d5020803050702011b0a1111010109040b0d100502000004c50201000004c3020b1f15650601243c3004110306020203100504c1020300000407170c01a00f0b019c3702091e06010502100000000c0c0a04023601018b1006010b0e1d019607052405070502166700090d0104ad02010400390101000100
      (by decide) ⟨220, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block87 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,2,false⟩,⟨367,2,false⟩],375,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_07Block86 (.nil))
      24 365 0xc05083a019c0636663e07010813070a011012000a3601e302010603266c1e4e13130519050c0507df0203000001850804010b05141e042b0902020a1f0501030201142c0009019f0107c902230405662a3e300c020703010b010e0507c70203000007a30211010c0402091a250204140402020102100507a10203000006f9020902040303101554181d073c30230101100506f7025702080103020201020e0f28030d0b0602020201140504000006e56700053a01c302570206020105020101250c060f10010a0a0312050200000f1e0303050a480f0b02210110010101102a0009019201069b02010000069502150902225d0f022444370c0306010e050693020300000e08040903060a05061418111406050501373100092e01f502090b0425026a02026a1131070c05020000040c0406020c02020106300c1f033c010101122600081e01ef020100002506060104341b060116021a03130401101600070b0105dd02010400290101000100
      (by decide) ⟨187, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankSevenAnchor315component_07Block88 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,true⟩,⟨367,1,false⟩],369,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_07Block83 (.cons fangRankSevenAnchor315component_07Block80 (.nil)))
      12 819 0x1160203540a02360d070b0c0c000000140b02010215171304060a1b000903a90118490216470118010a09000a03af010601e70110e1a0b9db05000501e2010797b2bda705000501dd0103ad86bedf05000a01d801018f8294f505001001d30111c4cfff11a0c2ad08000801cb010503b1018eb08503c0f6b303b9da8902f7fddf02c0d4c902bbc0ab17000501b301f9b3c701f5b28501afbad70195d29101939e837da9f56af1c36995b94b99934090f53f8cef3abe9d28001b0191012e0100060191011302fb01fb0102040501102a010501090304300804010301120532a3e1ad9102f51acc02b90a8793bc9d05cb8ae8c902b2bbbf8d01b7f0bfbb6693eaaf3da5bfe914c7f09914b795a306eda5b305ec9ad5048eb08502a4b7910195d2914b999329e3a715b0a708adbb0795f702b1fd6b000801ea012bdb16811805000501ea01f501001302e501fd010300003903030301010101010c0c01120401010d0105010302160000000105010f030402010101480f4917092e000918010d02040202010513011402010d0b01011011000c04cd010601a0011183e1beb50a9bedd8d307a697bfa90f000501910103b3f9f2f105000a018c010191a8d0fb05001001870111e8ddd111a0c2ad0800087f0105e0968f04002a7b011f0100067b011302ad01d10103eb02338ba4bb9f02fb1ad202b905d6cb94e702b7b2bfe301baeb8cd567e695a13ea3d9c714f29b9714e19ded06fbb3dd05f89f9b0496ebeb3b000501b20198869f4cb3fd2ab9a915dca908bed507a4d902b6f315000901b201b501000802ad01fb01001302ad01e8010300000101011501010139273b140b020202011016000a029a0106019c01119ae296f10aa9d4c0f707b085c0d50f0005018d0103b8c6eafd05000a0188010192ecf8ff0500100183011280e6dd11a0c2ad0800327b011e0100187b0107b70103df0233d0a6c4d302ff1ad602b905dea0dcfb02bad795c701bce7c09168f2b1ed3ef7eadb158eb7eb14fda3c90784e7f90680a29f049cbeaf02bbc0ab0199d3d34d9b992af2d515f9d508ca9107aec502ba9702ad87019a8755cb2cf116811708cd07ab02ff02ef02bb02b9693f2d23150f09070503011103db01037f000f0101000100
      (by decide) ⟨184, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block89 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,false⟩],369,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_07Block78 (.cons fangRankSevenAnchor315component_07Block73 (.cons fangRankSevenAnchor315component_07Block71 (.cons fangRankSevenAnchor315component_07Block77 (.cons fangRankSevenAnchor315component_07Block76 (.nil))))))
      12 343 0x240202220a090101019f03091a6d4813130a040214000a3701b9020917020123020e070e0b030409070301100507b30203000012021007050401012644010e0611080402030101142f0007110107a10201000006ff0201000000000e000e02db0138040201020202021914040c01060402100000001004031901130503090602010321000916010301130202312c420802021204010e0f000c0294010601940111a7b2f9d70ab19ec98107b5bab4930f000501850103bb8a98ab05000a0180010193d8ddb90500427b011c0100187b0107a90103df0233f698ed8502fb1aea02b905e2bbd39d02bcbe91b101bdf28ab769bfb0bb3fa683bd159df7ad158cd6bf0789fd8f05f89f9b049fcb8902adff850198869f4dd3ef2b929315dca908d0b707a4d902b6f302b1fd019a8755cb2cb516811708df07ab02fb02f502bb02b9693f2d23150f09070503011103d401037f000d0101000100
      (by decide) ⟨184, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block90 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,true⟩,⟨359,1,true⟩],481,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      20 1075 0x4010302010202010102011e0f120703100000000501010206120e0715070a1f000a09970103e71b9e02b915b3ed8ad10cebf4d3970791a4ae9b0387b493e701eaec8bf10182bc86cd4ea483fb1aa1ad8b1a8c81a916f2d39508e0b9d907d0f18703e098dd40000801a9014ad99703000701a901d5f106f3bd038fbf02a6bf01ab9b0e000c01a901e701001301a901870101000019040202050206020202023a07040201120902010601161c000903a5010581020003eb1ba202b915caadcaed0cf9b4f9db0798e4c3cf038acfd3eb01ece2ff8d0183c59bf94ef6aaaf1abcfaff1aa7b8e5178adca108e9d3d507d8f48b03e491c94400080181014ba7db030007018101e18d06f3bd0392e302a6bf01accf0e00060181011a010005018101eb010012018101058002000503a00103f31baa02b90d94b5c6e307a7e4eeb7039186d3f301f0d0e5c50185d7c6d1509af7971af496e71adea7dd17baeeb908fc87cd07e8fa9303ec83a13b0006018401839b4cc4e30500060184010af7c506f3bd0399ab090012018401f3010013018401f30101000004ed020003f71bae02b90da1f5eda707afa583eb0394a293f701f2c7d8e10186e0dbfd50ed9dcb1b8fe4db1af9df9917d2f7c50985a1c907f0fd9703effc8d440005019b019091f14d93a7060007019b0182e106f3bd039ccf080012019b01f7010013019b01ec0102000008030701018805277e040506040c13000a03c101e5020003fd1bb402b90db696a78d07bac5a3f903998bb3fd01f5ba85cb0188aebbff51e8d7991bb999c91ba2f2b317f78597099388c307fd81dd03f5f1af01f085ad0191edfb4e898d4900077d0193cb06f3bd03a1c508000c7d011908b507ab03fd0700137d01e4010200000004891bc002b90dded79ad907d185e49503a2ddf48901fb9edf9f018bc9fc8353dfcab51c8c83a51bf598e7310005019401958ae90481dbf3070006019401a68f4ff4d922a5ab14c9cd0bb59f06f3bd03abb1140007019401cb01000a01940189010013019401d301010000090801153b0f192a18140a010c12000801ac01d10200048b1bc202b90de5b7adfb07d4e5eeef03a4abd48b01fc9a98ed018c8ec6d95488ddcf1c99ea9f1c82f4c510f0b09508998cab0483d8a902b4d0830195efbd509bfb22b0c714c9cd0bbaed06f3bd03ad8302a6bf019a8755e72a8916811808b507ab048b02e702bb02b9693f2d23150f09070503011104d00102000001090405090c020148062a35010c06011000000001010102010109094305066112070e01a20009018b0104bb02030d042b05040c3503090a0504b9020802010101010106080101090402010905020101140504b302030102080b2808300b05040b01010e0504ad02240404010101010e010602020302010103060602140504a30209000004b50224040402010f01010804020104050306100504b3020c0201010508021905040a0504ad0205018200230101000100
      (by decide) ⟨240, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block91 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,true⟩,⟨359,1,true⟩],419,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_07Block90 (.nil))
      25 1579 0x8020501120c0665070188131a0c0e000b09950106b9020003a31ada02b912b5a4c6f50b86afc49307f2a1f9e90691e1c2a703d7bac1b102d0e0d3a301ca86e595019d93c0bb70a09be143acf78716cc80d716b9d2ad420005018e01c4809d04c2b3ab070008018e0152d0bd2882f714c9cd09979506f3bd02d7db120006018e010506ce01f51c020005018e01a3010013018e01b80102000006b1020003a51adc02b912c0c4e7830b8d8fd7b507f78b99ef0695c1cd8103d9dac7e702d2aeb3a501cb829ee370e4e6b743d68aa116d9e7d116c7ae8b420005018601c8cd9b04c594dd0700080186015382fb289bb114c9cd099ce306f3bd02d9ad12000b018601831b020005018601a5010013018601b001000608f901af1ae602b912f8e687c90baef0b7df088f99ba8d06a8a282c302dab393af01cfebbee973bbdbe545a3eaa3179eeab3178bf8e1330005018901dfce9104d2fbd707000801890154ffb12995d314c9cd09b8e906f3bd02e1c712000b018901c9010006018901af0100130189018d010100000687020003b11ae802b9138486a7d70bb5d0cb81089482da9306ac828d9d02dc80f3b101d0e6f8b77480a6bb45ccfdbd17acd1ad1799d4bf3d0005019f01e49b8f04d5dd89070006019f01839b55b1ef29ae8d14c9cd09beb706f3bd02e399140005019f018755cb2a8917d7070006019f01b1010012019f01068601020000120704012d05020805010103020114000903b101f5020003b71aee02b913a5e788810bc9f184e708a2bebaa506b7a2adab02e0ea93b701d3d9a5a175ce86bd46c8b78b17d6869b17c2e7d9370005018901f2828904de819f07000501890190a4ef56c9a929f7bb14c9cd09cfa106f3bd02e88f02a6bf019aab1b000501890107029201b7010013018901f4010005018901e9020003bb1af202b913bca7c89d0bd7b1abab08ac90fab106bee2c2df02e485d3bb01d5d098bd76d79be9479addbf17f1d48f17de9f9510f0b09507fb9c8504e3c48343000501890191cd934c95bb2aa8af14c9cd09dabd06f3bd02ebb302a6bf019bdf55cb2a89189d210006018901bb010013018901e80102000005d9020003c11af802b913de88a8c70bebd1e59108baccdac306ca82e2ed02e8eef3c101d8c2c5a778a4fbeb4896978d189b88fd1887b2af3d0005019a018982ff04ebe899070005019a0193c9c94d99c12af1dd14c9cd09eba706f3bd02f0a902a6bf019ded1b0006019a011a010005019a01c1010013019a01d80102000007010201030107100248083a3007130008019a0105c5020003c91b8002b9148b89a8ff0c86d2b29906d9838dd502efa5f3c901dcb0abdf7ab7a6c349bae3f518d2a4e518bea1a7330005019b019bb6f704a682ff070005019b01969a914ec9c92bd3c514c9cd0a81df06f3bd02f6f102a6bf01a0d51b000c019b01c9010013019b01c4010200001101010405010716121b030f070c0e000016000b03ac01cd1b8402b914a1c9e99b0c9492d8dd06e0c3a38902f2c1b3cd01dea79efb7bc0bbef4a8d8aa918edf2d918d9d8e32e0005018401a4d0f304aaeb9b02b4d0830197c2b54fa1cd2c84b914c9cd0a8cfb06f3bd02fa952100050184018901000c018401cd010013018401bb010005028501b7020003cf1b8602b914acea89a90c9af2ebff06e4a3ade302f48f93cf01dfa2d8c97c8586c54ab69dc318fbd9d318e7b4c1320005018101a99df104ad9fa902b5caa5019896c74fcdcf2c9cf314c9cd0a92c906f3bd02fbe702a6bf01a2e327000c018101cf010013018101b6010200000003d31b8a02b914c3aac9c50ca8b392c306ebe3c39702f7aad3d301e199cbe57d8e9bf14b88c3f71997a7c71982ebfd35000501a801b2b7ed04b287c502b8a0d10199beeb50a5d32ccde714c9cd0a9de506f3bd02ff8b02a6bf01a49727000c01a801d301001301a801ad01010000050606010201132003090a030c00000001080104610e030601243c010c22000a01890103df1b9602b91586ec8a990cd0f4868f0782a483b30380fd93df01e6fea5b90180a9dbf54cffb79319ea91a319d592b110f0b09508ce85e104c0c09902c0a3d5019db7d752addf2de0c314c9cd0abfb906f3bd0388f702a6bf01a8b355cb2a8916811908b507ab03df02e702bb02b9693f2d23150f090705030111059501017f00290101000100
      (by decide) ⟨209, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block92 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,true⟩,⟨359,1,true⟩],375,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_07Block91 (.nil))
      15 1395 0x90101022e020d02010801020c00000f000604ea018f020003000601ac0110d49fc4dd05000501a7010791e8f8f105000501a20103aab9c0f905000a019d01018e9395d305001001980111e8ddd110f0b095080008019001050584018b97c303c892dd070005058401f5d9f903002601800122010018018001088e0104890231fcdece9702fb1ab202b909ffacc2eb05c6dfec9f02b0cdd2fb01b6e1e4fd65c4c6a93cf5f6ff14b7f5cf14a7a7d506e7fcc505f89f9b048b97c341000501b10198869f4adee529c2f115dca908a6fd07a4d902b6f315000901b101b501000802b101fb01001201b101048701040000051b023907080e0a30180208020604031017000a02bf01f3020003000601980110eae084f9050005019301079bbbb8fd050005018e0103aef9cde505000a018901018fd399f70500100184011280e6dd0400320180011d0100060180011302cf01f20103fd0232c0a08eeb02ff1ab602b90a8cece9af05cea081d302b3e992ff01b8d8d89966cddbd53dc89db314d3c3c314c2df9106f196c10680a29f0490daa740000501cf0199d3d34bc3e129fafd15f9d508b29907a8c702ba97150008049b012cf116811808b507ab02ff0b001302ca01f90104000009023a2741140b01080e00051201080c1f6606120b040345301c0c00000f000c02bc01cb020003000601a801118cc0e5a30aa18da39507a9f7998f0f000501990103b5d9e18705000a0194010191f3a0ad050010018f0112a4f4af10f0b0950800080187010502bc0198febd03d497a303b089d10b00267b01210100067b011302cc01ca0103e70233a5c2afe903851abc02b905d9c0a1e102b8d2b38501bbcb8583689bbbd73ec3d78114fcf8b114ebf2ab06fefdbb068ca6e50498febd3b000502cc019c87e14cdb9b2acf8f16a5d708c38307bda702bf8d02a6bf01b0d955cb2dcb1f000802cc018501001302cc01e501040000500e060404063a06020b130302020e14000b079401079d020004000601b80111b9c1e5db0abc8df09d07bd9c99a70f000501a90103bed9fadf05000a01a4010194f3a8f5050010019f0112d586c710f0b0950800080197010504cd01a4848503dde7db07000504cd0187b9df02d5a5c107000504d101b0bb910289b9cf0700227b01250100067b011302a3019c0103cf0234acc5b191038d1ac402b905e8c0ccc902bf89b38d01bfb8ebbb6aade6af3fe8a3e915b4949915a2e1a30791b1b3069caced04a484853b000501a8019fa2c94ea5932bbfa716e0af08d9bb06f3bd02c5d515000c01a8011701000501a8018d010013029e01ce01040000010b010217473e15011a020802010e14000a04c8010601940111d082a5f70ac9ce96e107c6eed9b305f080e1fd03c39a87cb19000a7b010196b3ad9905004276011c010018760107870103c90234f086f1e503911ac802b902c2a4f39101c1afded76bb6fbdb40baca9d15cfe28d15be98df079acbaf06a4aff104a9c6e902b4d08301a0effd4f8a8f2bf7b316fddb08e4d706f3bd02c8f951000b01ca01811602000501ca019101001302bb01c301000502bb010601ce0111fd83a6af0ae4cee3e907da93d9cb05ff818ce503cc9aa1a302c8dbf3991e000501b0010199b3b5e105001001ab01139da1eb10f0b09508000801a30105d0908704b4ccb103eca0af03b089d10393a4a302dfcdfd02b9d58d02b4d083200005018701f085ad01bc99bb01a48ae50190839b0186b6e17599ff66f08119001e71012b010018710106e10103b10235f789f38d03991ad002b901c59dc58f6dc9a6b341df97851686fdf515f587d707acffa706b4b5f904b4ccb10291bcd30190839b50d4872788d514c9cd08fb8f06f3bd02cfc102a6bf019a8755cb2a8916af1508b507ab039902e702bb02b9693f2d23150f09070503011103b0010375001b0101000100
      (by decide) ⟨187, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block93 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,true⟩,⟨359,2,false⟩],445,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      30 321 0x1a02080114101b0602031005060104031011000801a001dd0100054001c9020a0704011a060e09050b03010c0505c51200051901bf0203087504062428080404020101010e0505bd0203000005bb02011c000601870105b10201000005990201020602020103230c020d01030617000701c901058b02090c01042b090702040301040c050200000703010405020104090113120f0a07091f01120000000103083a0e3402124824242d0f0d0e3900090194010583021006020503020101100402010d0802010102070308020201180505811f00092b01f70100050601ef0100052501e70206020612073a0d3d24040f0102010101100504e5020300000106008104d70201000004d30239030408181d0407050101020c0504d10203000004bf0203041503390b04133525010204030101100502000004b702015700390101000100
      (by decide) ⟨222, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block94 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,true⟩,⟨359,2,false⟩],391,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_07Block93 (.nil))
      21 323 0x7a302020105020e094904121a48010c0507a102030000040b2055190214461d19020604060c020203122a00094901078d020205040111014e123409130a020602031005078b0203000006e702010000050b11271f0401070d0c02030c000000062e5a020d2742170b13011203043f000b5f01bd021601020208260102020a0b020c0506bb0203000024080103010301060c131b091201040c0101120000000507020301020101250c08060703031b0304123f000716011a342002010102020608070504030e00001100081e01b5020100005a030c012624020d03020a1000054d01082401069302010000068b020100001b04010b0204051d1b10020d0e010502101d00083501f9021204140611070c01070201020c0505f5020300002f070204030201010201010f060f0124120c0601142b00090d0105ed02010400210101000100
      (by decide) ⟨195, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block95 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,true⟩,⟨359,2,false⟩],361,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_07Block94 (.nil))
      15 379 0xa010545033f0402036c1a05010426110304020404011600000002011f071e07010f15010a25000714010301031901091d030d0b10020c0d000a3401ff02010000500c0b050519010511110213050d13000601b801121b0902610a0f0b077d13050c00000f000c6f01c7021e0408010101010230020e0206010e0508c502130206020103012c0602110104010e0508c3020a0c01015e013c100b0704010c0508bf0207000007140202020101120e06081109091d014c00061601050901011f054824245a021002041a051011000b01b701089702020101100301044a480c0e0b030206011005088f0203000009015d09081807452a080c020c032900064f011f08020204000502010102240a0b0f0210110101140c000a3501fb0201020501010e07020141150a3c0705020413120507f50203000027010404030126081c120e0102020e2b0009330107d3020413010301024812361e050308030e0507d1020d06020101021b080c0102010d0c0e0507cb02052a00150101000100
      (by decide) ⟨180, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankSevenAnchor315component_07Block96 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,2,false⟩,⟨359,1,true⟩],451,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      28 363 0x5c9020b1217080207010209040a0505c50203000005c10204014c0808690f0301010a0505bd02032800074601bb01000501ba010801060301010a1a511b4840022a011010000701940105b302010000059b020b0104010302010d0a010b0a0201010306010a0201021620000801fa01058b020705030103010101012d030102070705030112050200000585020a010101184701183d0208011403010110050583020f0807141804050c02020a050581020500000e0104010505020a182a040e0c03035300055101050405012103521a6b36080c0c0d000a5301f70100055301f102010300077c01e7020318410304460f030d0e05010c0504e502030000140401050105184f1410246c0618060110000000130b010202012202081c1f0203010e390009460104d70201000004d5020401020417310d0b0606540907040401100504d10203000004bf021103130530100802164814050c050200000106008104b902013d00350101000100
      (by decide) ⟨225, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block97 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,2,false⟩,⟨359,1,true⟩],391,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_07Block96 (.nil))
      20 375 0x1a030809021c081405141a020c0d000a4301a50209040204011905110909010803020e0507a1020300000f0a07031f06081704050914240006120108031a0a6912125e0f0d0d09030d000b01bb01078f02060a011748020a080628180d050f0e05078b02031700065d0106e9020005019e01bf02070106164517063b15020a0201020e0506bd020607011305371110083018030e080e0506bb020500000512040503262407110105010201023a000501a6010e080e6d1401018103151c0a0c0007430101060081000006b702010306195a2e310501020a0506b5020300000902040401290210080d011606280005120119020403060c1a230118070302010e0f00097601069302010000068d0800054c01fb0212010214080d08030a0b03010c0505f9020f030204010101010a0d15020103070e0101120505f502050000011d2565050224480f14010208041601103e0007220105ef0201000005df020c0e04140617010d030701010c0505dd02031b00250101000100
      (by decide) ⟨195, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block98 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,2,false⟩,⟨359,2,false⟩],465,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      24 380 0x5b7021d760c0c0224470f1b050d0902030e0505b302030000059d02010000058f020405157b091313443c0e01020c05058d0203000023140905031845030e07161105020e0000000b140c0c0101010228133420010f0357000b01ca0105870201000004fb02110e06011c1d0d020409051002010e0502000004f3020100003c1f11301f1a030e0f1207010c2f0008019401eb022805010502080602030833010c0613030801120504e9020300000d1406060502041125221205140d011210000000592c06171e04020f02030404131a0e000000010400814600074701d90202050f12035d040a1101800d07040802010101120502000018080901c5060d151601ad2d09010c0000004c0f030204032b090708260824110101103d000a3501d702010000130c0c0602020507012b0525171e0501060501011400000002014701820b45065a27081e320c2b00092e0104c1020100000106008104bb02050302010204040407231e070b0909040301120504b9020325002b0101000100
      (by decide) ⟨232, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block99 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,2,false⟩,⟨359,2,false⟩],409,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_07Block98 (.nil))
      21 344 0x4c031007020201010a1e310d050322131011000a3401ef020b0a0c1960741d08030e14030c0506ed02030000101e19060601a304091d105a44040a1a110101122a000a0186010501fe0120457d1e052911019a080206040f090c040201121400086501bd0252040b0801091c012102051c02030e0506bb020902060701060102010f140117020101060201010d0b0b021805040000069902540c08020114110415070303020603110403120502000009040c0c010505065839010709010e5b00095d0106910200050601ff0100057201f3020c7c091b081c4c200d0a0d010c0505ef0203000005080c0507060503010101053001362b0903122900082001e3020100001a040802060102154c0208012e0304021000001800081b01cd0201000009193d7019052a120d01a82a080c130007240105c50201000005bf0212070301040319070324031f03010e0505bd02031d00250101000100
      (by decide) ⟨204, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block100 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,2,false⟩,⟨359,2,false⟩],361,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_07Block99 (.nil))
      18 422 0x2901330301850c4403366a02020607052311000a018a01098d023e1135060208023d0b48012a08170e05098b15000502a6010d14023701860c0f011a18036816391107050205141500085601d5021506020602010318131a020a09030a0b0101120508cf020300000a01010b040225010b0181151125117e260b0d0c0e0201163400051601250101043e0123040112090904120c011011000c5901a3021208040701070102120e041e04020d040e061205089b02030000110c01050b211301a00424030d01a630042d000701c50116100705040115190602250106050401010214100c0301011819000b01c40108850203030501082611040f060601010406060403120507fd1900056e01060f020f02112519110b01020b091609021200001400083901db024f0206020803020401010c18110c0603050415020201160507d7020300000223040e0196390801832103250804030e3100083101ad020a0b011d04522b1042240e0c02150e0507a90203000020012c097f23082c6e3803110c140201102900071d010797020b010701141207160105030b1203020110050216001f0101000100
      (by decide) ⟨180, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block101 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,false⟩,⟨359,1,false⟩],361,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_07Block95 (.cons fangRankSevenAnchor315component_07Block92 (.cons fangRankSevenAnchor315component_07Block100 (.cons fangRankSevenAnchor315component_07Block97 (.nil)))))
      17 908 0x101602000502b90121032301140606040109000a44010983020402440202192c0e040918020c0509810207040802021910010a0c030106010e0508ff02050000150a06030202010101241c0b1a020205103b000a02c201cb023e030102020101061210010613070e0508c90204020103010201020101050e1a02090808040102140508c5020f02140b17010907030104010c0508c3020407183d040418032f15040207090601100508bf020900000d0e0802180b14011d0116010c64000801d6019b021b04010e09010a0e06040a0301010e0508990202020202010102150b080503040408071005088f020500000702011a0a610b19472d01020d0c0b01103e00084e01fd02030102020218060a06020f0a0c0507fb02071203033d036809030505030c0507f50205000012080505010101022f000501010110090604011906030101031c04031c100009330107d50268030809072f1b05090402030c0507d1020c0d010401010214020f07020a080601100507cb02052a000b01010e038401f5020003000601c4011090de848905000501bf0106f4f1b8cd05000501ba01039cf99ab505000a01b5010189d388e705001001b00111a0c2ad10f0b09508000801a80105d0908703facf9703b9da8903b089d102e9efb502bbc0ab02b4d0831c0005019001f5b28501f085ad01a8efdd01939e830190839b13001e018001280100060180011302dc01f40104bb0230b29a8c9b02ef1aa602b909d6ebcf9f05b09fac8302a6fb92ef01b0fd8ba962a986a53aff83e313e58bf313d581a106ccaed105e0968f03facf970299ba9b01939e8348aff1289acd1584a50885a907879502ad875a000901dc018101000802dc01ef01001302dc01ba010400001104020202231a020107041000072701011903420118291c08020c0505010e0f00051301020f070401018e081a060802010c0e000d02a60108bf0200040006019c0110b2bee4b30500050197010783ad98df05000501920103a3d9add705000a018d01018bf38f9d05001001880111c4cfff10f0b0950800320180011e01001801800108be0104a3023197bcad9902f51aac02b909eb8c898505bbbfcc9102abe4b2f501b3efb89363f6e6a73bfabdb1148ec0e113fe94bb06da95cb05ec9ad50482f3ad029e87990195d29149c7ab28eedf15b0a70896930795f702b1fd02a6bf019a8755cb2bdb16811808b507ab02f502e702bb02b9693f2d23150f090705030111049f01040184000d0101000100
      (by decide) ⟨180, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block102 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,true⟩,⟨353,1,true⟩],493,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      20 1011 0x40203040206020102021d081e050112040706021415000901ad010587020003f31b9202b915c8b8eeb30cf8a28f85079892fa91038aacd8f501ecce82930183b9c8a74eefabb11abacee11aa58ebb17baeeb908e8efcb07e8fa9303e3e6d744000501a7018eff954ba18506000701a701e09306e4db0399ab08000c01a7011a01000501a701f301001201a7010586010200005a07010101010c000605aa01120a06021309040202011c0503011a0f000c07840103f71b9602b90d85c5c4a1079fc389bd038dc1a8d101eec0e5970184c0b89b4fc0a1dd1ad5e1cd1ac08b9f17d2f7c508f1f5ef07f0fd9703e7d78b3b0005019e019091f14beea1060007019e01eb9706e4db039ccf02a1c9019a870e000c019e01f7010013019e01ff01010000050e060302275913050a1569150909011016000a03c201f7020003fd1b9c02b90d99bad48b07aacba0bf0392a0a09b01f1acf9dd01868ae08950b9d39f1afebdef1ae8c6b517f7859708ffbfa507fd81dd03edbfd901ec83eb0191edfb4ce28b4900060192010afbdd06e4db03a1c509000a01920116811908a307ab03fd090013019201f601020000050b03045c30280206190a10000802ac01e5020004891ba802b90dc1a4f3df07c0dbcec3039bde8faf01f785a2e901899fafe552acb6a31bcff6b31bb9bce12e0005018001958ae903f990f5070006018001a68f4ec9df21dbfd149dcb0b9ce906e4db03abb1140007018001cb01000a01800189010013018001e40102000004e30200048b1baa02b90dc7f6cead07c4b3d699039da8b79d01f7fed4ab0189e2e7df52d4f1b91bddbfe91bc6fb9310cca2c308998cab03fb898f02afbbe50195efbd4ef0ad21e781149dcb0ba2ab06e4db03ad8302a1c901addf55e729af18e91808a307ab048b02e102bb02b9693f2d23150f09070503011104e2010200000301010202011848184014030305010110000000160102010201010c150a0315050101a7000b028301cb020201030d2b0401042418080402010101100504c1021401070c090402060402030101010e0504bb020303012d000501d801030c0a0205110e0700056e010e26100c212001080504b30b000501a501040a03230d4c02030c0504ad020410012405100720180404010c0504a3020d000004c50204020103010201010b03030a01020b0103030101140504c1020806320c0408041818040c010c0504bb02140404080908030803060a055a00055a010906012609012025030403020e0504b3021c2303092d14030606020a0504ad020b0000060103010501020101040115031d07050101020101021600000003020103020302010119100817020e4c0009220104b90201010101010c052b05091f2301020102100504b3020319001f0101000100
      (by decide) ⟨246, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block103 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,true⟩,⟨353,1,true⟩],441,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_07Block102 (.nil))
      22 1245 0x1020103010157180265020b000902da010685020003bb1ada02b91392d3e9fb0bbeb2a5fd089aa3f6c706b0f1a3a902de8bfced01d28797db74d9a9cf4682b2c917bec6f917abbbc338000501a101ea97d304d9a7e507000501a1018f95d555f3b32aa8af149dcb09c5db06e4db02ebb302a1c901addf55cb29af189d21000601a101bb01001201a10106840102000004011b125f1b16620a07110d0c000015000a08b501f3020003c11ae002b913b3ecaf810bd2a7b5e708a8c0dda506bbf9baab02e2eaf4b701d4f3aca176a3d1bd46fbe48b17e7a39b17d3f6d910cca2c307f7e18904e1ba9f02afbbe501918def5788a92af1dd149dcb09d6a106e4db02f0a902a1c9019ded63000c068401c101001301b301f20102000011010302090005010101060d0202010112040101020a0c0e0005078a010f183e07130104272a0f03010c0d000a088a0103c91ae802b913e08d8b890beceea09f06cad9d98302e99493ef01d8d8f2a978b1b1a5489dd0e3189dc8f31889f0a12f000501810189edd104a682ff02b1c8e30193d8e74ec9c92bd3c5149dcb09eca906e4db02f6f102a1c901a0d527000c018101c9010013018101dd010100000003cd1aec02b913f69db98d0bfa91d5bb06d289e8af02eca8e3cb01dacbd5ad79b8a19948eec78f18b8dbdf18a4ed85350005019a0192f3f504aaeb9b02b49f8f0194fea34fa1cd2c84b9149dcb09f7ad06e4db02fa95210005019a018901000c019a01cd010013019a01d30101000002010301194315361a1204010101130009019a01cf020003cf1aee02b91481a5d08f0c80e3b08906d5e1f08502edf38bb901dbc586ef79fbd993499782a518c6a59518b2abb7320005019a0197b78704ad9fa902b5caa50195d1814fcdcf2c9cf3149dcb09fcef06e4db02fbe702a1c901a2e327000c019a01cf010013019a01ce0102000010010501030102110716050a07060e140008019801c5020003d31af202b91497b5fe930c8e86e5a506dd91ffb102f187db9501ddb7e9f37b82c98749e7f8d118e1b88118cda89b10cca2c308a0bdab04b287c502b8a0d10196f6bd50a5d32ccde7149dcb0a87f306e4db02ff8b02a1c901a4975e0006019c0119010005019c01d3010013019c01c40102000001041d4105024215070d0c020c12000802b001ab020003df1afe02b914d9e7889f0cb5f184f906f3a2adb502fac5caa901e39092ff7e9798e34bdadbd519b2f0c5199e9ec716c2c0fd08bbd09707c0eaff03d0b4d3420008018601489ef9030007018601a8ff06e4db0388f702a1c901a8b30e000c018601df010013018601aa01000502b10103e71b8602b9158687e4a70cd0b7efb1078282cc8d0380eee9e101e6f5d9870180a4f8cb4cfcc8ad19e9969d19d4988f16f2d39508cddcdf07d0f18703d895bb40000801ab0149b9b103000701ab01bf8706e4db038fbf02a1c901ab9b0e000c01ab01e701001301ab019b010100002b04020502020104010202010101071e091a011407080101181e00090190010595020003eb1b8a02b9159c9892ab0cdddba4cd0789b2dbb9038483b9bd01e8e8bc8b0181abe8bf4dcdbed91a84a98919ef94f3178adca108d6e38307d8f48b03dc85ef01ec83eb018dcf8d4a86cd21dbfd149dcb0aca8b06e4db0392e302a1c901accf55cb29af16811a08a307ab03eb02e102bb02b9693f2d23150f09070503011105940102018700230101000100
      (by decide) ⟨220, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankSevenAnchor315component_07Block104 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,true⟩,⟨353,1,true⟩],399,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_07Block103 (.nil))
      18 1208 0x2030203170135130e0604540204020202011213000a02a9010601940111aaa886d10ab2feb79707b6daa7b50f000501850103bbd4e7dd05000a0180010193f1cd9f0500427b011c0100067b011302ae01af0103df0233fef893f303911ab002b905e3b8829b02bcf3b7e701be9287f169d192cd3fb0d7fb15a1c18b15909da9078b95d906a4aff104a0a6cf028c8ffb018dcf8d4de0f926a6ed149dcb08d1f106e4db02c8f955000b01b301811702000501b3019101001302a901d7010300000203040602010e15041504040102070c09080101141a000b049c010787020004000601940111d6c8e2d90acdc5a1cf07c9d685dd05f298a0f303c4c1e0c519000a7b010196eba09705004276011c010018760107860103c9023583daa88b03991ab802b902c39cd79f01c1f7cdf96bdef2b540d2c4d315d7e6e315c696f1079da2a106b4b5f904ab94c70291bcd3018dcf8d4fa7c12788d5149dcb08e7f906e4db02cfc102a1c9019a8757000501e001af1602000501e0019901001201e00103c3010400000b0f020223030a070506020202010e0000003f0402030e0a1202030c07070c25000720010c02030103010101120401010c03020104010102100501011819000b01cb01a31ac202b9128df1d5e30aeedde6d507e1b0dbcf0684d0c7a103cfc9f7c702cb909ec501c6d6c5c3019ac3a7ed6eb08a97429cecc1169bd5f11689ceeb13d9b8400006048801b3f1fb06c8bdc304b8ddfd0b000901c3019fdb2882f7149dcb0983c306e4db02d7db11000a01c30116f51e03000501c301a301001301c301d90103af020102040501010d03290403080127100904041205030000080e0302010124190802011c020303011000002f000b01b801a51ac402b91298f9ece50af5afc1a307e68fd3990688a8cef703d1e595e102ccdac6b301c7cff785019ba1dccb6ef3c29142c5a7d716a99fa716978d9d3d000501b301b8b58d04bbb9bb07000801b30151d1ad289bb1149dcb09898506e4db02d9ad12000b01b301831c02000501b301a501001301b301d10103af02020000080403030101181b060d02010c00000003041308019b070909030a0a24000a02b30103af1ace02b912d0a2dfef0b96c886a907fdeaa98b069ae0f5a503dcedace302d4ce8dd901ccaeeecf71c4d9f3448fcfc516ed8eb516dac597390005018e01cf84e704c982f1070009018e01c9c72995d3149dcb09a4cf06e4db02e1c711000b018e01c9010006018e01af010013018e01ab0101000006a5020003b11ad002b912dbaaf6f10b9d99e0f70882c9a0d5069eb8fcfb03df88cafd02d698b5c701cda8a091728891ed44b88adb16fad7eb16e883c942000501a501d3c7f904cbdeaf07000601a501cf8d53fb9929ae8d149dcb09aa9106e4db02e39914000a01a50117d71b03000501a501b101001301a501a401020000260202040301030124231601040901011016000b0192010691020003b71ad602b912fcc3bbf70bb18ef0e10890e687b306a9c193fd02daf7ad9101d094b4d773d2b9db45b1bc9d17a3b48d1790bedf10cca2c307e191af04d3f0e902afbbe5018df09955908f29f7bb149dcb09bad706e4db02e88f02a1c901addf55cb29af18811a08a307ab03b702e102bb02b9693f2d23150f09070503011106900102018700190101000100
      (by decide) ⟨199, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block105 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,true⟩,⟨353,1,true⟩],367,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_07Block104 (.nil))
      17 1496 0xc030c03080e02160202160b000c02c00106019c010fee9cffaf05000501970106e68cb6cb050005019201039685e6a305000a018d010187accce105001001880111a0c2ad10cca2c30800320180011e01001801800109b50104df022fcad6fe8d02ef1a8e02b909c291b2e905a4deffe502a284929901ae82be8f60d6dbb33a80ea8513bae0f513aaf8d706bea0a705e0968f03f293b10294e08d01939e8347958727c4cb1584a507f48f07879502ad875b000901c2018101000802c201ef01001302c201da01030000022e03012e590a1208120410000712011c3f04020f0b25150c1a01010c0d000c08800106019c01108fb5c4b505000501970106f4a99da9050005019201039cd7c0f105000a018d010189c7eafb05001001880111c4cfff10cca2c30800320180011e0100060180011302e701f90104c10230aea0cd9f02f51a9402b909d686c2d305afe796e702a6e389e301b0eed2d562a183a13afa9bc713e3bd9713d3b3ed06cbe9dd05ec9ad503faa5eb40000502e70195d29148a9fd2897a915b0a70884d50795f702b1fd15000801e7012bdb02000802e701f501001302e701bc010300001f01020210080c070208080c0c12000608cd01060107020102181406090805010e000010000a02ed01c5020003000601bc0110b0ce89bb05000501b7010782c6848705000501b20103a3a99bbf05000a01ad01018be3899505001001a80111e8ddd110cca2c308000801a0010505b90182b8a503c892dd07000505b901efbabf02c5e8e707000505b9019de6b101fdb58901ec83eb0b0022018001260100060180011302c501c40104a3023191ea9cb102fb1a9a02b909e9fbd2bd05baefade902abc281ad01b3dae79b63ebab8f3bf3cd89148c99b913fbef8306d9b39305f89f9b0482b8a540000501c50198869f49bef328ea8715dca908959b07a4d902b6f315000901c501b501000802c501fb01001302c501a2010400000b09032812050501010301010c1200051c011001010201030207000502c4010105140e050304150101160b000902cd0108a5020004000601940110c6deb7bf050005018f01078c83f39b050005018a0103a7dfd7f305000a018501018d9ff2d10500420180011c01001801800108a401049d0231d49ba6bd02ff1a9e02b909f79f87d905c29fbd9502aed6d18901b5cdca9f64f29b833cc4c3b514a7aca51496ebe706e2b9b70680a29f0487efa141000503850199d3d34aa29729a19b15f9d508a09f07aec502ba971500080285012cf102000703850102ff0200120285010492010400001c01030103020c000503820101010d0604010104050102030301030101021006012016000802f3015602064e04080b0a08000c0592010601cd0110e7f6fcc505000501c801079aa0d9f905000501c30103aeb1b2c105000a01be01018fbb90eb05001001b90112a4f4af10cca2c308000801b10105c48bc1049081db03d497a303a8eda702f993c102ceb59902afbbe502a5abcf02848cf701ec83eb01b080c9019c87e1018dcf8d7ddbeb6fbcb36593f73d001e0180012b0100060180011302c501f90103fd0232b7e4f5cf03851aa402b90a8b9497c305cda7d49702b3b5c8d301b8b9dee566bcc2f13dbdf4f714d088c714bfa6fd06f082ed068ca6e5049081db40000501c5019c87e14bb78d29f3f916a5d708b0e507bda702bf8d02a1c901addf55cb2dcb16811822000501c5018501001302c001fc010300000e0603010201010230070508030213000614010a061a01014519262412030102010e0f000b029b0107c70200040006019801119497d8cd0aa5db81fb07ad9cb8a10f000501890103b79eaba905000a0184010192b4e3e30500107f0112d586c70400327b011d0100187b0107c60103e70233bcc789e7038d1aac02b905dc87f2ef02b9dee88b01bc9fa4ed68caa2d93edfe1cf1586ae9f14f5a0c507828fb5069caced049aefd302afbbe5019fa2c94cfdd52ae2a1149dcb08c6ed06e4db02c5d502a1c9019a8755cb29af16811708a307ab038d02e102bb02b9693f2d23150f09070503011103e301047f00170101000100
      (by decide) ⟨183, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block106 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,true⟩,⟨353,2,false⟩],459,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      28 383 0x4090408040103271c080202080d05010402120000000a21095614781a030f0a07020c0000250008019d01d70100054f01d3023b05030212091701050704090c0505cf1200051b01c90241060113040111040201070605020302100505c51600051701af020108184807410a0d010c010c0c0505ab1200051d019f020100000597020717041006010103011004010c050595180005780189020f0e470f013c2708010a02010c05058702030000060707050801010111052f01140205090201122900076c010583020508051305024305120204610c0505810203000004f9020e0b0d031601040e07010a0504f7020300000106008104e702100f020216030f09050b04050c0504e502030000050575021a246a02041a5100061101012466060182020408031b06010c0e0009520104e50200051c01cf02020c0c01044301041855080102010e0502000004c70201000004bd020807050101010101020507310c010e0504bb02080608113c070449081c010704010e05044200350101000100
      (by decide) ⟨229, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block107 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,true⟩,⟨353,2,false⟩],403,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_07Block106 (.nil))
      21 390 0x60404021905010568047d0302102003101100094101078d0205010111014d0159070c06070c05078b02030000050126024811040d0222025e151b020110000000061f0c670404215f1c060c070c38000a01b001df020a06041203034808062233030e050e0506db0201090618014a10023a1218010c050400000401030409060c2d1a0312010c3300055d01010600810400056f01d70207020206310401010e0603020c0506d51200057701b1020302010112063e040602163007170c0402011205020000040e03255c101a560d1a1c020c0000000503231063091e3c2a0c0e06100137000816010f070103012f080f0c0706060c070e0f00094b0106a90201000006950204021838090502090e01480216010e050693020300000689020e0919090c010204010f01040c0506850203000009260a6606110801993f000d2f01f70207020501020102020119111308030101100505f5020300001e0f0303083d171102010a2500091d0105e1020d010403050110081805090605010e05021400210101000100
      (by decide) ⟨201, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block108 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,true⟩,⟨353,2,false⟩],369,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_07Block107 (.nil))
      17 416 0x14010405040221030d16150208050e000c01fc010985020a02134c0201441a04170a050981020711043f03020616321308050d020201100508ff0205000002022201016108031f55150502130c063a00061601141901050561091b0b420a380802020110000013000a5a01cf0207020602030201270304051501010e0508c90201021105024503510f020a0107010103100508c502050000120101236d0444321811060704010e000000030201030246024834102b21122a030a4f000b4601ad021303390a1d4a0504010f0a0508a7020a02153a0e031501021830020b0401040201120508a5020500000a150401020101020b3a0102051e013a000b018a01088102020217040101390f080a043218020a0d100507fd020808070d05210d010a010a0507fb02050000160e04030101040201014b18040203023a000b4601cf0210010103020706060611060102170e0507cb020906020205080c040e080f0407010e0507c702050000010303050603200e180301020d110401103c0009220107b7020305010f0901301105021501024a0413100507b302031900190101000100
      (by decide) ⟨184, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block109 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,2,false⟩,⟨353,1,true⟩],459,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      28 399 0x5d9020b58223d0a11030103020a0505d71100051901d3020c07020202110d012107020202030e0505cf1400051501c9020710084a163f020d060d0a0505c51000053801af02080902520503421420010a0505ab0203000001060081059f02010000059902240502020d0e0c080301090708010e05059533000501a7018b020c01183c0b011830070f0204050e01011005058702030000020e050301044c080e0504250007018c010907060301050206030308013c1e03020101121300090188010583020c01040201010101010e0307160508090401120505810203000004fb02110801010b0b1a0a0b050a0504f7020300000308010b0c0d63181401920a3e00084301e90207040204030413160502090803050e0504e502030000050219035e120e66280f100101010e0000000e06032c6606781d1102060302020e3900094e0104e50200051a01cf020c0203030a260306050204050c0502000004c70201000004bd020103150442020f55030d04050c0504bb020a05040b2b0103040203040601020e05043e00350101000100
      (by decide) ⟨229, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block110 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,2,false⟩,⟨353,1,true⟩],399,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_07Block109 (.nil))
      22 445 0xa0a08126c0222244d1d02010c0d00083101b9023602020e30040506010107010c0507b302030000110805030401010101060718210303170902122900077801078f02070b0d0548021632081215020c05078b13000501dd01e10202164d1a2c0b09031d010a0506df020501010a0d0146020246151407010e0506db02200d0203160b1f0401020a05060000030a010404020199194a0b1b1808030e43000516010b100603011e071012020501180204011011000a6301d9020704011901370c0f0e28220e08010e0506d5020300000106008106b302011e3d02090206104703080a042c000601d8010c020c68021802243c2a06030b02140f000514010d0a01050430030f110d0f18030303011011000b01b10106ab023803020407170104270104010c0506a9130005170197020402184205113c04100513010c05069302030000068b0237040204030411030413050904010a01100506850203000008147c01180c6c02130c03010c3e00083501f90210010201010101120203011104020101030d010302010101180505f502030000170210142703180105020a2d00071b0105e30202040203223206220412481008010e05021400250101000100
      (by decide) ⟨199, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block111 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,2,false⟩,⟨353,1,true⟩],361,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_07Block110 (.nil))
      16 496 0x4c080e0203010201011e06240d07060b10110006220103080606291808020a020409030a010f00065201010600810400094a01c5020202113f0904020117012812100e02020203120509c10216030101010e0a0a0805061201010e0509bd02050000060704051e01690324244802061a010210400009420109870202042f082904023125080316040e03061005098102040610081110050406010a0508ff020500000e050609010d1815030b03071b010e39000a01c201d1020c27320533220e160c0f0a0508cf0215070101011801150903010404020203100508c9020a060204010102160802080804040a020201120508c50207000008b102030601011a1602020806030302010e0508ad020102173e0407182e1903070107010403100508a702030105021146020403481a070106010301010201140508a50207000014050501020301030124010e0d0206030c020808030216019e00051801050b0206010104070005330142150b0604011207000b0181010885020c16013e040712064806030108020401100507fd020b01080102010101011701010a0604020103070106060201180507fb0205000057060d02110d06170c041d050c450007310107d10203032b05230603344b0b0a010c0507cb0204030202150102591f200c0402020510100507c702052a00190101000100
      (by decide) ⟨180, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankSevenAnchor315component_07Block112 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,2,false⟩,⟨353,2,false⟩],493,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      22 364 0x70f030b080803191b0d1f0f2d0d00050180010408030e366c2312011c019e1d012103010b071214000a30018d02010000110207050c080301010108011c0b086e100000002d3c770412291678350a1b1325000a02990105870203020602020604040f031104240d10030401120502000004fd020100001e012e120182312670072d10120c070e0000000f0c0501b41e06019c1f1226120303040e44000a018e01eb02280d0405000501010201010a17041b0304010422140504e9020300000e030a0302356e360a01a9042136010e2400085801e90202050102040301060102011201100221030d130103011605020000090505020104010b0b040119193901010507180106090102180000000d01090306060a0105016a011604100703020101144e000a3e01d1020100000106008104cb0201000004bf020100000e031f01af1501a00923250c06010c000000060911362505040719010f0f0c3400090d0104b902010400230101000100
      (by decide) ⟨246, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block113 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,2,false⟩,⟨353,2,false⟩],433,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_07Block112 (.nil))
      22 330 0x6b10205031c0b0b68065e14340c010c0506ab020300000e02112e7f38091e027d37250c24000901ae01069b02010000068f0201000005fd021011080401100e081d04101005030e0505f9020300001a1d1104251b101701020e2501010e0035000601cf01053201e702130201286105060e070a70010d180e0505e30203000023130301831f0e286c15210202200c0205102a00083d01dd020100002b01010801b705050e375a4b011b05040c021700056c0117050a01010108020302270a05041d130201240e04011617000a5201d7020100001f023e01a0021009019f440f010101010e1600083401cf0201000030071d19140718020413081203040e0000001801010b0d01010214041c381c080c030301122a0009320105b3020100000106008105a302020a027c1302241410280f0f0227150d100505a102030000059d02012900290101000100
      (by decide) ⟨216, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block114 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,2,false⟩,⟨353,2,false⟩],375,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_07Block113 (.nil))
      21 425 0x21406270a01019705062b01ad032305010604011215000a3a01db020805050104206104040301840e18070301100508d5020300004a050804010a0401010630141e0301190f0b01031430000a2201b902010000180c05260f0101a00214180a019b0916180717000a019a01088d021a040701030102020e0d0a012105180801021205088902120c0b051e06021e0504081a0c050887020500000108040a0f13090301a401d8130b060c0205104100085201d70201090102010104022a1c020d060508020201120507d10203000007c1022204040f01370501030b0109010a0201100507b9020300000903010b0202370d27041212070601031048000901af0107950204010619050303531b16500b1d17030b1005078f0203000006e70201000079070505010601050206010c2c36022b03020401143600085201df02070a040301040201010101012301041e0101021e01010102180506db02030e01070201071e23010a030b050107100506d9020500001902052f027d21041212126c270f07151a01124a00071e0106b70232090a010e180a1604020d1104010e0506b502031700230101000100
      (by decide) ⟨187, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block115 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,true⟩,⟨353,1,false⟩],355,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_07Block105 (.cons fangRankSevenAnchor315component_07Block108 (.nil)))
      11 525 0x25016804011f551c031d010102010e0f0006028d010b01850402020220046a0518040101051011000601e001060081030007028a01a30208020102050102030201170b07010104040c0402040116050a9b020205030304010c0d0106080a060601010a0112050a97023f020702150109150406020202030e050a9502070000110707050103010102100c0401090a0c040101120a03010201021a0000004b050c080304011b0c2001150f010e7700081c0105070104030402100610180b031c070f000c6d0109c10217010302060118060804080c02020601100509bd020319000a49010c0e07033a050405182424020a010502020312130005160101010a0b03300807040518550109010f00071601041a020130100305170139030c0216011000000014000a02b0010a95020004001001a40106d390d8a3050005019f01038d98edbb05000a019a010184b2f9e905001001950110f0b09510cca2c3080008018d0105c48bc103e7a5b903b089d10c0026018501200100180185010a9401058d022ec5f4e9f502e71a8602b90fc1fca3a709a7cac8b10595fee18d029bdaf2e101aa9cf8875ec8fbcb38defdad1384bb9d12f4ff8f06ac93df05d0908703e7a5b9028edbf50190839b45cebf26d6a314c9cd07de8706f3bd02a6bf02a1c9019a8755cb2a8916811908a307ab02e702e102bb02b9693f2d23150f090705030111058a0104018900090101000100
      (by decide) ⟨177, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block116 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,false⟩,⟨353,1,false⟩],355,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_07Block115 (.cons fangRankSevenAnchor315component_07Block111 (.cons fangRankSevenAnchor315component_07Block114 (.nil))))
      13 373 0xab5021306020901290703100501021a02040310050aaf02235a07010a01246c0409010a0108030110050aa9020a060207030105020101010102040c120e0c09012002020118050aa702070000050a366c36021e160185011902132003025e000b5f01d1021110035d040404020121022559111000051501cf0201196c0603021b095616021c020f00061501cd020e020909022428020701040d01020201100509c7020700000e19060402021e1636040d06180a0101102b00092601099102100201020501010108042b0e100402020c0e08011405098b0203001e000d5401100e010302020201010220010f090d080606060204051617000638010403030e030101191c060a0202020d160211000618010802040a0105010334090c010206061202031200000016000a4b010aa7020a0701051906040404020202040203010606020114050a9b020a0407090806080a0507040402110e050a97021106124302331a1501080f020c050a9502074100090101000100
      (by decide) ⟨177, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block117 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,true⟩,⟨349,1,true⟩],489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      21 1205 0x5a3020003eb1afa02b914fdb4c1ff0ccb9fc19906ff91c0d502ffd0d2c901e696e4df7ff09bc34cdcf6f519dec7e519c9d2a7178adca108ca97f707d8f48b03d6d3b343000501da018cd9dd499b9906000701da01badf06daef0392e3029ea501accf55cb28f3168114000601da01eb01001301da01a201020000020d03020402062701150a00000003020302010319000507cc01020114180101020d0405010102180e000722010a0203020201040105021309060201080a090602010d050e03021a00001d000b01ae01f31b8202b915a99585e70ce5bfe9f1078ddcaccd0385f0dca101e9f6eac70181faf48b4dfcf8ed1a949edd19fefdcf17baeeb908dc8a9f07e8fa9303dea8fb3f000501ae018eff954ab3f106000701ae01d0c706daef0399ab029ea501afb70e000c01ae01f301001301ae019301000501ae01010557030318330f17080101010e00000011110101180a0506080709040c1e000b01aa01f71b8602b915bf85a7db0cf2cffe9d079581e2c9038980e18d01ebe6edbb018380a0af4eccf9e91aaf8a991a99d3a317d2f7c508e583b307f0fd9703e293df01e9adbf019091f14b809d4a000701a101dbbb06daef039ccf08000c01a1011a01000501a101f701001301a1018d0101000003060401010d0e42060f09610c0000000b0e040613180f0603010a20000a05fe0103fd1b8c02b90d86a89cdf079ff9f3c3038dd8e8af01eecef1e90184c8a2e54fc4fba31ad7abb31ac1d3e110b499b707fd81dd03e7f3f53700057d0191edfb4bf2df0600067d010aebe906daef03a1c50900117d0103fd0200127d010583010100000004891b9802b90dadd8d9e307b5ea95b7039788f6f301f49efac50187d8a7d151b4fe971ba7ede71b91d4dd320005018001958ae903f3b4a1070006018001a68f4dd7e321ab8914809f0b8cc506daef03abb1140007018001cb01000a01800189010013018001f10101000004ef0200048b1b9a02b90db4a0e3f907b9bcf0b50398d0f9a901f596fbff01889afde351dcfed51bb5a3c51b9effc710b499b708998cab03f5a9d340000501a70195efbd4dfdf921b5fd14809f0b91ff06daef03ad8315000601a70155e728f318c51807000501a7018b01001301a701ee0102000003020204010105020203021000070101010c11040301140206050201121101012211000902d80104d70200049d1bac02b907daa5a3a303a6d98f8f01fdcf8989018cf3858554c583831cae87931c97818110b499b709ba82b1058b8fcb02ac83d101acee875d829d2ed5f314809f0bc38906daef03bbe5029ea501abe358e128f318c517089707ab049d02dd02bb02b9693f2d23150f09070503011104d60102000004cf020c01030c0e05060403050a0504cb022a010101020108080904060109040e0504c1020304010937030d300305030104010e0504bb020c0c0902040a0703030602030c0504b902010103031204030f0501cd000651010701080b081f0201080504ad020d000004c502011400055c01050b010d020504010602100504c1020e5c0e021401060504bb020801043c010c041029080a0504b9020f0101030a03090413010a0504b30209000004bd02021013040401020401010a0504bb0203040c250b05033d0305030102010101100504b902056300270101000100
      (by decide) ⟨244, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block118 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,true⟩,⟨349,1,true⟩],433,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_07Block117 (.nil))
      22 1307 0x20402010101090f010b0b0101020a0606011213000512010d0405021a2c02040d1201020c00000f000d089501b11ac002b912c098d6ad0b8cf59a9b07f6f8a5810695b2f28f03d9d1de8902d2a88cab01cafebacd70e2d9b943d4e8ef16d9b1bf16c6f8a5380005018e01c8bb9504c589f3070006018e0181d95381b529ae8d14809f099ccd06daef02e39914000a018e0117d7020006018e01b1010013018e01b901000503c801a5020003b71ac602b912e181899b0ba0cdb8dd088580bae706a0ab838903e099e89f02d78093cd01cde6befb72aadbef44cceaa91781d2d916eef8e33c0005018601d5f0f304cd90c50700050186018ca2b55494d329f7bb14809f09acfb06daef02e88f15000a01860118811b030005018601b7010013018601a401000604df01bb1aca02b912f6f1ab8f0badddcd89088eb0c9ab06a7d0b98502da9098b901cfd6c1ef73b08893459ceba5179cbe951789ceb733000501b401deea8704d2bfd102ac83d1018dc68154f6e72aa8af14809f09b7ef06daef02ebb321001201b401bb01001301b4019701010000180501010201011305011402010103090c01120000000f010404090f1503010c030603010e2a000b04c801c11ad002b91397d9ddfd0bc1b5ebcb089cb8df9106b2c8c9ff02dee89fdb01d2bec69d74f88ac94694ecdf17c4dfaf17b1cef533000501a101ec9fe504dac6a302ac9c8b018fbbb3568a852af1dd14809f09c89d06daef02f0a921001201a101c101001201a10106850101000006070802010206080919020a060501011017000805c901ef020003c91ad802b913c3baa1e50bdbd694a308af98fc9906c193b5f702e588a9b301d69ecc857782e39147b4eed717fab6a717e6fa9d10b499b707fe928d04e5a4bb02b1c8e3019282cb57cead2bd3c514809f09de8506daef02f6f15d001203a601c9010013018401ee0102000005e5020003cd1adc02b913d9aac3d90be8e6a8cf06c8b8ebf302e898ae9f01d88ecef978888fb54884efd31895a1e31881cff1380005018101878ba104ead3c702b49f8f0193a69758b0c12c84b914809f09e8f906daef02fa95210012018101cd010013018101e401000504c40103cf1ade02b913e4a2d4d30befaeb2e506cc8bc6f102e9e0b0d501d986d0b378cae5c748acf09118a2d7c1188efadb10b499b7088bc7eb04edab8d02b5caa50193f7fd4fcdcf2c9cf314809f09eeb306daef02fbe755000c01a1011901000501a101cf01001301a101df010100001702060901020303031d0910121412011016000c03b00103d31ae202b913fa92f6c70bfcbec79106d3b0fced02ecf0b5c101daf6d3a779d091eb48fcf18d18bdc2fd18a9d0af15faa5d90894c0ff07a8e1f303bfd2db3f000801880145d19103000601880109f9a706daef02ff8b090012018801d3010013018801d50101000005bb020003df1aee02b914bbe3dca30ca3ef849506e9a19ee102f6a0c48501e0c6dc837ce096d74aecf481198e85b118f9d1ab16c2c0fd08afacbb07c0eaff03cb9387480008019a0147b695030007019a019a8306daef0388f7080012019a01df010013019a01ba010200000d600e3a130407060c010a100007018d0105ab020003e71af602b914e7c4a08b0cbe8faced06f7ec8ad902fcc0cddd01e4a6e1eb7eeaef9f4c8cf5f919c3dca919aefcd316f2d39508c19ee307d0f18703d2e8cf01e9adbf018c81d948ceed21ab8914809f0aafeb06daef038fbf029ea501abe355cb28f316811a089707ab03e702dd02bb02b9693f2d23150f09070503011105aa0102018600250101000100
      (by decide) ⟨216, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block119 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,true⟩,⟨349,1,true⟩],385,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_07Block118 (.nil))
      17 1580 0x1530d0206050705080000000719440f08350e041e010a17000a02bc010601940110cfc5e1b1050005018f01078fe78595050005018a0103a9c193bd05000a018501018deb86bf0500420180011c010018018001089b01049d0231eed1a49303851a9402b909fcc3bab705c597a0bb02aff7d78701b6ae9ad165a7f2ad3ce4de9b14b293ab14a1ca8906e686b9068ca6e5048a83ef41000502ff019c87e14ac9d929b79516a5d708a4d107b79d02bf8d1500080284012dcb16811805000502840185010012028401048d010300000f02010102010101101b020f010108031000000005010112050101450318480e0427000c08af010601dc0110fba6a5990a96e3e38f07a2c7a29d0f000501cd0103b2a1a18505000a01c8010190e0b5d705001001c30112d586c710b499b708000801bb010502eb0194e28703dde7db03a4858b02fcc68502d5a5c113000502eb01a7fdcb0289b9cf07000502eb01b1cbad019fa2c9018c81d97eecd771e1eb64819b4c8e8144a18d3c80dd3b998f358bc32ed5f326001b7b01300100067b011302dd01e50103f30232f1f2efcb038d1a9c02b905d3e28cb302b697e0df01ba8ea0b967b2caf53e84e09314e7eaa314d6f5b106f7f8e1069caced0494e2873b000502dd019fa2c94c8e812aa49d14809f08bab906daef02c5d515001202dd018d01001302dd01f201030000080107000502f00102302e02543c0107000b05c4010601ce01119196c78d0aa3f3f7bb07abf7b0e10f000501bf0103b6d1a7e905000a01ba0101929b8da305001001b50112ed8fd310b499b708000801ad010502ef019a919303e2cff703a4858b0380b0e902d8ddd502ac83d102aafba7028c8ffb01e9adbf01b3b0b101a0effd018c81d9018090a372f4c764819b39001e7b012b0100067b011302c101cd0103e70233b3c3d5a703911aa002b905db87c2af02b9a7e5cb01bbfea3ad68b7f7993ed4e18f1582d5df14f1cb850780f1f506a4aff1049a91933b000501c601a0effd4cf0952adae114809f08c5ad06daef02c8f915000b01c6018101000602c1019101001302c101e6010300003e030103020108100b0811010505010110000000270301010101150518030f070c26000a02d5010601a00111bcf78af50abe94a09307bed7cde90f000501910103bfb1b5b105000a018c01019590bcbb050010018701139da1eb10b499b70800087f0105bc88bd04002a7b011f0100187b0107a10103d30234b6e5a0df03991aa802b905e9d2aea702bfc7efa301bfdea9956ac2cfe13ff4e38715b8acd715a6f6ad0792e49d06b4b5f904a4efab3c000801da014eb4bd2788d514809f08db9506daef02cfc112000b01da01af1702000501da019901001302cb01d0010300000907020401010e090b1b09030c0000000105050a0301351818480b0a030123000816010e070202020311071602020808070e0f000a02a9010601a00111f3cfdfd70adefcd38107d68ff29305fbeff59d03caa9c6ab02c7affbb11e00050182010198e397b90500107d0113d9b8c9040008790106c8bdc305bc88bd08002a71011f01000671011302a701f10103bb0235daef9f8503a31ab202b901c4b6b0b76d8ffebb41bce5bd15fbb9ad15e9ccbf25000501b201a9938f04b2a58907000901b601a9ef2882f714809f08f6b706daef02d7db11000a01b60116f51503000501b601a301001302a201b80103000018020201031b0303610b0e16245a090303041218000c03980106019c0111fec7f0d10ae5c4dd9707dae7f9b505ffc2d09b03ccc1c9dd02c8f7fde701c5aeb1f10199c0c39f280010740113e5bd8f040008700106ccbf8504002a6c011e0100066c011301f701e90103b70235fbd7d1f303a51ab402b96dd2d4cd41e4e5fb1688ef8b15f6f7a9200005018b01adcfd904b4fccf070008018b0150daf9289bb114809f08fbf106daef02d9ad12000b018b018314020005018b01a5010012018b0103b4010300000003af1abe02b912b5a0c5b30b86ad908507f2a09ddf0691e0979103d7b9dad702d0e089f501ca86b99370a083a743ace8b116cbfbe116b9cdbb10b499b707c3fecb04c2b2ad02ac83d1018c81d952d0ab2995d314809f09979306daef02e1c7029ea501abe355cb28f317c91b089707ab03af02dd02bb02b9693f2d23150f09070503011106c10101018f001b0101000100
      (by decide) ⟨192, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankSevenAnchor315component_07Block120 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,true⟩,⟨349,2,false⟩],463,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      28 377 0xa0309011610018a06362a0f0f12010e000000050501870e061101050d364a110c000023000801b101e30201000005d9020105010b0d3f08014806120210020203100505d71c00051901bf0204040a0f42040218300c040818010e0505bd1400051501ad0209055d120a2c140b15010a0505ab1000051501a70202030502010d0c1c0f060a0505a502030000059702120405052b040902040203020c050595020809181d01030208010605010c050400000591020305010302081125060104010c050200000f24573942131708070f02050c5a00075c010587020b040313054602090b04243105070e0502000004f50201000004f10201000003010402050104010103010102010106191a0d01071b0202180000000508070203044400060101011a07240101011d0701160b00094d0104d902030201020501131b0303010d03050e0504d71500051701d3023405080704120217070f03010c0504d10203000004c71800080a0104c102010000010600810a00330101000100
      (by decide) ⟨231, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block121 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,true⟩,⟨349,2,false⟩],403,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_07Block120 (.nil))
      21 405 0x1002070104000501a30101013e0801041106040502140c000b6d0107a9020c0403010102020b120d0502020a01070302120502000006f902011302450502184c0a0b0a0506f7020e1a460406060a5609020a0506f3022108010415050e0307020208010702010101120506000006081b066f020a01840202120c04016100067d01010600810400053101ef0201100c420d112424021006010c0506ed020300002003010102010224040b0a040a0f0b010502122900084601c7010005018101bf02060c030101010a280c0604010c0506bd023909030205130c0d0507060203020e0506bb020500001912160268041e53061902040e110e3800083b01ab0210030102031812100c030a0506a9020300001007021f720f04483802201f000540010d0429140c040c060c0101050c000a3001069d02010000068b02330504110103030206050b010c05020000130f072419070509091002010c270009390105f302020314063f08011626240d0104070e0505ef0203000005e90239030201020403181005120702010e0505e702033000250101000100
      (by decide) ⟨201, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block122 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,true⟩,⟨349,2,false⟩],361,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_07Block121 (.nil))
      19 387 0x5805040103010102011115140a0402190a0212000602dd01010600810400053f01f3021701370d0a5f0d0303010a0509eb0203000002190801024c081502016c16101101111000000012040d016c1f01036b160b0634000a310109b1020402013c0502021b300602150f020201100509a9020300001c0a0b2601010114100a16050c28000a018501f7020100000e0c0d081925010404080703040b0e1400086901d502370202030102030101210b06020c05030201120508cf02030000110905040616290602150702020203021000000010020a12060259792f0d080301030301104100071e012903010202040301040a0123010c08060a021c04020116170009300108a502030515030101410403113d060e0b05071300053001131e07015a18206e0a06080406010e0f000a3401ef02030103021701391018390d02020b0b011005020000080206040306011114140e01010219030403122a0009260107d50207020303020102020101160101170102070c0301140507d102031d001d0101000100
      (by decide) ⟨180, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block123 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,true⟩,⟨349,1,true⟩],351,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_07Block119 (.nil))
      17 1374 0xe060203010609081f10060b000712010a0205220604020803030a010c0d000516010c0e4d020203162421031004020101011011000d02e6010bab020004001001b40106bbb682b105000501af01038290d6b905000a01aa010180daf29305001001a50110cca2c310b499b7080008019d010509fc01d9dc8303a8eda703a4858b02d2afb902afbbe502ac83d1170026018501240100180185010baa0105d7022d9ffa90d702e119f002b90f8ad3b09d0986b283ab0583c6badf0293e7abbb01a5be80bd5bf7e3e93794d5bf12c0cc8f12b1c7950695c48505c48bc103d9dc83028796d7018dcf8d43d6a525ccb1149dcb07c2bd06e4db02a1c960000801c60129af02000802cb01e101001302cb01d5010400000406020501020c0c1204020805010a0115000609e3011804570a3614100501010a0b000e0bed0110019c0106c9be98970500050197010388d8e0cf05000a0192010182f2f5c5050010018d0110f0b09510b499b70800320185011e0100180185010acd0105ab022e82b3a9a102e719f602b90fabbbe38b099a8aa1ed058ebecbd90298bfb2dd01a8a684eb5dbfe69f388cd6f912e8eda912d9c7d306a2f9e305d0908703e1e2d5028bd3a10190839b44e9c3269e9714c9cd07d2eb06f3bd02a6bf60000801c3012a8916811905000501c301e701001201c30105a60103000004070005050101030103020f0405050405010301010202020709020202011e19000902b90109e70200040006019c010fd79ca6f305000501970106dc9eb59f0500050192010391b8ee9705000a018d010185e8a4dd05001001880111a0c2ad10b499b70800320180011e0100060180011302b601e60104f7022f85d4f4d902ef19fe02b909b4aacac5059d89b7d1029edfbcb501ac868ad35fcabee739acd8f1139ec4a1138ef2fb06b4ec8b05e0968f03ecc0ed0291ced901939e8346adeb278b9f1584a507e8d307879502ad875a000901b6018101000802b601ef01001302b601f3010400000101020103020104180a04060407030706020203141a000a06eb0106019c010ff884d9e105000501970106eaa6cb85050005019201039880f8ad05000a018d01018880a88f05001001880111c4cfff10b499b70800320180011e01001801800109a50104d7022fe88e8da302f51a8402b909c882e98705a881c8cb02a3b7c3d701aeee8f816192c19d3aa4daab13c6e5bb13b6f3b906c2a1e905ec9ad503f4c7bf410005019f0195d29147c18927dd8515b0a707f9810795f702b1fd150008019f012bdb020008029f01f5010013029f01d20103000008ed020009000601a0011098ed8ccf050005019b0106f8aee0eb050005019601039ec982c305000a019101018a98abc1050010018c0111e8ddd110b499b708000801840105bc88bd04002a0180011f0100060180011302ad01ec0104b90230cac7a5ed02fb1a8a02b909dbdb87c905b2f9d9c502a88fcaf901b1d693af62dac3d33b9cdbe513ef86d513def3f706cfd7c705f89f9b03fcce9140000501ad0198869f48d4a728aeeb15dca90889af07a4d902b6f315000901ad01b501000802ad01fb01001302ad01b60104000011020c0902014701041004183211010510160009029a0108cb020004000601940110aeddaec3050005018f010781deefaf050005018a0103a2f989a705000a018501018bd3838d0500420180011c01001801800108ca0104ad02318c988bc902ff1a8e02b909e8eb9bf505ba9f8fc102ab9fcfe501b3c696a363dfeff73becdce11489f29113f9c9cb06d8d0db0680a29f0481fd9d02ac83d10199d3d349b6bb28e5af15f9d50894a307aec502ba97029ea501abe355cb2cf1168118089707ab02ff02dd02bb02b9693f2d23150f09070503011104a50104018400190101000100
      (by decide) ⟨175, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block124 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,2,false⟩,⟨349,1,true⟩],467,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      30 402 0x5018301db020e052007110109060104020101010e0505d71400051501bf020e08012f02030e0601020a0505bd1000051701af020b0601040101110226010e010c0505ab1200051501a70261184208090506010a00051501a5020300000599020c0b0c240605060801010a050595020d0a020e0704080d030401040b050e0504000001060081059102100201030101010116011104020103070b01030114050200005009100306120408210101030a071159000501ad01050701801301018f13070b010a0d0009019d010587020e0c0505121a03060a0302010c0502000004f51600050601f30201000004db020f0501030201120105011601010a06060102120504d9020f0203010201010101011005020106100101090c0301160504d70205000004d302040c010212061c1203010a0504d10203000004c702010000160905010404030f151c0d200c0000000c24056a010122541a1107050402010110790009300104c102010000150302011b06037e5f13110d090a0e0000000c0107171348241e710111080b010e27003c0101000100
      (by decide) ⟨233, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block125 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,2,false⟩,⟨349,1,true⟩],403,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_07Block124 (.nil))
      21 483 0x605018e0265090206020d09030c0e0009019b0107ab020a011b48120402371110020204010e0507a90201050102010101030509081602190e0504000006f9020d030402010113051802040a07020e0506f7020a0701034b02144a020a05054b00055f01f3020b050501020202022e100101020310000501eb0100005a0105020404010123011a0801010306150301031417000516010e0102020605010203041e020b3607011011000a018a01f1020c0407331602164a0301060c02010e0506ed1400051301c90202080a12604c0b0a080506c70e00057301c102090b0c4d0160030d020202030c0506bd02100a0102010614170307070305010e0506bb02050000060c010601050301010a07370103011a04010101140000000a0b0602011e5c070f6b250a0509030306011254000901b30106ab02080303100853570c0a010a0506a91100051b019f0209040201012d02013018185c020101011005069d02030000068b0226030502110618010306030503010101010112050200000d01860209180c026c0217050402010e440007500105f5020c06010102020e0b130502070f010e0505ef0203000005e9020e0a021c0d070311010201010c0505e7020300000106008105e502070706110148302a0c080a010c0505e302034900290101000100
      (by decide) ⟨201, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block126 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,2,false⟩,⟨349,1,true⟩],369,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_07Block125 (.nil))
      17 400 0x804020d221519010c0c0803010d000b02fd0109b502040615030b0f080a02030a0509b1020404040602050d041205010a09060e0509a90205000017030f150169036c150309052235000702bd011a0401050401071d1411180602050e0f000c018a01f90201000029140701030e150116052b030c12000a6e01d7020315033b060502481206140d0005028b0108d502010107113c05372c040405100c0508cf020500000714011813031a080e01070a02032500061401140606060727111009080706060201011000087101020905040a1c1e02140d07010c0d000b5d0108a7020f040402010414110105011503010e0508a5020e13060141060111052e21040405030410050400001116020201010102181a110102050b173b0006160110050b05030101170c010e1c1408010210000013000a4001f102070b0402021a0f050210020301010e050200001c075d171705026c0d0b01090222000512010e010d01010201351301100a0c010e0f0009200107d7020316024107182c0c1908030202010e0507d102031700190101000100
      (by decide) ⟨184, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block127 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,2,false⟩,⟨349,2,false⟩],465,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      29 300 0x5df0204120f04622b2748020417080c0505dd020315000601d30105c3020100000c0c030b01060818060c1f100704072c101700082201b30100052201090c0501060602070105140e0a063401191807141400083701ab02010000059d02010000110606060b01c31302367614186c010e0000002e0301030609042a101a0c062f020e2d000901a8010595020107060524610b2424321604130407031005059302030000058b0208020801170d62090a1b6c0d13050e2d00055501f9023768041c083c151407070b060a010101100504f70203000004f51c00051a01dd0100090a01d7020100000106008104cb0201000004c502120806040c14051d0501010d0b01030601022400051b0104bd0210040101870404010b14294809040b080202011205021900370101000100
      (by decide) ⟨232, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankSevenAnchor315component_07Block128 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,2,false⟩,⟨349,2,false⟩],399,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_07Block127 (.nil))
      24 386 0x180060312010401302c0b0501090a0809090a121400084001df0216070501020102170d190a01020209010f010205140502000008070c0b01070403010101350119071202010102020b230201021a36000901e20107b1020f040101010c0e092203030b12050e0507ad02030000078102010000160912102601061c031e011b0102102e000a5401f7020904070101190504026c1e75150206020201120506f3020a0503010304040534110103010805130104120506f10205000006cf020100001a0801c40716090f1e019f030222100101014b0008550106c70200051c01b1021d09050101010114300301030b180e0502000006a3020100000691020100000406150201180f0f35040b160a02040310000000019101080810150b2f06060105190b09051000004900083301f902060d0901012301150e010a0304070a03100505f5020300001701060d020905210f013602220b0602102b0007240105ef0201000005e90256090603030107320f021d0102030e0505e702031d002b0101000100
      (by decide) ⟨199, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block129 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,2,false⟩,⟨349,2,false⟩],355,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_07Block128 (.nil))
      20 518 0x1040701040c0304020401011021072804080202170b0c0402011a1b000a5b01f102120812020220040a0d020106020206070f02060114050ae50203000029033801822002022d01a4032c04020201023000067b010514010a0101020403010a000503a701294104060c1c020401180a000b77010a8502100f03020237010f0106080a0206020310050a83020708030805060a17011c0c0214040207100509ff020505741d036a1d0217060a030c0509fd020700001a0f3e0e225f0804016b6a024a091605510006019c011a010a020604020231370404121002030704020114000017000a3501c1020d01430647017b13281006020a010e0509bd02030000190d0c020201361509061504020c18060302122b00094b01098502074736080a37470d0422061c021000051501098102080b2301580d7113060f160206020201100508ff02050000171e1607019012022f5f48140413030801102d0009750108e1020a080b050302010f12031d06010216040207120508dd0203000008b1021a0b01020101031a0422070303170309100508ad0209060302246a110954260b1403010e050400001d0c01042b0801019a3e6e2315062f5700061401030a467e1e2a1270072b121a0a010e0f000b3b0107f9021b021a04066c190106700206060c0a01100507f5020809040102010401020101012412200b0904120507f1020530001d0101000100
      (by decide) ⟨177, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block130 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,2,false⟩,⟨349,1,false⟩],351,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_07Block126 (.cons fangRankSevenAnchor315component_07Block129 (.nil)))
      13 517 0xd0a0106050402024808140401010b250205121300051b011e02250c0201020191060b021024363e2e2c0503031416000e01d101d3021a08040206000501e6010f15010e090b02240112050bd1020918700909011b6b071208021a00053101cf020b116c0806000501a601021d073c300204080a06020101020118050bcb02019b0b0212015325030f09020802010e050bc902092900065f010712246108020309087c01180a030e000602af015704030306050a0414010f0c0a02220f000716014807042f17010148341301240e14020110000601a401260602000504010201010219170218021608060c0a020a0118000000150010029a010bc1023a04000501010201081112040e020405010112050bbf0212060202010101030d0801070a0d0406020712050bb3020a04040301060a0e0208050207080a02020312050bad0202021003073d04060144061401010204040f12050bab02090000245f0202040201176022070a06020203106a00090197010ae1020e04040406160206040c04020204080710050add0203010110160902050506040202010e050ad702050217013707030402011828200205020702060114050ad102070000060e0801022452320c5f0f170b5400071401130d2c0a0c060202020a0c0804010e0f00050901010600810400061b0109f7020d02094106015e0407010e010c0509eb020315000f0101000100
      (by decide) ⟨175, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block131 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,false⟩],351,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_07Block116 (.cons fangRankSevenAnchor315component_07Block101 (.cons fangRankSevenAnchor315component_07Block89 (.cons fangRankSevenAnchor315component_07Block88 (.cons fangRankSevenAnchor315component_07Block85 (.cons fangRankSevenAnchor315component_07Block87 (.nil)))))))
      17 254 0xb07032601050901019201e3061318010a01101300086c018f020107030503196c240108026c020f0b0602011205088902090808081c6b030c1847320b05080e05088702052d00063501041b0801010161240902461813080704020404031400061a01010406080101012e17010101483c0c2c043e2201141500093d01088702060f051615030c04010105020c0507fd023d010903160610040d0702010c050400001906020262090d6a1503050c16010e340009490107db020a0718301305113b0c08020610010e0507d702230204020716060a170a0a050400000106008107c10205090401020219010e0c070706030e0507b9020340001d0101000100
      (by decide) ⟨175, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block132 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,true⟩,⟨347,1,true⟩],489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      23 1251 0x60101060d77030108245d2102040c011011000c0ad00103eb1af202b914ee82d9e90cc281cfbf06fa80f3a302fdb79f8f01e4edf9897f92b5854ca4d38319cbd79319b6f181178adca108c3f2b107d8f48b03d3fa953f00050186018cd9dd48e5bf060007018601b38906d5f90392e3029cd301accf0e000c018601eb010013018601a9010100000003f31afa02b91599c391c10cdc8ed7a70788c185eb0383d2ddf701e8cb9ee101819bc9fd4dc3dfcb1a8186db19ebf59917baeeb908d5d7c907e8fa9303dbca8d46000501a5018eff9549fda706000701a501c8e106d5f90399ab08001201a501f301001301a5019b01010000020501050225610b24480b070e04150b0416000b06df010595020003f71afe02b915afa3adad0ce9959b9b078fe18f8f0386e0bdab01eab9f1cd0182a094b94e93a5ef1a9bdebf1a86b7a534000502ae01deca9505b886fb03dfb28901e882a9019091f14ac99b160007018501d3cd06d5f9039ccf08000c0185011a010005018501f70100130185019401020000058b020003fd1b8402b915cff3d78f0cfcdf8189079ad19d85038bb58cb901ed9fedef0183e784934f8acfa51ac3e2951aae9ab710a894f107fd81dd03e58e8345000501a50191edfb4bbb8906000601a5010ae3ef06d5f903a1c509000c01a50119089107ab03fd07001201a501058a010200001a03073f060318480203060e0c00000006010101035407671d07060501010e25000b04aa01891b9002b90da3f2cce507b0b1b8f10394deaad501f2ebe6b30186f4e3c750f9a2911b93e9c11afde0db2a0005018001958ae903f0c5f7070006018001a68f4d9ee52192cf13f1c90b84b306d5f903abb1140007018001cb01000a01800189010013018001f70101000004f50200048b1b9202b90daab5eedf07b481bdc30396a59aaf01f3e38fe90187b788e551a185a31ba195b31b8b81e13400057b01998cab03f2b9f50700057b0195efbd4dc4df219dbb13f1c90b89e906d5f903ad831500067b0155e728d518b3180700057b018b0100137b01f40100057b01dd0200049d1ba402b907d4d1e7a503a4a387d901fc9584cf018c8bd7f3548781c51c99a0b51c82ab9710a894f108bd99fd0483cde302aaa7c701abefa1509aa92eb3d513f1c90bbacf06d5f903bbe5029cd301aae558e128d518b317089107ab049d02db02bb02b9693f2d23150f09070503011104dc0102000004d5020f7e000502ad01010b0401130603050e0504d102050201040c013c04300b05010c0504cb020c0202020101080402010405010302010c030102140504c102063800080198010f0604060a030307000801f1010102010d0320030b02090235030d01100504b902020904010b1203040b020a0504b302032400056e01010100055501090e02031001120504ad020f000002011a050401481a0a246c080a04050405011221000b01c80104c90202033110042f0d0305040d0005019201c1021302020903050904020a07010c0504bb020201031600050101010402010301020304020102010102020105040301041e0504b9020c1c0005210107020302010901070005580108010305160504b30209000004c3020b0301020101050c0e01040108020102100504c10203010101020e2f080c180b0d040406010101120504bb0208030408452f0103010804010c0504b90207000004bd0218030101010115090201030508010e050263002b0101000100
      (by decide) ⟨244, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block133 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,true⟩,⟨347,1,true⟩],421,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_07Block132 (.nil))
      27 1672 0x1b0235110a0e022e120a0a0a020d000c0e82010601e00111f1aef2c70addcfab9107d5948cc305fb8fd0ed03c9efe3db02c786d9c11e000501c2010198cff6c905001001bd0113e5bd8f04000801b90106ccbf8505b886fb04b1de9903fad98303a1d0fd03919edb02e9f6b902b8891f000503d1010299bfd70400050baa01bb9fb301a8f381018b9aff0185dfc978d29363b7ed509fdf48b1a53eb5913bd4db38a6ab2eb3d52ccac32a001b710131010006710113028401f50103bb0235d48cd7d503a51aac02b901c49dcfa76d829deb41b4c58d15f8d6fd15e6ecaf250005019301a89cff04b1de99070008019301509fdf289bb113f1c908f5a706d5f902d9ad12000b0193018315020005019301a501001201930103ba0103000006cd020003af1ab602b912a7dfb8950afe9fd4f307ecbb9889068d9fe88703d4dff1d102cee9888301c8f29eb5019c9ffb9b6fcdd88142fbb4e716bbb2b716a991cd48000501a101bebbbd04bf8a8b07000901a10193dd2995d313f1c90990b506d5f902e1c711000b01a101c91c02000501a101af01001301a101cc01020000090601031c062104020301010c12000b05da01b11ab802b912b2cfc68b0b84e2f6ed07f18fe7970690efecd903d6f6a7cf02d0aff7dd01c9e9c7eb708ffd9f43a397f916c8dea916b6b2d3380005018b01c2f4e304c1dfd5070006018b019aff52c4c329ae8d13f1c90995eb06d5f902e39914000a018b0117d7020006018b01b1010013018b01c50100050a880103b71abe02b912d39fefed0b98acdcdb07ff8dd4c1069bdffacf03ddb9c9c902d584c6eb01cccfc48d71d6ecf9449ac1af16f0e1ff16de95e5390005018901d0a0d504c9e0b30700050189018bbbc353d6f529f7bb13f1c909a68d06d5f902e88f1500060189010508fd01811b020005018901b7010013018901af0101000006a3020003bb1ac202b912e9808bd90ba5b3a0cf0888b6f2dd06a38083f302d892a69f01cebe96f972dbb7b544ea87d3178bb9e316f8d7f13d0005018601d993a104cf8bc702aaa7c7018cde9754b8c12aa8af13f1c909b0f906d5f902ebb3210012018601bb010013018601a2010200000003c11ac802b91389d0b5bb0bb8fd86bd0896b4e08706adf091e902dce6f5ad01d1a4939b74a2a78f45e1b18917b3bdb917a0bb833a0005019d01e6bf9304d78ca502ac9c8b018ed29555caf32af1dd13f1c909c19b06d5f902f0a9210012019d01c1010012019d01068f0101000004050c080435111109480b0e0c130007019f0105f9020003c91ad002b913b590ed930bd38a8ea508a9879cbf06bcb0a4b102e382b49501d581b8f376abbc874780bdd117e8ed8117d5bf9b10a894f107f8a4ab04e1e2cd02b1c8e3019197bd578e8b2bd3c513f1c909d6f306d5f902f6f15e0012019e01c9010013019e01f8010200001e06020404010502110117010c0d0e14000b04b401cd1ad402b913caf188ff0be090d29908b2b0badb06c3d0add502e69093c901d6f08bdf77b086c347d083f51883c4e517f081a73300050184018196f704e78de102b49f8f0192ba9157efd72c84b913f1c909e1df06d5f902fa95210012028c01cd010013018401ed0101000005e9020003cf1ad602b913d5e196f50be6d3f49306c7a0b2a702e7d783a301d7e7b59577f2abe147f7e7871890f0d717fda2ad10a894f10885d09d04e9e3ab02b5caa501938bbb58a0bd2c9cf313f1c909e79506d5f902fbe75e000c01880119010005018801cf010013018801e8010005018801df020003d31ada02b913ebc1b2e10bf3dab88706cec0bbcb02eae4e2d701d9d6888178f6f69d48c7adab18abc8bb1897e4b915faa5d9088ec2e907a8e1f303bd8aad420008018801459e8703000601880109f28106d5f902ff8b090012018801d3010013018801de0102000005c3020003df1ae602b914ace286a50c9aee83e306e4a0d7b702f48e80f301dfa280c57c84d5d14ab6809718fbcfe718e7aadd16c2c0fd08a99acd07c0eaff03c8c2a1480006019f019aff4781e3050007019f0192c506d5f90388f7029cd301aae555cb28d51681140006019f01df010013019f01c201020000070607255c030c700519061d04010e14000c018e0103e71aee02b914d8a2bdfd0cb4fb8bcb06f2e0e9ff02faa9bfdb01e2ffa69d7e8deac94bd58cdf19b0ffaf199caef516f2d39508baffe507d0f18703d0929901e882a9018bc7814899cb2192cf13f1c90aa89d06d5f9038fbf029cd301ab9b55cb28d518b31a089107ab03e702db02bb02b9693f2d23150f09070503011105b101010182002b0101000100
      (by decide) ⟨210, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block134 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,true⟩,⟨347,1,true⟩],375,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_07Block133 (.nil))
      17 1516 0x3020402051b1f080609100506010e0f000b07b8010983020004000601c501108cfcce9905000501c00106f3a38f9d05000501bb01039c98f68505000a01b6010189b2fcd705001001b10111e8ddd110a894f108000801a90105b886fb03f9d98703c892dd0c000507ba01e99b8502c5e8e702aaa7c70298f8cb01fdb589130022018d0125010018018d010982010304010301040806220c0a4403020e0530a6f5eacb02fb1a8202b909d4cae28f05aefeefb302a6b6afdf01b0d3e9b962928ff53af1a39313e0bda313d0b6b106cae9e105f89f9b03f9d9874e000501b90198869f489f8128919d15dca90883b907a4d902b6f315000901b901b501000802b901fb01001302b901c101040000240303010201010d0b010c0302120005078e0112051403000904d40108df0200040006019c0110a2dcea8505000501970106fcccadb905000501920103a0c5e28105000a018d01018aeccbab0500100188011280e6dd10a894f10800320180011e01000601800113029301de0104b30230e896be8f02ff1a8602b909e1d1a68305b69ef8d702a9c48f9301b2c2bca56396dab13bc0e9b713fb958713eaf8bd06d3dcad0680a29f03ff849b40000501930199d3d34980cd28c7b915f9d5088ea507aec502ba971500080193012cf102000702930102ff020013029301af0104000008af020009000601940110c3ad93e7050005018f01078aca9ae3050005018a0103a78983fb05000a018501018d8381a90500420180011c01001801800108ae01049d0231ca87bbb503851a8c02b909f59b8bf105c18f86cd02ae98dea101b5a8b8c764ddca8b3cb892ed14a398dd1492dbcf06e1889f068ca6e5048784f941000501d1019c87e14a92ff2998e316a5d7089ec707b79d02bf8d15000801d1012dcb16811805000501d1018501001201d101049701040000270301010202100821100a11000512010601050103120c030f1203250c0d000d098f0107f7020004000601a80110eeedcbbf0a8fa893d9079d9cd79b0f000501990103afe2dbf305000a019401018ff69ed1050010018f0112d586c710a894f10800080187010506ec0191dba103dde7db03a1d0fd0b00267b01210100067b011302a901f60103fd0232ccc8e2bd038d1a9402b905cfcf999502b4b49d8901b985de9f66e6df833dd79fb514d8c8a514c7dfe706f2edb7069caced0491dba13b000501ae019fa2c94bd6972a859b13f1c908b49f06d5f902c5d515001202a9018d01001302a901fb010400001d04050104010102011206060f0302171016000a02a501060198011184cde7ab0a9caed7cd07a6c5f5b70f000501890103b48fc7ef05000a0184010191afeda50500107f0112ed8fd30400327b011d0100067b011302a101dd0103f302338de9b68103911a9802b905d6efa2b902b7c1fcbd01baf4b18b67eba9bf3ea6e5d914f3a08914e2a1f306fbe08306a4aff1049786b53b000501a601a0effd4cb7e32abbb713f1c908bf8b06d5f902c8f915000b01a6018101000602a1019101001302a101ee010300000302180542041604341a0c070c12000a04aa010601940111b08e9f830ab6bbdfb507b998b1ef0f000501850103bce99fe705000a0180010194a38acd0500427b011c0100187b0107af0103df023490aadd8903991aa002b905e5afb58102bdddbba501bed1d6e369f4beb73fc5f2a115a8cfd11597a68b078dc59b06b4b5f904a1dcdd3c000801a7014dfafb2788d513f1c908d4e306d5f902cfc112000b01a701af1702000501a70199010013029801d70103000006ff020009000601a80111e6bee4d10ad78c899707d0bfbdb505f7bfcc9b03c7d9addd02c5bfe9e71e0005018a010197f38f9f05001001850113d9b8c904000801810106c8bdc305b886fb04af88cf03f8a4f503a1d0fd140026710121010018710106fe0103c10235b3bcadf303a31aaa02b901c3a6a5f16cbff8cd418ce1fb15ebab8b15d9cba910a894f107a3e3d904af88cf02aaa7c7018b9aff4feef92882f713f1c908eff106d5f902d7db029cd301aae555cb28d516f515089107ab03a302db02bb02b9693f2d23150f09070503011103bf010475001d0101000100
      (by decide) ⟨187, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block135 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,true⟩,⟨347,1,true⟩],351,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_07Block134 (.nil))
      17 1208 0xe0204020201010201010213030e09030c0802011415000605de010302441c2e1a020b08030a000705de0122450302150148020903040402010e000605b801040209020c013f040202174a020606080211001308e6010bcf020004001001cc0106b6d78ae705000601c701fff5b89f04000a01c2017ffcbdb504001001be0110cca2c310a894f108000801b6010505c001d780c503a8eda707000505c001d0b79f02afbbe502aaa7c70b0005019e01ec83eb03000505c0019d8097030022019201270100180192010bce010401030c0601201009072b05020f0e052cfee1cbd102e119e802b90effcb999b08ffe0a8dd04ffeeb38902929d83cd01a4c4cefb5bb4abef36ec9aa912b382d912a488e3069180f305c48bc103d780c50285d5d1018dcf8d43a4d325b0e7149dcb07bcfb06e4db02a1c96d000801ab0129af02000802b001e101001302b001e7010400000c4b28460703021501010a000012000805cc01ed020003001001980106c4d4f8910500050193010386b8da9905000a018e01018292f3b305001001890110f0b0950400320185011d01000601850113038d01ec0105bd022de0d2c8f702e719ee02b90fa09bc2fd0993aa8ecb058adec0ff0296f1d2db01a7aacb9d5cfb9bc937e3c3df12db86af12cbebf5069eace505d0908703df81a3028a8ef70190839b44b78526829114c9cd07cd9d06f3bd02a6bf5f00080288012a89168119050005028801e7010013038801b60104000040030101031201050b0c010d07050e1400051201140605011c0b030a020e080b00070388010c03150149140227340402030c0d001003a2010601ca010fcbdbfad505000501c50106d7a7b4c905000501c001038f92b29105000a01bb0101858690db05001001b60111a0c2ad10a894f108000801ae010503a401e9d7cb03b9da8907000503a401dde39102bbc0ab07000503a4019085ff01f5b28507000503a401a39d9901939e83018b9aff74cbdb6995b911001e0180012a0100180180010a81010581022ee393efff02ef19f602b909adb796b305999ed3c7029d8d91c301ab87f0f55f84b0c13982d0a71390b5f71380f08d06b091fd05e0968f03e9d7cb41000503a701939e8345fa9d26eec91584a507e2f507879502ad8715000902a7018101000803a701ef01001202a7010580010300000102161201010202040802020202040110000000110404022e02030f010302010c2700072c010a0c050345030246240604030c0d000518010f24230120282325241c081c2c1b040203011213001202d8010601cd010fecaca4b705000501c80106e5a5a1f305000501c3010395d5d48b05000a01be0101879cc6d905001001b90111c4cfff10a894f108000801b10105b886fb03f1d8a903c0f6b303a1d0fd02e3bf8b02c0d4c902aaa7c70294bfa501f9b3c701e882a901a5f2e30195d291018b9aff76bfd96af1c363b7ed3d001e0180012b01001801800109bd0104df022fc584eda502f519fc02b909c180fca105a48ee1bd02a1e1e0d101adeded9760cba09b39f9f9dd13b8b9cd13a8d39f06bdbdef05ec9ad503f1d8a902aaa7c70195d291478ccf27bff315b0a707f3970795f702b1fd029cd301aae555cb2bdb168118089107ab02f502db02bb02b9693f2d23150f09070503011104de0103018400110101000100
      (by decide) ⟨175, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankSevenAnchor315component_07Block136 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,true⟩,⟨347,2,false⟩],465,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      29 348 0x20509156a2d6b03041f0a0b0008019a01e30100055301c7020205530605023c12120c040402010101100505c51600051901b50202010601021308150303090505030e0505b31400051901ad021008050106180e0a0304090501030e0505ab1400057e019f020100000597020107031c18030903030402010c050595020300004e130206250b100b02100d0104010e00000001030b246a01012004242a020a370e3d00096b01058d02000501a701fb021002010205010101040310081c04040107030101140502000004f90201080201131d021305010a0504f702030000050103010407010401010202020101290c2610010101160000000605030108020107020e0d1d110b1209105b00094f0104df020100000106008104d9020a0103011348011a2610141305010e0504d71f00051901cd0208060113013411020559071107010e0504cb0203000004c70201000004bf02012200370101000100
      (by decide) ⟨232, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block137 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,true⟩,⟨347,2,false⟩],403,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_07Block136 (.nil))
      21 311 0x905081c7724243515120c0202010e0f00094e0107b702130205010202020201080907150203150101120507b30203000007851f00053101fd020b0f030150100426350302030c0506f70203000014091204100f12090c130a21000a5d01d3010005018001cb0212011e01040d0604080309020c0506c7020300000d0b0304040104430103140b0123000547011704040105240e1417100a0b00081c010603020901020402034701120704010601121200050101052301b5020100000d04030702010b1a4c01a907051e020e00000018000657010000000006a7020100000695020f03022e020301010c0203080c0506931d00051701fd020e02040401011810150209010c0505f90203000005f30210040101010101130419030e02030102100505ef020300000106008105ed02013900270101000100
      (by decide) ⟨201, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block138 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,true⟩,⟨347,2,false⟩],361,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_07Block137 (.nil))
      19 487 0xf050c0401010e15130f16120c000602c60104020702190b59100201170c25480212050a01011415000514012e097304011e05014c2002081a010e00000012000602b7010a7a010a8f0211040341040309010b03182f0314020110050a8b0207061246020403183e0c0a0604030e050a89020624430203182421050b05070c050a83020700004c0103010407010401040402080a1101140104010606150904011a5a00051601171502015c0101030a1311016e21010110000013000a5601c90209040318602c15060f0405020c0509c7020f05021717020701080202070c0509c1020711040201410601440a140b03020601100506000005230151100803200103243a0e02120a0403124c00093d01098d02090c09034503131d3e0b0a05098b0203000013060102160e01650503246a15120e0000002f010101091f1c01210108020c34000901830108e90208020401100504470101184a0a060403100508e3020300000106008108b90201000007ff020801020101011603042a02010c0507fd0206030503010101010a040d18021004010101120507fb02050000170303021206020503026c1a0a245b070a011200000013010c060424140d02011a0103040201107a0009200107e5020d0a0301010e0901081c010702030e0507df020317001d0101000100
      (by decide) ⟨180, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block139 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,2,false⟩,⟨347,1,true⟩],465,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      29 352 0x7081e0c01ed0f030d0201110c000501f9010505010203020102011113051009061110041213000901f50105e30200055301c7020605184815034a080a0301010c0505c51200051701b702020e183413011848090b01040c0505b31200053e01af02040d03040c0a020a0b030702030b0101100505ab020318000601dc01059f020100000599020c01050202030a0a040e090109100e05059502030000058f0203030418485405070d03040202010e05058d3400052b01fb0211040202140403170103060305040202100502000004f9020406010f09530d61080504f72600055401e1023b06150a1106070a010501020c0504df0203000011020a01030b2c2a020a02010c000000040f0102144306040110140605020e35000b470104d90243172e1507060413080504d70f00051b01cd020104020101030411140a0d0303010101100504cb0203000004c7020100000106008104c102012800370101000100
      (by decide) ⟨232, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block140 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,2,false⟩,⟨347,1,true⟩],399,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_07Block139 (.nil))
      26 401 0x7e7020a030403020218110402010f02080e0507e50206010401021e0c080707020202030e0507df02050000050f04060202010122010f0a0501040101050213060201021800000004463c0b72160239030f03040c55000901cc0107b9020a2e333053070801080507b30f000801de0107870200053b01fd02280104000501b50118050a06020101020707070101140506f70203000010020101090248020c0703040222000a3301d50100057a01cd02020804134d02020c08540e010c0506c702030000020402080108080e0724031606070e2500084701b7020a0213030346182a1317080402010e0506b5140005018701040206020106170702230102150d0e0007018701080a040102011d26061008010b010e0f0009730106a902010000069502040c010201010101150201110402010102090b03140506932100091b01ff020560040202051128300304020c0505f9020300000106008105f302101336661002090b04010a0505ef020300000a060302190b1d061003020406040201104000090d0105ed020104002b0101000100
      (by decide) ⟨199, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block141 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,2,false⟩,⟨347,1,true⟩],361,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_07Block140 (.nil))
      15 449 0xc130e0361020602090f4930071304050101121300051c0105040104010403020105020101201911020204060c0b16170007019c011b150a1d090a0c0a02010c0b000f0394010a9302013f060201173023070103040c050a91020e0103010204020101010101180d050804040404050216050a8b02020f17024503182c1c05050602070e050a89021f0a010201010103130101011a170e050a83020900000b1f04016a01011a6e08050815036600061401560701090104090f0c14100705190e0f00062201060b030305240a100404020e08020602020201140000000018000a5401cd020f020403020d010c1703040e04010e0509c7022c410417341502030601040506010e0509c1020a1148070a020b290a2c01020c050600000501240206640a06124f2c1602040648000b6101098f02060118411f182d0102020f080c05098b0203000008eb02090707114501021848080802022700061501e90211041346031203032e1a090704020201100508e302050000021f03025714190505026e0701100a01102b0009370108bb0201000001060081088102060102031a485b07080f0a0507fd020a02020b0d0f0805010f04010c0507fb02052e00190101000100
      (by decide) ⟨180, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block142 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,2,false⟩,⟨347,2,false⟩],463,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      34 292 0x56a01f3020b020603312013030105010101010e0505ef1400056601e9020e080f700d20086817120a0505e70201880d06020617054c42030a0504000005cb0201000005bb2900054801011001bb1b0215215a442807030304021011000701be0105b30200091f01a302072405637511161a03050a0505a102030000059d02011800063d0105930200050601ff0100050601fd0100050601e30100052b01db0257030402050302010124091a010409080a0102010101160504d9020300000106008104d12600050601c90201000004c30213080202031314011009080620020e0504c10203000011090237018b0e0306091a0d060199091f1601310005170106030601015b115e010701c40e472506010501121400090d0104c1020104003b0101000100
      (by decide) ⟨231, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block143 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,2,false⟩,⟨347,2,false⟩],403,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_07Block142 (.nil))
      22 399 0x7c10206070503020101040c340103020b140410050200001a0503090a020a2a01201e120e0b030710290009018201078d020a0a02020224011e06020c1002050e05078b020300000785020100000a1b2f060301a10116205a17330a081c073000096901db020612070d3b05010c0904090201010e0506d90217136d02021b7b060604080202010e0506d5020500001004020e0c04013501062b0301010c09190603011440000a019701d30201000007280234027b2304240201951f260a0401101700087801bd020f0a0205010201010f0c0404012002011f040201140506bb020a10060102010122020e070a12120501100506b70205000006af020b0808081c060104150f02230c0506ab0215080805030112310303010d020906020401120506a902050000330312152c1d0e141c0203020c6e00095901069b020100000683022d0503080403030a03330603150308030101120506810203000004150204060608011f4c031b090c0601103400071c0105f902040508040b061228030918010c0505f502031500250101000100
      (by decide) ⟨201, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankSevenAnchor315component_07Block144 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,2,false⟩,⟨347,2,false⟩],369,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_07Block143 (.nil))
      19 393 0x240c2a01850c060c36018123220c06010e11000a018401d902110404010301010202010135110101020c0a08020201160509d5020e0506043c09080206020501060406050101120509cf0214072301543a01630c0b010b05070e0509cd02070000270f01811606051d195300055b01010e0303000601b90144761c0a0204013104016a0830240804020202011415000d028301099b02284e0e070402032444350d0307010e0509930203000008f7020100003107160101931124010d02025a48071b0311310007770115271001019c0203012511661106270a081e0513000d5e01c502220367200740173205070a0508c302090208070101040202010f0d2d022102100508bf020500001f01170a042712141f010213010b03153900064e01110913033d14120f010407090d0f020202011213000b4c01088902060202190504015b1220581a22010e050887020300000c0b0433056c0806171136019b09023201102b0005160116043c018d15191d018f37020a0402010e11000d110107ef02010400190101000100
      (by decide) ⟨184, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block145 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,2,false⟩,⟨347,2,false⟩],349,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_07Block144 (.nil))
      15 612 0xcdd02023e01830e0609000504cd0101a038250c050110050cdb0216040c010b02082b033b180804020402040512050cd50249019208040205121d050185063a03060a0110050cd3023701020404020201012c0703080c10070104040204040b01060a020a02051e050ccd021a0c120204040201010223110202180b010101030105042d08031a050cc9020c0f025c0e024f0c060b3622125d080603380b06070c0e0318050c000000000cc70211080101a10005018d0101011111021d050101020c040802020402011a050cc1025903080107051a443011090602030e050cbd0205000016140202040401010101020230112502010102180a020a0402011a48000515010320360201970404220202116e38350e10000e01b301f90230035c08040403194f27031b0104010210050bf3020d04020701020202020101020906132002040408100716050be702050000121c310501a1011124016c36020d040108090b04034a000654013e0c0311040838250904020211020102040c08040401161700051e01790701040c0102030102040103110e11060d1811021c0811181900051a011f010c06020301043501080c17011209030e14011400000018001001b1010b9102570901052a3c3018020404030c050b8f022a0808030104040422060503120202021608020314050b8102050000060f31070181100e022001ac070834010e41000519010181050c0a01010201122203081e10022212011214000b47010aa10220040a015f0901037a18180202070e050a9b021a0b080369018c07051504020201020e050a9702211c02652b5019030c0115030c050a9502073c000f0101000100
      (by decide) ⟨174, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block146 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,false⟩,⟨347,1,false⟩],349,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_07Block135 (.cons fangRankSevenAnchor315component_07Block138 (.cons fangRankSevenAnchor315component_07Block145 (.cons fangRankSevenAnchor315component_07Block141 (.nil)))))
      13 926 0xcc702102d10160203180808050cc10233080152100d1f0102018005010402040110050cbd020527000502bb01b302031d4b0739200a0508020a050caf0237060405120701060c06020d09010e050cab0208332a052a072a051f03010f30000504f3010c020216023d060202010a402a02020f000604f30109000002040c050301010220020e0b090202060602101600071a011406060204050102011a0207021909041a02020514000017000c018e01e502020300050d0101020201010f020d01030102040702040406040202011c050bdb020f0206014104030e0a2c0a14070e010110050bd5020566060b33060a0c10090a050bd102073d04040d0c2a0a0d0902060a070e4e000702db01080603070801050d0d0820040212060b10000602db011c080115030b0b110404100a0c010e0f000701010501dd018102091a300a08010203021006610c0f000702cb010d02c901c3021402040203012305080a02080301021602040204040116050cc102150401030404330a090202120d040e050cbd020e140210670524470318120903063e000502bd01af020703000701fe010f020101020101021203020106080717020312050cab0202010205010203020b06020707020501020402030406040206011a050ca3023604040202030101190e01020103030d05020203144b000701e6011c216e01170a76060f0404010c0d00056c0101060081000000000be1021d024815033713090d010a050bdb0217065838130b120208050bd5020b04040302030a1a0a0204080202060110050bd1020c0501010108160e0404040404020206020312050bcf02090000336804030f12392b0b13010c010102011067000924010afd0205020801020102020206040e18020a0a020112050af7021a000502e5010802e1010cad020618023a0b02023d320604010c050cab021502033c03040713033e1e050c050ca30206020402022605020201040405010a0110050c9f02073b0005029e0110019b0106adadeccb050006019601fbc8cca304000a0191017ec2eee1040010018d0110b499b710a894f10800320185011e0100180185010c99010693022cbdc0f88d02dd19e402b90ee9eafdaf08f2d9e4e904f8cea9e5028f8fa49901a2d5fc8f5aafe1b3369cd4851298aaf51289c6d706888ea705bc88bd03d1d5b10282da8d018c81d942c38724facb14809f07b28f06daef029ea5029cd301abe355cb28f3168119089107ab02dd02db02bb02b9693f2d23150f090705030111068c0103018900070101000100
      (by decide) ⟨174, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_07Block147 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,false⟩],339,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_07Block146 (.cons fangRankSevenAnchor315component_07Block131 (.cons fangRankSevenAnchor315component_07Block130 (.cons fangRankSevenAnchor315component_07Block123 (.cons fangRankSevenAnchor315component_07Block122 (.nil))))))
      15 261 0x1a0603030203010504030b1518040811030a040514150006380105121101610106010324422c0f0305010b1212000516011006020201010203011d0b1a1c0803081011000f01cc010bbd021017440202020102130201480c0203040101010114050bb3020c0256080101301a220e0405030b0e050bad020711010501410202144f020a0105050210050bab020700000a1c094c190403210336350102110b5600054e011400000023046902012103571d1d0a0f00071801040a01205b03120607173638100c06011011000b3b010add020302530804020f0a24170f1402010e050ad702280202010101030a0b010608020206060802020714050ad102053000130101000100
      (by decide) ⟨169, rfl⟩ (by decide +kernel)
end

theorem fangRankSevenAnchor315component_07_closed : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,false⟩],339,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  fangRankSevenAnchor315component_07Block147

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem proofOfStep : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H1_R1_H2_R1.H4 := by
  change rawFangClosedBelow [(3, 2, true), (5, 1, true), (7, 1, true), (313, 1, false)] 339 3 (10 ^ 21)
  exact box_closedBelow_iff_raw.mp fangRankSevenAnchor315component_07_closed

end FangRankSevenLeaf6C0C290AB2876AF9

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H1_R1_H2_R1.H4 :=
  FangRankSevenLeaf6C0C290AB2876AF9.proofOfStep
