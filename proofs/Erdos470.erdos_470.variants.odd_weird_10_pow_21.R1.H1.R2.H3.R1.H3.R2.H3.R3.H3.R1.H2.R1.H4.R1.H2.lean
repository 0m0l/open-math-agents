import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H2_R1_H4_R1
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

def mergeDivisors : ℕ → List ℕ → List ℕ → List ℕ
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | fuel + 1, x :: xs, y :: ys =>
    if x ≤ y then x :: mergeDivisors fuel xs (y :: ys)
    else y :: mergeDivisors fuel (x :: xs) ys

def sortDivisors : ℕ → List ℕ → List ℕ
  | 0, ds => ds
  | _ + 1, [] => []
  | _ + 1, [d] => [d]
  | fuel + 1, ds =>
    let (lo, hi) := ds.splitAt (ds.length / 2)
    mergeDivisors ds.length (sortDivisors fuel lo) (sortDivisors fuel hi)

private def divisorLayers (p : ℕ) (ds : List ℕ) : ℕ → ℕ → List ℕ
  | 0, w => ds.map (· * w)
  | e + 1, w =>
    let scale := ds.map (· * w)
    let rest := divisorLayers p ds e (w * p)
    mergeDivisors (ds.length * (e + 2)) scale rest

def sortedDivisors : Coordinates → List ℕ
  | [] => [1]
  | (p, e) :: fs => divisorLayers p (sortedDivisors fs) e 1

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

private def readPackedBytes : ℕ → ℕ → ℕ → List ℕ → List ℕ
  | 0, n, v, tail => (List.range n).foldr (fun i acc => ((v >>> (8 * i)) % 256) :: acc) tail
  | fuel + 1, n, v, tail =>
    if n ≤ 8 then readPackedBytes 0 n v tail
    else
      let mid := n / 2
      let bits := 8 * mid
      readPackedBytes fuel mid (v % (1 <<< bits))
        (readPackedBytes fuel (n - mid) (v >>> bits) tail)

def bytesFromNat (n v : ℕ) : List ℕ := readPackedBytes 16 n v []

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

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

private theorem twoTail_factorization {u s p q E : ℕ}
    (hp : s * (p + 1) < 2 * (u * p)) (hq : s * (q + 1) < 2 * (u * q))
    (he : s * (p + 1) * (q + 1) = 2 * (u * p * q) + E) :
    let δ := 2 * u - s
    let x := δ * p - s
    let y := δ * q - s
    0 < δ ∧ 0 < x ∧ 0 < y ∧ x * y = 2 * u * s - δ * E := by
  dsimp only
  let δ := 2 * u - s
  let x := δ * p - s
  let y := δ * q - s
  change 0 < δ ∧ 0 < x ∧ 0 < y ∧ x * y = 2 * u * s - δ * E
  have hs : s < 2 * u := by
    by_contra! h
    have hm := Nat.mul_le_mul_right p h
    rw [Nat.mul_add] at hp
    nlinarith [hm]
  have hδ : δ + s = 2 * u := Nat.sub_add_cancel hs.le
  have hdiff {r : ℕ} (hr : s * (r + 1) < 2 * (u * r)) : s < δ * r := by
    have hmul := congrArg (· * r) hδ
    rw [Nat.add_mul] at hmul
    rw [Nat.mul_add, Nat.mul_one] at hr
    nlinarith
  have hxp := hdiff hp
  have hyq := hdiff hq
  have hx : x + s = δ * p := Nat.sub_add_cancel hxp.le
  have hy : y + s = δ * q := Nat.sub_add_cancel hyq.le
  have hmain : x * y + δ * E = 2 * u * s := by
    zify at hδ hx hy he ⊢
    linear_combination
      - (δ : ℤ) * he + ((δ : ℤ) * p * q + s) * hδ +
      (y : ℤ) * hx + ((δ : ℤ) * p - s) * hy
  exact ⟨Nat.sub_pos_of_lt hs, Nat.sub_pos_of_lt hxp, Nat.sub_pos_of_lt hyq, by omega⟩

theorem twoTail_dvd_of_excess {u p q E : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hup : u.Coprime p) (huq : u.Coprime q)
    (hdefp : (u * p).Deficient) (hdefq : (u * q).Deficient)
    (he : (∑ d ∈ (u * p * q).divisors, d) = 2 * (u * p * q) + E) :
    let s := ∑ d ∈ u.divisors, d
    let δ := 2 * u - s
    let x := δ * p - s
    let K := 2 * u * s - δ * E
    0 < δ ∧ 0 < x ∧ 0 < K ∧ x ∣ K ∧ x * x ≤ K ∧
      p = (x + s) / δ ∧ q = (K / x + s) / δ := by
  let s := ∑ d ∈ u.divisors, d
  let δ := 2 * u - s
  let x := δ * p - s
  let y := δ * q - s
  let K := 2 * u * s - δ * E
  change 0 < δ ∧ 0 < x ∧ 0 < K ∧ x ∣ K ∧ x * x ≤ K ∧
    p = (x + s) / δ ∧ q = (K / x + s) / δ
  have primeSum {r : ℕ} (hr : r.Prime) : (∑ d ∈ r.divisors, d) = r + 1 := by
    simpa [Finset.sum_range_succ, Nat.add_comm] using
      (Nat.sum_divisors_prime_pow (k := 1) (f := id) hr)
  have factor {r : ℕ} (hr : r.Prime) (hc : u.Coprime r) :
      (∑ d ∈ (u * r).divisors, d) = s * (r + 1) := by
    rw [hc.sum_divisors_mul, primeSum hr]
  have reduced {r : ℕ} (hr : r.Prime) (hc : u.Coprime r) (hd : (u * r).Deficient) :
      s * (r + 1) < 2 * (u * r) := by
    rw [← factor hr hc, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    unfold Nat.Deficient at hd
    omega
  have hmul : (u * p).Coprime q := huq.mul_left (hp.coprime_iff_not_dvd.mpr
    fun hd => hp.ne_one (((Nat.dvd_prime hq).mp hd).resolve_right hpq.ne))
  rw [hmul.sum_divisors_mul, factor hp hup, primeSum hq] at he
  obtain ⟨hδ, hx, hy, hxy⟩ :=
    twoTail_factorization (reduced hp hup hdefp) (reduced hq huq hdefq) he
  change 0 < x at hx
  change 0 < y at hy
  change x * y = K at hxy
  have hxs : x + s = δ * p := Nat.sub_add_cancel (Nat.lt_of_sub_pos hx).le
  have hys : y + s = δ * q := Nat.sub_add_cancel (Nat.lt_of_sub_pos hy).le
  refine ⟨hδ, hx, hxy ▸ Nat.mul_pos hx hy, ⟨y, hxy.symm⟩, ?_, ?_, ?_⟩
  · rw [← hxy]
    exact Nat.mul_le_mul_left x (Nat.sub_le_sub_right (Nat.mul_le_mul_left δ hpq.le) s)
  · rw [hxs, Nat.mul_comm δ p, Nat.mul_div_cancel _ hδ]
  · rw [← hxy, Nat.mul_comm x y, Nat.mul_div_cancel _ hx, hys, Nat.mul_comm δ q,
      Nat.mul_div_cancel _ hδ]

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

theorem twoTail_sigma {u p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hup : u.Coprime p) (huq : u.Coprime q) :
    ∑ d ∈ (u * p * q).divisors, d = (∑ d ∈ u.divisors, d) * (p + 1) * (q + 1) := by
  have primeSum {r : ℕ} (hr : r.Prime) : ∑ d ∈ r.divisors, d = r + 1 := by
    simpa [Finset.sum_range_succ, Nat.add_comm] using
      (Nat.sum_divisors_prime_pow (k := 1) (f := id) hr)
  have hmul : (u * p).Coprime q := huq.mul_left (hp.coprime_iff_not_dvd.mpr
    fun hd => hp.ne_one (((Nat.dvd_prime hq).mp hd).resolve_right hpq.ne))
  rw [hmul.sum_divisors_mul, hup.sum_divisors_mul, primeSum hp, primeSum hq]

theorem twoTail_excess_affine {u s p q E : ℕ} (hs : s ≤ 2 * u)
    (hp : s ≤ (2 * u - s) * p)
    (he : s * (p + 1) * (q + 1) = 2 * (u * p * q) + E) :
    (2 * u - s) * p - s ∣ s * (p + 1) - E := by
  have hd := Nat.sub_add_cancel hs
  have hx := Nat.sub_add_cancel hp
  let D := 2 * u - s
  let x := D * p - s
  change D + s = 2 * u at hd
  change x + s = D * p at hx
  have h : x * q + E = s * (p + 1) := by
    zify at hd hx he ⊢
    linear_combination -he + (p * q : ℤ) * hd + (q : ℤ) * hx
  refine ⟨q, ?_⟩
  change s * (p + 1) - E = x * q
  omega

theorem twoTail_excess_congruences {u s p q E : ℕ} (hs : s ≤ 2 * u)
    (hu : Odd u) (hp : Odd p) (hq : Odd q)
    (he : s * (p + 1) * (q + 1) = 2 * (u * p * q) + E) :
    E % Nat.gcd (2 * u - s) s = 0 ∧ E % 4 = 2 := by
  let M := Nat.gcd (2 * u - s) s
  have hd : M ∣ 2 * u - s := Nat.gcd_dvd_left _ _
  have hσ : M ∣ s := Nat.gcd_dvd_right _ _
  have h2u : M ∣ 2 * u := Nat.sub_add_cancel hs ▸ Nat.dvd_add hd hσ
  have h2n : M ∣ 2 * (u * p * q) := by
    simpa only [Nat.mul_assoc] using
      (h2u.trans (dvd_mul_right _ p)).trans (dvd_mul_right _ q)
  have hσn : M ∣ s * (p + 1) * (q + 1) :=
    (hσ.trans (dvd_mul_right _ (p + 1))).trans (dvd_mul_right _ (q + 1))
  have hE : M ∣ E := by
    have hsub := Nat.dvd_sub hσn h2n
    rwa [he, Nat.add_sub_cancel_left] at hsub
  refine ⟨Nat.mod_eq_zero_of_dvd hE, ?_⟩
  have h4 : 4 ∣ s * (p + 1) * (q + 1) := by
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    refine ⟨s * (a + 1) * (b + 1), ?_⟩
    rw [ha, hb]
    ring
  obtain ⟨j, hj⟩ := h4
  obtain ⟨k, hk⟩ := (hu.mul hp).mul hq
  omega

theorem twoTail_head_le_of_certificate {B u p q E H : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hgap : p + 2 ≤ q)
    (hup : u.Coprime p) (huq : u.Coprime q)
    (hdp : (u * p).Deficient) (hdq : (u * q).Deficient)
    (he : ∑ d ∈ (u * p * q).divisors, d = 2 * (u * p * q) + E)
    (hepos : 0 < E) (hsize : u * p * q < B)
    (hcert : let s := ∑ d ∈ u.divisors, d
      let D := 2 * u - s
      let x := D * (H + 1) - s
      B ≤ u * (H + 1) * (H + 1 + 2) ∨ 2 * u * s ≤ x * x) :
    p ≤ H := by
  by_contra! h
  have hp' : H + 1 ≤ p := h
  rcases hcert with hs | hf
  · exact hsize.not_ge (hs.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hp')
      ((Nat.add_le_add_right hp' 2).trans hgap)))
  · let s := ∑ d ∈ u.divisors, d
    let D := 2 * u - s
    obtain ⟨hD, _, hK, _, hsq, _, _⟩ := twoTail_dvd_of_excess hp hq hpq hup huq hdp hdq he
    have hx : D * (H + 1) - s ≤ D * p - s :=
      Nat.sub_le_sub_right (Nat.mul_le_mul_left D hp') s
    have hle := hf.trans ((Nat.mul_le_mul hx hx).trans hsq)
    have hDE : 0 < D * E := Nat.mul_pos hD hepos
    change 0 < 2 * u * s - D * E at hK
    change 2 * u * s ≤ 2 * u * s - D * E at hle
    omega

theorem twoTail_larger_le_of_certificate {B u s p q E L Q : ℕ}
    (hlo : L ≤ p) (hpq : p < q) (hs : s ≤ 2 * u)
    (hL : s < (2 * u - s) * L) (hE : 0 < E) (hsize : u * p * q < B)
    (he : s * (p + 1) * (q + 1) = 2 * (u * p * q) + E)
    (hcert : B ≤ u * L * (Q + 1) ∨
      s * (L + 1) ≤ ((2 * u - s) * L - s) * (Q + 1)) :
    q ≤ Q := by
  by_contra! h
  have hq : Q + 1 ≤ q := h
  rcases hcert with hsiz | hr
  · exact hsize.not_ge (hsiz.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hlo) hq))
  · let D := 2 * u - s
    let x := D * L - s
    let y := D * q - s
    have hy0 : s ≤ D * q :=
      (Nat.le_of_lt hL).trans (Nat.mul_le_mul_left D (hlo.trans hpq.le))
    have hD : D + s = 2 * u := Nat.sub_add_cancel hs
    have hx : x + s = D * L := Nat.sub_add_cancel hL.le
    have hy : y + s = D * q := Nat.sub_add_cancel hy0
    have hcross := hr.trans (Nat.mul_le_mul_left x hq)
    change s * (L + 1) ≤ x * q at hcross
    have hleft : s * (q + 1) ≤ y * L := by
      zify at hcross hx hy ⊢
      linear_combination hcross + (q : ℤ) * hx - (L : ℤ) * hy
    have hright : y * p + E = s * (q + 1) := by
      zify at he hD hy ⊢
      linear_combination -he + (p * q : ℤ) * hD + (p : ℤ) * hy
    have hmono := Nat.mul_le_mul_left y hlo
    omega

theorem twoTail_not_weird_of_filtered_band {u p q C : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hup : u.Coprime p) (huq : u.Coprime q)
    (huo : Odd u) (hpo : Odd p) (hqo : Odd q)
    (hdefp : (u * p).Deficient) (hC : C ≤ u * p * q)
    (hcover : Covered (u * p * q).properDivisors C
      ((∑ d ∈ (u * p * q).properDivisors, d) - C))
    (hlow : let s := ∑ d ∈ u.divisors, d
      let D := 2 * u - s
      ∀ E, 0 < E → E < C → E % (Nat.gcd D s) = 0 → E % 4 = 2 →
        HasSubsetSum u.properDivisors E ∨ (s * (p + 1) - E) % (D * p - s) ≠ 0) :
    ¬ (u * p * q).Weird := by
  intro hw
  apply hw.2
  let n := u * p * q
  let T := ∑ d ∈ n.properDivisors, d
  let E := T - n
  let s := ∑ d ∈ u.divisors, d
  let D := 2 * u - s
  change C ≤ n at hC
  change Covered n.properDivisors C (T - C) at hcover
  have ha : n < T := hw.1
  have hE : 0 < E := Nat.sub_pos_of_lt ha
  have he : s * (p + 1) * (q + 1) = 2 * n + E := by
    rw [← twoTail_sigma hp hq hpq hup huq, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    change T + n = 2 * n + E
    dsimp [E]
    omega
  have hdef : s * (p + 1) < 2 * (u * p) := by
    have hsum := hup.sum_divisors_mul
    have hpp : ∑ d ∈ p.divisors, d = p + 1 := by
      simpa [Finset.sum_range_succ, Nat.add_comm] using
        (Nat.sum_divisors_prime_pow (k := 1) (f := id) hp)
    change (∑ d ∈ (u * p).divisors, d) = s * (∑ d ∈ p.divisors, d) at hsum
    rw [hpp, Nat.sum_divisors_eq_sum_properDivisors_add_self] at hsum
    change (∑ d ∈ (u * p).properDivisors, d) < u * p at hdefp
    omega
  have hs : s ≤ 2 * u := by
    by_contra! h
    have hh := Nat.mul_le_mul_right p h.le
    rw [Nat.mul_add] at hdef
    nlinarith
  have hpD : s ≤ D * p := by
    have hh := congrArg (· * p) (Nat.sub_add_cancel hs)
    change (D + s) * p = (2 * u) * p at hh
    rw [Nat.add_mul] at hh
    rw [Nat.mul_add, Nat.mul_one] at hdef
    nlinarith
  have hsubset : HasSubsetSum n.properDivisors E := by
    by_cases hEC : E < C
    · obtain ⟨hmod, h4⟩ := twoTail_excess_congruences hs huo hpo hqo he
      rcases hlow E hE hEC hmod h4 with ⟨t, ht, hsum⟩ | hrem
      · exact ⟨t, ht.trans (properDivisors_subset_of_dvd hw.1.pos
          ⟨p * q, by simp [n, Nat.mul_assoc]⟩), hsum⟩
      · exact (hrem (Nat.mod_eq_zero_of_dvd (twoTail_excess_affine hs hpD he))).elim
    · exact hcover E (by omega) (by dsimp [E]; omega)
  obtain ⟨t, ht, hsum⟩ := hsubset
  refine ⟨hw.1.pos, n.properDivisors \ t, sdiff_subset, ?_⟩
  have hdiff := sum_sdiff (f := fun v : ℕ => v) ht
  change (∑ d ∈ n.properDivisors \ t, d) + (∑ d ∈ t, d) = T at hdiff
  dsimp [E] at hsum
  omega

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def twoTailHoles (C M bits : ℕ) : List ℕ :=
  (List.range C).filter fun E => decide (E % M = 0 ∧ E % 4 = 2) && !bits.testBit E

def twoTailRemaindersOk (s D L H C bits : ℕ) : Bool :=
  (twoTailHoles C (Nat.gcd D s) bits).all fun E =>
    (List.range ((H - L) / 2 + 1)).all fun i =>
      let p := L + 2 * i
      decide ((s * (p + 1) - E) % (D * p - s) ≠ 0)

private theorem liftPairOk_of_endpoints {fs : Coordinates} {L H Q C G p q : ℕ}
    (hC : 0 < C) (hs : number fs ≤ divisorSum fs)
    (hpLo : L ≤ p) (hpHi : p ≤ H) (hqHi : q ≤ Q) (hpq : p < q) (hp : 0 < p)
    (hhead : H * G + 2 * C ≤ divisorSum fs - number fs + 1)
    (hsize : number fs + 2 * C ≤ (L + 1) * (divisorSum fs - number fs) + 1)
    (htail : Q * G + 2 * C ≤ L * (divisorSum fs - number fs) + divisorSum fs + 1) :
    knownTailLiftOk C G fs [(p, 1), (q, 1)] = true := by
  let u := number fs
  let s := divisorSum fs
  let T := s - u
  have hsum : T + u = s := Nat.sub_add_cancel hs
  have hmul := congrArg (· * p) hsum
  rw [Nat.add_mul] at hmul
  have hT : s * (1 + p) - u * p = p * T + s := by
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm p T]
    omega
  have hhead' : p * G + 2 * C ≤ T + 1 :=
    (Nat.add_le_add_right (Nat.mul_le_mul_right G hpHi) _).trans hhead
  have hsize' : u + 2 * C ≤ (p + 1) * T + 1 :=
    hsize.trans (Nat.add_le_add_right (Nat.mul_le_mul_right T (Nat.succ_le_succ hpLo)) 1)
  change Q * G + 2 * C ≤ L * T + s + 1 at htail
  have htail' : q * G + 2 * C ≤ p * T + s + 1 :=
    (Nat.add_le_add_right (Nat.mul_le_mul_right G hqHi) _).trans
      (htail.trans (by
        have hm := Nat.mul_le_mul_right T hpLo
        omega))
  let loss := 2 * C - 1
  have hLoss : loss + 1 = 2 * C := by dsimp [loss]; omega
  have hsizeLoss : u + loss ≤ (p + 1) * T := by omega
  have hscaled := Nat.mul_le_mul_left p hsizeLoss
  rw [Nat.mul_add, Nat.mul_comm p u] at hscaled
  have hLossScaled := Nat.le_mul_of_pos_left loss hp
  have hqSize : u * p + 2 * C ≤ (q + 1) * (p * T + s) + 1 := by
    have hstep : p * ((p + 1) * T) ≤ (q + 1) * (p * T + s) := by
      calc
        p * ((p + 1) * T) = (p + 1) * (p * T) := by ac_rfl
        _ ≤ (q + 1) * (p * T + s) :=
          Nat.mul_le_mul (Nat.succ_le_succ hpq.le) (Nat.le_add_right _ _)
    omega
  simp only [knownTailLiftOk, Bool.and_eq_true, decide_eq_true_eq, and_true]
  refine ⟨⟨hhead', hsize'⟩, ?_⟩
  rw [number_append, divisorSum_append]
  rw [show number [(p, 1)] = p by simp [number],
    show divisorSum [(p, 1)] = 1 + p by simp [divisorSum, powerSum]]
  change (q * G + 2 * C ≤ s * (1 + p) - u * p + 1 ∧
    u * p + 2 * C ≤ (q + 1) * (s * (1 + p) - u * p) + 1)
  rw [hT]
  exact ⟨htail', hqSize⟩

theorem twoTailRemaindersOk_sound {s D L H C p : ℕ} {seed : List ℕ}
    (hL : Odd L) (hp : Odd p) (hpLo : L ≤ p) (hpHi : p ≤ H)
    (hok : twoTailRemaindersOk s D L H C (subsetBits seed) = true) :
    ∀ E < C, E % Nat.gcd D s = 0 → E % 4 = 2 →
      (subsetBits seed).testBit E = true ∨ (s * (p + 1) - E) % (D * p - s) ≠ 0 := by
  intro E hEC hmod h4
  by_cases hbit : (subsetBits seed).testBit E = true
  · exact Or.inl hbit
  right
  have hE : E ∈ twoTailHoles C (Nat.gcd D s) (subsetBits seed) := by
    simp [twoTailHoles, List.mem_filter, hEC, hmod, h4, hbit]
  let i := (p - L) / 2
  have hi : L + 2 * i = p := by
    obtain ⟨a, ha⟩ := hL
    obtain ⟨b, hb⟩ := hp
    dsimp [i]
    omega
  have himem : i ∈ List.range ((H - L) / 2 + 1) := by
    apply List.mem_range.mpr
    dsimp [i]
    omega
  unfold twoTailRemaindersOk at hok
  have check := List.all_eq_true.mp (List.all_eq_true.mp hok E hE) i himem
  exact of_decide_eq_true (by simpa only [hi] using check)

theorem twoTail_no_weird_of_prefix_band {b : Box} {L H Q G k p q : ℕ}
    (hcore : PrimeCoordinates b.minimum)
    (hfull : PrimeCoordinates (b.minimum ++ [(p, 1), (q, 1)]))
    (hup : (number b.minimum).Coprime p) (huq : (number b.minimum).Coprime q)
    (huo : Odd (number b.minimum)) (hL : Odd L)
    (hp : p.Prime) (hq : q.Prime) (hpo : Odd p) (hqo : Odd q)
    (hpLo : L ≤ p) (hpHi : p ≤ H) (hqHi : q ≤ Q) (hpq : p < q)
    (hdefp : (number b.minimum * p).Deficient) :
    let pre := b.minimum.take k
    let data := buildCentralCover pre
    let C := data.low
    let u := number b.minimum
    let s := divisorSum b.minimum
    let T := s - u
    0 < C → 0 < G → C ≤ u → 2 * C ≤ divisorSum pre - number pre →
    H * G + 2 * C ≤ T + 1 → u + 2 * C ≤ (L + 1) * T + 1 →
    Q * G + 2 * C ≤ L * T + s + 1 →
    data.ok (number pre) (divisorSum pre - number pre) = true →
    lowDensityOk data.seed C G = true → knownTailLiftOk C G pre (b.minimum.drop k) = true →
    twoTailRemaindersOk s (2 * u - s) L H C (subsetBits data.seed) = true →
    ¬ (u * p * q).Weird := by
  intro pre data C u s T hC hG hCu hCT hhead hsize htail hdata hdense hknown hrem
  have hsum := properSum_of_validCoordinates hcore
  have hs : u ≤ s := by
    have hs' := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u)
    rw [← divisorSum_eq hcore] at hs'
    change s = _ at hs'
    omega
  obtain ⟨hcover, hnd, hseed⟩ :=
    prefixCoverFromData hcore hdata hCT hC hG hdense hknown
  have hCT' : 2 * C ≤ ∑ d ∈ u.properDivisors, d := by
    have hp := primeCoordinates_left ((List.take_append_drop k b.minimum).symm ▸ hcore :
      PrimeCoordinates (b.minimum.take k ++ b.minimum.drop k))
    have hdvd : number pre ∣ u := by
      dsimp only [u, pre]
      conv_rhs => rw [← List.take_append_drop k b.minimum, number_append]
      exact dvd_mul_right _ _
    have hsub := properDivisors_subset_of_dvd (number_pos hcore.1) hdvd
    have hsmall := properSum_of_validCoordinates hp
    exact (hsmall.symm ▸ hCT).trans (sum_le_sum_of_subset hsub)
  have hd := (lowDensityOk_sound hnd hdense).mono hseed
  have hpqLift := liftPairOk_of_endpoints hC hs hpLo hpHi hqHi hpq hp.pos hhead hsize htail
  have hfullCover := knownTailLiftOk_sound hfull hC hG hCT' hd
    (hsum.symm ▸ hcover) hpqLift
  have hnum : number (b.minimum ++ [(p, 1), (q, 1)]) = u * p * q := by
    rw [number_append]
    simp only [number_cons, pow_one, show number [] = 1 from rfl, Nat.mul_one,
      Nat.mul_assoc, u]
  rw [hnum] at hfullCover
  apply twoTail_not_weird_of_filtered_band hp hq hpq hup huq huo hpo hqo hdefp
    (hCu.trans ((Nat.le_mul_of_pos_right _ hp.pos).trans (Nat.le_mul_of_pos_right _ hq.pos)))
    hfullCover
  dsimp only
  rw [← divisorSum_eq hcore]
  intro E hE hEC hM h4
  rcases twoTailRemaindersOk_sound hL hpo hpLo hpHi hrem E hEC hM h4 with hbit | hn
  · obtain ⟨t, ht, hsum⟩ := testBit_subsetBits hnd hbit
    exact Or.inl ⟨t, ht.trans hseed, hsum⟩
  · exact Or.inr hn

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def twoTailStart (b : Box) : ℕ :=
  firstAllowedOdd (max b.next (nextThreshold b)) 32

private theorem twoTailStart_odd {b : Box} (hodd : Odd b.next) : Odd (twoTailStart b) := by
  unfold twoTailStart
  apply firstAllowedOdd_odd _ 32
  rcases le_total b.next (nextThreshold b) with h | h
  · simpa only [max_eq_right h] using nextThreshold_odd b
  · simpa only [max_eq_left h] using hodd

private theorem closeBelow_twoTailStart {B : ℕ} {b : Box}
    (hr : b.remaining = 2) (hodd : Odd b.next) (hdef : divisorSum b.minimum < 2 * number b.minimum)
    (h : ({b with next := twoTailStart b} : Box).ClosedBelow B) : b.ClosedBelow B := by
  rcases b with ⟨ss, start, r⟩
  change r = 2 at hr
  subst r
  apply closeBelow_jump_next h
  intro p hstart hlt hp hpo
  let b : Box := ⟨ss, start, 2⟩
  have hthreshold : p < nextThreshold b := by
    by_contra! hn
    have hbase : Odd (max b.next (nextThreshold b)) := by
      rcases le_total b.next (nextThreshold b) with hh | hh
      · simpa only [max_eq_right hh] using nextThreshold_odd b
      · simpa only [max_eq_left hh] using hodd
    exact hlt.not_ge (firstAllowedOdd_le_prime hbase hpo hp (max_le hstart hn) 32)
  apply closedBelow_of_closed
  apply close_nondeficient_squarefree_prefix (by decide)
  have hbound := threshold_odd_product_le hpo hthreshold hdef
  have heq := congrArg (· * p) (Nat.sub_add_cancel hdef.le)
  let m := number (ss.map Slot.minimum)
  let s := divisorSum (ss.map Slot.minimum)
  change (2 * m - s) * p ≤ s at hbound
  change ((2 * m - s) + s) * p = (2 * m) * p at heq
  change 2 * m * p ≤ s * (1 + p)
  rw [Nat.add_mul] at heq
  rw [Nat.mul_add, Nat.mul_one]
  omega

private theorem bandCoordinates_eq_of_fixed {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) (hf : ∀ s ∈ ss, s.fixed = true) :
    xs = ss.map Slot.minimum := by
  induction h with
  | nil => rfl
  | @cons s x ss xs hx _ ih =>
    have hx' : x = s.minimum := Prod.ext hx.2.1.symm (hx.2.2.2 (hf s (by simp))).symm
    rw [List.map_cons, hx', ih (fun t ht => hf t (List.mem_cons_of_mem _ ht))]

private theorem twoTail_exponents_eq_one {B u L p q a e low : ℕ}
    (hL : L ≤ p) (hpq : p + 2 ≤ q) (hp : 0 < p) (hq : 0 < q)
    (ha : 0 < a) (he : 0 < e) (hmin : low ≤ p * q)
    (hbound : B ≤ u * low * L) (hsize : u * p ^ a * q ^ e < B) :
    a = 1 ∧ e = 1 := by
  have hlo : B ≤ u * p * q * L := by
    simpa only [Nat.mul_assoc] using
      hbound.trans (Nat.mul_le_mul_right L (Nat.mul_le_mul_left u hmin))
  have hpp : p ≤ p ^ a := by simpa using Nat.pow_le_pow_right hp ha
  have hqq : q ≤ q ^ e := by simpa using Nat.pow_le_pow_right hq he
  constructor
  · by_contra! h
    have hp2 : p * p ≤ p ^ a := by
      simpa only [pow_two] using Nat.pow_le_pow_right hp (show 2 ≤ a by omega)
    have hh : u * p * q * L ≤ u * p ^ a * q ^ e := by
      calc
        u * p * q * L = u * (p * L) * q := by ac_rfl
        _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _
          ((Nat.mul_le_mul_left _ hL).trans hp2)) hqq
    exact hsize.not_ge (hlo.trans hh)
  · by_contra! h
    have hq2 : q * q ≤ q ^ e := by
      simpa only [pow_two] using Nat.pow_le_pow_right hq (show 2 ≤ e by omega)
    have hh : u * p * q * L ≤ u * p ^ a * q ^ e := by
      rw [Nat.mul_assoc (u * p) q L]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hpp)
        ((Nat.mul_le_mul_left _ (hL.trans (by omega : p ≤ q))).trans hq2)
    exact hsize.not_ge (hlo.trans hh)

private def twoTailCoreOk (B : ℕ) (b : Box) (H Q G k : ℕ) : Bool :=
  let u := number b.minimum
  let s := divisorSum b.minimum
  let T := s - u
  let D := 2 * u - s
  let L := b.next
  let least := u * (tailPrimeFloor L b.remaining).prod
  let x := D * (H + 1) - s
  if B ≤ least then true else
    decide (Odd u ∧ s < D * L ∧ B ≤ least * L ∧
      (B ≤ u * (H + 1) * (H + 1 + 2) ∨ 2 * u * s ≤ x * x)) &&
    b.slots.all Slot.fixed &&
    if H < L then true else
      let pre := b.minimum.take k
      let data := buildCentralCover pre
      let C := data.low
      decide (0 < C ∧ 0 < G ∧ C ≤ u ∧ 2 * C ≤ divisorSum pre - number pre ∧
        H * G + 2 * C ≤ T + 1 ∧ u + 2 * C ≤ (L + 1) * T + 1 ∧
        Q * G + 2 * C ≤ L * T + s + 1 ∧
        (B ≤ u * L * (Q + 1) ∨ s * (L + 1) ≤ (D * L - s) * (Q + 1))) &&
      data.ok (number pre) (divisorSum pre - number pre) &&
      lowDensityOk data.seed C G &&
      knownTailLiftOk C G pre (b.minimum.drop k) &&
      twoTailRemaindersOk s D L H C (subsetBits data.seed)

private theorem twoTailCoreOk_closes {B : ℕ} {b : Box} {H Q G k : ℕ}
    (hr : b.remaining = 2) (hodd : Odd b.next) (hdef : divisorSum b.minimum < 2 * number b.minimum)
    (hok : twoTailCoreOk B b H Q G k = true) : b.ClosedBelow B := by
  dsimp only [twoTailCoreOk] at hok
  split at hok
  · exact closeBelow_of_ranked_minimum_ge hodd ‹_›
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  obtain ⟨⟨⟨huo, hL, hforce, hheadCut⟩, hf⟩, hband⟩ := hok
  intro xs ys ⟨hfit, ht, hlen⟩ hv hsize hw hprim
  have hxs : xs = b.minimum := bandCoordinates_eq_of_fixed hfit hf
  subst xs
  have hyLen := hlen.trans hr
  obtain ⟨p, a, q, e, rfl⟩ : ∃ p a q e, ys = [(p, a), (q, e)] := by
    cases ys with
    | nil => simp at hyLen
    | cons first ys =>
      obtain ⟨p, a⟩ := first
      cases ys with
      | nil => simp at hyLen
      | cons second rest =>
        obtain ⟨q, e⟩ := second
        have he : rest = [] := List.length_eq_zero_iff.mp (by simpa using hyLen)
        exact ⟨p, a, q, e, by rw [he]⟩
  obtain ⟨hpLo, hp3, hp, hpo, ha, hpq, hq3, hq, hqo, he, _⟩ := ht
  have hnum : number (b.minimum ++ [(p, a), (q, e)]) =
      number b.minimum * p ^ a * q ^ e := by
    rw [number_append]
    simp only [number_cons, show number [] = 1 from rfl, Nat.mul_one, Nat.mul_assoc]
  rw [hnum] at hsize hw hprim
  have hfloor : (tailPrimeFloor b.next b.remaining).prod ≤ p * q := by
    rw [hr]
    have ht' : TailFits b.next [(p, 1), (q, 1)] :=
      ⟨hpLo, hp3, hp, hpo, by decide, hpq, hq3, hq, hqo, by decide, trivial⟩
    have h := tailPrimeFloor_product_le hodd ht' (r := 2) (Nat.le_refl 2)
    simpa only [number_cons, pow_one, show number [] = 1 from rfl, Nat.mul_one] using h
  obtain ⟨rfl, rfl⟩ := twoTail_exponents_eq_one hpLo hpq hp.pos hq.pos ha he hfloor hforce hsize
  simp only [pow_one] at hsize hw hprim
  have hpq' : p < q := by omega
  have hvCore := primeCoordinates_left hv
  let u := number b.minimum
  let s := divisorSum b.minimum
  have hs : s = ∑ d ∈ u.divisors, d := divisorSum_eq hvCore
  have hu : 0 < u := number_pos hvCore.1
  have hxsCoprime {r : ℕ} (hr : r.Prime) (hmem : (r, 1) ∈ ([(p, 1), (q, 1)] : Coordinates)) :
      u.Coprime r := by
    apply Nat.Coprime.symm
    exact coprime_coordinateProduct hr hvCore.1 fun x hx =>
      ((List.pairwise_append.mp hv.2).2.2 x hx (r, 1) hmem).ne.symm
  have hup := hxsCoprime hp (by simp)
  have huq := hxsCoprime hq (by simp)
  have hdefp : (u * p).Deficient := by
    apply hprim
    exact Nat.mem_properDivisors.mpr ⟨dvd_mul_right _ _, lt_mul_of_one_lt_right
      (Nat.mul_pos hu hp.pos) hq.one_lt⟩
  have hdefq : (u * q).Deficient := by
    apply hprim
    rw [Nat.mul_right_comm u p q]
    exact Nat.mem_properDivisors.mpr ⟨dvd_mul_right _ _, lt_mul_of_one_lt_right
      (Nat.mul_pos hu hq.pos) hp.one_lt⟩
  let n := u * p * q
  let T := ∑ d ∈ n.properDivisors, d
  let E := T - n
  have ha : n < T := hw.1
  have hpos : 0 < E := Nat.sub_pos_of_lt ha
  have hexcess : ∑ d ∈ n.divisors, d = 2 * n + E := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
    change T + n = 2 * n + E
    dsimp [E]
    omega
  have hpHi : p ≤ H := twoTail_head_le_of_certificate hp hq hpq' hpq hup huq hdefp hdefq
    hexcess hpos hsize (by
      dsimp only
      rw [← hs]
      exact hheadCut)
  split at hband
  · omega
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hband
  obtain ⟨⟨⟨⟨⟨hC, hG, hCu, hCT, hhead, hsizeLift, htail, htailCut⟩,
    hdata⟩, hdens⟩, hknown⟩, hrem⟩ := hband
  have hexcess' : s * (p + 1) * (q + 1) = 2 * n + E := by
    rw [hs, ← twoTail_sigma hp hq hpq' hup huq]
    exact hexcess
  have hqHi := twoTail_larger_le_of_certificate hpLo hpq' hdef.le hL hpos hsize hexcess' htailCut
  exact twoTail_no_weird_of_prefix_band hvCore hv hup huq huo hodd hp hq hpo hqo
    hpLo hpHi hqHi hpq' hdefp
    hC hG hCu hCT hhead hsizeLift htail hdata hdens hknown hrem hw

def twoTailBandOk (B : ℕ) (b : Box) (H Q G k : ℕ) : Bool :=
  decide (b.remaining = 2 ∧ divisorSum b.minimum < 2 * number b.minimum) &&
  twoTailCoreOk B (freezeSizeSlots B {b with next := twoTailStart b}) H Q G k

theorem twoTailBandOk_closes {B : ℕ} {b : Box} {H Q G k : ℕ}
    (hnext : 1 < b.next) (hodd : Odd b.next) (hok : twoTailBandOk B b H Q G k = true) :
    b.ClosedBelow B := by
  simp only [twoTailBandOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hr, hdef⟩, hcheck⟩ := hok
  apply closeBelow_twoTailStart hr hodd hdef
  have h2 : 1 < twoTailStart b :=
    hnext.trans_le ((le_max_left _ _).trans (firstAllowedOdd_ge _ _))
  have ho := twoTailStart_odd hodd
  apply freezeSizeSlots_closes h2 ho
  apply twoTailCoreOk_closes (b := freezeSizeSlots B {b with next := twoTailStart b}) hr ho _ hcheck
  have hm : (freezeSizeSlots B {b with next := twoTailStart b}).minimum = b.minimum := by
    simp only [freezeSizeSlots, Box.minimum, List.map_map]
    rfl
  simpa only [hm] using hdef

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private def readTwoTailPruning (B : ℕ) (b : Box) (data : List ℕ) :
    Option (Bool × List ℕ) :=
  match data with
  | 130 :: 0 :: rest => do
    let (H, rest) ← readVarNat 64 rest
    let (Q, rest) ← readVarNat 64 rest
    let (G, rest) ← readVarNat 64 rest
    let (k, rest) ← readVarNat 64 rest
    if 1 < b.next ∧ Odd b.next ∧ twoTailBandOk B b H Q G k = true then
      some (true, rest)
    else none
  | _ => (jointExponentPruning B).verify b data

def twoTailPruning (B : ℕ) : BoundedBranchPruning B where
  verify := readTwoTailPruning B
  sound := by
    intro b data tail h
    unfold readTwoTailPruning at h
    split at h
    · obtain ⟨⟨H, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨Q, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨G, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨k, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      dsimp only at h
      split at h
      · rename_i hok
        exact twoTailBandOk_closes hok.1 hok.2.1 hok.2.2
      · contradiction
    · exact (jointExponentPruning B).sound h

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
namespace OddWeirdSubproblems
private def cofactorEffectiveLow (bits total : ℕ) : ℕ :=
  let mask := 2 ^ (total / 2 + 1) - 1
  let missing := mask ^^^ (mask &&& bits)
  if missing = 0 then 0 else highestPresent 13 missing 0 + 1

def buildCofactorCover8192 (fs : Coordinates) : CentralCoverData :=
  let n := number fs
  let total := divisorSum fs - n
  let ds := (sortedDivisors fs).takeWhile (· < n)
  let seed := smallPrefix 8192 ds
  let low := cofactorEffectiveLow (subsetBits seed) seed.sum
  let high := seed.sum - low
  let growth := CentralCoverData.growUntil low (total / 2) high (ds.drop seed.length)
  ⟨seed, growth, low, high⟩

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

theorem cofactor_ge_of_excess_residue {A S E L r t : ℕ}
    (hS : 0 < S) (hL : L ≤ t)
    (hr : S ∣ A * r + E) (ht : S ∣ A * t + E) :
    let M := S / Nat.gcd S A
    L + ((r % M + M - L % M) % M) ≤ t := by
  let M := S / Nat.gcd S A
  change L + ((r % M + M - L % M) % M) ≤ t
  have h0 : 0 < M := Nat.div_pos (Nat.le_of_dvd hS (Nat.gcd_dvd_left _ _))
    (Nat.gcd_pos_of_pos_left _ hS)
  have he : A * t ≡ A * r [MOD S] :=
    Nat.ModEq.add_right_cancel' E
      ((Nat.modEq_zero_iff_dvd.mpr ht).trans (Nat.modEq_zero_iff_dvd.mpr hr).symm)
  have hmod : t ≡ r [MOD M] := he.cancel_left_div_gcd hS
  have hLmod : L % M < M := Nat.mod_lt _ h0
  have hsum : L % M ≤ r % M + M := by omega
  have hLadd : t ≡ r % M + M [MOD M] := by
    calc
      t ≡ r [MOD M] := hmod
      _ ≡ r % M + 0 [MOD M] := by simpa using (Nat.mod_modEq r M).symm
      _ ≡ r % M + M [MOD M] := Nat.ModEq.rfl.add (Nat.modulus_modEq_zero.symm)
  have hsub : t - L ≡ r % M + M - L % M [MOD M] :=
    hLadd.sub hL hsum (Nat.mod_modEq L M).symm
  have hle := (show (r % M + M - L % M) % M = (t - L) % M from hsub.symm).trans_le
    (Nat.mod_le _ _)
  omega

theorem cofactor_residue_excludes {A S E L H r t : ℕ} (hS : 0 < S)
    (hL : L ≤ t) (hH : t ≤ H) (hr : S ∣ A * r + E)
    (hcut : let M := S / Nat.gcd S A
      H < L + ((r % M + M - L % M) % M)) :
    ¬ S ∣ A * t + E := by
  intro ht
  exact hcut.not_ge ((cofactor_ge_of_excess_residue hS hL hr ht).trans hH)

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

private theorem residue_number_of_fits_mul {ss : List Slot} {xs : Coordinates}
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

private theorem properSum_ratio_of_dvd {m u T : ℕ}
    (hm : 0 < m) (hu : 0 < u) (hdiv : m ∣ u)
    (hT : T = ∑ d ∈ m.properDivisors, d) (hratio : m ≤ 2 * T) :
    u ≤ 2 * ∑ d ∈ u.properDivisors, d := by
  have h := Nat.abundancyIndex_le_of_dvd hu.ne' hdiv
  rw [Nat.abundancyIndex, Nat.abundancyIndex, Nat.sum_divisors_eq_sum_properDivisors_add_self,
    Nat.sum_divisors_eq_sum_properDivisors_add_self, ← hT, Nat.cast_add, Nat.cast_add,
    div_le_div_iff₀ (by exact_mod_cast hm) (by exact_mod_cast hu)] at h
  have hr : (m : ℚ) ≤ 2 * T := by exact_mod_cast hratio
  have hs : (0 : ℚ) < m := by exact_mod_cast hm
  have hineq : (u : ℚ) ≤ 2 * ((∑ d ∈ u.properDivisors, d : ℕ) : ℚ) := by
    by_contra! hh
    nlinarith [mul_nonneg (sub_nonneg.mpr hr) (show (0 : ℚ) ≤ u by positivity),
      mul_pos (sub_pos.mpr hh) hs]
  exact_mod_cast hineq

private theorem odd_number_of_factors {xs : Coordinates}
    (h : ∀ x ∈ xs, Odd x.1) : Odd (number xs) := by
  induction xs with
  | nil => simp [number]
  | cons x xs ih =>
    rw [number_cons]
    exact (h x (by simp)).pow.mul (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

private theorem odd_of_fits {ss : List Slot} {xs : Coordinates}
    (hfit : List.Forall₂ Slot.Fits ss xs) (h : ∀ s ∈ ss, Odd s.prime) :
    ∀ x ∈ xs, Odd x.1 := by
  induction hfit with
  | nil => simp
  | @cons s x ss xs hx _ ih =>
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hx.2.1 ▸ h s (by simp)
    · exact ih (fun t ht => h t (List.mem_cons_of_mem _ ht)) y hy

private theorem odd_of_residue_tail {p : ℕ} {ys : Coordinates} (ht : TailFits p ys) :
    ∀ y ∈ ys, Odd y.1 := by
  induction ys generalizing p with
  | nil => simp
  | cons y ys ih =>
    obtain ⟨q, e⟩ := y
    obtain ⟨_, _, _, ho, _, ht⟩ := ht
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ho
    · exact ih ht y hy

private def cofactorHoles (S M C bits : ℕ) : List ℕ :=
  ((List.range (C / M + 1)).map (M * ·)).filter fun e =>
    decide (0 < e ∧ e < C ∧ (¬ 4 ∣ S ∨ e % 4 = 2)) && !bits.testBit e

private theorem mem_cofactorHoles {S M C bits e : ℕ} (he : 0 < e) (hC : e < C)
    (hM : M ∣ e) (h4 : ¬ 4 ∣ S ∨ e % 4 = 2) (hb : bits.testBit e = false) :
    e ∈ cofactorHoles S M C bits := by
  simp only [cofactorHoles, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', he, hC, h4, hb, and_true]
  refine List.mem_map.mpr ⟨e / M, List.mem_range.mpr (Nat.lt_succ_of_le
    (Nat.div_le_div_right hC.le)), ?_⟩
  exact Nat.mul_div_cancel' hM

private def cofactorResiduesOk (A S L H : ℕ) : List ℕ → List ℕ → Bool
  | [], [] => true
  | e :: holes, r :: residues =>
    let M := S / Nat.gcd S A
    decide (S ∣ A * r + e ∧ H < L + ((r % M + M - L % M) % M)) &&
      cofactorResiduesOk A S L H holes residues
  | _, _ => false

private theorem cofactorResiduesOk_excludes {A S L H t : ℕ} {holes residues : List ℕ}
    (hS : 0 < S) (hL : L ≤ t) (hH : t ≤ H)
    (hok : cofactorResiduesOk A S L H holes residues = true) :
    ∀ e ∈ holes, ¬ S ∣ A * t + e := by
  induction holes generalizing residues with
  | nil => simp
  | cons head holes ih =>
    cases residues with
    | nil => simp [cofactorResiduesOk] at hok
    | cons r residues =>
      simp only [cofactorResiduesOk, Bool.and_eq_true, decide_eq_true_eq] at hok
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact cofactor_residue_excludes hS hL hH hok.1.1 hok.1.2
      · exact ih hok.2 e he

private def cofactorFixedSigma (b : Box) : ℕ :=
  ((b.slots.filter Slot.fixed).map fun s => powerSum s.prime s.exponent).prod

def cofactorPaletteOk (B : ℕ) (b : Box) (G k : ℕ) (ceilings residues : List ℕ) : Bool :=
  let pre := b.minimum.take k
  let data := buildCofactorCover8192 pre
  let m := number b.minimum
  let T := divisorSum b.minimum - m
  let S := cofactorFixedSigma b
  let floors := tailPrimeFloor b.next b.remaining
  data.ok (number pre) (divisorSum pre - number pre) &&
    lowDensityOk data.seed data.low G &&
    decide (2 ≤ b.next ∧ Odd b.next ∧ 0 < G ∧ 0 < data.low ∧ data.low ≤ m ∧ 0 < S ∧
      2 * data.low ≤ divisorSum pre - number pre ∧ 2 * data.low ≤ T ∧ m ≤ 2 * T) &&
    b.slots.all (fun s => decide (Odd s.prime) && (s.fixed || decide (0 < s.exponent ∧
      s.prime * G + 2 * data.low ≤ divisorSum (b.minimum.erase s.minimum) + 1))) &&
    knownTailLiftOk data.low G pre (b.minimum.drop k) &&
    freshSizeLiftOk B data.low G m T floors ceilings &&
    cofactorResiduesOk (2 * m) S floors.prod ((B - 1) / m)
      (cofactorHoles S (Nat.gcd S (2 * m)) data.low (subsetBits data.seed)) residues

private theorem odd_excess_mod_four {n E S : ℕ} (hn : Odd n)
    (hS : S ∣ 2 * n + E) : ¬ 4 ∣ S ∨ E % 4 = 2 := by
  by_cases hs : 4 ∣ S
  · right
    obtain ⟨u, hu⟩ := hn
    obtain ⟨v, hv⟩ := hs.trans hS
    omega
  · exact Or.inl hs

private theorem prefixCoverFromCofactorData8192 {b : Box} {G k : ℕ}
    (hv : PrimeCoordinates b.minimum) :
    let pre := b.minimum.take k
    let data := buildCofactorCover8192 pre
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

set_option maxHeartbeats 0 in
theorem cofactorPaletteOk_closes {B : ℕ} {b : Box} {G k : ℕ}
    {ceilings residues : List ℕ}
    (hok : cofactorPaletteOk B b G k ceilings residues = true) : b.ClosedBelow B := by
  intro xs ys hmatch hv hsize hw _
  let m := number b.minimum
  let u := number xs
  let n := number (xs ++ ys)
  let pre := b.minimum.take k
  let data := buildCofactorCover8192 pre
  let C := data.low
  let T := divisorSum b.minimum - m
  let S := cofactorFixedSigma b
  let floors := tailPrimeFloor b.next b.remaining
  simp only [cofactorPaletteOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    Bool.or_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨hdata, hlow⟩, hP, hodd, hG, hC, hCm, hS, hpreT, hCT, hratio⟩, hslots⟩,
    hknown⟩, hfresh⟩, hresidue⟩ := hok
  have hxs := primeCoordinates_left hv
  have hvmin := minimum_valid hmatch.1 hxs
  have hm : 0 < m := number_pos hvmin.1
  have hu : 0 < u := number_pos hxs.1
  have hn : 0 < n := hw.1.pos
  have hnodd : Odd n :=
    odd_number_of_factors fun x hx => (List.mem_append.mp hx).elim
      (odd_of_fits hmatch.1 (fun s hs => (hslots s hs).1) x)
      (odd_of_residue_tail hmatch.2.1 x)
  obtain ⟨hcover, hnd, hseed⟩ := prefixCoverFromCofactorData8192 hvmin hdata hpreT hC hG hlow hknown
  have hTm : (∑ d ∈ m.properDivisors, d) = T := properSum_of_validCoordinates hvmin
  have hdense : DenseLowSums m.properDivisors C G := (lowDensityOk_sound hnd hlow).mono hseed
  obtain ⟨extra, hExtra, hEq, hprimes⟩ := residue_number_of_fits_mul hmatch.1
  change u = m * extra at hEq
  have hmu : m ∣ u := ⟨extra, hEq⟩
  have hsub := properDivisors_subset_of_dvd hu hmu
  have hTu := properSum_of_validCoordinates hxs
  have hleT : T ≤ divisorSum xs - u := hTm ▸ hTu ▸ Finset.sum_le_sum_of_subset hsub
  have hratio' : u ≤ 2 * (divisorSum xs - u) :=
    hTu ▸ properSum_ratio_of_dvd hm hu hmu hTm.symm hratio
  have hcofactor (q : ℕ) (hp : q.Prime) (hd : q ∣ extra) :
      q ∣ m ∧ q * G + 2 * C ≤ (∑ d ∈ (ordCompl[q] m).divisors, d) + 1 := by
    obtain ⟨s, hs, hfix, hp'⟩ := hprimes q hp hd
    obtain ⟨he, hbudget⟩ := (hslots s hs).2.resolve_left (by simp [hfix])
    have hsm : (q, s.exponent) ∈ b.minimum := by
      exact List.mem_map.mpr ⟨s, hs, by simp [Slot.minimum, hp']⟩
    let rest := b.minimum.erase (q, s.exponent)
    obtain ⟨hrest, hq, hnot, hnumber⟩ := erase_coordinate hvmin hsm
    have hrest' : PrimeCoordinates rest := hrest
    have hnot' : ¬ q ∣ number rest := hnot
    change m = number rest * q ^ s.exponent at hnumber
    have hc : ordCompl[q] m = number rest := by
      rw [hnumber, Nat.mul_comm, Nat.ordCompl_pow_mul_of_not_dvd _ hq hnot']
    constructor
    · rw [hnumber]
      exact dvd_mul_of_dvd_right (dvd_pow_self q he.ne') _
    · rw [hc, ← divisorSum_eq hrest']
      simpa only [Slot.minimum, hp'] using hbudget
  have hcoverU : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C) := by
    rw [hEq]
    exact cover_mul_existing_prime_factors hm hExtra hG (hTm.symm ▸ hCT)
      (hTm.symm ▸ hcover) hdense hcofactor
  have htail : knownTailLiftOk C G xs ys = true :=
    freshSizeLiftOk_sound hP hmatch.2.1 (tailPrimeFloor_correct hodd hmatch.2.1 _)
      (by rw [tailPrimeFloor_length, hmatch.2.2]) hsize (Nat.le_of_dvd hu hmu) hleT
      (hCT.trans hleT) hratio' hfresh
  have hfull := knownTailLiftOk_sound hv hC hG (hTu.symm ▸ hCT.trans hleT)
    (hdense.mono hsub) hcoverU htail
  have heqN : n = m * (extra * number ys) := by
    change number (xs ++ ys) = _
    rw [number_append]
    change u * number ys = _
    rw [hEq, Nat.mul_assoc]
  have hdivN : m ∣ n := ⟨_, heqN⟩
  have hCN : C ≤ n := hCm.trans (Nat.le_of_dvd hn hdivN)
  have hsubN := properDivisors_subset_of_dvd hn hdivN
  let total := ∑ d ∈ n.properDivisors, d
  let E := total - n
  have ha : n < total := hw.1
  have hE : 0 < E := Nat.sub_pos_of_lt ha
  have hσ : divisorSum (xs ++ ys) = 2 * n + E := by
    rw [divisorSum_eq hv, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    change total + n = _
    dsimp only [E]
    omega
  have hfixed : S ∣ 2 * n + E := by
    rw [← hσ, divisorSum_append]
    exact dvd_mul_of_dvd_left (fixedPowerSum_prod_dvd hmatch.1) _
  have hM : Nat.gcd S (2 * m) ∣ E := by
    have h1 := (Nat.gcd_dvd_left S (2 * m)).trans hfixed
    have h2 : Nat.gcd S (2 * m) ∣ 2 * n := by
      rw [heqN, ← Nat.mul_assoc]
      exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
    simpa using Nat.dvd_sub h1 h2
  have hAttained : HasSubsetSum n.properDivisors E := by
    by_cases hEC : E < C
    · by_cases hb : (subsetBits data.seed).testBit E = true
      · obtain ⟨ds, hds, hs⟩ := testBit_subsetBits hnd hb
        exact ⟨ds, hds.trans (hseed.trans hsubN), hs⟩
      · have hhole := mem_cofactorHoles hE hEC hM (odd_excess_mod_four hnodd hfixed)
          (Bool.eq_false_of_not_eq_true hb)
        let t := extra * number ys
        have hL : floors.prod ≤ t :=
          (tailPrimeFloor_product_le hodd hmatch.2.1 hmatch.2.2.ge).trans
            (Nat.le_mul_of_pos_left _ hExtra)
        have hH : t ≤ (B - 1) / m := by
          apply (Nat.le_div_iff_mul_le hm).mpr
          change n < B at hsize
          have hle : n ≤ B - 1 := by omega
          rwa [heqN, Nat.mul_comm] at hle
        have hselected : S ∣ 2 * m * t + E := by
          rw [Nat.mul_assoc, ← heqN]
          exact hfixed
        exact (cofactorResiduesOk_excludes hS hL hH hresidue E hhole hselected).elim
    · change Covered n.properDivisors C (total - C) at hfull
      exact hfull E (by omega) (by dsimp only [E]; omega)
  obtain ⟨ds, hds, hs⟩ := hAttained
  apply hw.2
  refine ⟨hn, n.properDivisors \ ds, Finset.sdiff_subset, ?_⟩
  have hsum := Finset.sum_sdiff (f := fun d : ℕ => d) hds
  change _ + _ = total at hsum
  dsimp only [E] at hs
  omega

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private def readCofactorPalette {B : ℕ} (fallback : BoundedBranchPruning B)
    (b : Box) (data : List ℕ) : Option (Bool × List ℕ) :=
  match data with
  | 137 :: 0 :: tail => do
    let (k, tail) ← readVarNat 64 tail
    let (G, tail) ← readVarNat 64 tail
    let (ceilings, tail) ← readNatList b.remaining tail
    let (residues, tail) ← readLengthPrefixed tail
    if cofactorPaletteOk B b G k ceilings residues then some (true, tail) else none
  | _ => fallback.verify b data

def cofactorPalettePruning {B : ℕ} (fallback : BoundedBranchPruning B) :
    BoundedBranchPruning B where
  verify := readCofactorPalette fallback
  sound := by
    intro b data tail h
    unfold readCofactorPalette at h
    split at h
    · obtain ⟨⟨k, _⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨G, _⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨ceilings, _⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨residues, _⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      dsimp only at h
      split at h
      · exact cofactorPaletteOk_closes ‹_›
      · contradiction
    · exact fallback.sound h

theorem checkRankNineCofactorBlock_closes {B : ℕ} {b : Box} {cuts : List Box}
    (hcuts : ClosedBelowCuts B cuts) (fuel count value : ℕ)
    (hlo : 1 < b.next) (hodd : Odd b.next)
    (hc : checkBoundedBlockWithPruning fangOddSplit true B
        (cofactorPalettePruning (twoTailPruning B)) fuel b cuts count value = true) :
    b.ClosedBelow B :=
  checkBoundedBlockWithPruning_closes hcuts fuel count value hlo hodd hc

end OddWeirdSubproblems

namespace OddWeirdSubproblems

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightOnceFiveonlycomponent_03Block0 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,2,true⟩,⟨61,1,false⟩,⟨71,1,false⟩,⟨73,1,false⟩],75,0⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 229 0x240a4a01d501d86967040202702840010e0000001601f4028c02df2f1a080202c4010a000000018d01b413039d1c01c959660a01be01f4010c000000343301841907f706030301844e726d0c0000000d019e01a0028b02f66604020203810a00006100082d01a601b7743b7803b501a10192049a130a00000002fa060d02ac048f060402019001f827020c00002700063501b47d079b3306030331174801902745250e11000501010a4501267e03e303a103f44b2d01ad3c0d0e00071501bd01b82e04be03bc72261201d86d0a0010000c0801010700810000000003060a00090101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block1 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,2,true⟩,⟨61,1,false⟩],73,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 203 0x2702ec03e20d01bc028f01bd02c50800000001fd0101bd01a002b003f3040201924847020c00000002ca394502d004c5600604026c696906010e00000001da01c101a72503ce71245701e10d0a000000030604530005040103060203000945011701f402ff5506cd02dc01d801080000007201936a01f7059604c01203e612010a00000002f919019601ce03ad6c240b010303018d1501a20c0197103c000927013c04b30c4302e00d5d02c70703a90c010c00120008060101070200121401010500810400130101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block2 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,2,true⟩,⟨59,2,true⟩,⟨71,1,false⟩],73,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 69 0x1d211018002f826024a6c20050a10000c01010d34010701a701d301dd01fe02fe01e41c50010a11000b1a0101030081000000070005040103060803000e0101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block3 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨29,2,true⟩,⟨59,2,true⟩,⟨61,1,false⟩],63,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 168 0x6b2601f174480102cc0286360e00052201152d5c4a1401df02cb1202c1040a0000006002a81b02ca550301cd3024011e000e01840101c004a901b002dc6f6d01bd0184381c10000a66017d028a7801cc4301ef0c036f3601841d01010e000000001700050401030608000107008108000e3901470201000003062d02e0049a0d6c5701de381a0101a201a30c0000003601dc4601bb01cc01e5016c6b020a2b00160101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block4 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,2,true⟩,⟨59,2,true⟩,⟨61,1,false⟩],63,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_03Block3 (.nil))
      12 198 0x19f01ef029a5401b302d002b50d02ba0d0a0000006d62022501a102b9058d0402c66c36010c00000003830289019d04ad01f4042c03a40a030a3a000846010757010201000538010530010101000630016b026b7c3e2e029c02c402029e1808026e01be0e0b0210050200000106008100005d020100000000010700810000000004d601ff040401d4361a0714020a000000004200050401030608030005010106210151020c01bb0b24029b292418080202486c180802010212054f02031b00050101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block5 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,2,true⟩],61,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_03Block1 (.cons rankEightOnceFiveonlycomponent_03Block0 (.nil)))
      21 149 0x3060295028d140f01b9010f09080e000b43017402c87e732f0adf0c01cc067248180c010e0000003504ac2f04cb0e02a001186b03bd0a00000003f27604d907da0802020b02ad0209020c38000b49013c03a301a403da018d01fc07fc180b020a00000001c503c66c05ab01f001b406031b02e72e040c27000b0801010300810400081e0116010106080103060200050101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block6 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,2,false⟩,⟨23,2,false⟩,⟨29,2,true⟩,⟨53,1,false⟩,⟨73,1,false⟩],75,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 209 0x144301be03ba02ff019f08026e6c48251000052901a00a0183014a090187301004024a78190e0000005c6804b6377302b602ab03c9460224010c00000003af17114505d403b20301d801b21f04040c00000001cc03e904a501d13901c01801a818010a4e000929010a2f08fc01038e01c84902fa019c070a0000007d0c04ad01a503fa02f226250820000b01010520010100810004000504010306080001020081010700810c000a08010107008100000007000b17015f04010000010500810306080c0008010100030655040100000800
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block7 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,2,true⟩,⟨53,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 84 0x613801ff01cb01b06e01af09080000000107008103060717000a3501030081068201ae03c403c802fc64181e03010a1300050e01070100050101161a0101050081040005010105040103060803000c0101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightOnceFiveonlycomponent_03Block8 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,2,false⟩,⟨23,2,false⟩,⟨29,2,true⟩,⟨53,1,false⟩,⟨71,1,false⟩],77,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 286 0x2e401af02bb02ea01be02ba6c600c11000720010c028f010e06f501a20402b27e781901bf010a0f0007018d01096602f34f202f01d406a206be6d0a0000004203a301aa03c102ad05ab03cd1f0c0122000501a701830801b805bc03b6040801e60196050a000000058d01e66d591704ff01e102d120000501b001082e01e101a97803a2038003a034030902a0018a070c00000001e72202af06de01f8286a02af17010a2600050101061601062a0105100102008103060000010709000608010101008104000701010b3e0163040100000000028e340104fa4e0301db6c6b020a000000018701852a01af01ee018f01d46c24090601a501871b6c350101123300080101050401030608000000000059020000030658040200001300
      (by decide) ⟨38, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block9 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,2,true⟩,⟨53,1,false⟩,⟨71,1,false⟩],73,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_03Block8 (.nil))
      17 140 0x19f04934603c348773d01ea0c070a0000004503930106de1802a0540a080000002300107f0101a16733116801af3d2808010c000614010444019c05c102cf0492181e35020e000845010106008104001145010b41014d0201863e065f01860b060502000011018c019b018502710c040188090a1e00090a0107010105040103060803000a0101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block10 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,2,true⟩,⟨53,1,false⟩,⟨61,1,false⟩],71,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 137 0x1c0201b2644c1806000000043c682d1401e31f06080000000286640813050b0e3b0c3d23000a2a01250c2d5b1b0d0190040201014817020e00000001b802b6171a030e0195240c072000124e0151123626028e6634150800000001a37c6d597e36170b100518000b240106040106080003e23b03c901e901c2018801bd3d62040a1400180101000100
      (by decide) ⟨35, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block11 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨29,2,true⟩,⟨53,1,false⟩,⟨61,1,false⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 295 0x2e01f202ad7d02ff28020a000521016004a101a35801a5701e01873301a30a000000092707ce6f01832448010800000001e703b47901d42b01d401c301852f0005018d01dd01c415019b68100190602e030d000e5c0118039102e40e01ea23256c22030a0000004102f25b3002c804022c3618301701010e00000061147d03ad039f06034b241b4e040c000036000a0194019301864402ce1603a424028206010a000000120010018b016b14028306880102c9620b080000000286089d1012030180205c21041c00081601048802b802b526183601cf1b5a6d0a0f000a010105040103060800048b03831f0188029959541601da6d0a00000002b21709d401870901b72424180d0a26000701010806010107008104000f01010069020000030668040200000c00
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block12 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,2,false⟩,⟨23,2,false⟩,⟨29,2,true⟩,⟨53,1,false⟩,⟨61,1,false⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 375 0x306080003060207000506010601f7010701ed0185027601a502ea02f5019b3c2401e16f010a0501830242038801f6029801f50a026c019b0c0d180a030e0504000003f301bf4a01b55e0801b708193b000523016e0c3005a203916e644033020a0000003e019301e8039801d82f7201af181e000501c4011602be02824f0e0390060201d73114050c000000028102924301f10105b31f070821000e7d019a04cb0c1b571e44050800000002bd7902bf775c02a01806046e019c1823020e00000001cd3b03b101970502f7020601bc540c5804050e00000003fc05c50197019d7901db141001a40f01014c000d019201050a01000003060800010600810306080d0011740103067f040100004401ae01e602a43802ea600705140005130102a001c502f002ee1602c2561e06010a0000004e06d90295490703a40c010800000005844601b23008243704d10f280a3000091a01098c0d7a01eb2a01018309038f444c250c1100120101006f02000003066e040200000c00
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block13 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,2,true⟩,⟨53,1,false⟩,⟨61,1,false⟩],63,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_03Block10 (.cons rankEightOnceFiveonlycomponent_03Block12 (.cons rankEightOnceFiveonlycomponent_03Block11 (.nil))))
      16 227 0x3dd02df0201f60e296c4201cc01a30a00000003f102b103f501ba04e701967727122200065f011375015b040100000c191901945f01ae0a018e0211000524015f7b2002d201b7201f0183019a090e00051201fa3e0396105177018601be120c00051101018308240f02c6336c01b3010c000b1a01019401f32d039802f52901b44001ce010a11001001010504010306080063114001da02b67903fd0c04026c6b37370e000000010700811d000e01010615015102380601d2164801c406054f02030f00061a0147023a018904360c0601480805430203000003061400050101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block14 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨29,2,true⟩,⟨53,1,false⟩,⟨59,2,true⟩],75,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 189 0x1ad02ed039701ad01e66401aa01a22b1c0a010c0017000e0188010000019a350273018701de600c6c6d0a00000002bc02fa01df01c10186018736019f03010a0000005203d94f04e9018d03071e33000e0183010103008104000a390102ba02e203c51977059a281e5a030a0000000013001555015702010300050101050401030608005301985801ef01a60638366b020a0000000d01f41003950a02190b600b01010c00000001ed0183384c01db3f1201083300140101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block15 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,2,true⟩,⟨53,1,false⟩,⟨59,2,true⟩],61,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_03Block14 (.nil))
      14 259 0x3060080030608000a05e37901b303d62e0484081c010a0018000e01cd01018f023001c1019e01ce4903f71602ea0c010a05018b0204e6650381625901f701250805040000010500810000792e000648011201f04201f55367018801b6180d0a000000019b2c2801962902cf02b204020190246d0c0000002f7b01f2018103902c02fb130834000d5701710201000000006e038c44019603cb690302e1450b0a160006010106040106080003b001a301d4393a3901b21f36240c04018d4d3636360c180c04010101180000000107008128000d0101006302111c077e02d701e42a1806010a05610203000000004b0201c114170d5f22013b0e2424010c050200002c00
      (by decide) ⟨30, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightOnceFiveonlycomponent_03Block16 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,2,true⟩,⟨53,1,false⟩,⟨59,4,false⟩],61,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 38 0x30602000a1101112c010923010801001801010a0e0101070081040007010100030607000500
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block17 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,2,true⟩,⟨53,1,false⟩],61,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_03Block13 (.cons rankEightOnceFiveonlycomponent_03Block9 (.cons rankEightOnceFiveonlycomponent_03Block7 (.cons rankEightOnceFiveonlycomponent_03Block6 (.nil)))))
      21 143 0x306000004000a018c0101981d4d3803ca0c01fc0a00053501072304a0612d01d30801b8080c00053b014702a601c2322401c201be0c01b41804090c0000003b3a02dd01aa496802880120000a4a015f039c310202aa01de482424010a0000000d01e00c01b3692506031001cb48490c000000030626000e1b010106008100050005040103060803001e0101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block18 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,2,true⟩],55,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_03Block5 (.cons rankEightOnceFiveonlycomponent_03Block4 (.cons rankEightOnceFiveonlycomponent_03Block2 (.nil))))
      23 148 0x4687a2dbfd34c0d4aad502b89de28b20aed1adff0ee882fcd721e7c2bcf901a5daa5d710a0f48bd10803acc80ea5060300893200067f010a5201048005e71d02a5595a026d24010a0000000904cb0604a0542501bf038001d8250a00000002d4116f04db2f01a603b70203d41101010c000000346702e50607c60328029501a6070a480026010105040103060600000000000800
      (by decide) ⟨27, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block19 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,2,false⟩,⟨23,2,false⟩,⟨29,2,true⟩,⟨47,1,false⟩,⟨83,1,false⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 393 0x1c401af01a57c01ab01f7485b11200410000538014c029d2e06039e01dd0801c0100d000513014e03f52301a201b17453018c018c090f00056d01887502aa4601029f482460060c00067101059c4a029a02254b029c0c0192018201b4010c13000f02a90102a67e4606ed02901c2005080000005c5c06be01e201c501d62002a4243a321f00052b011804b601d102ee22266d01d703e601a31000054701bd060388028e029101ff03a6091503cb06010c000000039a47029c6c02e703c82809039b0d0a26000d01bb0113029804ff1d05f7039602e00c600e00053f0102a906019603be04e102d66001e44801910a0000002901c903a702e57803801c01986c580401c448790e0000007c5403c801883b04864a029f49010a3c000b5f0104d83305ba01c1019603c71a03970c038c1e070c00150006080107250107008100000500051b01aa7234019d029f1d029b02c40c010a0000000106008100001800062901030608000000010308000a1f010817016702000003066604020000010200810f00070101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block20 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨29,2,true⟩,⟨47,1,false⟩,⟨79,1,false⟩],83,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 117 0x5b0198018f018849250e01a542070a00000001f601ee3d673701cb0a0121000f5401050401030608000103d1414f05fb52361a523601a2010c00000005ee0190038a067701b5126e01d60c4e130c002a00070a010700810300060d010105008103060807000e0101050401030607000400
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block21 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,2,true⟩,⟨47,1,false⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_03Block19 (.nil))
      16 148 0x5b022904bd39241b421e01080559020310000626016f03ae7702b201ab1505a663090d00051101029503ca03da26164e13176c010a0e000a1d01c73206e06d01f501018e029412010a0f000901010b43010c2901030081000001a203ff038401c4083c02dc1e06010a00000001021a000d2001081001050401030608000105008108000f01010504010306070300080101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block22 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨29,2,true⟩,⟨47,1,false⟩,⟨73,1,false⟩],103,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 273 0x1e3710501bc02cc2d2520040c0005550101dd018e018b7c5603803801a810040410000501880103ad01d16520530d01833c060448021c750e00000043404401ac2501b301b4180603034848241806030201011400000001c6121c1103b008117708010a3d000c2d01d31d1303d274039c250d0a00055901be4a01fd077f01d50301d848490d000c6a01054301c15603a0630908020248018e020d00051701274502c3018923018301d202c303b7039e12010c00000001c3162101831e03d005ed03e10800000001052a000608010107020006450102eb03a801b001aa5a03ae4a2220070a10000d310108d5019b01af28480398106d03010a0f00080101050401030608000106008108000d0101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block23 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,2,false⟩,⟨23,2,false⟩,⟨29,2,true⟩,⟨47,1,false⟩,⟨73,1,false⟩],107,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 268 0x4b44402a803813401d2020202b80d0a0000006302b901e62606ab0c7c0188406d0a00000003db097d3704833c03d40c040201a20502ad0c0502103b000701ae010801e5010801000f01cb010183025d01fd01c002bf029226657f68050a057f0203000003f04e01b20c018003af2001f424092700052901d502800186048f72029727046601bc24010c00000001f94402e6730f049701ba01b2182300063e01aa5105c84c01d645019303080000007d01cb02a801a7038a3f506302d0010a1f000d4d013e5502a409d94101f04935010c000625010701000525010701000825011d03d9019301b001807d06c801f001d8010a0013000806010103008104001101010003067b040100000800
      (by decide) ⟨53, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightOnceFiveonlycomponent_03Block24 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨29,2,true⟩,⟨47,1,false⟩,⟨73,1,false⟩],75,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_03Block22 (.cons rankEightOnceFiveonlycomponent_03Block23 (.nil)))
      12 216 0x142001dc05d944265022020b000512010901fd4401dc019a7e0602970b0d000549013802901d01de02a0180a1b7301b90a00000001d64b01dc028415019573018401de01d224010c26000f5d01113b03da04b903e612029f01970190010a1100053d010106008104000c5b012804b11104d21c4d0f1f02a5600a030c00000001be03b20181272903ba01960d080000000107008128001019016b01000525016a040203000f0101062301071f01650200000306640402000001a3166702913d277549081600050c0108010008010100030659040100000800
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block25 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,2,true⟩,⟨47,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_03Block21 (.cons rankEightOnceFiveonlycomponent_03Block20 (.nil)))
      17 273 0x1c70c01d56a02af018201d749180d0a0000005002fc023c2d049e01a57b0190010a000024000737017a30466d049c04441808046c486c180b021000000003ec0204c302bd6c015701b03c2200053201010200810400096c010d4c016d0401000000000e03d944260c01d80e06d002010a00000003a77301a80903d20901a20b6101874e040c000000241201e303a6045d3917550c18018406070e3f000d7f01080100052601107101610200000306600402000000005302010000010500817c594a02bd04ef125701b730070a0000004501a04303de02a501822901a20190050a029136010e00000001fc03c22101d87a3101a9440202861a010c52000512010f01010504010306070300080101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block26 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,2,true⟩,⟨47,1,false⟩,⟨71,1,false⟩],73,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 105 0x2068460d1945320c24090005100139062d02ab264601d0086c010a0000000e01a6019701c75620324e18071d0010490108080105010105040103060800261b0f058a018101a23002023503366c010e000000028a0101ca02ce6c20018101366d0a2800180101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block27 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨29,2,true⟩,⟨47,1,false⟩,⟨71,1,false⟩],93,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 249 0x2901d66d01ff038d1a220a000501bc015b183d1201f66b01c02a661810040202605c02010101140000004003a101831f2202e22401ae0c010a00000003b5684544355d03b03500050f0102cd02967360081c018e03080c000e10011165010001000504010306080011018206be6001ca02fd23140d050a00000001b904fc503001d101ba01fb6c7f4710030c00000002b101aa0289019305a21202ab07060903010c00000001df17028004ef01af1c0905084e000d150103060000010700810009000f3b016902000003066804020000290386606701bc042002a508000000733e019801af5a240c044529231d0197020e2c000e0101000100
      (by decide) ⟨46, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block28 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨29,2,true⟩,⟨47,1,false⟩,⟨71,1,false⟩],73,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_03Block27 (.nil))
      13 242 0x691620391019a02bf018a7e01bc22010a0000001400054801e705d94e7003a701b4019801080d00082b010100810300093f018904010000663001d501dd01bb10020202400a4847020e170005220100000102040006080101030081030608070011018c010181040100002902f00201e801f501e4481e02050a0000000101871902bf05f902d0135a080000005f02960c02b501a70201c001053a78090c00000002913e0e3106b60c0963018501c803010c4d000928010296574c05f90296462302080000000290525f4602b403bc0f01a501f3520a1f001401010003066f0401000000005d02000003065c040200001500
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block29 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,2,true⟩,⟨47,1,false⟩],73,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_03Block25 (.cons rankEightOnceFiveonlycomponent_03Block24 (.nil)))
      17 165 0x4e591c3e4a220606034b244824010e0f000756017801bf12163602018a2b69010a0000002704e803a30a01c11b180349095002a91b010e000000010300812a000c7001019b154c019c04bb01e83c01a501990a0a11001355010206008104000a3c014f020100000105008100006602997e03bb01b703091c02a7020a1a00071801665202e5175b1002d060090336365a130e11000c010105040103060803000c0101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block30 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,1,true⟩,⟨23,2,false⟩,⟨29,2,true⟩,⟨47,1,false⟩,⟨61,1,false⟩],85,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 167 0x2fc03b602cc02fc5a0190445e1201c77d010c1300070a01071d0107008103000a260173010005019401720402030006130101dc3c01d5018701c2096d3d0c000b2e01050401030608000e0d04a6072401d0030a0800000001ec5b5201ad028903b01201081f000b350102e5012501f1018001ad01e30301a25101d81c0c00000017019e7401c405eb220201a2018a018202010c2a001401010065020000030664040200000c00
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block31 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨29,2,true⟩,⟨47,1,false⟩,⟨61,1,false⟩],117,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 170 0x306030608003b049803924946180d180a030a00000001ca3503d3660402066625653c130c2500052201062801635b01ca01be05fb6b6c6901a5370a0f00054401071a01070081000400054e01106b010193020300056d019204020000028264155f0747661806034b24690201011017000610010b01010a0e010106008100050006040106080003800296018b3001ae2304019201840b01010c16001601010003060189040100000900
      (by decide) ⟨58, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightOnceFiveonlycomponent_03Block32 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,2,false⟩,⟨23,2,false⟩,⟨29,2,true⟩,⟨47,1,true⟩,⟨61,1,false⟩],183,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 373 0x102008104000501e301c901000501e301866501c101bd0393023b5501880404010c00000033028f05eb02a4081b01f2110221000501e001019102d901503202b6301004020248018c020102100000006301f3028a7b7201eb35216f6c15580c00002a000a01c601cd2302a26c03c12402a801e030190a000000093d02bf02ae6301a72f01a958090a00000004f34d0a03af01bf6702b82401d86d3300056401e401aa03a702b401a60201903016030f001001e10104db02be4a03882c019c5d02d1080000000107008100000306081a000501011201920102991b5403ae03c303c04a01f944070f000511019c3b4b480b04e75c06d40c010c00052b01c5515e04a52b01fd13028c018f030e00052c01063f018a03bd73345f05ee726602be0d0a00000002805e01ab0388028603802403b00c012100084101078946029902a4377c04a5029824010f00062a010103008104000a2101030601bf0401000001a504b604e50188115a68605c050a17000e0101000100
      (by decide) ⟨91, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block33 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨29,2,true⟩,⟨47,1,false⟩,⟨61,1,false⟩],85,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_03Block31 (.cons rankEightOnceFiveonlycomponent_03Block32 (.nil)))
      12 271 0x306030603060600075001c70100060f01c604020300054101b70100064901b60402000001eb018d01f501c5019e02991203d103130a00000002c3018c03d903c61501a90202a06701ba0a000000010500813300070184010600810300057c019f0100067c019e04020300071b01a601cd3319019203ae115a01240190010c11000801010504010306080001834a028a4b02ae6d01d8600b020a0000003613281d04980b019248400922000816010202b41303c703c60802e80e5e010e000947010c3f01950200000306019404020000067004942b03be2c0201d836181e5a11020e00000003b401a3018402a301bf150902a30294520a33000b0f010107008104000f010100030675040100000800
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block34 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,2,true⟩,⟨47,1,false⟩,⟨61,1,false⟩],63,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_03Block33 (.cons rankEightOnceFiveonlycomponent_03Block30 (.nil)))
      15 192 0xb01986c6607343724180802262447010110000000467a2701d40601b4542422030a0000000582350f0e0d09293709040a0000005802b26c0c0c400603083e000a1c01cf019d01963e01fa090639361b50020c10000b220101c2267d660401d86c36240c030336361323240c0502140000001a00103601195501d60285483d01f807080c000d01010a0d015f0401030007010105040103060803000a010100550213217935194d1319080553020735560c240513231d090a054f020500002000
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block35 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,2,true⟩,⟨47,1,false⟩,⟨61,1,false⟩],63,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_03Block34 (.nil))
      16 135 0x30601a44c3f4004020101163248300b0e0e00000036740192019d3001be03c10383028e010a26000f6c01561901942c1004020101103801018d0101011013000732011e03c95a14571c018603b321130a00000001ec1f2b03cf0380040600000001ce02c004e35f3e4903e3552a000c1801010300810005000504010406080300160101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block36 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨29,2,true⟩,⟨47,1,false⟩,⟨59,2,true⟩],129,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 268 0x1a3024f1701e8039c0204de280201d86d0c0000000507a14801c503ce040201d86c05310a2a030e00002a000701de01010200810400073e01a70201a7018c01de1004b50302c701080501a302030000526f049c7402f41d07010800000002bc0201901204c522020190242411380c3600084001e40282503930540294060401920190010c0000000107008100000000514402e703ca7601bf3c26082800130101052c019b0203ba261a194e01d64a24240435100c05019702483d02f3412401b23f5348010a05019502050000000001d001a20f1f1f69482201020a3800072a016805995d01ba01a201f3630d32520a00000000130005040103060800010500810306080b000c0101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block37 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨29,2,true⟩,⟨47,1,false⟩,⟨59,2,true⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 293 0x38a4702b401b80a4a493213010110000501a4016302bb4e1d6d727901a724010a0d00095b0101800101de01f07e01c602b20c04056901c6111300053d0142029f3a04bd550a01fc0190240d000501aa0101aa018201ed05a802d902ee093f636c2d0a0c0000002a01fe02d202b76d0604024824482201020e000000002c0011019b010e37017f0201000003019b03a601a7796801fe0f250f03010c1600076e01142a01ca5903b701d7029f030800000f000b50016d0201b9103502f5044a491b26070a056b1100066001054f3902a4060201c6060190010a0000003d5301e601d601b229061b0009130102c4586d164a126178080a000a01010504010306080000000600061901670201e65d01952b240d01520c010a056502031300050101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block38 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,2,true⟩,⟨47,1,false⟩,⟨59,2,true⟩],61,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 156 0x1c36c1301923339020c24020e000613010801801902bc5d1702ac2424010a0e000713011f019c038e125701e43601080c000d650101b95303df6a010101ab01f3030a03030c00000001f4018301d71c0182010201c31f6301871c0c27000b3101480502d05801fd610601080b00051b011205ab3101a3152102c4100180130a0000000107008116000801010a0d014702010300090101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block39 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,2,true⟩,⟨47,1,false⟩,⟨59,4,false⟩],61,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 39 0x30600800400074e0100800200240101090c010406040001050081080014010100030607000500
      (by decide) ⟨30, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightOnceFiveonlycomponent_03Block40 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,2,true⟩,⟨47,1,false⟩],61,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_03Block35 (.cons rankEightOnceFiveonlycomponent_03Block29 (.cons rankEightOnceFiveonlycomponent_03Block28 (.cons rankEightOnceFiveonlycomponent_03Block26 (.nil)))))
      22 158 0x306057e11019c2651041038490a0000005e01e72801d1170c17754008041e00065e01b90e4901cd590196037501d8010a0e000e0101050401030608003601fb03da05c438341202a0100006120103ec05f20a018c6d6b5101e112010a0000001202923602de7564019a2402802202010c000000010500812a000608010306020012240151020208532d01fb08321844050a054f02031200110101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block41 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨29,2,true⟩,⟨47,1,false⟩,⟨53,1,false⟩],63,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 235 0x1d10197581a058e2936018f11030a00000001956701e002e702a804241434250a00000003b501c203c51d01cf630f040800000002827b0d427102e24e01083f000b2e016a01e27a3601cf6c4107170b020d0005140102be018256395402fd120304fc0603011000076e0108500106008100040005040104060800010700810800104f0104065d04010000120b440390160c04026c142201a101010e0000003c0191480903870182020d08270007180101d902ba01972c2b15026401a8365a130c110010010100510201d41d21280830181908054f02245c051645280402011a174c13020e050400002300
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block42 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,1,true⟩,⟨23,2,false⟩,⟨29,2,true⟩,⟨47,2,false⟩,⟨53,1,false⟩],159,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 136 0x39c3601a25903df01951201ef292f0a00000002e605058101fa02a3039e0b05022100051d010106008104000519019704b202a401d401e802be3c01d836010a11000849010300810300060101054201b5040103000501010504010306080001ed01cc37048b02d54a019001807c019024010c18001401010001ab020000030601aa040200000e00
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block43 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,2,true⟩,⟨47,1,false⟩,⟨53,1,false⟩],107,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 191 0x18e01fb01b77f02510403356c36010c000000581e1b01a802a2407825081e001401b5010e01a7010a4901830228019201c60193046c121308057f020300004202803f2a63215424241e00055a0102e201152d263138020800000001f8018f4303453e1e02290d19000c170101e07b1a69696c4a3c0a030b00055801112f017b040100006c260f1c7901a554050c0f0005320141067b6b533002018f080a000e0101050401030608003a01b801c44e1536019c0402010a1200100101000100
      (by decide) ⟨53, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block44 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨29,2,true⟩,⟨47,1,true⟩,⟨53,1,false⟩],207,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 162 0x30608004c03fa01c80198077002019c0190010a000016000779010b3f01eb04010000210e1803e97401f50c02940c010a130005120102bb01d512462d04df6302ea080000001000074c01104a01dd0401000019028e496a0d01a8100402035f5f01010e16000524010a03a302d3086002481402010a0000000107008114000614010001000b2001080c0101d9040104000501010504010306080300080101000100
      (by decide) ⟨103, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block45 : (⟨[⟨3,1,true⟩,⟨5,3,true⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨29,2,true⟩,⟨47,1,false⟩,⟨53,1,false⟩],163,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 229 0x901912e01e0069b4802fa1420030a0f00061c01c701d8394c69782301ff01d8010a0e00104401bb040103000a01b90105c203d5073b060701db62224b0d00051101f408200297282448028044250a0d000512010701010b01810101af040100006b161610132021246c0f0005230120019167018b7e0260184006010d00055301030e02c40193330c01961a2e010a0e000925012703853701c22724620405020a00000009018201ad6a4601ce01021b000a3b012d01c5029701a902c00193090c01874801d7020c14000701010a0e01010600810005000504010306080300100101000100
      (by decide) ⟨81, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block46 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,2,false⟩,⟨23,2,false⟩,⟨29,2,true⟩,⟨47,1,true⟩,⟨53,1,false⟩],327,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      9 149 0x306000003990600060801980100081f0103060200080101052a01f30100062a01f2040200060f01060100072e018101000508010380020005130105330102f1020300051601f0040200000306080000000b000b2501e50401000003061f01851f3f02eb07d3061100050901010300810400082001030602dd040100006301930101db5d1f01a101fa0186010a18000e0101000100
      (by decide) ⟨163, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block47 : (⟨[⟨3,1,true⟩,⟨5,3,true⟩,⟨17,2,false⟩,⟨23,2,false⟩,⟨29,2,true⟩,⟨47,1,false⟩,⟨53,1,false⟩],231,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 282 0x306008003060000028f020b000540018e0402000003af5801fc02ed019201ea2a0d0800000002e002cc1401bd028301d10f01a501c67b03010c2a000f7c01073f0181040100005402aa01c97e018d03865d02c0019c0184160006140103cb04c102df0c39028d4e1e10500a030c11000839010300810300063b010287040100005302c103c0028101927c78200c130005018d0102a902d7601c01f15a02a1633f01a30f00087a0101070081040008310101fb0401000070282e03d501aa01903c0c47020a000000410195038d01f302830401190824000b43010306080002b469019b1d01a62402956001c0610a00000003b5029b02e8707d03f3019501c40800000003c0029101e413029b20301602010a3800180101000100
      (by decide) ⟨115, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightOnceFiveonlycomponent_03Block48 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨29,2,true⟩,⟨47,1,false⟩,⟨53,1,false⟩],163,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_03Block45 (.cons rankEightOnceFiveonlycomponent_03Block44 (.nil)))
      13 257 0x3c4038b03c801c57801fd01d301a60c045c122b416a010101121a00073b0102870200054301028604020000028865530485029d5d341538018d6c2e3d021800066f0103f04904b701a502d301fe01b401080f001001a401f70100065b01f6040200006c018b01a102e802ed01e601fc1b19150a00000003887a531b01b203946c4848010a27000b1f015905c601f51f0802020d018369250101010e00001400072a01074901f10100064901f0040200006a02f22402b701d818018201861f2a0a000000010700810000030608006630038002b3400c01a51f58050a30000d0101050f01e30100060f01e20100060f0101cf020000030601ce0402000000000f00
      (by decide) ⟨81, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block49 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨29,2,true⟩,⟨47,1,false⟩,⟨53,1,false⟩],107,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_03Block43 (.cons rankEightOnceFiveonlycomponent_03Block42 (.nil)))
      16 167 0xb018f010a6a01a90100066a01a804020300055d01ba01a903018c040608000520010804f27f683a018306000000643401f103c702931101d02824011a0008600102ae03820d02c50203e466660c01ab2d010c12000c01010e59019f01000659019e040203000801010c300103bf03840201a67a02b03659255b0a0f000701010a0e010106008100050005040103060803000c0101000185020000030601840402000000001000
      (by decide) ⟨53, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block50 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,2,true⟩,⟨47,1,false⟩,⟨53,1,false⟩],55,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_03Block41 (.cons rankEightOnceFiveonlycomponent_03Block49 (.cons rankEightOnceFiveonlycomponent_03Block48 (.cons rankEightOnceFiveonlycomponent_03Block47 (.cons rankEightOnceFiveonlycomponent_03Block46 (.nil))))))
      19 288 0x306008002ab1603e94a02d0390191039a2401130006550151038a3502a904c91d01f13b180802030c11000c4b01a9010005080103a8020006770134028501a902de01840585029d0f0190100005018b0102c706c7630303018d0190018c03020a1000091001080101090c01ff01000a0c0102c702000b0c01e704010300065201030601a30401000000006b0b000507016a0402000003061a01ff01bd01026a060000003b018601b2235a2a0b021d00053601f2360429060a2a3b6c010a0000000187661821031b2e1858090a1a000d360104018b6a02182c08018d0800000001bf01ca3a05543b091202bb0a0a000000280c674501d1440d010829001a0101003f02140b26310611160308053d02083c262c0701011847020a050400001e00
      (by decide) ⟨27, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block51 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,2,true⟩,⟨47,1,false⟩],49,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_03Block50 (.cons rankEightOnceFiveonlycomponent_03Block40 (.cons rankEightOnceFiveonlycomponent_03Block39 (.cons rankEightOnceFiveonlycomponent_03Block38 (.cons rankEightOnceFiveonlycomponent_03Block37 (.cons rankEightOnceFiveonlycomponent_03Block36 (.nil)))))))
      23 225 0x3060080554607931604c305a75a7f08000000018d019c464207a103844e0402c6010a23000a2401ad080e6b6e048b03fb06f70c010a0e00062d010201000f2d01e304010000028603d4295301a95803c40402038c1e070c17000626010300810300060101066e0101d704010000030600800306080d00050101052b01a90202854f03bc4b1202952401080501a7021a217c01ff029001ab01ae7824010a0501a30205000000000181023a5f018f1b019701ce0a0308057f0203000000005b02442101d64a05063d3e08030a050200000054000504010306070300080101000100
      (by decide) ⟨24, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block52 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,2,true⟩,⟨43,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 231 0x3c802ac050c010c0186433a350a000000340101f101a3019401d801c0100404483058090e000000018a03e702f90205b708018302b205030a00000004bc028c4601d30402de038921064a00053801304002be02872702d101c305440474050c11000501010a3801052e01c3028f01ef019c01b4313b3602b2010a0000000f03e3048601ff01904803112c090a22000808010c1801a406b003df0a7f02d40101080c000b08010107008104000c3c01690202e5028801a00409431f11481008010c0567025a01eb2f029101a22d154a01010a0565020500000106008103060830000c0101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block53 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,2,true⟩,⟨43,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 193 0x1020081010500817502010000000002e96104cd0182062501a10c01d20a021f0005018b0101070200061a0108049c05ba029e1c02f4010c080d00062d010501000a018d01670201c202df750190180606220347480184060401021005021900092101e301cf01cf01aa01b47e12018901852103130c00001500103f0105040103060800246c01b7028403da120188080301b001010c00000003e304fd7502f301de14222a4f1710030c2a000b0f01010200810400170101050401030607000400
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block54 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨29,2,true⟩,⟨43,1,false⟩,⟨83,1,false⟩],93,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 301 0x5923467d01b502a71001c0180d0a000000336301e34103b81c601f11310a0000000e05c2019301405e01c602462d000512012f02c50386018f39040c01d206010a0f000a3a018301d301eb1a02ce02b11202b644370a0000007302e402fc028c24180606018a4e061e600605021028001101a90102a5029b06b32d4c01d401944c400e00056e0101b90c5c01b40ac52c02df3724130e000d7601060401060800039001b8028702eb01c9081a7a241456031400052401b56f04be02f501af01ff060108000000604405a1377a018f726c01c60c06010c00000003892101d8500c48043001d82f000d1a01080302cc56089d01d401cd7d6c010a0f000601010f33016902000003066804020000038533233b01d1232105080000006d04b702de0e6e1852030824000e0101000100
      (by decide) ⟨46, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block55 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨29,2,true⟩,⟨43,1,false⟩,⟨83,1,false⟩],85,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_03Block54 (.nil))
      14 325 0x9b9681913019503eb018f0111020a0f00055501080002e702aa4c0182235f03b108046c4801910c00000004e502f403be01890203bc481113250005150103d701c002ce029e0595028201d20c06010a120007720107680102010006680105018501890401000002810a3b3c03c5447c3c24010a0000001b038804a74c1304ea01de483c302401250005018801d30d0f0180048517018448100401c448601701011000000001a4019405ef04fc0601de3b0d5b360a28000d7101051a0103008103060800010609000761010a4f01810100055c010180040200004901d879049504115b44043856030c00000003a701d603c90601a2067901a76c06120d0c000000019c2a031602955e01ef06a501906c24010c3f00090d01010700810400090101006f02000003066e0402000000005d0201b509402b04060a1a4e310a0559020300002200
      (by decide) ⟨42, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightOnceFiveonlycomponent_03Block56 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,2,true⟩,⟨43,1,false⟩],85,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_03Block53 (.cons rankEightOnceFiveonlycomponent_03Block52 (.nil)))
      16 105 0x3060306002284059d09000a1e01018be09cad0ebbe88d01a29ccdd10301adc40bd91400083f0103060200061b0169020333048506d801b00602ab1306010a050200000306071800051b010d9ac8d111cbbaf31aad9fb70303b6f712ce060300891600170101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block57 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,2,true⟩,⟨43,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 233 0x30602c101d203f2048b019401d201a8562726130006018201080003aa0c05be019b01911103bc510f0d1100056b01b304c202e56c018101d502c401900c0f00055601010702000508010b6201056d019504010000019f01f8018d029f01a8028008010800000003ef01f66b264d6e1101833018301004050e00000003ee018e01ac755101fb02a01806070a3c00076f01080100081a01020081030608000106008100000d000c4901018b0200050801018a040200000600101901750100071901800100092301071501610401000003060700070101050e0103060306070003060700000000000e00
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block58 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,1,true⟩,⟨23,2,false⟩,⟨29,2,true⟩,⟨43,1,false⟩,⟨73,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 251 0x7501019601a00192028a040e4a01910a000000217d21019a0b01f124341840082000057e015101b502fd1b01a624482508000000039701b64556018e53038d0603019301b4250c00000025000e018d01028701f2018d497a0293486c66070a0000004103c101f12f02a123048a123f019901c6130c25000a01010504010306080002a0451d0b038001817f4c6c2202010c00000065049a2701953f4902ac060c046e3661420e000000019103d501b72b02fa037e2401d8370a3c00060101062e010700810004000d30016b02000003066a0402000001c501af5101cf170d05681600060c010106008103060807000c01010003065d040100000800
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block59 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,2,false⟩,⟨23,2,false⟩,⟨29,2,true⟩,⟨43,1,false⟩,⟨73,1,false⟩],135,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 321 0x102008101b90201b84378019d019204ec6305026e01b42004010e0501b50203c70c02de03dd0193100c028068050a0501b302050000030606b401d902c614190288080201da019c3008034b000501900120029304ea12048901a204831a0d00070191010e2101b10202000501e801b0040203000501ca010501c60101060081040008650101a9024d02e301bc4b02a50806020194450a0501a70201f0115b04da081904020201a42c090c0501a3020500007f3b01b403bb2404b9060000004504c003e20b741806046e0f557201020e000000019905b302f501b001ac018406075c000c5c016902cf02fe01c2028a4801a401c606018602a4070c00000002c6018a5005b801be501001c06f520a00000001070081000000000e01b4018101ce04ba03b37e01a202a0010a45000b160108010012010100030601a1040100000900
      (by decide) ⟨67, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block60 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨29,2,true⟩,⟨43,1,false⟩,⟨73,1,false⟩],109,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 200 0x30602000501d701c402fc01f106d63234063402028f0a0f000a01b8010801830187020000030601860402000001d82603a7181f1d200c18190a0000000e4862038b01880501c031080000007175624602c42101c0220236000b3f01572701b101e50102e830424e310a0000000384280603b001863c0a3001aa1e000916011708a2028b2a038801bc52620a010a0f000b1201010600810306080000000a001013017d040103000d01010504010306080001d60301bc676502084a30540c010c13000c0101000100
      (by decide) ⟨54, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block61 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,2,true⟩,⟨43,1,false⟩,⟨73,1,false⟩],75,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_03Block58 (.cons rankEightOnceFiveonlycomponent_03Block60 (.cons rankEightOnceFiveonlycomponent_03Block59 (.nil))))
      19 215 0x51f01060081030005290191010006290190040200052101097a0102008103060806000c4f01870100050e0101860402000000006d02000003066c04020000111166576c240829080000002303d4170676193d13080000003402851f74723916019803013800105c0101a06858477d012748180d0b000541010504010306080001a903e302df03b35702c55101080000000604da6201a7038c0a02303c01a30a00000003c003ce019f02bb03070296010287190a38002201010051024c1a301630181004020218122e06010210054f0203000000001c00
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block62 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,1,true⟩,⟨23,2,false⟩,⟨29,2,true⟩,⟨43,1,false⟩,⟨71,1,false⟩],83,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 216 0x3603a70a701901b30a0842018c040e000501a10104dd3401ab0196171806040248670104180b02100000005403b1019e028e0848194b10050a000000019402a0018702b91e018b0506034b6c180c010e00000001a1018501947f4401910305084c000d56010845016f01000578016e0402000001ba036101ab080321520e0d0a0000001e01901b02aa4a2401844824010a0000002301e1501001c21601f9019f6c180c010c37000e01010504010306080005850180330701d3019c0601080000000105008118000f01010061020000030660040200000c00
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block63 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,2,false⟩,⟨23,2,false⟩,⟨29,2,true⟩,⟨43,1,false⟩,⟨71,1,false⟩],113,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 292 0x306010304000501a301c701000601e001c60402000501d8010702a501bd0401000001bb01f01a01a5039801a4020192225617020c0000002d019802a304ca03df0c3a01e246070a0000005403883801e502930b0201a672090a0000000824088602b5048d55015e486d0a00000001e001d7028c08049f019e019c5448010a0063000e01b10102bf5c02a901f2068f4901cc02d048251000056601050189010f6001064e01b50201bb604b01d4024a019001080501b3026601dd01e30286018001a84801080504000003062600052301ad0100063101ac0402000003af604502ce03d101df03d40c0184010a000000190008060101060200061d010199020300052201980402000001060081030608000107008111000d0101000306018d040100000900
      (by decide) ⟨56, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightOnceFiveonlycomponent_03Block64 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨29,2,true⟩,⟨43,1,false⟩,⟨71,1,false⟩],83,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_03Block63 (.nil))
      16 206 0x10200810306080700053201010600810400052e0107008103000b018b018d010005018b01b201ed01e10191040a181008010a0e00052501061801019403ef6e3402866e029f01c0241e06010c12000d4c010a3401069701de0301fe54030301f429040a0000007502d3028102f8018301990181330301220009510105040103060803000d41010306018304010000019310018c3a018f4501870a02010a00000001887f0298140430100908000000405e01d7536a0a6e2442070a34000e01010071020000030670040200000c00
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block65 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,2,true⟩,⟨43,1,false⟩,⟨71,1,false⟩],73,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_03Block64 (.cons rankEightOnceFiveonlycomponent_03Block62 (.nil)))
      18 168 0x56f140193181d190a08010a0000002932065423240b0d0802266008020102100000000c02029452018c4824596d130a30000801011344016501817f3001e4080202091b303b01010e1100052801061b0105f401b80c0a6101d901c1018003480901a2361c0e15000a0101050401030608000400124001530201ad17080127380f2208054f02030000422b01830401a9171702081d00050101080601010700810400110101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block66 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,1,true⟩,⟨23,2,false⟩,⟨29,2,true⟩,⟨43,1,false⟩,⟨61,1,false⟩],125,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 259 0x1f705b001ac03b4031501f30134030f000501db01e9018c0405bb018201a20202a10800000002d55801de01a60588020248018f020a0000002603bf4e01be0203e901873108000033000e0184010801bc01a702035e0191029f58018802bc3b31010a0501a3020300000604f3039303019a01c43624480a2a0328000616011103a105f12303e1562a243601a235020c1100160183019f04010300075d01b501cf028e01dd6621240602e8010a0f000a010105040103060800018a156e01920a3e780a560f0005260101c23973437901e906486c180c010c0f0007140102f52f3904dc6b0f420f0c010a0d00070b010107008104001501010003060193040100000900
      (by decide) ⟨62, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block67 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,2,true⟩,⟨43,1,false⟩,⟨61,1,false⟩],101,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 150 0x2f8605b240e484702080000005303e601930c663611131218000b160105ee6a6b3e010201eb1702010a00000f000f660175020000030674040200001e019f41270a11096903010a1700074c01018875057b221711490800000001ad018e35111a302623170008370162018901e002017d03696a030a0000003601c4018b4501ea01061a000e010105040103060803000c0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block68 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨29,2,true⟩,⟨43,1,true⟩,⟨61,1,false⟩],187,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      9 205 0x19c019301ba4901d001bc6504020190018f020c1400090101053b01cf040100000502d62603960d029f181908000000065a03b4587153041c000d7901030608030008018601c5020000030601c40402000003a014029f1e3a0c15350190180005110102e01d018f02116f3801c0080c000953012f01a62502d901805401de0b0005240101fd01f701cd0196472a0193018a05020a00000022028801a001da1801d1230120000c29013001b101eb5d01b47501a702a00c010a1000070e010106008103060807000e0101000100
      (by decide) ⟨93, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block69 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨29,2,true⟩,⟨43,1,false⟩,⟨61,1,false⟩],151,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_03Block68 (.nil))
      13 176 0x493502b303b5400c5e6e544e36010c00001100062501e9020200054901e80402000037065501b203d86c02910a01926c180b1500085f0101b10280028f5701be01d35801080e000716010800010700810600174001d7058904f751117202fa0a1a130d000640011b6301db04f02d01cf01a20c0401da01d20501010e1500122601db0401000001c0754567047701f101a47a02a30a1400090101090c01cf0401030005010100030601bb040100000900
      (by decide) ⟨75, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block70 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,2,false⟩,⟨23,2,false⟩,⟨29,2,true⟩,⟨43,1,true⟩,⟨61,1,false⟩],283,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 184 0x29e01fc2c019103e6038001ec1c01da4824010c1400083701cb0100061101ca0402030006480102c30200060801c2040200064e018c0b37068901d202ea01aa7604050a0f00083001806703d20c01a12802ef0402026060481004020102121600070b01010300810400182e010526010306019504c9069c0201c00417039a08000012000d370102b10200060d01b00402000002ab020000030602aa0402000001e9028c4b029701b9080e3b01e3050a22000c0101000100
      (by decide) ⟨141, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block71 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,2,false⟩,⟨23,2,false⟩,⟨29,2,true⟩,⟨43,1,false⟩,⟨61,1,false⟩],151,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_03Block70 (.nil))
      13 289 0x306030600000600056801eb0100066801ea0100086801030601ad776f01d15f02887803e10800000001ff04b41005ad0e02901201800f020a22000824018101b002a70403a3025701b71201910a1000110101050f01cb040100000000029b0900050801029a040300055d010080131601f221019c01e206ad01cb0e010a0000002502cf450602f93001ef01335902019202a0010e2900074a01085f016d4401a301cb2401c75503b248250a0010000e7d0101e9020300054c01e804020000241a02a103f102f501f2018e6605020a1500094b0103960f0806bd06040201c2165d6f0a01020e120007140108000103008106000f2c01db040100006c045706126102e802020190563b0c000000010700811b000d010100030601cf040100000900
      (by decide) ⟨75, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightOnceFiveonlycomponent_03Block72 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,2,true⟩,⟨43,1,false⟩,⟨61,1,false⟩],63,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 231 0x34200f75350c01d8233d0d0a00000e000521010102008104000c2e01040659040100000406040608000406080002c47163250303be0186018701ff029f21001601c1014d02292a3f373e194c4508054902630e2f2a200418790805470205000003062303913b075e01e940070800000002871401eb33010e0201432901d8010c00000001da01e32d0e090b01c401840c010a00000001bd6501940185019305065d000c3501d26101a201bb01d54b1c03a03c490a0000004b04b947018c02a46f3601fc11020a000000030626000e1d01019d27048701f65557474201a80a0a0f00160101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block73 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,2,true⟩,⟨43,1,false⟩,⟨61,1,false⟩],63,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_03Block72 (.cons rankEightOnceFiveonlycomponent_03Block67 (.cons rankEightOnceFiveonlycomponent_03Block66 (.cons rankEightOnceFiveonlycomponent_03Block71 (.cons rankEightOnceFiveonlycomponent_03Block69 (.nil))))))
      17 286 0x2fd019f049e38019c0201c16d04130a00000004d272581908770190051d00070e010501f1010901f701052f01020100057701a40402000077144b01b126780190241e070a000000445301dc01942a02213027093f010c00000001a501a403034e1e104c0d0433000a29010202e1227b01cb26247101af010a00000001b31f3d3901d301ad5e15028e370a20000f01010a019401019704010000027901d63003200802024824084020030210000000028c7101961b292602010800002800061601c901af275154080202350f0424600d0e100005160101b502a95d02917501f501fc03913a1c0a11000501010a0e010106008100050005040103060803000901010811017d02000003067c04020900070101000306650401000000000a00
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block74 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,1,true⟩,⟨23,2,false⟩,⟨29,2,true⟩,⟨43,1,false⟩,⟨59,2,true⟩],111,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 210 0x3953d03de3f04a73415593605018b130c1100051301697908fe7a7667172401a201a30a0e0006010105019d010a4e0101b70401000002bc7765049004420812126b01130005150101b1018601d5049a1c0c0e5e018b1d0c010c0000007f1c018206cc0c282d066f1b01871d18020e2700050101081001114701a7023901e401bc2301a2018501824824010a0501a30203000000007401d501f90d3f791601d908270007170105080105008103060800010700810b0007010100018b02029b01ce1e01851904220308050189020300001700
      (by decide) ⟨55, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block75 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨29,2,true⟩,⟨43,1,false⟩,⟨59,2,true⟩],173,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 214 0x306020008019e01028b0401000001821103b206a11d77029e37081300077001092a01fb0100062a01fa0402030006590102bc03874c011f01b83c0407020a0e0006010106018301eb020200054b01ea04020000019602a80494018d0c0192582c06070a1500051a014c01a313028d4a6e5c06010302246c483c0a0102121500085f010901010b3f01dd040100005c584a434a04f32401a312039e12130007160170018e01a44701c36e6004f6781101010c11000509010107008100000600080c0101bd040104000609010306080300060101000100
      (by decide) ⟨86, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block76 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨29,2,true⟩,⟨43,1,false⟩,⟨59,2,true⟩],111,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_03Block75 (.nil))
      13 174 0x54a018a028604c106018d0181376b01d803b10a1100062901062101970100060801960402000501820103060306040007010109390102ef040100000306008001924101c35c01930702bd620801da01d81b0005310155018a018501940b0381029d6f180d0a1000071e01030608000802018e0e38049102d101fd038b01840c010c170008120107008103000a0101050f01fb0100060f01fa04020000000001ad020000030601ac040200001400
      (by decide) ⟨55, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block77 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,2,true⟩,⟨43,1,false⟩,⟨59,2,true⟩],65,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 152 0x2892b04a8041d5c02b7010800000001c115313d06b73b5101cd12010a1f000b5b0105a03d7b0701da671b6c048101a2510f00073f01040608000102008108000a320161020100000e3b01da1901e00e2e0c244901e9130c000000019c240b5f019b3904a376363501010c28000d2c01530201000003060700061801038849232409040202036a217935060202101200140101000100
      (by decide) ⟨32, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block78 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,2,true⟩,⟨43,1,false⟩,⟨59,4,false⟩],61,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 61 0x3010005330101ad02010000018b08000c0e010181020104001028016f02010000040600800900080f015302010000030607001a010100030607000500
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block79 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,2,true⟩,⟨43,1,false⟩],61,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_03Block73 (.cons rankEightOnceFiveonlycomponent_03Block65 (.cons rankEightOnceFiveonlycomponent_03Block61 (.cons rankEightOnceFiveonlycomponent_03Block57 (.cons rankEightOnceFiveonlycomponent_03Block56 (.cons rankEightOnceFiveonlycomponent_03Block55 (.nil)))))))
      27 123 0x30601030400077b010504010306080002e7660503a40603bb02a14e6c371200051201ce07d004e8061f018f2a5b1d0c0005140102be04e9018c0181540199028f08040f0005250145029a01de03c50a0242018a08050a00000001d902cd05f501b6257b01f42b01010a22000f1301010700810400270101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightOnceFiveonlycomponent_03Block80 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨29,2,true⟩,⟨43,1,false⟩,⟨53,1,false⟩],73,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 256 0x365402bb7301b501951f22020c00062701fb01a026122e1a1806046e0d06356c1e0710000000019602ec051a021a01891d60210005100101c25a01ae6a7f4b4e06040b000501cd013e01a601eb247e0301853524600c010c10000d320106ac03fe02bd01e701e001ff018e2f24060a030c1400070a01074c0107008103000501010b5301710401000001db2e50243512790d00050d01331b040201019b5a25080000000b6a0201b71b1e1c13220218000e4d0101fd2901b65f01a502ef1101900c070f00093001050401040608002f04a401ee01d801bf2c06000000018d01be02ed028f7a01c40902bb09010a2300180101005f02000004065e040200000c00
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block81 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,2,true⟩,⟨43,1,true⟩,⟨53,1,false⟩],163,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 104 0x237c02a6010a19531305020a00000063124d295f1901903118000822016c19018d3954018e761a02010a0000000a01d901b5484b0706091a00071f010f19011116500701d63a33010900071b0105040103060800106c7004a502a702886b020810001a0101000100
      (by decide) ⟨81, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block82 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,2,true⟩,⟨43,1,false⟩,⟨53,1,false⟩],135,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_03Block81 (.nil))
      13 130 0x19e01be41018e0702bf6a2f09019c0601110006620102970703a201ef2c3601e407080d00062401b701b640018f5e01d7373006010a0e00082101090101054001bd0100064001bc0402030005010105040103060800585f4024434702a002244822030c12000d0101050f01b104010000000001a3020000030601a2040200001400
      (by decide) ⟨67, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block83 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,1,true⟩,⟨23,2,false⟩,⟨29,2,true⟩,⟨43,1,true⟩,⟨53,1,false⟩],229,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      9 107 0x85b0100000200084b010289040100000c029901c901d3243501a301ae06011500064c01071701f90100061701f80402000001070081090006110101f3020000030601f204020b0005010105040103060800028c03ee1a2b019d01c601b102dc030d0a1500120101000100
      (by decide) ⟨114, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block84 : (⟨[⟨3,1,true⟩,⟨5,3,true⟩,⟨17,1,true⟩,⟨23,2,false⟩,⟨29,2,true⟩,⟨43,1,false⟩,⟨53,1,false⟩],177,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 130 0x3701f93b1201f901d23c01811a01e00a00000001d0028d01a503612c6c01b00420000659010b380101060081030608070006010109200101c304010000000001ee01dd01bc02c012177f0605021600073201050401030608001a302401b53848018001e60210000715016001a103bc2301fe47019902d609010a1000140101000100
      (by decide) ⟨88, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block85 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,1,true⟩,⟨23,2,false⟩,⟨29,2,true⟩,⟨43,1,false⟩,⟨53,1,false⟩],135,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_03Block84 (.cons rankEightOnceFiveonlycomponent_03Block83 (.nil)))
      14 188 0x4ab02d6106d02a002ee019c6c36010a10000a6201b50100066201b4010006018e010556019d0401000001d501ef5e01d001886402ce02940c010a00000002c702cc018c02ea6a0e4825080000002900055c01b301f901bb05fc01b547170902030a0000000105008116000b2c01970100062c0196040200003c5a01a8038f01dc0901890201a86c0a030c170007010106200102850200050f0102840200060f0101e5020300050c01e40402030005010100030601b1040100000900
      (by decide) ⟨67, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block86 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨29,2,true⟩,⟨43,1,true⟩,⟨53,1,false⟩],341,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 209 0x306020009019001d50100056901bb01e604da01af2a08018e3315010a00000002df01ec03f801c4045010011e00086101221f02ad01c203dd4274160a030a00000011000b1d01083e01af0100062701ae0100062701010600810400072701a3040100000107008109000517018502020005120184040203000e5c01039304010005000946016f029b256c018f04903c5445040a0e000b010108390102f7020300052601f60402000001b903d864019406093f01d9632d0a1400070a01080100070d01030602ed04010600070101000100
      (by decide) ⟨170, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block87 : (⟨[⟨3,1,true⟩,⟨5,3,true⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨29,2,true⟩,⟨43,1,false⟩,⟨53,1,false⟩],239,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 160 0x2bf0200060f01be04020300054f01ad0100064f01ac040200006d038101c740580601d649100006250101c13403881e01800c2501f704010e00063d0106018d213d7701cf2d02c50b000538010d3c010291020300053701900402000002bc01940301f9106c360248490a0000001600092401081c01070101080c010283040104000501010504010306080002493001ed4d15480610030a10000c0101000100
      (by decide) ⟨119, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightOnceFiveonlycomponent_03Block88 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,2,false⟩,⟨23,2,false⟩,⟨29,2,true⟩,⟨43,1,false⟩,⟨53,1,false⟩],417,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 189 0x30617ad0600121e010d9d040104000614010f9b0200085f010a4b010a930401040006240103060bd10400063f01381902e702e0612202fe3440018060010c1100071f0108130109d1020300051001d00402030006010106380109870401000003060306078a06ce2863251301bd1602010a0000001b000c210108b7020005210108b6040200000000030607c104010e000b01010006ff020000030606fe0403c102018c01a601be0195122c3401a107490a0503bb020500002500
      (by decide) ⟨208, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block89 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,2,false⟩,⟨23,2,false⟩,⟨29,2,true⟩,⟨43,1,false⟩,⟨53,1,false⟩],239,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_03Block88 (.nil))
      13 132 0x30600800400051501d30401000003060700063b0104970200060d019604020000049b0700050801049a040300050b01050f01e9020200050a01e804020300070c01d504010300094b01c504010300083f01080022019207666401c7019d6e0a010a100005120101f83302d9662f01ab0c01f5080d001a010100030603a1040100000900
      (by decide) ⟨119, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block90 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨29,2,true⟩,⟨43,1,false⟩,⟨53,1,false⟩],135,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_03Block85 (.cons rankEightOnceFiveonlycomponent_03Block82 (.nil)))
      12 37 0x1110010e0e01060101050401030608002701dc019d02360b613302020a1100160101000100
      (by decide) ⟨67, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block91 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,2,true⟩,⟨43,1,false⟩,⟨53,1,false⟩],73,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_03Block80 (.nil))
      14 122 0x2a3e170f020d176b010b00053f0114262f0801256b0208000575010f6101085b01635b187102610401080000003f19143606380501c506010a000000110328028536270c020148246d0c29000b3101010600811b3001a0038002d001ab018717262f480a0c16000801010504010306080300100101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block92 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,2,true⟩,⟨43,1,false⟩],55,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_03Block79 (.cons rankEightOnceFiveonlycomponent_03Block78 (.cons rankEightOnceFiveonlycomponent_03Block77 (.cons rankEightOnceFiveonlycomponent_03Block76 (.cons rankEightOnceFiveonlycomponent_03Block74 (.nil))))))
      21 143 0x3d019b3d236f01d824180604022448180b1300065601140e0105040103060803000b36010181020602d401bd180604262e160423020c057f020300006e120f2a01e3371323240c0438019c040102102b000a01010534016f0225396a40520543019108056d021066140b5601a00a02246a02010c05040000000041020100270005040103060700000000000800
      (by decide) ⟨27, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block93 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨17,2,false⟩,⟨23,2,false⟩,⟨29,2,true⟩,⟨43,1,false⟩,⟨47,1,false⟩],121,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 182 0x103008101b70600061b01b6040200000000070005019a0108018a01a90202000501a701a80402000006060d02c7733c3602b80a100005560124035101a90e14020901893009580c000000028e02f329492f01e102eb0193150d0a22000d58016b02cf01a70604026c48241f290a19020e110005240103dd01f7533401ca20296b22030a00000001d4019e3a17039d018202a6051e000a1601010300810005000504010406080300140101000406019b040100000900
      (by decide) ⟨60, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block94 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨29,2,true⟩,⟨43,1,false⟩,⟨47,1,false⟩],87,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 178 0x1896e5f222469512b08000000680d6501ad25504a3c160007330186640926472301d80800054d01018e1126110197140203080b000b71014c046a045f7501983e02010a00000001d1072c1c04140603014a010c770a01021021000725011f4301bd01a21f3b01ea01080000002e048b430c161501ad3f632f06020c1e0011470136296201e901996e0d296c3501010c0f000b01010c0f016704010004000c0c010801010504010306080300060101000100
      (by decide) ⟨43, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block95 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,1,true⟩,⟨23,2,false⟩,⟨29,2,true⟩,⟨43,1,true⟩,⟨47,1,false⟩],495,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 238 0x30602857f02bf028544350e1c086a02010c12000b440106930401000004d3018d4930029965370282200e02010c1700051a010c02a7760190028e1260200806590929018710011015000d0101070a01f5010008019b01059b04010400077201fb0100062a01fa0402000002ef019e01bd606040591f04024a3f39010e170005270101030081000004e50800064801e4040200004a03de01281f01f001bb1d018c050a00000017000b3401d1040100004f01941d019e028904256308010a000000160008130104c9020300050e01c80402000000000700070a01b70100060a010306048304010600070101000100
      (by decide) ⟨247, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightOnceFiveonlycomponent_03Block96 : (⟨[⟨3,1,true⟩,⟨5,3,true⟩,⟨17,1,true⟩,⟨23,2,false⟩,⟨29,2,true⟩,⟨43,1,false⟩,⟨47,1,false⟩],303,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 113 0x306010600810600060c0103ad040104000a2d01010700810400060101052e01e9040100003e02bd4546019d5f01902510000a0c01030608030009350102df020000030602de0402000002a701b0080b040950610818000514014902dd2001a00c1001c1018b0c010a0f00140101000100
      (by decide) ⟨151, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block97 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,2,true⟩,⟨43,1,false⟩,⟨47,1,false⟩],197,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 215 0x3060200054901810100050f01038004020400052701df0100062701de01000501a101fa6601940187774801840d08000d00050182010700810300054e01c90100064e01c8040203000b5001af04010300070c01bf04010300093a01a704010300097101066d01d8151059330506000a720102990203000510019804020004000b430102850401000001f30800060f01f204020000000001db020000030601da0402000001a53423180604020a1a0c180d1403180604010101142a0008010105040103060800029f01ab1f182e07060d00100101000100
      (by decide) ⟨98, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block98 : (⟨[⟨3,1,true⟩,⟨5,3,true⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨29,2,true⟩,⟨43,1,false⟩,⟨47,1,false⟩],541,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 220 0x30603064e03983301c201fb03c404010811000d01860108f50200053a0108f4040200000a37028f200c02027b261f3044040444011000000001d302360a01b203a01a4802a0490a0000002d00076201f70100066201f60402000001ae02bb1b1201c90190283305310a00000003b53b761554672f1d01b8042300081301028613731a3f2d74332d610b000c4801092301f501000642010306020006110106b9020000030606b804020b00081f0105c70401000006e30b1a08302a664804150a1200050101061201030604db04010000030600800c00050101000100
      (by decide) ⟨270, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block99 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨29,2,true⟩,⟨43,1,false⟩,⟨47,1,false⟩],197,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_03Block98 (.nil))
      16 255 0xa01010a01e90101c8c1020400052101c8c00464a9050005210164a004040400080a010a01850101c6ed0463c3060005230163b6040304000851010649013edf02000521013ede041fb305000521011faf0404000003060306008000000000418b1200051701418a0420d1020100030620c5040400001fbf021300050c01be04020300081d011f9d0200063e011e8102000550011e80040204000a210119890401000001cf01811b7c01a91f14041c2a02010c0017000a460115b504010400083a0114e3040100000600082a010de302000003060de204360601f44001b50e4008182806030c050100030606f104042200070101000306049d040100000900
      (by decide) ⟨98, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block100 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,2,true⟩,⟨43,1,false⟩,⟨47,1,false⟩],87,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_03Block94 (.cons rankEightOnceFiveonlycomponent_03Block93 (.nil)))
      15 117 0x3e902260d1e1b1601830a00066301029201924601b4371b1d460b0008260102d45136110106063e61510101a136180202101300120e0105040104060803000f3c0101810401000033103b1b0624036306011000061201015f2b01b4247f3501a224130a0d00160101000406790401000000000a00
      (by decide) ⟨43, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block101 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,2,true⟩,⟨43,1,false⟩],49,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_03Block92 (.cons rankEightOnceFiveonlycomponent_03Block91 (.cons rankEightOnceFiveonlycomponent_03Block90 (.cons rankEightOnceFiveonlycomponent_03Block89 (.cons rankEightOnceFiveonlycomponent_03Block87 (.cons rankEightOnceFiveonlycomponent_03Block86 (.nil)))))))
      20 209 0x306008000000600052401ad0401000003060700054001e90100064a01e8040203000633010481020005390104800200053901a005ca7f024404160e24091b250c000000028e391f666c06db061a00093101092701d3020200050e01d204020000010500810900051401c5040100000107008100000b00080c0103a10200080c01030602d5040100000800050f01ef0100060f01ee0100060f0101870200000306018604020000000049020201800133580701010805470227270a4215030113053010090c054302052f00050101000100
      (by decide) ⟨24, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block102 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,2,true⟩,⟨43,1,false⟩],45,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_03Block101 (.cons rankEightOnceFiveonlycomponent_03Block100 (.cons rankEightOnceFiveonlycomponent_03Block99 (.cons rankEightOnceFiveonlycomponent_03Block97 (.cons rankEightOnceFiveonlycomponent_03Block96 (.cons rankEightOnceFiveonlycomponent_03Block95 (.nil)))))))
      20 145 0x3060080040006250107b904010400050701cd020200051601cc040203000556010600000000050008480106a9040100000306000005c50c00062b0105540101da01a3422801be3022230289050a0f00090101061101059f0200052901059e02000a290103ef04010400081d0102af0200081c0101c5020000030601c404020b00060b0103065704010500050101000100
      (by decide) ⟨22, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block103 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,4,true⟩,⟨61,1,false⟩],69,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 54 0x90c010700810004000b1c01030602000c1a0103060203000814010501000c1e01070a01010100080a01010300810400110101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightOnceFiveonlycomponent_03Block104 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,4,true⟩,⟨53,1,false⟩],73,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 66 0x60f016102010000010507000a1b01073e010c0c0109300107008103000e3301030602000716010300810004000504010c10010105008103060807000e0101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block105 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,4,true⟩,⟨53,1,false⟩],69,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_03Block104 (.nil))
      14 47 0x306000300080f01000000005902010008000d08011221014d02010300080f010105008103060807000e0101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block106 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨29,4,true⟩,⟨53,1,false⟩,⟨61,1,false⟩],71,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 40 0x60a0101070200091001063f01050081030032010105040103060800010600810800110101000100
      (by decide) ⟨35, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block107 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,4,true⟩,⟨53,1,false⟩,⟨61,1,false⟩],63,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_03Block106 (.nil))
      16 86 0x9290181020103000621010a2d016f020103000b0101083301060100060c0103060800010700810800050101071701690201030008120100005d02010500071401010500810005000504010406080300060101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block108 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,4,true⟩,⟨53,1,false⟩,⟨59,1,false⟩],61,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 53 0x306008073020107000b15010b01010a43010801002401010814010103008104060800010700810c00070101050401030607000400
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block109 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,4,true⟩,⟨53,1,false⟩],55,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_03Block108 (.cons rankEightOnceFiveonlycomponent_03Block107 (.cons rankEightOnceFiveonlycomponent_03Block105 (.nil))))
      16 57 0x306008004001215015302010300080a01030602000a180101050081000003060800010300810e000d010105040104060703000a0101000100
      (by decide) ⟨27, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block110 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,4,true⟩,⟨47,1,false⟩,⟨73,1,false⟩],75,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 76 0xd1101010502000c1701087501052f010c53010936010601000f3601141f01072f01010500810400061f01010702000613010b1a0101060081000000070005040103060803000a0101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block111 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨29,4,true⟩,⟨47,1,false⟩,⟨71,1,false⟩],73,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 55 0x2000d1601063b010500810000010707000c350153020103000e0101080801050101050401030608000101008108000f0101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightOnceFiveonlycomponent_03Block112 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,4,true⟩,⟨47,1,false⟩],73,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_03Block110 (.nil))
      14 66 0x3060306020061020109000c2d010501010745015302010300062801123601061c0108010009010108060101030081000000070005040103060703000e0101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block113 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,4,true⟩,⟨47,1,false⟩],69,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_03Block112 (.cons rankEightOnceFiveonlycomponent_03Block111 (.nil)))
      15 65 0x20005080183010006530101c04a07db1c6b01f601f201080d001001010606010000000003060800010700810c001301010a0d015d02010300090101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block114 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨29,4,true⟩,⟨47,1,false⟩,⟨61,1,false⟩],85,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 60 0x10500810005000539010d2501082f016502010300090101131d01000003060800010100810a00060101091001010600810306080700080101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block115 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,4,true⟩,⟨47,1,false⟩,⟨61,1,false⟩],63,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_03Block114 (.nil))
      13 68 0x91401b902010000030607000a0101132501030603060800010600810a000534018b0201000001050700112e010504010406080300131001010700810400150101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block116 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,4,true⟩,⟨47,1,false⟩,⟨59,1,false⟩],61,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 61 0x3060080019d020108000d210183020100000306008003060b00162e0107008103000628011e0101100a01010500810400140101050401030607000400
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block117 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,4,true⟩,⟨47,1,false⟩,⟨53,1,false⟩],107,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 28 0x601012c2f017d020103001501010504010306080300100101000100
      (by decide) ⟨53, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block118 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨29,4,true⟩,⟨47,1,false⟩,⟨53,1,false⟩],107,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 59 0x62b0102cd020104000f43011130018003060080050009510102008103000e280110170114010105040103060803001201010001a5020100000700
      (by decide) ⟨53, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block119 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,4,true⟩,⟨47,1,false⟩,⟨53,1,false⟩],63,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 43 0x606010106008104001337010107008104000a0d0151020103000b010105040103060803002e0101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightOnceFiveonlycomponent_03Block120 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,4,true⟩,⟨47,1,false⟩],55,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_03Block116 (.cons rankEightOnceFiveonlycomponent_03Block115 (.cons rankEightOnceFiveonlycomponent_03Block113 (.nil))))
      17 69 0x306008077020107000c130167020100000306000009000f1b0103060803000713010619010b2201010500810000010700810a0005010105040104060703000a0101000100
      (by decide) ⟨27, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block121 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,4,true⟩],49,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_03Block109 (.cons rankEightOnceFiveonlycomponent_03Block103 (.nil)))
      17 121 0xfebf59f0fc08dfdaf10d6d9eaed11eda5d8ab0df3e698b90b86aacd9b1096b5facb078ceb8da9080dedf11d890603008931000604010600030600800007000f3e0101070081000000070005040104060703000520010284efd5ab01cef4cde902099de919cd06030089040606000406061b000e0101000100
      (by decide) ⟨24, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block122 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,4,true⟩,⟨43,1,false⟩,⟨83,1,false⟩],85,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 68 0x923018102010300051b010301000a57016f01000e250101060200050c010f300169020103001027015d02010300070101050401030608000105008108000f0101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block123 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨29,4,true⟩,⟨43,1,false⟩,⟨73,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 45 0xa2901093e011317016b02010300060a010107008104001a010105040103060800010600810800110101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block124 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,4,true⟩,⟨43,1,false⟩,⟨73,1,false⟩],75,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_03Block123 (.nil))
      15 82 0xf3801a301000616010306010504000634010a0c010306020005160187020103000501010d17010106008104000717010c1601030608000000010700810a000b0101006d0200060701510201000000000700
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block125 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨29,4,true⟩,⟨43,1,false⟩,⟨71,1,false⟩],83,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 48 0x61d011f23010105008104001a0101050401061601030600000107008100000000010600810306081300100101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block126 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,4,true⟩,⟨43,1,false⟩,⟨71,1,false⟩],73,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_03Block125 (.nil))
      13 69 0x30603060400092e01030602000e5401080601018f0201000500050401030608000400092c0185020103001101010c1b015302010300080c010105008104000b0101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block127 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,4,true⟩,⟨43,1,false⟩],69,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_03Block126 (.cons rankEightOnceFiveonlycomponent_03Block124 (.cons rankEightOnceFiveonlycomponent_03Block122 (.nil))))
      20 79 0x3060306020003060800050f010616010714010623010200810000000600050401030607030014320101abf2b8d890a902b0e5859befeb01fc88bc80dfc70308ef02d2060300891e001f0101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightOnceFiveonlycomponent_03Block128 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨29,4,true⟩,⟨43,1,false⟩,⟨61,1,false⟩],151,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 41 0xb0d01030602001c330106008103000f2101bd020103001301010a0e01010700810400090101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block129 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨29,4,true⟩,⟨43,1,false⟩,⟨61,1,false⟩],101,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 62 0x306008003060807000a1c010100810300071201950201000005001a1d017d020103001029010f1201071a010f16010106008103060807000e0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block130 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,4,true⟩,⟨43,1,false⟩,⟨61,1,false⟩],63,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_03Block129 (.cons rankEightOnceFiveonlycomponent_03Block128 (.nil)))
      13 70 0x30600800400075101008002001a0101070d010801000a3e010406040608000406080001070c00142b0105040103060800000001070800080a01010600810400110101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block131 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,4,true⟩,⟨43,1,false⟩,⟨59,1,false⟩],61,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 72 0x7040180030603000814010636018b01000e3f010105008104001c4001040600800000010700810a0006090153020103000901010504010306080300230101050401030607000400
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block132 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,4,true⟩,⟨43,1,false⟩,⟨53,1,false⟩],135,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 62 0x3060080030606000b1801b3020100000306030609000e120101ad020104001a01010d10010b180105040103060800010600810306080b00140101000100
      (by decide) ⟨67, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block133 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨29,4,true⟩,⟨43,1,false⟩,⟨53,1,false⟩],241,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 53 0x7040180030600000500091001fd0201000005000b2f01db0100092f01182801030603060400080c01028702010400170101000100
      (by decide) ⟨120, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block134 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,4,true⟩,⟨43,1,false⟩,⟨53,1,false⟩],73,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 65 0x106008173020107000b47010500810406080600053f010e11015f020103000e170103060200092001111e01010600810005000504010306080300100101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block135 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,4,true⟩,⟨43,1,false⟩],55,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_03Block131 (.cons rankEightOnceFiveonlycomponent_03Block130 (.cons rankEightOnceFiveonlycomponent_03Block127 (.nil))))
      18 80 0x60c010181020100000306008000006d02010f000d01010b380167020103000815015b02010300070c01070100091a01090e01030603060800010500810a0011010105040104060703000a0101000100
      (by decide) ⟨27, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightOnceFiveonlycomponent_03Block136 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨29,4,true⟩,⟨43,1,false⟩,⟨47,1,false⟩],87,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 73 0x40600800400060a01092e01070081000400071e01071c019d020103000a2e0104060800010600810800070a01830201030006120101a039543b6401cc01b13d080c00150101000100
      (by decide) ⟨43, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block137 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,4,true⟩,⟨43,1,false⟩,⟨47,1,false⟩],197,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 51 0x30600800400191e01c502010300140101062201028902000a120101dd0201000001d902010000030600801000050101000100
      (by decide) ⟨98, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block138 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,4,true⟩,⟨43,1,false⟩,⟨47,1,false⟩],87,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_03Block137 (.nil))
      13 73 0x1cef04000508011cee04020400083f010eeb020104000d1f010004eb02010000000009000f21010a1d0104c502010000030608000b130103060080030600800800270101000100
      (by decide) ⟨43, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block139 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,4,true⟩,⟨43,1,false⟩],49,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_03Block135 (.cons rankEightOnceFiveonlycomponent_03Block134 (.cons rankEightOnceFiveonlycomponent_03Block132 (.cons rankEightOnceFiveonlycomponent_03Block133 (.nil)))))
      17 96 0x7a10200072201112b0103a902010400052301f10100062901008003060080010300810a00090101092401e70201000001c502010000030608000000010700810000010600811b00080c0101b30200070e010609014902010300050101000100
      (by decide) ⟨24, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block140 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,4,true⟩,⟨43,1,false⟩],45,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_03Block139 (.cons rankEightOnceFiveonlycomponent_03Block138 (.cons rankEightOnceFiveonlycomponent_03Block136 (.nil))))
      16 29 0x1a23010106008104000521011d01010504010306080300110101000100
      (by decide) ⟨22, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block141 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,4,false⟩],43,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_03Block140 (.cons rankEightOnceFiveonlycomponent_03Block121 (.cons rankEightOnceFiveonlycomponent_03Block120 (.cons rankEightOnceFiveonlycomponent_03Block119 (.cons rankEightOnceFiveonlycomponent_03Block118 (.cons rankEightOnceFiveonlycomponent_03Block117 (.nil)))))))
      24 120 0x3abe9fee902f6b2c1c56ba7b09303abdfdde702f6a8a0c301a0a1a7ab04969192a36ae9ea870801ddce09820381060300890306050003060080030600803e0006160102c93403cf08507a6e0850019808010c100017010105040103060800010600810800080c0101850201040017010100030605000500
      (by decide) ⟨21, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block142 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨29,2,true⟩,⟨41,1,false⟩,⟨97,1,false⟩],103,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 219 0x2aa5f01ae01dc01d42c440a61020a000000110101a002d31302b101cb02f60800000002ee0303f202a1136c01d20105300005100102cc6d0364645c018a5812010a0000002901927702bb01d7390c051b0009019501061501f12e01d9028503bb720601d824250a001000066c0100000003000b4a01028701ce6e01bd02b901fb6c04018b01920a0000000596039d01fd01f12b02b20601a20c6c360127000617011d5602a401d35602d305881225028d0c070c1200050101070a0107008103000615010102008100000007000504010306080300080101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block143 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,2,false⟩,⟨23,2,false⟩,⟨29,2,true⟩,⟨41,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 391 0x4ca038401933f25085e4e019002c30110000601850189275f039701ad01ac0c03a404090a00000004a47e01cd01b702de04d12e74241321000501b901f204b4018808019203ac01f802c3050f000502930103b303f6029903c65e02877f6c2a060610000f01e201029d3c06b302fb01900d02b768029c5741110005150104c101d503ff0403b160180c3102fa05100005019b01069d01b35f02e205d146150508050a0f000701010606010913010701bb017f04010004000901bc0105019401020000030676040200004725028a1503ca2901a018018e031800056f019101b034018330010f0401943006261c17010110000000080291038701d00601b610122e3206070c00000001e619019a1901bf02e54b48018609013b0005120142028f155a01b9274818481404010c0f000d47011302c71e018303b45401f00804010a00000001071400062401771302b101e86801843a01e660790a000000001300050401030608000102008108000f0101006702484a01ae02970878183b09050a0565020300001600
      (by decide) ⟨49, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightOnceFiveonlycomponent_03Block144 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨29,2,true⟩,⟨41,1,false⟩,⟨89,2,true⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 178 0x306008003060306080009018801870201000001050081000073025301b401d901c62a01bf01b40c4b2d0c010c0502000006b2019701c61b0135141909010a3100076701000001cc01857903018a05c3014823020a11000f5e016d0201c941381e466601b401f804010a050212000519018001ff684002ba1201be01ed29010a0f0009290101b8037f06e05002019701f201010a000000001300050401030608000107008108000f0101005f020100000600
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block145 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,2,true⟩,⟨41,1,false⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_03Block143 (.cons rankEightOnceFiveonlycomponent_03Block142 (.nil)))
      16 179 0x528018202ff019f25028702c502ba0a0800000001c902f510261521180606010a1e00091a010106008104000501010504010306080004000c3f0103067b0201000075021d01bc03d5048202b003224a01b4250a0502000002b6a0aaf9608991f76b8bccc10323af05be2f000e4e01030601c2add58335bca2ef01aa838ccb0301bef00ca21600092a013d91f24eca0500070e0102b1d9bc01afdb0700070e0136f789f606cad9060300890b000b0101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block146 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,2,false⟩,⟨23,2,false⟩,⟨29,2,true⟩,⟨41,1,false⟩,⟨83,1,false⟩],125,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 289 0x3060103040007029201ab0203f4294401a6028d6801fa26180d0a0501a70239614b04bb724202cc018801d86d0a0504000006fa1201dd01b91302dd018301a86c01c60c0501010e3e000743015403cc4b0488038002823b7f24010a0f000701b2010601ac010d01c201a30401000001a65a07dc3b01cf01490d17010a13000501a90108000e03e3018201911101d4113b305f0111000565011501e001b5345a03fa040298080d00052e013c02a94f2a01910f03c418067248246b020e1200093e0105ec018402e801bd760201a00701010a000000019803c91f1b07d8483f1b30070a00000014049501ef371801c13b6c01b80404010c35000701010508010601000610010103008103060800010700810c000f01010003060195040100000900
      (by decide) ⟨62, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block147 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨29,2,true⟩,⟨41,1,false⟩,⟨83,1,false⟩],103,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 230 0x2c202b55501826802bd020b08000000028603a84905666c028f0d04010a000000029e4701e401f72902fd1f01a4363730000a01bf013201a223506f04b76c03b0018c050a00000003fd018e01b53704ac1201ef1f2a200005019401750a09c30104a706020a01d85a11020f000c69010106008104000c15017f02000003067e0402000a000572010e5a017504010000201e7602a2114c242e1a2301010c00000001c73a02a958164e0401080000004e4457212d09412b362c0a6d0c31000b1801485f5e018b07029b2748180d0a0d000e010105040103060800010700810800110101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block148 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨29,2,true⟩,⟨41,1,false⟩,⟨83,1,false⟩],85,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 265 0x701bb01973d01b21a2102b201d306018c702302100005019c010f01b401020801de02df687c01db02080000004b04d8153d4501d6027e1e300c1c00056b01029101a802d43d7a690301b7240d0005130102c93302ec01ad3001bb26019901010a10000d46016603917401f101c9442a48220c000501820107077701da0285038e01c602f40d0006018d0101cb02c403f70b02952101a001d901d401ca12010c15000d2f0102ae01dd0e068b03cd0d16010c070e00105901010700810400090101073d016502000003066404020000770e3701ae4a0301b4180a030a00001a00092601590201000002bf029b196d5901be1d0906010a13000601010504010306080300060101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block149 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,2,true⟩,⟨41,1,false⟩,⟨83,1,false⟩],85,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_03Block148 (.cons rankEightOnceFiveonlycomponent_03Block147 (.cons rankEightOnceFiveonlycomponent_03Block146 (.nil))))
      15 154 0x2860c01db02a82201c001b42004010a00000077350197047e03cf431c00061001af07af01a101ba2b30060108000000028001e10103c001f201e201b4018f0185310a22000d480102c55202e301a50401b101870703030a000000526e05894303a90482136d1e070a21000a01010908010105008103060807000d010106180103067d0401000000006702000003066604021200050101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block150 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,2,false⟩,⟨23,2,false⟩,⟨29,2,true⟩,⟨41,1,false⟩,⟨79,1,false⟩],109,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 205 0x3060306020002eb03e401860b5101dc039e0401d8485e3101010e000000078302da018e02fa01aa7201d603082d000564010401000625010600810300051d01b5020200054f01b404020000030603060102008100000f00075101a902059d018418487f01bf720b3d2466070c0501a70202fb02ed03fd120657615b250606010c05042800113e01a304010004000504010306080001050081000900052401018b0267038f4501a201ca461a0606010a0501890203001700050401030607000000000003060187040100001000
      (by decide) ⟨54, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block151 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨29,2,true⟩,⟨41,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 144 0x30602000a018e0101050200083001074501937901ff01b802851601b3090603b003010c1200060101074301010700810400083c016d021903874d018c01bc16019c1f23010a0502130006210101d802a17d03f801e5028c7d01bd080f000c23010b0e015f020103000d0101050401030608000e3e02f401b203ba0d01c50c01060a1300160101050401030607000400
      (by decide) ⟨40, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightOnceFiveonlycomponent_03Block152 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,2,true⟩,⟨41,1,false⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_03Block149 (.cons rankEightOnceFiveonlycomponent_03Block145 (.cons rankEightOnceFiveonlycomponent_03Block144 (.nil))))
      16 50 0x1020081000500063a010d1a0101050081000500050401030608000107008108001101010504010306070300080101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block153 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,1,true⟩,⟨23,2,false⟩,⟨29,2,true⟩,⟨41,1,false⟩,⟨73,1,false⟩],87,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 219 0x1ed02ac1f1c1c01bc01cc0404050a000000580801e201df02d603b00c0108000000010700812600082801430e01fd02c80186019f6e48018c0301010c00000002ff1d018c038a02ce030620000801010908010106008103060807000f410179010005018a0178040200003104112542028401881808024a018e01020e00000001880401ce04846f08010601a53601d7020c2c000e0101050401030608000601cc01d446016c0c0401a401d8240c06010e000000058e2a1e362a01cb01b206030201a002a9120a0e2e001601010069020000030668040200000c00
      (by decide) ⟨43, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block154 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨29,2,true⟩,⟨41,1,false⟩,⟨73,1,false⟩],123,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 311 0x1987b715301ff0c0403c37b0c000802ae012101d81a02b14802ab04d2240c04026c6c660502101500050296010708010200810300055d01a5022602890c14048c01c00501a848010a0501a30203000004dc04f301c201bd0103dd062400096c01059b03c926018601a4028c01fd4736240c0401d602026c5a0c04010101161e000801010a0193019f0202000501bc019e04020300052a01ce221a2e6b01b602863b1b0d0a00000001d06301cb5703ba02cd0201a236011f00095a010504010306080001b15e01b903e702055d5c03020a00000055018c02ca01f901a51e044a6c2301010c00000003865e019801d8602807020835000918010501c10c02c50603b40190483b0e0a0f0009230101e447030184029847019803aa0401da24250c000000010700811a001301010003060191040100000900
      (by decide) ⟨61, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block155 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,2,false⟩,⟨23,2,false⟩,⟨29,2,true⟩,⟨41,1,false⟩,⟨73,1,false⟩],157,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 297 0x306010300810600074d01eb01000501c0010602ab02fa029703dd041a03c601ca029c010113000501e50101b83c01bb02dc1b04ec470192029c0510000849010901a805e702f13a0203d4040e010a0f000816010600810300135d01dd0401000004a24a05d201ec02d93e0c02c3610d0a15000e3a01d704010000476c3a02e92c04da0239336c303d0c0000006b17028e7905e90501be025802a9250010018c0105019301cf0401000003bb1901c0039037130102110181484701010e000000018437018b05bb01f6046b0301cc0d0a00000001ac1a01d4211619028b01d34d6001c0010c40000b3801554503b201995302fa049a01ef0d250f00081d01030608000288039101e9038f01991801c07a0182010a16001201010001c5020000030601c4040200000e00
      (by decide) ⟨78, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block156 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,2,false⟩,⟨23,2,false⟩,⟨29,2,true⟩,⟨41,1,false⟩,⟨73,1,false⟩],123,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_03Block155 (.nil))
      12 167 0x8018e01010500810107008108000b6e01ad0202000501a001ac04020000771501876503900330100402023d534840040318000541010835552a7d01c5039f1806046e01cc060501011000000002d3202027029c0c6c01c05e030a00000024018902af01ad4048180603036c521a481e040102123e000b29010106008100050005040103060800068934019b07fd5e01a931048d1a0d0a1400180101000306019d040100000900
      (by decide) ⟨61, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block157 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨29,2,true⟩,⟨41,1,false⟩,⟨73,1,false⟩],87,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_03Block153 (.nil))
      15 202 0x30600006402a16c7f2f07060c000f019c01144e01e434415d02246b020a000000057e212d3a02fd01993f6c3006240906396c2409060201011600002a000a3e01f7028701f5792a4d2a01b42c0802010c0000003901bf270d03f901f90339363630070c00000001b7690284455f1a7e01840c010a3400092301010700810400054001b122028a77048f7901a501d1223f090a0c00001300123801093401630200000306620402090008220102a62441018a2f0601d9370b00070e010504010306080300080101000100
      (by decide) ⟨43, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block158 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,2,true⟩,⟨41,1,false⟩,⟨73,1,false⟩],75,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 189 0x140d0c02f867070102df010b00051101019d01d96a14354a029e5e0e0c0005260104db018c4a0120406d01a13601920f020c0000005001d54801ab01901f716c01b4012200097d010504010406080300073f01019402c403be1901ab2b019203de0800000001e703a3028502aa01aa03a62301080b0a0000000f02b3019a02c4018e0192256e69246c250c3800092e0105f601986803bc0703df48167a0904c401a80c0000006e04e904961201d702e13c020c070a2500180101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block159 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,2,true⟩,⟨41,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_03Block152 (.cons rankEightOnceFiveonlycomponent_03Block151 (.cons rankEightOnceFiveonlycomponent_03Block150 (.nil))))
      18 181 0x30600800306010500810000018b022e7405c57d01cf232501d866070a05018902030000018e501c01b94602a22418064e242447020e00000002e801c65801d96c0c0c029406070a00004a00076601080100070101051701810201aa4d577901a70601a03f08057f02030000000001c803e32101ed018a3401863601a2010a27000501010a30016f025301d7446901960c48240c1842070c05020014000504010306070300050a0103066d04010500090101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightOnceFiveonlycomponent_03Block160 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,1,true⟩,⟨23,2,false⟩,⟨29,2,true⟩,⟨41,1,false⟩,⟨71,1,false⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 191 0x30604000508010801b2010b0184010187040100000502e10801b748140b5960010a1300056c01000002eb01c7780294193b02018806010a00000005c70701b001c104021634322e100402010101100000000189411e5d01bc02e102c4029a09043a000814015d6101cf029b0c486c0f090d0a0d001201010b22017d0401030006140101f801b91939060701c54806070d00091f010504010306080001c2019e011d4801974c2468050a12000c0101006d02000003066c040200000c00
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block161 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨29,2,true⟩,⟨41,1,false⟩,⟨71,1,false⟩],129,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 160 0x3060800019001b402c201d202e9035c366c250a0000002604d801d501aa02d3075c0c02ca010a002800070a01060100086d0101b1023b01a14b02ad01bb01d4024a482e16050c0501ad02031900061e0101a9020300055901a80402000044018d744e16160203080f00050c010c3801000100050401030608002f0901af04bb01ce4c01fa2606010a000000010700811a001501010003060199040100000900
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block162 : (⟨[⟨3,1,true⟩,⟨5,3,true⟩,⟨17,2,false⟩,⟨23,2,false⟩,⟨29,2,true⟩,⟨41,1,false⟩,⟨71,1,false⟩],167,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      9 198 0x3102917f110204c002019c5302c30c010c000000039601d501d601990d7f020202a001902a560f020e000000600189019b019703876804039e7e010a3c000f7d01537b02c243018909020981080c000b6601010602000a7601030601b90401000002b201f5384b57390402019248440301010e00000003eb4e5e01d201e560060708000000024b02cd01ad3801a80a0f080000001a049f01c11a4f0e02941824010a49000a0101050e0100010005040105080106008103060800010700810b000f0101000100
      (by decide) ⟨83, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block163 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨29,2,true⟩,⟨41,1,false⟩,⟨71,1,false⟩],129,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_03Block161 (.nil))
      13 132 0xe792502bb2001d523010b010c0005240101b75201c54701d84601850d01910a00000002b451641801f3580301db24250a00000001b702f1100402023d275c42160403020e34000c1d01ba36066002f6570c470197040a0000000011001728010103b302c6393302a965460190127e010c11000a010105040103060803000c0101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block164 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨29,2,true⟩,⟨41,1,false⟩,⟨71,1,false⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_03Block160 (.nil))
      16 185 0x561301bc150280027f05080b00050f01170808796b390194342c050a0c00055701000000001a300286019c054f019001080000001c0702fc01b20a2e741201fc1f00052f010e3b471c0725241806040204206a02011011000d4701018a5403cf1b072f01900f030c00062c010504010306080001d102a923071301d8060000001d02cb01a701c102aa04e801ee018a0621000c3401112a01670200000306660402000002ef7a01dd44262e367001ef010a1900100101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block165 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,2,true⟩,⟨41,1,false⟩,⟨71,1,false⟩],73,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_03Block164 (.cons rankEightOnceFiveonlycomponent_03Block163 (.cons rankEightOnceFiveonlycomponent_03Block162 (.nil))))
      18 215 0x30601030081000002830a000508010282020008019d0101f30200061101f2040200000103008101eb0b00067b01ea040200000602fa32028705fe0286380303010a0000000103c702bd03ea060260434b2a0825000515012d02c002ae02a36c5f02f6440302be061000072201085001080003a202d702ad374f03a801cb016c0c02c4010c15000610010600810300080101051301e10100061301e0040200050b01051b01d50100061b01d40100061b01050f01a704010000000001810900050e0101800402000000005b02000003065a040200001300
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block166 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,2,true⟩,⟨41,1,false⟩,⟨71,1,false⟩],73,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_03Block165 (.nil))
      14 146 0x1800916690184450a00055c01916c23020e000000265a1d19029701a201d5233a130a0000001201dc4b782e2b01ea133c0b0c070c28000f5f0102f51e5805076c1009080a00074601422c01d0677748180802224c05436c1808020101011400000001aa04d701db7575364e01fa680a019824090a0e0000006102a501813304ba292602e370250a3f001c0101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block167 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨17,2,false⟩,⟨23,2,false⟩,⟨29,2,true⟩,⟨41,1,false⟩,⟨61,1,false⟩],85,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 288 0x4bd7701f212101b018f01b763130a00000002c101cc5004a902b201b824010822000a01010504010406080002f72c7b381a0198264816020a0312000501dc01a301b2029f03eb6e1d0f019001b76c633f36010e0000003f01a21801dd3654042e27735a6c2401910e29000d01b60101dd0d02e13b174a03a4483d04c9020f000517016b03b002e501bf2a01db1b01b102d301c015010c00000019019304af0280320a01da01e003a2072700054101da02d603d86001db310194544c3016030c11000b31013c5a01e3387c0c01f305d902c40d0005120103a701bf2b068f5604832b010c010a000000040614000c270102a701b82f019a0702900401b901f936019c070c000000010700811b001101010063020000040662040200000c00
      (by decide) ⟨42, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightOnceFiveonlycomponent_03Block168 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,1,true⟩,⟨23,2,false⟩,⟨29,2,true⟩,⟨41,1,false⟩,⟨61,1,false⟩],143,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 211 0x51601d9040100000103008109000d4201cd040100000603c501c801d93b02c401a27c12020c070c000000018301f802a96502a60292020804010a002b0009018b010e01a301c3040100007f0a018801eb02ea01a001840606010a1500064f01d201ed0b5b01d001fb6c246902c80a00000001a401aa03b6450180607c0308000000018202b001d00d5705bb6313082f000d4b01050e0107008103000a300101b9020300053201b8040203000501010504010306080001ad5f1101da70019b02019108110010010100030601af040100000900
      (by decide) ⟨71, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block169 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,2,true⟩,⟨41,1,false⟩,⟨61,1,false⟩],115,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 136 0x10760101ad2602fc01d3691801c46605020a00000001038f019402eb6b01a26b011d4f36010c000000010500812a000b3a01903504b7627401ac4801080000000106008112000701010b4801019102030005430190040200040013210102e601da2f018a060705780c010a0e0008010105040103060803000a010100030601850401000000000b00
      (by decide) ⟨57, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block170 : (⟨[⟨3,1,true⟩,⟨5,5,false⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨29,2,true⟩,⟨41,1,true⟩,⟨61,1,false⟩],235,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 185 0xf01ef03db028802a802a246563c6c24010c1200081b019b0100061b019a04020004000504010306080300073201028d020005018f01028c0402000001da740e02f50e01882e01c30800000001cb7b1d68028301f0140301010a2400074d0103a301ce01c55001c919090b04010a0f00064901c11804bd02b62262302e01020a0000007903ac01a651012402811609010a0000007d01a001d301ee2f63240c210d02010c31001601010001fb020000030601fa040200000e00
      (by decide) ⟨117, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block171 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨29,2,true⟩,⟨41,2,false⟩,⟨61,1,false⟩],235,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 251 0x2855d03f501f43204e101e06606010a10000c018e01bd040100001a25028901ff04b701cc6001e40a3f14000701c601d101c902c202bf0401b41401e8180804010c12000a01cd01b701000601cd01b6040200007513039203a70301d708024a48242003020e00000001804804224b01a66d2303e05e02010c0000002f019f4f03d00c02a62902aa03013b00072b01132501030603b1200d01ab01cc03e502a648420711000a4b01055801a50401000001aa019303882301ef256201c802010a1500063601c7039d02a646056627480c3d0c0006150101a902a302e2131a610194029808050a100012010100029102000003060290040200000e00
      (by decide) ⟨117, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block172 : (⟨[⟨3,1,true⟩,⟨5,3,true⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨29,2,true⟩,⟨41,1,false⟩,⟨61,1,false⟩],181,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 156 0x10200810400051901d50401000001070081000a00086d01cb020000030601ca0402000002ec6760040213352466070a00000002f0018a56530d231004042600051101095001de01e412240901ce01010a0e00094b013e5c4f039401c40c01b3124f0a02010c10000713016b01ff0401dc6d640202c5080c00071f01018f048302f8372e66150602ac7e09010c000000010600811800130101000100
      (by decide) ⟨90, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block173 : (⟨[⟨3,1,true⟩,⟨5,5,false⟩,⟨17,2,false⟩,⟨23,2,false⟩,⟨29,2,true⟩,⟨41,1,true⟩,⟨61,1,false⟩],409,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 187 0x30601c66203de46019701dc263f01f90a01b601840c010e1800092b0104890200050801048804020400062c0105dc01b901aa4d45740201d8305e02010c110012018b01f504010300051101060100097701db020200057201da0402000002901401fb5c2902914a01a848010a0000006d1d03a301d76d582901c34801f006070c2800072e01019e018e01e3019302cf0298019801081000072b0108005d01b30198085701e203e7029908100018010100030603c9040100000900
      (by decide) ⟨204, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block174 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,2,false⟩,⟨23,2,false⟩,⟨29,2,true⟩,⟨41,1,false⟩,⟨61,1,false⟩],269,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_03Block173 (.nil))
      13 183 0x30600800400071a01ef0100061a0100800306030606000c49010499020006490102c209850d01cb16029b56350c010a0f00072b01018f028202c701ec01c101ed026a01882d6d1806070e1600167501cb04010000030619048802d53c566102986016030a1500050901010300810400094c01bd020200054701bc040200000902986304d301f301a5366501070a00001600050401030608002701ed01ea01fe02b66001c0090812001601010003060399040100000900
      (by decide) ⟨134, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block175 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,2,false⟩,⟨23,2,false⟩,⟨29,2,true⟩,⟨41,1,false⟩,⟨61,1,false⟩],181,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_03Block174 (.nil))
      13 228 0x30600800306060009018a01d304010300075001bf0100065001be0402000004e702151c3003db048f060205120006150105ae01d301cf02b71f04980205020d0a1000064901b306e90501cd04f50d018c050c000e01a50102b3020300052901b204020000019b01a203b701ba01ac0a01920183792301011800114901a10401000001b26401ae049f60606a01cf080000002201925301d417251e02a801db01b42325000512013806f02f380201da48141c1601020c0f001030019b040100004b06e701b15e1706120d0810000608010712010801000e0101000306028d040100000900
      (by decide) ⟨90, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightOnceFiveonlycomponent_03Block176 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨29,2,true⟩,⟨41,1,false⟩,⟨61,1,false⟩],115,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_03Block175 (.cons rankEightOnceFiveonlycomponent_03Block172 (.cons rankEightOnceFiveonlycomponent_03Block171 (.cons rankEightOnceFiveonlycomponent_03Block170 (.nil)))))
      16 149 0x1a20801e201880101d101c9019a060401926c1e0501011000000001ef1671410901dc6f36240906036c01c6090602021231000730017301ac05b3340901020190018a070a0f00062501933001874f01a601ff02a64602010a0f00051201133301fb0100073301050401030608007003c77f101871071810090a10000b01010b0e01eb0401030007010100030601b5040100000900
      (by decide) ⟨57, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block177 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,2,true⟩,⟨41,1,false⟩,⟨61,1,false⟩],67,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_03Block167 (.nil))
      13 101 0x2502b73413028401a9733e2a36366903010e140008010105040104010009470155020000040654040200000306171a055302010130154307020c1a00050e012752790908390f49080006180101060081040007010105040103060803000e0101000100
      (by decide) ⟨33, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block178 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,2,true⟩,⟨41,1,false⟩],63,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_03Block166 (.cons rankEightOnceFiveonlycomponent_03Block159 (.cons rankEightOnceFiveonlycomponent_03Block158 (.cons rankEightOnceFiveonlycomponent_03Block157 (.cons rankEightOnceFiveonlycomponent_03Block156 (.cons rankEightOnceFiveonlycomponent_03Block154 (.nil)))))))
      21 167 0x30669230d1101b62701a8010c0d00052701029c019c01930101b22926010c000a710177018701de114d03f8012202010a000000040e028706049636240c046e2114375a0c0501011200000002d601e80193317801d73d0b190c06010c0000000401cf2e3602e331606030310a4a000701010833010306080003060800010600810306080f000501010e22017b02000003067a04020900060b01030657040105000d0101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block179 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,1,true⟩,⟨23,2,false⟩,⟨29,2,true⟩,⟨41,1,false⟩,⟨59,2,true⟩],127,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 186 0x1f9020300053d01f8040200000e0195038402c76b3401a40901993601c6130c0000000b02cd01e6038e02cf03a501ba01f4022b000765010b2801e9040100007810029302f73f01d63a1001840d0a140006710107008103000a100101cd04010005000d0c010000000300091901018a01f478019f02b33003e60504010a1000051c01030608006902cd02c602a601b919040201a20501bb4f0c17001801010001a302314101fa0b01e0060501cd04030a05019d020300001900
      (by decide) ⟨63, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block180 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨29,2,true⟩,⟨41,1,false⟩,⟨59,2,true⟩],213,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 196 0x612010508018304010000030603060900072701e10100062701e004020000019c4e01a701ce04a55f02ae5101872422030c1800082501d10100062501d00402000024203102df01de03b4018c2422030a14000a4401bd0100064401bc040200003d0e018b3e21018d05be5601be0d0a1400064501a701c102f11201d4180604026030018a05020e130006010109220102a5020005220102a40402000015162503a003992903870308000000150006110101f3020000030601f204020b00050101000100
      (by decide) ⟨106, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block181 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,2,true⟩,⟨41,1,false⟩,⟨59,2,true⟩],69,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_03Block179 (.cons rankEightOnceFiveonlycomponent_03Block180 (.nil)))
      15 234 0x306008003060080080006500105e104010000030603060a0008310104ed020005080104ec0200061101008002f3020500052601f20402000400090401030602000e018501080c0102d904010400066c01030601d5040100005b58520904cf240c043107452735020e1800065a010700810300055201a5020f2b028102ad3d01d70113080501a30222312f1e059e0203336c370a050400001803a17b5a0f244a160c010a2e000512010b01a001b602de049c2349010c0012350101970201a70d6602a0014701010805019502031300061101735501b52d01e9722413080b00100101007f020100000600
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block182 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,2,true⟩,⟨41,1,false⟩,⟨59,2,false⟩],61,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_03Block181 (.nil))
      16 248 0x306030607000000694603860198012110039c0614000521015703f6018f01d803c2082e010800000013737b0331038d6a01b602a0010a1e000d3b01029e04fc02dc7a0901ce6c7e5a010a0f00051f010406080000001e1d05df62180c0c0401a46c063001900c0403101a000d018f016b020100000107008109000a2a015b021f01ca5848015a1e2442070a05590203000000000101bd7d26226034030820000b4f016c290c0101b16b0c6c2d06026d01d8010e000000001500050401030608003e380d04c301e90a782b0601ec480a0c000000018b0d019c2801b301d2040101a35401b4070c2a001c0101004502010000030607000a00
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block183 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨17,2,false⟩,⟨23,2,false⟩,⟨29,2,true⟩,⟨41,1,false⟩,⟨53,1,false⟩],105,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 138 0x4060800010200810800084101018d02030005018c018c04020000351f0281315f3955260e0006200101cd01c601081b50019d190800000001c1015b02ea02c3475a3624010a1d000d490103e603f04514018c04f55d010800000f000f1f011d02f202fe0303a902fa111f02870e0a100006010105040104060803000e01010004060181040100000900
      (by decide) ⟨52, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightOnceFiveonlycomponent_03Block184 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,2,true⟩,⟨41,2,false⟩,⟨53,1,false⟩],197,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 219 0x4c1c02d64934038e6c0269020c00051401b403e803aa045a01b001a11b01880e0005120103bf0f01ae0399018f4b301602010a0f000f310102810401000002c703827f031501039f1000051001019201c704d1253b680280010c000c018a0105019501f104010000018826029001c625025e3f080000002a04c60c01b161270a018f180121000a1501577b5d02920c1432026c250a0c00113301646d7001d66c1e0502090006280102b20f05d60181019206060303366c3302020e130008010105040103060803001201010001df020000030601de040200000e00
      (by decide) ⟨98, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block185 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,2,true⟩,⟨41,1,false⟩,⟨53,1,false⟩],157,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_03Block184 (.nil))
      12 135 0x1c244d2403ab01124610040a0c00077c0101a9083301d8072b0197580800000001ef018208130a029506190005520104fc7b019e0d010230421e200f020c0f000b0f010107008104000501010e3e01d3040100005f1b01b44821211a0202010a0000000c6401b44e0b0f21041d000b120105040103060803000a010100030601c5040100000900
      (by decide) ⟨78, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block186 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,1,true⟩,⟨23,2,false⟩,⟨29,2,true⟩,⟨41,1,true⟩,⟨53,1,false⟩],305,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 266 0x30603064a02bf01a03901b91f01b41806040248246006040102121b000601011001b901f7040100040005040103060800010700810800084b0102d702030005019801d60402000001dc654804981848136103021100053f019401dc01850601ac062a08600c00052d016501a101ee687001b4180602014b2b590b0101101400093b01712903fb461a140501a6010b000501800101fc01da63028515018f018a0908000000049201b87904602002ac48018a0303010c22000b12010103008103060807000d4901030602cb040100000192255a0564775c695b5e02010c16000512016301ad03d248182c110b10090c000614011f03ba2c171203ac01a6029a06010a0f00140101000100
      (by decide) ⟨152, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block187 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,1,true⟩,⟨23,2,false⟩,⟨29,2,true⟩,⟨41,1,false⟩,⟨53,1,false⟩],221,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_03Block186 (.nil))
      14 168 0x30609913e2d6d01b57d6e4601a2010a1000104301df040100004f5d5901b105049002cb02b87801130006170101fb01c3019302d27e038c2401d60203b10a12000710010c0101050801ab04010300052701064304d304019604de58365201a0310a10001040019b0100050801039a040200050005040103060800633a03a7019703b202891001c07e1220110c1600130101090c01f30401030005010100030602b1040100000900
      (by decide) ⟨110, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block188 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,1,true⟩,⟨23,2,false⟩,⟨29,2,true⟩,⟨41,1,false⟩,⟨53,1,false⟩],157,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_03Block187 (.nil))
      11 209 0x2ec0187019101d601d206018703846f0f1100065b013e029c01f701de01a401f60401b4362901ad0101010e1600064a0106008103000637010295020005400102940200056d01b101ae01f9038e300301a532045b7c020c00000001d302e201df446501ab0c0202010a2300106901fd0100062d01fc04020300061901030608001602b90902ab0184026c019023020a13000a3c01ef0100063c01ee0402000001ee1f01a964043a3524018f020a00000001aa02d91725085277030821001201010001dd020000030601dc040200000e00
      (by decide) ⟨78, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block189 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨29,2,true⟩,⟨41,1,true⟩,⟨53,1,true⟩],549,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 225 0x19901d801880e02f802ec019030180f00052a01019701a503ea01823302a00201a830190a1100072a013303f202c101bb01bc7c181c14010a0000006e02b701ea02ce3c54019218171914052200085f01010200810400072301f50100062301f4040200001405a7301d01ad1a1c090810000b360105d9020300053101d80402000002d4011e0e03ee44602804050a00000019018973286706030348242e3f0c00000026000a0e01059504010400060101052301ff04010000029602db028314018a6e2e0308000000150006110104e7020000030604e604020b00050101000100
      (by decide) ⟨274, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block190 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨29,2,true⟩,⟨41,1,false⟩,⟨53,1,false⟩],323,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_03Block189 (.nil))
      14 226 0x3060080040006540108e30200060801e2040200060701b1020200054a01b00100073001df1601d44e04a810164a3030242c0c050e000013000d330107f9020300051201f8010008330108460107b90401000500050401030602000e2a0106a7020300052501a6040200057a01030602b0048d04d82d4d244801080e00102501db04010000039b019f03ef0357018541029d03010a000017000e2301b70401000004e81501d3304701f94601b601b4010a00000018000a2301068d04010000010700810000000005a9020000030605a80402190007010100030604a5040100000900
      (by decide) ⟨161, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block191 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,2,false⟩,⟨23,2,false⟩,⟨29,2,true⟩,⟨41,1,false⟩,⟨53,1,false⟩],323,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 183 0x82d0105c7d90300057c0105c7d80402e3f1020100030602e3ec04040000030600800306030603061d000c3c010afd0200063c010306217c0182024301af1103c1080e000515010c6902856e019e456001901f0f02010c000012000f3b0108a5040100000306010300810000000007d3021300052401d204020000039001d902ab04231f191002a0490a0015000c1f010306078d0401000006b90a00061701b8040203000b010100068702000003060686040200000e00
      (by decide) ⟨161, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightOnceFiveonlycomponent_03Block192 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨29,2,true⟩,⟨41,1,false⟩,⟨53,1,false⟩],157,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_03Block191 (.cons rankEightOnceFiveonlycomponent_03Block190 (.nil)))
      13 201 0x3063402c94002aa018a524402a048480190010c00000003fe02e201a14f563a02d67210060201904848018e03102e00073101010600810400052c01cd0100066c01cc04020000474c5705ec5a034b030800000001070081000003061a000d3801ad0401000001ab4701bb01ab01912e34300180110a00000002d21b710601e3561201d866070a26000d0101050d018d040100000387070005190103860200061901050d01eb0401000002d90700061701d8040203000b01010002c3020000030602c2040200000e00
      (by decide) ⟨78, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block193 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,2,true⟩,⟨41,1,false⟩,⟨53,1,false⟩],79,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_03Block183 (.nil))
      12 200 0xc0201c564246c0c0e2e250a000000019601a641034b243e0a241a00052e011d265640081101be3d01c06903010c0f000d46017b1401c20801be01ea121201a20d00086a01050401040608003602da02ca4d3c0e35020800000001a7018f2c01af16018d59491e00076301113a01040669040100006b1a2d02aa0187018b01a7100214000513011701910283028e16018c3502f506010a10000701010c0f015b04010004000c0c0108010105040103060800067f01e422150136082e3624130c1200100101000100
      (by decide) ⟨39, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block194 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,2,true⟩,⟨41,1,false⟩],55,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_03Block178 (.cons rankEightOnceFiveonlycomponent_03Block177 (.cons rankEightOnceFiveonlycomponent_03Block176 (.cons rankEightOnceFiveonlycomponent_03Block169 (.cons rankEightOnceFiveonlycomponent_03Block168 (.cons rankEightOnceFiveonlycomponent_03Block182 (.nil)))))))
      18 161 0x30607007301e401e701eb1f5f145801d20501010c0000006a02f869022238043023022300086001049c01dc01f00701fb0601a501cf5a1c1000092c01074001019d0203000549019c0402000001b40d03e90101a2160194018305131400051c010504010306080001c32f04fd141601d901af0909010a13000d01010824010306018f040500071601730200000306720402000000004302011000070101000100
      (by decide) ⟨27, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block195 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨17,2,false⟩,⟨23,2,false⟩,⟨29,2,true⟩,⟨41,1,false⟩,⟨47,1,false⟩],139,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 211 0x4f302e601ba62615a28019b6e019e041000054301017c03af02ee02f701a23701c510030a10000a100102008103000d5c01e7040100007b018e01cc03b817028f5d4f1902021400057c0102bf01d80401871121590e6c250a0e000b7d010b1f01d104010000396101c5028b72038c22030811000e6a01cb040100000902ac6a0b0401e1018c05081100063901b1028f471e3a02b801bc050800000002c30a01e63a543c01d947256803010c000000191804f7180291352201082d000b0f0101070081040013010100040601bb040100000900
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block196 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨29,2,true⟩,⟨41,1,false⟩,⟨47,1,false⟩],97,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_03Block195 (.nil))
      13 186 0xa1f01ac4003c401a8300108000000019f0701ef1801dd4348484808161b0c040e00000001c503b25218307b01ab01c303010a33000d3c0102eb01b201ee4806033b67514901970a08020e13000d5d0143780a32133c59363666040101010e0f00135b0101990203000558019804020000019f1b01c60131018e2a1f081100071701501301b801f80a3f6601ab36010a00000000120005040104060800214d2a037302553b242442070c1100140101000406018b040100000900
      (by decide) ⟨48, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block197 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,2,true⟩,⟨41,2,false⟩,⟨47,1,false⟩],367,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 160 0x3060200071001cf0100051001060081030006240105b50200052401ba01b1785e02a03a0e01d602010a0e00103901cd04010000019b104a028e02f01d01ab01b00c0202150005120104a901c0480b3c25200203236c010c0f000b0101050f01a104010000000004930200000306049204020000019201cb361701912e576c080000000f01bf2001ea4f018601c9130830000e010100030603d3040100000900
      (by decide) ⟨183, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block198 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,1,true⟩,⟨23,2,false⟩,⟨29,2,true⟩,⟨41,1,false⟩,⟨47,1,false⟩],457,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 265 0x2000642016793020005230167920433cf050005230133c9020010500117c70200052d0117c6040be70500052d010be30200092d01800100062f01309f020008018d0124d502000501990124d40412ab05000501cf0112aa04040000030608000c540110d30200064201164202ad019401ce02fb010401e8090f000677017201f70494324957018e086018700303030e12000601010d5a010eeb040100000306000000000c00070a01c304010300060c010d91040104000832010cf502000832010bf502000536010bf4040200000182344e2a01a15402bb2006030a0015000a1001030609af040106000901010008c9020000030608c80404ad020100030604a4040400001800
      (by decide) ⟨228, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block199 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,1,true⟩,⟨23,2,false⟩,⟨29,2,true⟩,⟨41,1,false⟩,⟨47,1,false⟩],251,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_03Block198 (.nil))
      14 272 0x3062c02ca1702d001d45e045e3401c35b030c00000001d83f0901a70a08262102be039a18010c27000501010561019201b76d0c04be02e21f460b000961010f01920106d70401000016164d01c5029801c501b73402cc051500083601058d0200051101058c04020400072701ed0100062701ec040200051f0102f403d401d71c010388200e02010e000a370104d7020300053601d6040200000d018c26028b01ba7b10029010010a000000019d028001e805019a0625093e372500054e010b2c0104bb040100004f3b01ab2f35018b02011000061001019201b31a2e23145309080b0008010105040103060800084b01b30b0298060250630e0a11001601010003c9020000030603c8040200000e00
      (by decide) ⟨125, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightOnceFiveonlycomponent_03Block200 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨29,2,true⟩,⟨41,1,false⟩,⟨47,1,false⟩],251,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_03Block199 (.cons rankEightOnceFiveonlycomponent_03Block197 (.nil)))
      16 222 0x815011202cb02932502872016070800000e000b2f01095701ef020200052401ee0100057b01ef4d4f021b3a683324018136010c000010000e1a01b701000501a701070193010306080300091401039504010000030600800000000d00087901ef040100005b2233616003e37401df018a01c10a1400052f01010700810400052d01d10100062d01d004020000028d2b780741041b1112034b01a21e120302010112001b000a380102a5020300052301a4040200003f1d3b01e54c562d063936610a01010e1500050801080100050b010306029904010600090101000100
      (by decide) ⟨125, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block201 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,2,true⟩,⟨41,1,false⟩,⟨47,1,false⟩],97,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_03Block196 (.nil))
      12 139 0x670702a012773601a26c0b0514130c0f00071401049f0f03180f1202910c04030a0d000f7201750200000306740402000029090c0a01c8114305080000005f050f21360b0e0c0190010a00002600071801030608003e1311019d01a7363c3430031000051a01050401030608000188074f018721127c2401070a1100070b01010600810400150101000100
      (by decide) ⟨48, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block202 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,2,true⟩,⟨41,1,false⟩],49,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_03Block194 (.cons rankEightOnceFiveonlycomponent_03Block193 (.cons rankEightOnceFiveonlycomponent_03Block192 (.cons rankEightOnceFiveonlycomponent_03Block188 (.cons rankEightOnceFiveonlycomponent_03Block185 (.nil))))))
      17 124 0x722f0a3501ab05028937080b000608010d53010296019601d145030a1a3006010a0e00124601ad040100004410022369262403232002010c000000690c0b5f31240c1b45010a20000a010105040103060803000b01010621010306019d0401000000004f021a2903441918064101010a054902031b00050101000100
      (by decide) ⟨24, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block203 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨17,1,true⟩,⟨23,2,false⟩,⟨29,2,true⟩,⟨41,1,false⟩,⟨43,1,false⟩],119,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 182 0x74132501b3018d223a0c04024f1d01a22411021014001101aa015746514e0102cd01ec36187a2b01f351010e12000d018b016b1243018501d501e57d028336010a0f000801010e7301a50100067301a4040200003801bd2a04753e210d00050f015a0197232801d302b90c010b000a4001410c606e461e044a28440a1802010e0f000718015e7430029e01f23c09030f018101d8490c110008010105040103060803000c010100019702000003060196040200000e00
      (by decide) ⟨59, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block204 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨17,2,false⟩,⟨23,2,false⟩,⟨29,2,true⟩,⟨41,1,true⟩,⟨43,1,false⟩],293,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 150 0x4060406010600810800082b0102f3020300053101f204020004000504010406080003d50c2d046a61240a540e231000053e01135301d9040100006f2e0701b04701f701915c04010a13000615019c02dc234c1201814136127403020c0f0005180101ab0193025e0d01c601870189080e000512010501010b1e01040602b50401000013019d226101871829380813000a0101000100
      (by decide) ⟨146, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block205 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨29,2,true⟩,⟨41,1,false⟩,⟨43,1,false⟩],191,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 181 0x2ae2501d40f2a029c01a75911020a0000001200063601053801f30100063801f20402000002bb0838543d532844180d0a11000b0101051701d704010000010700810900062b0101d5020000040601d40402000001a33751082e0e22019308000000196b01a558553b3c0d24000848012d097a612f0c0d156218440202010e0f000510015d0e0181363d018102030a000622011f5c01c001e7664801b8018b190d0a0f0006010105040104060803000e0101000100
      (by decide) ⟨95, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block206 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,2,true⟩,⟨41,1,false⟩,⟨43,1,false⟩],485,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      17 249 0x2f2018002a113072101b4151000061101018204e41301a30735221b080c000d01a70128e702000501ab0128e604020005000b420125ff04130400061a0112ff040304000a2a012384810411c285070005360111c2800403000035019701e14c01f73c0b0b080014000a0e011fe9040100000007000724011ea7040f9d0500057c010f930403000002bb033401d902121c023011000716010306080003df3b670a0201880f1118310a11000d0101050f01d70100060f01d60100060f0110a90200050f0110a80200060f010edf02000513010ede040204000701010009f9020000030609f8040581020100030604fc040400001800
      (by decide) ⟨242, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block207 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,2,true⟩,⟨41,1,false⟩,⟨43,1,false⟩],119,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_03Block206 (.nil))
      16 245 0x90181018c01f7019b06140202492f186d240c0f00071e012cc502000521012cc4040204000859012bd7040104000a47011ead02000501d2011eac040f9d02010003060f9604040000696203ec1501ff4901ee411b00083e014f74236c01c502980a03df080c00070e010f2901a3040103000521010002f701e53b01c0186d0a5908010e001244010893040100004e02bb091b0e2f0185110800000002eb3a34018101c60f03011f000835016d2a4102cb0402253b5c050a0c000d0101052101a10401000002900a661001d0590830081000091401058b0200051701058a040204000b01010003e5020000030603e4040200000e00
      (by decide) ⟨59, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightOnceFiveonlycomponent_03Block208 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,2,true⟩,⟨41,1,false⟩,⟨43,1,false⟩],45,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_03Block207 (.cons rankEightOnceFiveonlycomponent_03Block203 (.cons rankEightOnceFiveonlycomponent_03Block205 (.cons rankEightOnceFiveonlycomponent_03Block204 (.nil)))))
      17 226 0x406040604e902b06234018e01c901a1484501940a00000001ed02ed028902e702f40c181401f4010a29000d650103b10200060801b004020005690103002c02f4018401c101ce326c02038c01b003020c15000601880103008103000d3001f904010000029c1c02cd07274901b701b50800000001070081000004061d000e6401050f01df04010000000002a5020000040602a404021200062a01040601bf04010000384a1233126c01ab121b12000510013601cd01a27e7718177703010a0d000b1601011f02ec1101920f2007080b001401010077020000030676040200000c00
      (by decide) ⟨22, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block209 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,4,true⟩,⟨41,1,false⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 72 0x601010f0f010d25010306080000000102008100000c000806010105008104000501010c290109a702da04000509012ec3060300080c0108ae901d870603008909000b0101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block210 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨29,4,true⟩,⟨41,1,false⟩,⟨83,1,false⟩],85,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      9 66 0x712019701000a34010715010501000a3c017f01000717010727010105020006210177020103000601010c1401030608000107008108000b01010067020100000600
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block211 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,4,true⟩,⟨41,1,false⟩,⟨83,1,false⟩],85,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_03Block210 (.nil))
      13 57 0x2ae01c601a302ad7602812603037801b43d0c13001033010512010e1701010700810005001111010d010105040103060803000a0101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block212 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨29,4,true⟩,⟨41,1,false⟩,⟨73,1,false⟩],89,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 63 0xd0c010d1d017902010300083501061d01010600810400080b016902010300060101161a01010700810400071b011701010504010306080300060101000100
      (by decide) ⟨44, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block213 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,4,true⟩,⟨41,1,false⟩,⟨73,1,false⟩],75,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_03Block212 (.nil))
      15 97 0x306000001c7060007120180010300810500051b019f0201000003060700070a0103060803000f260101010081040009140193020103000901010826010601000526010e2301590201000000000406080a00070b010105008104000d0101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block214 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨29,4,true⟩,⟨41,1,false⟩,⟨71,1,false⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 75 0x3060200064f010189020104000841014302b001ef1501a9028605ba4e4e050a10000f2f017f02010300052d010d18016d02010300081401121a01030608000101008108001e0101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block215 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,4,true⟩,⟨41,1,false⟩,⟨71,1,false⟩],73,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_03Block214 (.nil))
      13 66 0x93901d7010007120180010300810500052701a902010000030607000b28010624010101008104000a0e01019b020104000d01010504010306080300160101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightOnceFiveonlycomponent_03Block216 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,4,true⟩,⟨41,1,false⟩],73,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_03Block213 (.cons rankEightOnceFiveonlycomponent_03Block211 (.cons rankEightOnceFiveonlycomponent_03Block209 (.nil))))
      20 72 0x30603060200030600800a00082501080a010a120108000105008106000601011033010623010501010f23016102010000010300810000000c0005040103060703000e0101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block217 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,4,true⟩,⟨41,1,false⟩,⟨67,1,false⟩],69,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 76 0x3060080030606000a0101051201008000007b05000b37010301000717010a2c0165020100000406080800050901010302000a11014d02010000010500810900090101050401040607000400
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block218 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨29,4,true⟩,⟨41,1,false⟩,⟨61,1,false⟩],115,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 84 0x3a10201000006000637010291024904a7694d02bf4702090805021000061b010930010201000d48010306008003060600070101151801cd020100000000070011140107008103000f01010001b7020100000700
      (by decide) ⟨57, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block219 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,4,true⟩,⟨41,1,false⟩,⟨61,1,false⟩],67,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_03Block218 (.nil))
      13 78 0x30600800400061e010e0101102f01051a0109330191020100000306070007250106008103000801010d08010306080000000600061001018702010000010700810a000501010073020100000600
      (by decide) ⟨33, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block220 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,4,true⟩,⟨41,1,false⟩,⟨61,1,false⟩],63,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_03Block219 (.nil))
      13 58 0x61d01010600810400060d010d2f01040100091f0155020103000c01011216010105008100050005040103060803001001010043020100000600
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block221 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,4,true⟩,⟨41,1,false⟩,⟨59,2,true⟩],71,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 43 0x306008004000b2501d7020103000b0901030600800400121601019702010400150101007f020100000600
      (by decide) ⟨35, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block222 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,4,true⟩,⟨41,1,false⟩],61,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_03Block220 (.cons rankEightOnceFiveonlycomponent_03Block217 (.cons rankEightOnceFiveonlycomponent_03Block216 (.cons rankEightOnceFiveonlycomponent_03Block215 (.nil)))))
      16 19 0x2001e22010107008104001d0101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block223 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨29,4,true⟩,⟨41,1,false⟩,⟨53,1,false⟩],79,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 61 0x40600800400051801f8028a04d0603b019b020402030a0e0005010105080106008100000000018302010b001501010504010406080300190101000100
      (by decide) ⟨39, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightOnceFiveonlycomponent_03Block224 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,4,true⟩,⟨41,1,false⟩,⟨53,1,false⟩],159,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 52 0x306008004000606010635010105008104000501010c3101e1020103001a010105040103060803000a01010001c7020100000700
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block225 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨29,4,true⟩,⟨41,1,false⟩,⟨53,1,false⟩],159,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_03Block224 (.nil))
      12 59 0xe2b0102d1020104001301010832010080030600800007000c1401df02010004000f1c0101af020104000501010504010306080300180101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block226 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,4,true⟩,⟨41,1,false⟩,⟨53,1,false⟩],55,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_03Block223 (.cons rankEightOnceFiveonlycomponent_03Block225 (.nil)))
      14 102 0x69f0201080006270107230180000005910201000003060b00081d0104b30201040007480100800306000002dd02010a000d01010508019f0201030005080107008100000000010600810b00161b010504010306080300120101004f020100000600
      (by decide) ⟨27, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block227 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨29,4,true⟩,⟨41,1,false⟩,⟨47,1,false⟩],97,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 25 0x141701750201030013010105040103060803001c0101000100
      (by decide) ⟨48, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block228 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,4,true⟩,⟨41,1,false⟩,⟨47,1,false⟩],253,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 91 0x8590106800b01a202e62c460180010c000e3101049f02010400071701dd0100062701050b01f902010300092301080000000005000a13019d02010300070d0108180103060080000002a902010000029d02011000070101000100
      (by decide) ⟨126, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block229 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,4,true⟩,⟨41,1,false⟩,⟨47,1,false⟩],97,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_03Block227 (.nil))
      11 71 0x4060080040600800000010700810e00070e0103008103000b3901bd0201030005310102008103000617010106008104000f1201040608030010010100018d0201000000000900
      (by decide) ⟨48, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block230 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,4,true⟩,⟨41,1,false⟩],49,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_03Block226 (.cons rankEightOnceFiveonlycomponent_03Block222 (.cons rankEightOnceFiveonlycomponent_03Block221 (.nil))))
      18 52 0x306040600800107008100005b0201001000171a0103060803000e01010915014702010004000504010306070300080101000100
      (by decide) ⟨24, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block231 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨29,4,true⟩,⟨41,1,false⟩,⟨43,1,false⟩],119,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 50 0x85301030603060106008108000d010112260103060803000e160197020103000801010a0e01010700810400090101000100
      (by decide) ⟨59, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightOnceFiveonlycomponent_03Block232 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,4,true⟩,⟨41,1,false⟩,⟨43,1,false⟩],119,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 139 0xa0c01080101051e018b040100002fb907000511012fb80403000745012485020005080124840402040008400111eb0204a91b054802d12e4c0201020a0511e90203000000000ffd0201b93101854301c8430d2850010a05022c00082d010abf0201000003060080000005b5022c05019001e7690192783c2a130a05020000059d020125000e0101000100
      (by decide) ⟨59, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block233 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,4,true⟩,⟨41,1,false⟩],45,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_03Block230 (.cons rankEightOnceFiveonlycomponent_03Block229 (.cons rankEightOnceFiveonlycomponent_03Block228 (.nil))))
      16 99 0x2000a42010c46010b950230604c01a801810702d80108050b93020300001600061c010cd90201040008180108fd02010400050c0180030600800500051001060100080101060a0103d1020008110101fd02000607016102010300050101000100
      (by decide) ⟨22, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block234 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,4,false⟩,⟨41,1,false⟩],43,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_03Block233 (.cons rankEightOnceFiveonlycomponent_03Block232 (.cons rankEightOnceFiveonlycomponent_03Block231 (.nil))))
      16 117 0x6edfa3db02b687da8b04bfe8a2cb01fe85ac8503c5ade2b53d9da08b7fd5b29b0284c5d6bb0801fe85099e0603008903060500330007040180040603000b2701008002000e280106008101d7020107000e11010406080300090101060a0101c1020104000501010077020100000000030605000c00
      (by decide) ⟨21, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block235 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨41,1,false⟩],43,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_03Block234 (.cons rankEightOnceFiveonlycomponent_03Block208 (.cons rankEightOnceFiveonlycomponent_03Block202 (.cons rankEightOnceFiveonlycomponent_03Block201 (.cons rankEightOnceFiveonlycomponent_03Block200 (.nil))))))
      19 161 0xa0a010a01a20130dd0418af0500051d0118ae04030400051d0180000049cf050005510149ce0424f10500051a0124e704040000030608000820011a9f040d9d05000537010d8f04030400070c01c304010300084b010e9d04010000000008000839010ac702000519010ac60405a5020100030605a304040000000001fb1400050e0101fa0200060d016102000003066004020900070101050401030605000400
      (by decide) ⟨21, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_03Block236 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩],39,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_03Block235 (.cons rankEightOnceFiveonlycomponent_03Block141 (.cons rankEightOnceFiveonlycomponent_03Block102 (.cons rankEightOnceFiveonlycomponent_03Block51 (.cons rankEightOnceFiveonlycomponent_03Block18 (.cons rankEightOnceFiveonlycomponent_03Block17 (.cons rankEightOnceFiveonlycomponent_03Block16 (.cons rankEightOnceFiveonlycomponent_03Block15 (.nil)))))))))
      23 74 0x1fe14651a026c450c04016d6c6c010e00000002c503ab06019501a733052301130a24000f180101070081040011010105040103060703000e010105040103060500000000000800
      (by decide) ⟨19, rfl⟩ (by decide +kernel)
end

theorem rankEightOnceFiveonlycomponent_03_closed : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩],39,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  rankEightOnceFiveonlycomponent_03Block236

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H2_R1_H4_R1.H2 := by
  change rawFangClosedBelow [(3, 1, true), (5, 2, false), (17, 1, false), (23, 1, false), (29, 1, false)] 39 3 (10 ^ 21)
  exact box_closedBelow_iff_raw.mp rankEightOnceFiveonlycomponent_03_closed
