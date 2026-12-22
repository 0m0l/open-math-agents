import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
  private theorem fangRankNineRaisedNeitherAt11At13component_22Block0 : (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨113,1,false⟩],115,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 241 0x305030501879d8101c9af8b0234b5079b05030089150006310114928dd1f9c11ea892979deb020bae03ad11000601810144b9a7cd16e8b7ef020193dd0c8d0e00085001051701b90196008242c2dde3012bf506cc0e00062101030501a5018f0082068dcc9ecb0284c48a9956ec83b3037cff0b911b000614010f8e81cf43e194c5020cd8ff28930e00056d010f210107f6d9a3015cde09cb050300890d000627010000000300071b010200030501f6d6e50117e104ed050300891100060c0103050305070003050209000520010281f1b9014dd908e30503008913d9a2e50107f2911fd4050300891b000d0101000100
      (by decide) ⟨57, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block1 : (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩],109,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_22Block0 (.nil))
      14 180 0x1b7d384d9877ffbf19aad0211af03f5100006100118c4c1e101038fc112e305030089030502000000140010018c0104e5e3bf03d3e99505aab387032d9b06e61100071f01056f010196018c00824c9c948355e2dc81027fb60bb51300082c010fa4ebcecd0bb8bdc4ef0225f1069d0503008965cd9ae521ef88f70ba582fd036be90ac005030089000000002c000618010001000c2601081a010504010606010305070003050700010500810c00190101000100
      (by decide) ⟨54, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block2 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨23,2,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨101,1,false⟩],103,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 146 0x30503056c6800820800063a011028017b70008204000806010944010e01010530010305020008370176c5838127c1d6ab08e8a9afb9031a9d04cc050300891600064a01020100074a01030508000103008108000d4001052401776e00820f85f0cb0bbaa499020693cf1996050300891600060a0104010005120103050080030504070005040103050803000a0101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block3 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,2,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨101,1,false⟩],103,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      8 337 0x30503056fac8d6b84bf0248a807d0050300891300062f0108a4addd4bb8c39f020fd603c60d000701db0182019e008205fbdab90101cbe50ce70f000d01a0018b01a3008237b3bdb7013ccb06fd050300891200055e01da0195008231dcdaff33c4bbd50201acb80be3130006260102a9aaaefdf714bfb9bbdffd021698049c0503008914cf92a6f30111c1d82abc2000084301083f01073d01093101053501a20180008201e5a1f7017ff80a920e0006100117a4b98b010cff9824ca0a0006530100000200064f01091b01e9018f008201f49ef10120e305910e00066c01020100061401d7018b0082030507000305020c00055a010305018775008205e2dbf5016b9809a41000062d0103050200063a0130c78ef3b505a6a7a2dbe70227a205cf0503008902e58798e9011efe8938bf05030089000001aeadbcb10103febe14a20503008903050737000a0101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block4 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨23,1,true⟩,⟨31,2,false⟩,⟨37,1,false⟩,⟨97,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      9 127 0x3050305020500051b01030502000c2301000003057304010008000706010305030508050007010106530103050bc8caaf0d91c2e50204ecc1169010000639010305090000006d02019c66703901aa671e01301701010c0502000001080081000003d5dfbccb02ccf6b2990201b3aef50186cc050300893700050101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block5 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨23,2,false⟩,⟨31,1,true⟩,⟨37,1,false⟩,⟨97,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 257 0x18d0203000501b6018c040200040005019101030502000b019e01c492ed9903eddbbcb3021d8004e4050300891a084b7702a001ec0193352506240d0c0000007102a22a01822d01c60d100a070a00000001a2274a0401d20286714010110a0000000470018601ba01945e01917801901701010c59000b35010108008104000631017f04010000010300817f020100000405080004050305080077020100000305082000090101065601030501807100822d9ffdf7349ad1fd11b3c5ff0306c4ab19d819000633010cb5f9930baba4b103e3e1bb0302bf820fee050300890be397bfb309b7e28d910e95aac9db0301f1e0d1019ca1050300893100050101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block6 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,2,false⟩,⟨23,1,true⟩,⟨31,1,true⟩,⟨37,1,false⟩,⟨97,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      19 320 0xa80aad296fb010aac02ed0b000601e301030502000400064a01039d01a003a92a5401d83069100b0c010c0000000f04c501dd3d02c82602901e20030a23000f48010107008100000007000832018904010004000d060103050305080002b92f7f01d26702e71001f03b15080701010e1900050c0107670107340101d1020300053c01d0040200000592a7b501dbb7e7021bd6059e0503008901f7c091c70102b0bc11b00503008925000f0101082401f2018e008201efb6a4a0b10103c4bb12f205030089030502000305021c000571010305019bccc90b81c9c30271e909bd0f0006130103050de5fcd3b5010bc7d722950d00084601079ec2dfad012bb505ed05030089028bdd818d599f80af0220f3b339d21d000621011adcb7c90104b4b5158d0503008937c489aea90103abdc9901cfec050300891f00070101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block7 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨97,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_22Block4 (.cons fangRankNineRaisedNeitherAt11At13component_22Block5 (.nil)))
      12 228 0x5018001040081019305000508010192020006018201040508030005650103052ae5fde701c5c8f28d019dc18a8f03518e08bb0503008919000c0101057401aee0aa9902caa79ac3021afd04ce05030089030501867300823fc6c58d2b9d808f3abfa7c50307e69b1c882b000a7e010617010108008100000000710900050701700402000003050305080a00093701340180180b462601db4530180c0903010e05020000000001b50666453e0101bf480c0401080c0000000305092c000925016902010000000003ac97fcb1018edda9bb020196a3ed7b99050300891c00090101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankNineRaisedNeitherAt11At13component_22Block8 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨97,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_22Block7 (.cons fangRankNineRaisedNeitherAt11At13component_22Block6 (.nil)))
      8 237 0x501b701dad7e10486d0eb04bff999034ce407e40503008914000633013fd0edd103b898b79b0192ddbd890310d203cf1300060181012eba8d9d3dd9e1df0201d8b20d88050300891200085801048501a900826cb782932492abb10240aa078f130008670101f1019b0082018f89ddfb0194bae7a90196a0bfe30301b78d0c821b0006140137b6f9bf31eb9d950212ccad2bab0e000756010719013a9799d9010cac038f0503008903050305021200053a010305068bd8ab012fdd06910b0006160103050dc1c7d31dd989f1020187ed0aad100006100113f0d5b7010de68925aa050300890e000b0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block9 : (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩],99,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_22Block1 (.cons fangRankNineRaisedNeitherAt11At13component_22Block3 (.cons fangRankNineRaisedNeitherAt11At13component_22Block2 (.nil))))
      12 198 0x3050305020002afc9bcc7890113bb03fa110006110103f190dec70101b2d80bfe0b00085f01030502030007260104cfa1a30104c8ae15d70a0006750105730108008103000901010533010a01800119e9cfcf249bd6c50214c504920d000610010e9bbb990103d8c013ef050300890e00063a010305736f008238efe8e901d49b9ca30218a304c0050300890793bef78302b194fd8102028b880ef8050300890000000001050081030502370006010107040107000405030507000305070b000a0101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block10 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨89,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      8 271 0x513018e760082030506000a6c010305019979008203050483a4d9f50108bff81da61400076a010901a701776c00820305060006380104fdacb1e901d4b9bba307a9f29be10322b9059b1400061601019077008249a1a4d5a3010296dd0eea100006240102000305020500075f01019277008203050ab0e4a2ef01078fc21ae812000a3b0111e1c08314a8b8811595b5ab0302faf911a5050300890feca6db013fe0078b1f00053501d4a0c2b68b010287be9601a3900503008903050414000801010003056a6700823fe797b115a2b2bb0219c704be0503008901d691c4db47b0c1c9020299930ef2270006150101f6b4fcc55291d49702448be052f6050300890014000504010305070000000600
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block11 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨23,2,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨89,1,false⟩,⟨97,1,false⟩],111,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 190 0x6540103051801e62201da6d019802e00838040b020c0000001e028e65370302ae2a0601a4341801d90c27000b019501010802000752010e3601a1040100000305030502001002ed6c01d70183315d4a01c013051a00054501061a01030502030009010105170199040100000107008109000741019b01000641019a04020000018c1963018576603860160e0c010c1400051201770287774022032c019c06070a0d0005080103050403000a010100018b0200000305018a040200000e00
      (by decide) ⟨55, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block12 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨89,1,false⟩,⟨97,1,false⟩],111,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_22Block11 (.nil))
      14 128 0x305008003050200000001fd3d01c1061e220188712601d86c4812080a01100000006f7a6201f1019001ea01b2266c010a0000003400092101051d010105008104000c35017f020103000609010305090300091d017b02010000000019029f461402a624063a0e050a14000c0101007102010005000504010305070000000600
      (by decide) ⟨55, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block13 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨89,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_22Block12 (.nil))
      14 180 0x30503050305020700074b01000005f5040005080105f404030006190100010006340107010009570104bf020005320104be0402a50251425e47092001ba2c0901b0601c04010e0504000003051d00060401008003050200000002ed0a00062701ec0100062701051b01cd04010000030509080005010106320102a50200061701a40402000400050401030507000000029b0200000305029a0401950201000305018d04041b000501010003056f040100000800
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block14 : (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨89,1,false⟩],99,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_22Block10 (.nil))
      10 218 0x3050305030501d5fd8902c29bd30253d80812000576010801ca0123be8d9901129203e40900061d0102d301b20082030507090006430193b0eb01468e07b805030089030504000305029f01a9008208e799930101c7c80cc622000614013fcad0f753f5aefd0214a2a92d9f0503008912000868012191d796c70115d004900503008902a2cbeb07a3abf9023cf906f70503008909aebae29910d5d1dbb302059eb817800503008933000b3101072501030548a8e2e50193fcd8f70202c0d20ff4050300891500060a0107010105040103050700000000000800
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block15 : (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨89,1,false⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_22Block14 (.cons fangRankNineRaisedNeitherAt11At13component_22Block13 (.nil)))
      17 102 0x30501bb0f1d01e501820c18019a01f22401903612010e0000001a00064d01019b4301a1305301c101c3446b0d0c0d0c1100070b01010700810400082e016d020100000105008100000b00160601030503050905001401010504010305070300060101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankNineRaisedNeitherAt11At13component_22Block16 : (⟨[⟨3,3,true⟩,⟨11,2,true⟩,⟨13,1,true⟩,⟨23,1,true⟩,⟨31,1,true⟩,⟨37,1,false⟩,⟨83,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 115 0x108008101810241300f01b4170c0f0181018d1833460217000a36010c38010e4a0101810212770190482202240e350524018133010e057f02030019000b3f0128510177020100000500062001070002000a1c010b2a01050e01008002000e0a010606010305080003050807000c0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block17 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨23,1,true⟩,⟨31,2,false⟩,⟨37,1,false⟩,⟨83,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 137 0x305030502001ba9bcf9098de9d3021db104e813000611014e88d689910101dddf0d9d05030089030502000305021600052201030502000e0601137e010c3301870201a034101a623b12420801b8019c0d0c12000631010c33010e450101850201991f18121801b00c02851e010a050200001500180a01060601030508000305080700100101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block18 : (⟨[⟨3,3,true⟩,⟨11,3,false⟩,⟨13,1,true⟩,⟨23,2,false⟩,⟨31,1,true⟩,⟨37,1,false⟩,⟨83,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 198 0x305018974008201b9020a0005018301b804020000030507000801890103051dadd5a709e4c78d024fb508af0f001201a90105bda8bdf101e9e2e9fb4df6a3a90327ce05cb0503008901ee677001bc0379780189130d0a0000000c4e01ee2302b84020401b060a350006060105120102000108008106000a5501030501a304010007000912010606010305080003050080030502000305080002da83d502b5a6c7027fe10acf050300890fdcaf84a312aadaf6e10216fac332f70503008935000f0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block19 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨23,2,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨83,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_22Block18 (.nil))
      13 280 0x305030501a37f00820305020c00066c01c304010004000906010c01d9012f96c3bd448cc3bf025ee509920d00140285012df6d339deb1021fc304fe05030089030501af018000820be4af9f0a9cf6f502098ecb1eab050300892900096901a77d00820fccc2ad0ac0ae8f0207d1b41be212000601ad0108edd0db11acbdc905e494c30303b3db12c5050300896654018f01ac01a402850f0d5d030a00000001885001e701be0901ac3f01bd01901212010c3b00097001010800810400066301030501930401000700091a010a0a010305080300070c0100800305040500050401030508002ff5e8a701d9c1888d020afdb0239c0503008906b586929f8108f8b0929aab0201fcc3e101a8f6050300892f00130101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block20 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,2,false⟩,⟨23,1,true⟩,⟨31,1,true⟩,⟨37,1,false⟩,⟨83,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      27 220 0x30503050400081b01048c01a90082019eb6f70128d605d505030089030502001700054701b901a4008203050700030502000d00075901cd018e00820500170601051301080001f90400061101f80100061101030501d50400060801d4040200060701bf0100061b01be04020005130100000200050d01b50401000001af020000030501ae04021000280101064d010ca1a2f7010dc1a224f80a0006260104fed5f3f7e503b4f9cdf7f7023ba606eb0503008902c19af6bf0126b9e03ea82000061301059fbfc4b30103f3eeea01e0d8050300891100050101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block21 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,2,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨83,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_22Block20 (.nil))
      8 239 0x601c60106e201cc008201bcd1d302b9e2c10259de08b513000522010a01b101800305020057ac97eb0194e9b7f902138903f5050300891700050185018601c0008204c49def0101fcf20e9005030089130008690105e401c600820305736b008202d7e7a1014b9707d9050300891900064a0102ca01b5008228a0ae991be887b30201d5fe0cff14000626012197f7f0dc870b87fda5c9ad0221c205920503008902b3add0c50115ddee2eec20000e44010602010305020300053101030503050000030501f4019c00820280b1e101019ee20b9818000610010da8a9ad01108ffb28ad050300890e00090101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block22 : (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨83,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_22Block21 (.cons fangRankNineRaisedNeitherAt11At13component_22Block19 (.cons fangRankNineRaisedNeitherAt11At13component_22Block17 (.cons fangRankNineRaisedNeitherAt11At13component_22Block16 (.nil)))))
      14 271 0x6cbedcbd5db0118cf04b40b000611015bececc5a30101b9e40c8d0b000e5d010108008101810214019b277701842d6d4701190a057f02030019000c06010541010801000b2f010cadc0c70138e706d90503008907de97ce838f0135da9849d31900062901020003050205000a0101071b01756b008215cff88d014bf707de0d00071d01056e0108620107be97d7013fcf078a09000a4901064701019cd4cec1028bedd4eb021cae04dd0f00061501766d008205b4e78c930112b1f12b8c0f000815010000059ceaeccd0102f0d71187050300890305041400073201062401189697b5010291c40ed80a000610010ff0f7cf0101e5970db90503008900000011000504010305070300060101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block23 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨23,1,true⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨83,1,false⟩,⟨97,1,false⟩],123,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 218 0x3050305020025018e018a01de0d01915f029802ee030a17000512010201000501a2010001000c01a40199040103000673010750019b01000650019a040200004a1734011d131503af3c0b01010c000000622c01039a2001b41c1412070a000000028722137d6e48314719230c01cc04090e37000901010925018b01000625018a040200051d0106520102000000010800810800081c0101930203000518019204020004000837010b1f010185040100004401a8021604430a7d15202c090c140008010105040103050900010700810305090b00100101000100
      (by decide) ⟨61, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankNineRaisedNeitherAt11At13component_22Block24 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,2,false⟩,⟨23,1,true⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨83,1,false⟩,⟨97,1,false⟩],365,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 205 0x52d01050e010000030505f50600066b010a01dd0104bf0200062101be0100083e01020100071b0100800200061b0104e1020005080104e00200061d010080020006019d01020100061901e50100060801e40100083b010305070300084501eb01000645010180040404019302953d03d4080d000c2301cb0100060801ca04020006410105090003050906000b0101052b01ad0401000003051a1a02dd38018e02d61d3d0190010a000000001a00091d0103810200050801038004020005000504010305070300080101000100
      (by decide) ⟨182, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block25 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨83,1,false⟩,⟨97,1,false⟩],123,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_22Block23 (.nil))
      12 281 0x305000001d50600060801d40402000501a501060a0103050903000501b7010f5001b9040100000167161c02cc02af01e01801c001820d30011700054f013264132a019406bd019b300118180e000514012502bf04d40801a020651201876220010c0000000015000c6901c7040100003118018301845101d902b9664278180c0c010e1800054b0102000305090006000535010a7601af010006018801ae04020000164401c803cf2404200190244701912003020e18000953010405090300070101055801af04010000331006245d561801e010180c0d0c00000059216001a50e3a01901404107e030c000000166231018c783001b9271f020a35000a120107008103000d010100019d0200000305019c0402000000001000
      (by decide) ⟨61, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block26 : (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨83,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 145 0x601ab011001e72d049201b923123308000d00080601010702000a21010187020300051e0186040203000b500102008103000c5901018104010000010300810a00106b0177020000030576040200000601cf03fd1e79035c01cf040203010c1b00071f010e35016d020103000a2c010e0a010a0601030503050900010800810a000d010105040103050700000000000800
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block27 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨23,1,true⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨83,1,false⟩,⟨89,1,false⟩],137,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 194 0x3050080030503057e019f4101980297181450018807654823020e000000010820000518010800810300075801a3020100000305010600810000019b02220192019648114206024618180d4d070e0502000000005001961e2a0b5a3e0a25083f2448240a0812011200000028420303820b019501c210084a000e3b01bc019c690c1d5b028d0b01010a0d000516015f01f601ea01dd3904019613461336370c110016010100018b02685a2f01817d012022020d0a0502001300050401030508000400
      (by decide) ⟨68, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block28 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨83,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_22Block27 (.nil))
      13 286 0x2da9d0300053e0102da9c0401ad8f070005530101ad8e03000a5201020003050000030506090005029f010644010701000901ef0104cb0200061701ca04020300056b0107670104a30200052b0104a2040295020100030502910404000010000602010305008003050807000801b201df0100064601de040200053e0159170d1c02b801c61848186c01cc0e000514010601d901ae121a01d402b811371818010c11000d4c01076c01d10100066c01d00402000045019401ae490b028e2a02b8562223020c0000006c0e02b001a112080188240c0216019048019024081a0312310005100108000200061201093301d10401030008060101070081040006010108130101b7020300050e01b6040203000701010003050189040100000900
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block29 : (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨83,1,false⟩],85,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_22Block22 (.cons fangRankNineRaisedNeitherAt11At13component_22Block26 (.cons fangRankNineRaisedNeitherAt11At13component_22Block25 (.cons fangRankNineRaisedNeitherAt11At13component_22Block24 (.cons fangRankNineRaisedNeitherAt11At13component_22Block28 (.nil))))))
      18 205 0x30503050400061a010e01d501018702010400065e010901000740016f02112a0a01ec076c727c3d130a05020011000504010305070000006d0230072101a725350660301404190c05020000001b000504010305080300093f011ec1040fb50500053f010fa00403000003050305008000000f8710000508010f8604030005310100800305000003050409000d4301030508a904049d0700051901049404030000000002ed0a0005180102ec0401bf020100030501b60404000000007b02000003057a04021b000d0101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block30 : (⟨[⟨3,4,false⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩],153,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 116 0x55601d9c48987ed05bcc1dcaacf0209c203bd050300890697c689017be00cc61d0006160102e1afb6d3c775e5929bed021cc7068305030089000000001800121e01060c01030501020400060c01030502000a0c0108160106010105080104008100000000010500810305070e00160101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block31 : (⟨[⟨3,4,false⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩],141,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_22Block30 (.nil))
      13 168 0x305030503d3e2b101018ce10cf10e0008630126a7869f0120bd0698050300891fc2c1930103a6a316a817000e690107100100030507040005010106590107fd888a918f0c8cd4f99b85020aa303c6050300892d8f9786c3010185cb0ce60503008903050400000019ec8bad08ced98f021ee906930503008949cd82c9010390e1169505030089000000004d00081201030503050000010200810000000003051000150101000100
      (by decide) ⟨70, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankNineRaisedNeitherAt11At13component_22Block32 : (⟨[⟨3,4,false⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩],133,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_22Block31 (.nil))
      14 168 0x3050200060401070100055501028a8f90ceab09b1cfd78fb9020be103d905030089098da6af010198f40dab1f0006220101a2daaf8171b1b6ab0223a406b40503008917e3958d0103cade178d0503008920000601010845010a1001085001062d01063e01018ce6b5011e8705f505030089030500001ae4b9dd01028ec411df1b000a1701030508b8b9ed970106abce1ede050300891100080a010a060103050200090101000100
      (by decide) ⟨66, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block33 : (⟨[⟨3,4,false⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨127,1,false⟩],129,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 217 0x1beebddef0112b504ab0503008905b4deb7dd010fb703fc050300893fc7aea74bf4ba8d020ed203ef2900050e01bbb8fb0101bead0dfa09000677010400000057d48af553a6aea7022bf606da0503008948a597f10104bb8818961f00066e01000002000a018a010a1001086e01067201086601030501d502182d331c1919191001fe030a0501d30203000078bdb90120f3069820000630010c48011690a9810102d0e412c8050300890e00061c0108aeab830107f2ad2094050300890e00060a010806010000030500000305010300810c000d0101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block34 : (⟨[⟨3,4,false⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩],175,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 119 0x3051480ccf9011fc006d60b000610011cc1d2e4910173c20ce3050300890305041100050101093701050100064d010b5101050401030507000286e7e4e3890109e903ec050300891300061401061201010802000c1e010305000004000510010300810305070600090801010500810400110101000100
      (by decide) ⟨87, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block35 : (⟨[⟨3,4,false⟩,⟨11,2,false⟩,⟨13,2,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩],241,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      21 114 0x3050700049097c501289508fd05030089030507000000098bf5a707d0a0cd0226aa08f00503008901040081030502000305000000350005040103050700010006000824010a0c010624010100008101040600050a0102008103000606010105008100000305010300810c00270101000100
      (by decide) ⟨120, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block36 : (⟨[⟨3,4,false⟩,⟨11,2,false⟩,⟨13,2,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩],213,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_22Block35 (.nil))
      16 186 0x10d193c7939305c5dbed86b102118705c011000c500102db96e1bf02b1818b950223d607fa0f00061601030517a1b0b507e0bae7020388b71ab010000945010b490102a28b9ce1cf0110ce05b90b0006530100000200064f0110c68db3017fb10f8c050300890d9adb98990102fe931a921800064101113f010504010305070008ede2c90bc0b3c3022cfe099a050300890305030503051696ed850102d8f219bd050300892900060a0102010007060103050200130101000100
      (by decide) ⟨106, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block37 : (⟨[⟨3,4,false⟩,⟨11,2,false⟩,⟨13,2,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩],193,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_22Block36 (.nil))
      14 284 0xfea808d0fd2b1ef059bbba50316db05f411000d7d01b280efa102b4ccf98b022fbf08c60e00097d01e3a3f93893ded30201ae9410af050300891cbee7eb79f189f902048abe1cad1f00177f018f9cfb1f9992a902179305ff0c0006170107000cfbf19d8b09b5a3e3d90214c805e911000c6c01039eeabf97018aa3bfdd022b8108b50f00086b0130a2ecff399c99d502019dda100d00057f0101a4ef84fd01a7abe8ff0203d98e1bf61000126b01051901e1b59f8b9f06eec99b8bb50212ad05d30503008903050000030503050199adb6fb338f92a90226b008962a00062a0103052f8089c33ba1e8c102018cdd0fd40503008902a9daa4c902c48185c30203a6981b8f05030089000000002c000a0601030502000d0101000100
      (by decide) ⟨96, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block38 : (⟨[⟨3,4,false⟩,⟨11,2,false⟩,⟨13,2,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩],173,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_22Block37 (.nil))
      14 207 0x5ceb0e10888facb021bf2069f0503008911000f019c01e0c7bd0101d5ea11a50503008901fc81a4b701c4b1f3bd020581c01df91d0016019c0136f4d6bf011ad40691050300890d00064d0104000305020008b1eac0e999010aa303e7110007170107640119adeadb011cc906c305030089030507000305039abf96b30188eab2910217b705f80503008926000638010305030503050200030505d291870101b3d110ba05030089028b8c9d9502b9e7838702049af31cc0050300890000000030000a0601030502000d0101000100
      (by decide) ⟨86, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block39 : (⟨[⟨3,4,false⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨167,1,false⟩],169,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 226 0x3bdeaab0792dfb9021df206ad0503008911000801b601030502000305039bd79f0101e59911cc050300893993d1dd01f3e9bf9f0205afcc1ebe23000e7f01087901029fef8eee81010cc4048e0b00054501b3b8d1aacf010be303fe0503008901a4fad7ed0189e686cf0223aa06f41d00063c0103d7d6d5c3c3010ac003e20503008908c9f4e51781cef7020181c60d9d0503008903a18dc4ef02cfdb8be502b4caa3b7030384d216f53600061d010a31010305030505b1e18d01608e0bb205030089110008160101010200080a0101060081040006080103050200070101000100
      (by decide) ⟨84, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankNineRaisedNeitherAt11At13component_22Block40 : (⟨[⟨3,4,false⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨163,1,false⟩],165,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 493 0x1a83a58f08d6b78514b5e9d7031af206b705030089150009018d018add870117c505c508000602a3010570018212daebb90115ac0509000502db0105610180e2c2ab0180a0ebb90242ac09a60e0008460101e2f5d3a50113dc05890503008928b88dff1eabecd50212db04f80503008909818bf30101f3a111e829000615010295e889d95ccdadf30205d9e41eed0f001602ee0118e484aa908d08a1ac8e85af020da704950503008907f8bce2a5e302d2e9cbb7a1020cbf04840503008963fe8da90293ecafe304c0fe91a10325bf06ff3d000645010f93e3e9bcc70586cbf8beed020b9203e811000501dc01f989c11ebf83eb4597d7f9030189bf0db2050300893ddee5c301d9a0ec81028d8c98eb03039cbe179929001001d6011fc5c7b1011be9068309000538010514dfeac906f5a3c30266810bc4050300894f8ee6ab4bc59fa90202b28413fd20000a019801358a9fc30117a705c10503008903b8b297b3c502f291be81970208db03af0503008911989ff6f7015fea0b972c0006140112e7a4e506a2b6f702029fbe13ae0e000614011ca2b2af09b690e50206debc21c50e00083a011794858999011cbe068c0503008902b2d5dc93cb669cc9b1990255bc0ac71e000614012bb590e161a499cb020280b412a5050300890000000016000a06010305000000000600
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block41 : (⟨[⟨3,4,false⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨157,1,false⟩],159,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 393 0x6e78589ce9b0c98ef9ea7e5020e93049f110005018b01c8fbb3afdd089dd8abb59f020da5048e0503008902f5ffd49704cffac0dd03aefbbd9f0327f1079028000646010aa59bf6e0f90fa386e6bf93020bed03f10503008950cde3ff37a6b3d54ba5e0c7030192a00dd2050300890495ef96bd04bba7c6bf04c7e581950303b6e117d14000100289017ae0cf011dcc069105030089030502dbbf970881cefd026cc10be0050300890fb7a6a50592b7b70202c5c4142c000b01cc010cade5fd0118e505cf050300890194f4e0e2fb31d1caf6a90209a203b7050300890cea83e0c90165f70bb22b000614014ff3a1db3e91a0c90202b1e613dd0e00061401168ee1911f848ddb020795b422970e00086f011081f1f50ba9b7a7025af50ae10503008968b4f5df75cee5f5020290df12d11f0008180102ef8dbce104c1a1b9cb0202f5e115e8050300891400063601549fe2b2e965edf7e6a3021aa3ea41b910000616012480ccb8bb18a5ce8ee9024eebbe71ae050300890000000018000806010000030500000600
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block42 : (⟨[⟨3,4,false⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨151,1,false⟩],153,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 389 0x14e19ce9d1108e88bf8b020fa304aa050300893de5c7df0186a98bf5019ebfcda7030ead04990503008902a8b7879d62e7d7df0281daebf5032b8707a23d000646010d8984a7a09304add6e2b5b1020ce603fb0503008912fdd1953d83e38714abf6ad03019df00df527000532018af084bf02c8a6cbd502b28e8e870303d9d0188d14001002880130e39a85011ff906a109000538010505bdc3bd0fc0a8bf0275910bfe050300897eb79da75ba886fd0202dfb314e120000a5a010ef098bf011ae105dd0503008903b7ba830192be81026e840bcf05030089478aee8917d8fa830202ca8d148f2c0006240128e1b892b10dcb92dbbb025a830ac1050300891d929caa9b0107dea822ed1e000a700106d4f9e7029ca8cd0262910afc050300893ebfb1b53e9eafe70202a6b513801f0008180102afe4ca8b049af0d8d9020393bb169f050300891400063501018ef4bae32fd1bea1021caf9342de0f0006160106b5dcbca91adcddb6e302558dbb73cb050300890000000018000806010000030500000600
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block43 : (⟨[⟨3,4,false⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩],153,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_22Block40 (.cons fangRankNineRaisedNeitherAt11At13component_22Block39 (.cons fangRankNineRaisedNeitherAt11At13component_22Block38 (.cons fangRankNineRaisedNeitherAt11At13component_22Block34 (.cons fangRankNineRaisedNeitherAt11At13component_22Block41 (.nil))))))
      17 284 0x4968bf101b283fb11acf8a9031fe606c705030089150006018f0142c68901198505d208000501d80105030501c501c1008205e5d1870115b505bc050300891600051901b0b69b9501c0a8f5870244f009bd0e000a470101d783c39b0114fd05950503008902c4b9c121ab95eb0213f305840503008908a38bcd010282e0129329000614015f93dae71fdbf3cd020688a21fb80e000c7b010c0181011d8ee99b93010bd904850503008951828ba9cd010afe03f5050300891ba9f8e7098dfdcd0220fb06e52900063a0101e9d8f7f2a90109e603d9050300890cb2a0cf1980c3c50278ee0d80050300890392d1f0ad02caf1efcf6ea5fac50302eacb16c20503008900003a000a14010305030504000c080103050200170101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block44 : (⟨[⟨3,4,false⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨149,1,false⟩],151,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 329 0x6c7f3a8b301108c04ad0503008904f2f2a501d0fbb7020f8f049c1b00056b018091c9ef01becbb9a5022daf07a80e00063b01088bc9b2fea1010dbe03fe050300891599cc971987e4dd0201a6ad0e81050300897afdc3c501edd5e0d703d8c9df9d0303f38718a135001001e3010305030506cb8e8f017bb60c8805030089018688e19d018f83c5bf0202f2a214f30503008925000801b40101d4b487f3010ac503c3050300890305020064d0dcd34585def10202dbea14a02000061f010a90abcf8b015eee0aca050300891eb8c3d5f9010893be238a19000a6701059dc3fd0167b40b85050300896e82bff74e8a89fd0202b69c13901b000812012797aec90103a98f16b2050300890e0006360107e8b7bb9102cdbd93db021df28e43971000061601168cc791b313d4a1d7910259d6ac74ae050300890000000018000806010000030500000600
      (by decide) ⟨75, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block45 : (⟨[⟨3,4,false⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨139,1,false⟩],141,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 428 0x16f3b1eded18c885cabf0211be04c10f000601ae0101aa019e0082028fd885bb5ac881e901efd6dfa30310b604180005430108de86b102f4d7bb039f83abe90331a407c912000860013e9ec7b3bf1593a5cdbf95020ed304900503008931c0d88342f1ac812fbeabab033c9e08af0503008907d3ecba890be384ae8308c4c6f2810301b4db0ec03e00061a010492ebcf9b02f5cfe4c97cc5a1c303049e92198f140010028d010495a6f90124c806c30503008903050cd68ad10ac2eadb0201868a0cbf050300890d97e0f335c89dc10203929e15d12f000a01ce0112df9f9b011ed105fc0900054901cfe3ef02b1f1a5027df90c8d050300891f9febcd0ab5a3ef0202f9ed14fc1e0006140117b99ee71fbcf7cd0208edc924a90e00083e0139ebfaeda10125b806cd050300890298f6d6c7e35dd29ceda10270aa0bb71e00061801030514b39a97a9348b96ffe30202d18013e7050300891600064a01019c928ac501fdcabe97020ae9bc289410000616014f9e8c9fcf3fa6afcac50220bcb645c710000616011eecf6f2ed22ef90f3cf0261b5a478bd050300890000000018000806010000030500000600
      (by decide) ⟨70, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block46 : (⟨[⟨3,4,false⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩],141,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_22Block43 (.cons fangRankNineRaisedNeitherAt11At13component_22Block42 (.cons fangRankNineRaisedNeitherAt11At13component_22Block44 (.nil))))
      16 234 0x397b4d90187e6f3021eac06dd05030089110008490103050305020003050da7f9a90114bc0595050300894b9501028a8f12d11d0008160171ebbfbf25f995950206b1f920a30e001a01b30108e2c9fb0b85f9a913f6e9e3031fcd06d711000a120170b6d3011b8305e1050300890c00070186018211fe8fed0114ef05ca0a0008170102a6dedfc701e2d88fed0242e809d50f000a4a010186b5bec90116d205a20503008920c682ab1abd9bb902149905910503008906fde8af010286cc12c129000817013f9ae78d0185bab4af0206c5fa20870503008913000601010a060103050200090101000100
      (by decide) ⟨70, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block47 : (⟨[⟨3,4,false⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨127,1,false⟩],129,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 519 0x5d7a298c911afccf1c30215e204dc0f000564010501ca01a5008201ebd2a9f74ec68dfd01d9dbd9ff0314b904c90503008930d7bde501cdc1a9f70281e4cdfd033dad07f6310008620115bcf6b8cacb10e0b8f28e9902129e04a90503008926bed9df0cea9df532abdfa7034afe08e126000501b301e6efa59d0abedad1df0cdbfeb5f50301e0fb0f961400077201a2ef8dd701fafbcedd0298aab9df0305a2f31aa414001002e701030506e4b7af010f96030a0005019701649dd68d21b4c7af022dc206e90503008911000602bf010ba495d709c2b79d0237d107c50d000501e401daf99385039ae0b7d70201a6f40d880f000701bf018befbacf5fe5bbb50203f4dd16d10e000a6b012aa9e4d7012691069f0503008903fe809102dbaadb020ea003e80503008905f3c1bb01019ce50cd5280006140148e3c4b15fa1c1bb0203d6b115f80e000625010fa89a81991ce1f680b3020180a40bba050300892c9ec08d93010b839326801f000a0190010ac7c29508af9687022ece06f40503008901ccb5e6bf01c0b2c29502018bec0bfb210006140103f187bd2ad9ccbf0203a3c414dc0e00062501019be7e986f7010dca03dd0503008902ccbe908902a78bb083020dbcdf2a811f0006160149d3afb09b3db890d0890228b69e48e210000616010ae9ecc0d103cdf9c09b0279a2da7e85050300890000000018000806010000030500000600
      (by decide) ⟨64, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankNineRaisedNeitherAt11At13component_22Block48 : (⟨[⟨3,4,false⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩],129,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_22Block46 (.cons fangRankNineRaisedNeitherAt11At13component_22Block45 (.nil)))
      18 257 0x1948cd931aef301e6aef10319ac059a100008720101deefb9a4e34aa5938ca17debfd95cb030ea903f50503008928dfd7ebbdf90103c501f90503008907b1def70ca898fd026dec0aeb3500065601030502000901b60105040106060103050700030507000b90b4c703dae6ed1099cdcf031db906fb190006130105018301818eff011ad306800503008903056aa1c10114c305e816000614012ae0c4c301faedb1c10241f90a890e000a4a0101a4e0f28d0116a905bf050300891ed087b726fff2bd02149f05ac050300890e8adacb0102879913a529000817012cb4c1e101efc9e4cb0206ba8e21b5050300890000000017000e0801030502000d0101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block49 : (⟨[⟨3,4,false⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨113,1,false⟩],115,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 395 0x598ff301199e058008000601e70144fead994feddeb30215d404ec0d00050191018189a0cb639be9990240fe08b30d000a5c0105cbf789f9c501159204ca050300890ab28ab10aa6ccbb0250cb091b000501ca0104e1eef7930ae7dac2b10ce9d3dbbb0301f1e1108b1500081d0102c483b6f903f5aea6d304b0bccbf103068eb41bee15000636010a0289010a4401039f8dd90140bf07080005290101d1de80ab45f4d5b90201c1bf0ded0f0008160123e6b4b16ea2e19b0204c4bf17ff0503008912000801c1010305020003052bfddf0110c304860503008903050215000501a20111da85bf4cf3d7950204a1a817a10e000737018aa8bd1cada5bf020ce3f828a4050300891100057b01c5a79b01368507a9050300895ebfc1d11fbfeb9b0201a28f0cd71a000614010ea0fef357c893d10203e6ae15fb0e0006120103054af296e7010fcfbd2cc50c00061601448b86bcb560bcaebee7022eeeb94d92100006180110dead9d9f1e94f8acb502018ccbad0185cf05030089000000001a000806010000030500000600
      (by decide) ⟨57, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block50 : (⟨[⟨3,4,false⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨113,1,false⟩],115,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 260 0x305030503a082e90110fc048d0d00064e010633011ba584bb0132f6078d0503008933e9c8ff0105968419d017001901e5010901d50106968ebf015cc509ca09000b2d01ffccbe8501bbb5d3af020295d010cc0f000a01a00107f99dbd014dc408e20900062a0104000305019edffdb701e189e6bd0201e8cd0f9814000820013edf9d0129c906b60503008903056dfe8e9b0107bca31ee618000829012eeac1d7338eab9d027cdd0b8f050300892884a4e6d10dac8ca29b0216b4e935ad2100082a010abfff8503bfffd70202f69813a2050300890bcbd595f336fcd188d102439ebc5cb405030089002700071401030500000305030507000305070d00060101000100
      (by decide) ⟨57, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block51 : (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩],115,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_22Block33 (.cons fangRankNineRaisedNeitherAt11At13component_22Block32 (.cons fangRankNineRaisedNeitherAt11At13component_22Block48 (.cons fangRankNineRaisedNeitherAt11At13component_22Block47 (.nil)))))
      16 217 0x4df94aaacf308adc3a7f9d102169307a511000801b801056401abd28b011a9206a30503008908d6bbb50115a0068a050300890284edb29f01c38ebbb5023fe20ac5280008330172dde8f10115f305df050300893b96e0b2a30288b99890e102138105cc050300891198cfc70101f78e14972b0008180102ba8b88d501d98abfc70206aabc22fa100006380100000200080801083c0106340128a8b2baf285010c8f03cd05030089030503fda0d1015cf909fc05030089000003052200060e01000001050081060005010105040103050703000a0101000100
      (by decide) ⟨57, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block52 : (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩],105,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_22Block51 (.cons fangRankNineRaisedNeitherAt11At13component_22Block50 (.cons fangRankNineRaisedNeitherAt11At13component_22Block49 (.nil))))
      20 202 0x3050305070500077901083a010df69f830a86a2c102198b04da0503008944e6a882e6ed0104e20286050300890e84b18d0104c18916c92a0006190102010009019001028be2d1013fd807bf0900063a0105a79a8acb015bff0981050300890e00096b0105040103050400000500050401030507001d9394acdd0118f207dd0e00061f01063d01030503050200030501a7dca1e9ad0111c505f705030089170006240101f2cd8edb01c1a0c1c90205dfc82587050300890000000018000e080103050200110101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block53 : (⟨[⟨3,4,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨101,1,false⟩],103,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 294 0x30506e5dec1012ac605ed0b000b4b01a101800082328dceb3017fd40a910e000a4a0102940196008230a9afe9e90102fefe11c711000717010701bc0106deb8a30123d305ad0900085c01030501877500821792f4e9016afb09a310000a01c90101ff0192008206f9dabb0102c0f11088100008520104f58398b0e303c2c8adb2a1020d87039e110006110101c98cee8f010aa79720ca0503008903050400000053d588faa91bf1d8a8e302279705ce050300890d82bac2ad011ef5c738b73300095d01dfe6fb079588a90275c609dc0c000539018294e387015ce0d761df0a000839010a350108849cd301579b08b00900061e011dc9a7c901498907d50503008901f982f88d01158fd72ed205030089001d00060e01050401030507000000030500000a00
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block54 : (⟨[⟨3,5,false⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨101,1,false⟩],103,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 435 0x5bba9d4fb01188805a50a000601eb01069fd4d51bc2d0c70214d50590050300894d8ef0ff19daa5d5023e8008f105030089220007028b018999e9fcd101149504ec0503008910e4fe8d11eac5af024ed609e90503008906a585bda7028cacbf8d05a7d4a2af0301ec8411813400081d0101bba2b4b503c7e3a5e704a1a3cbcd0305ea8f1dbc15001002c2010c46010390e6d50142f208bb0503008901a8f4e1df38a6f5f50201c8d70ed31c000816010f9ceffd0589cfff0204f5d119b10503008912000a01f6010305020003050186bcc301119104a4050300890305021600053f0120bafda351e9a9e10204cfbc18cd0e000828010ad3f98fd6b503c6d3859ce702128f041000054d0105cdeac7e9010ea6a72ace0b00082801053a018de78f013ace07df0503008902dda7f1ad74b7fb8f0201afeb0db51b0008160173c98c8779aaedad0204a092179e0e00083d0102b8a7d3bdcf02cfeca1fcc502169304d8050300894a909bab0111bd852f8e1f0006160159a9bce28167c6c0cbab0234b79151cc1000081a0113e98c9a831f98c2d68102019da5b5018dab05030089000000001a0006080103050200050101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block55 : (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨101,1,false⟩],103,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_22Block53 (.cons fangRankNineRaisedNeitherAt11At13component_22Block54 (.nil)))
      13 164 0x3050bc90895008208000a4a01030502000305089dd3c50101cee916d00503008902c4eba0cf02cd86d9c50204ecbb27992400125a010c0601064601030505b091e50112fe04ab05030089030502b801c600820305071a0005200110a9d3af01408407c20503008925a885e30106c0bb1b8d050300891b000801010816010290b8810101cffc0cf7050300890e00050e0105040103050700000003050800050101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankNineRaisedNeitherAt11At13component_22Block56 : (⟨[⟨3,6,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨23,1,true⟩,⟨31,1,true⟩,⟨37,2,false⟩,⟨97,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 131 0x305030504001c018a01010800810193020100090006680115010106150105e081adab0114b4a32db3050300890000001200074d0101c30205420c3b0190323a0e1303077118010e0501c102270c112d1a6c2401014701b31010050e050400002b001a06010800030503050600061101018b0200000305018a04020b00170101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block57 : (⟨[⟨3,6,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨23,1,true⟩,⟨31,1,true⟩,⟨37,1,false⟩,⟨97,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_22Block56 (.nil))
      15 159 0xe06010c4801056401080081018702010700146d0101b9020c127201160315300a0e2d023d0a020110050200001800220a01060601030508000305080001850206981c07e701df151c20050805021900100101064a0102e6b4fc970107e4b71c850503008901b2b5da8db70105f38e9c0294941d0008230123f5d4c50117ada730c80503008921eff7e8a50111d9aad603deaa050300891f00050101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block58 : (⟨[⟨3,6,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨23,2,false⟩,⟨31,1,true⟩,⟨37,1,true⟩,⟨97,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 332 0x79f2dbafab010eb803b0050300893728301501c2181f1d310e12040c1c0005300109000ec303d47e3e03fb5c04f4038c0184310a13000514010b053f114a16103f120f0d221e030e000011000b1d01240e10b00dbd2501d903aa1e05c40b01010c1200050f01030504000000010700810a0008019b01028d020927296650111403210522010c0502871300061e01000002870205e502f73e09fe08af096f08d6360d0a05028102031a0006360103050305080001e7024930176512018f016707071b010c0501e5023204bd04fc048b3c0eb11808d327070a0501e302050000030508006db6ed01ac9fcf0236b706f70503008902a6f5b1cb05acf0b3990209e483219f050300895a000d01010022b4a4e12efca1cb0220eaad39ca0f0006280108c0da8308e08481020181fc0a900503008907fc9dc2a30797e0cce10262bf8963de05030089000000002a00
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block59 : (⟨[⟨3,5,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨23,2,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨97,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_22Block58 (.nil))
      12 214 0x3050200076201f101000a620106600118cbde851ac3c4b70228b105fc0d001001cf0101a2d7ff7d9dd5020187c70aab0d00061601030516b29bdd2bd8e9ff020396d711f4050300891400082d01056201cd0100066201040100055e0103050dfdeaaf0121eb050a00051d010c7d0125fcad8d689ba4af0271c909bb0503008911000622010113351701d1134901b301230148454b0e1100050c01080001070081060006440102a504010005000f060103050800030573be92e9a768b39c958d0202b0c610b2050300891a0013010100030500000500
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block60 : (⟨[⟨3,6,false⟩,⟨11,1,true⟩,⟨13,2,false⟩,⟨23,1,true⟩,⟨31,1,true⟩,⟨37,1,false⟩,⟨97,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      25 148 0x8560108c7d799012be2068609000868010627010b060107210104f1020300050e01f0040200052b0106690104e3040100050005060108000200060201082501054901b1020000030503b004020000338ea7012b89078a0503008903051a0016010106310118ca90df01049bec159f0a00061901061701030506adcb929d010db3e024e505030089000003051500050101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block61 : (⟨[⟨3,4,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨97,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_22Block59 (.cons fangRankNineRaisedNeitherAt11At13component_22Block57 (.nil)))
      23 149 0x305030520cd8ff50154a208930d000a140109909bdf0101fce60e8f050300890e000664011106010d28010108008101990202df03a15601ef01ba08a05005b858010a0502001b00070601030503050805001501010a390106defadce90118adf031cc0b0008200101b8f99b0160b608dc050300890396aadbbb014989d155f4050300890000000020000806010000030500000600
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block62 : (⟨[⟨3,5,false⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨23,1,true⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨97,1,false⟩],109,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 366 0x30502ddf0f10110c904c105030089169caef307b48fd10231dd07e70503008920000802eb0103a5cda905c0eac302408508d10d000501cd01aff0abdb3ad08ec90201c0910efa0e0008160149d1f2d149dbce8b0204e9ee19f30e000c018b01158fa2c3010ed10490050300893fcdfbc91599fec3022bf30793050300891e000602850101808dcf01b2bcc50210b404af050300890ac0a98de50101b4be0ebf1c000a3f0114cfe9af2ab08de50204c4b5198d0e00096a018bc6ee8aad01129b04b50503008913e8cbf48d18dc9f81af020de6d62bbe1e000c019a0105ab92cb099a8e990239c207f30503008901e59bafe102c4f4facb0201acc70dd8210008160134bbd1a311bec5e102048d9d17da0e0008250101b1dcc6b70117a304f00503008902e1b2d7d775e69d9d0211d29530891d000818013fac938785158edbd7d70236cbf153a21000081a011fd4f5fd8f2391e5f7850201a3e3d401909c05030089160009010100030500000500
      (by decide) ⟨54, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block63 : (⟨[⟨3,4,false⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨97,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_22Block61 (.cons fangRankNineRaisedNeitherAt11At13component_22Block60 (.nil)))
      21 157 0x45be810118f004fb050300890498ee97830114ec04c6050300892db2f5f90f90fcd30213e304b6050300890d80d1a50102818a0ffc050300890305043c0005240143e3c5eb69b3d5f9023ba907d6050300893fc7f0ef0106839e1bd4050300891f000e47010616010a4901030507c50401060006110104c9020005080104c804020000030503050a000c01010c0c010601010a06010305000000000600
      (by decide) ⟨50, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankNineRaisedNeitherAt11At13component_22Block64 : (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨97,1,false⟩],99,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_22Block63 (.cons fangRankNineRaisedNeitherAt11At13component_22Block62 (.nil)))
      16 248 0x3eea5d98706a3daedad0231b00eb90f0006300103050305000003050791f6d916c4a4f30201ba81178c0503008901e9fac28b01beafd2d90204ae8427ff2a001001c3010c01bb0109fed5c4ef09a0d29ff90217e405b30f00093301820af9a8a94cfca1e319d48ba10313cc059e0503008902f6f684fb028df2afa901eaf192e3033ae509882a000a65010be681b5a0d512cff5e6a2c70213f604f8050300892fc8c6c1338ff2eb34a7d6f9034ef40a830503008909fcaaddc303a9b8f4c1018de8a6eb0301ecdc11ae3f00081c0102b0bdcc8902aa95e3c363b1f6c10305e1a61e890503008900001a00120a0103050200070101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block65 : (⟨[⟨3,4,false⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨89,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 203 0x2783a7ff014faa0f8a0900061701040003050200069ab29bb3910114c007d50503008903050718000d01a301030504f802ec008203050200030501998a890148d00abb0503008907f587ed9b0bee8dbf890d96ba85830301d9f212903000081c0135b4b691039b93fbdb02cddd9e890305b9821fb214000845010c410102b582dcf4b10107c802ee0503008901a798cbbd01e592d6bf0215a904e70503008912a0ba9f02b5c7e9b50201eac70ffa050300890036000a120105040103050700000000000305000000000e00
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block66 : (⟨[⟨3,4,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨89,2,true⟩,⟨97,1,false⟩],123,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 256 0x70401800100077701b90100065a01b80402000000000700054e01a5010006350101d067182a371f40011f412f180b0e0e10000716010401000d0101092301f501000823010297020300051201960402000501b701030500000400070e019f04020005018b01066f01028904010000235826592c213136131c1639070c0e1500065501055101010700810400055501ef022305e4038505b9167801e101871803810a0501e90203000003271e030f5948016b2004016b1005020d0112000000486f2e04711f0144093f03010c3d00070a010305090300090101050c01df02010300061a01000001b902012e330c235f1e11260604010c05020000030500001a00
      (by decide) ⟨61, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block67 : (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨89,1,false⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_22Block65 (.cons fangRankNineRaisedNeitherAt11At13component_22Block66 (.nil)))
      14 219 0xa018b010ad502000524010ad40405ab020100030505aa04040e000509010a650102f7020000030502f60402000000007b020112000901b501074101790401000048a6beabf1cd01048401e4050300890988d3fd099bd1ff021caa05a62100084401030548cedee90101fd8c0ed70c000630010e5c011bbc9090e6e50104fd01fd050300897ef8f301bcacd102019ab10b8405030089200006300168e4ab0172c509c0050300890acdd8f1015ffc08d90503008905d184b8d5011bdeee34f70503008928000c060100000003000504010305070300080101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block68 : (⟨[⟨3,4,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨83,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 330 0x305018781d70134e706ba0b000b4701f4019c00822cc48d8501019eb60b970f000a470105dc01b30082059be5af0103dba313ae0503008914000601da0104e8ce95012c9f05f40900086601030501cc018e00821a96babf010184de0a9d12000a01ea0104e601ae008204eaefbd01038e9a11dc1000085c0165eac3b36db5ad910213dc03f80d000501ac01abf684b8f901038c01c80503008920d9b489010ce58823f818000a5e0109fcefe8ec9912b7cec2b9b3023b950610000625018699f49b0126af983ea00a000874010e94dacb04dc9e990201b1c10bea0503008902f7dfa0c1011bed04d8050300890197c7e4f4d101738dc86be90503008903050433000501010a380103051c8e9ea3010183d90a980c00061e011682f5b9016eac09aa0503008906aeebf9bd011ff2e538e105030089001d00060e01050401030507000000030500000a00
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block69 : (⟨[⟨3,4,false⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨83,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 412 0x2afece7950113c805090005430160d980c4b30110aa05d40503008969f5df994cdb94b30230ff09e61b00093d01e2f7fbccd70110b205ac0a00051101d9b3bb0da7cfe902429b0aeb0503008909a8fae0b107dbeeadbb0be5daa9e90301c6d312e2050300892900052301a3e8e3930495a5b5b104bb8efbbb0304ded220c114001002b7010847010200030503b5add30139e409aa0d00057701c89acbb90394c0f5930201adac10950f0008160157eba4db1da3e1c90204aac31c800e000e5c0103055ad8e487f5010efa04dc050300890305021300053f012f99c59556de9787020488f51b920e0008280107e992ac86e502cddbb9acf70213d905940503008902c4bccfbf010ce3832f1f000572010a018e01018e8ffd9b2fafff89020192e10ee60f0008160159e08bd147a9a39b0203e68b19d00e0008270101d695fde4df0195e7ef92f50218f805da0503008975a18dcd0110969533fc1f00091801d9a2f8e750d6b7fdcd0231daf45a810f00081a01148fbcfab51fa5a8a0e702019aea9c019bf405030089000000001a0008080105010100030500000500
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block70 : (⟨[⟨3,5,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨23,2,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨83,1,false⟩,⟨97,1,false⟩],213,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      19 146 0xa3c010a120107ef040100000600075601050e0106870200060e01071a01b1040100000500060201067d01080c0105810401000000000800081c01051401f30401030006210110300104cf0200061301ce01000813010000049b0205000510019a010007210180030500000305040800050101051301f5010005080103f404020000030500000000030502d7040100001400
      (by decide) ⟨106, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block71 : (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨83,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_22Block70 (.nil))
      23 222 0x200064801051201f50401fb020100030501fa04030d000641012201aa01b15c0401941a0c060318390b020e0013000c01840102f90200061101f801000801a00102d3020300053301d2010006018f01030503b704f91307098001b303f82403aa407404c7150007390107008103000d3b01b304010300062301072b01a90401000030121301b8381d6424074206010c13000641010800810300060101063101030502910401060006210101db020100050005040103050700000001d50800061501d4040200050d0105010100018702000003050186040200000e00
      (by decide) ⟨49, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankNineRaisedNeitherAt11At13component_22Block72 : (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨83,1,false⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_22Block71 (.cons fangRankNineRaisedNeitherAt11At13component_22Block68 (.cons fangRankNineRaisedNeitherAt11At13component_22Block69 (.nil))))
      18 140 0x5250182030503050cf2bf8fc90101f7c12b9e050300891400060e010201000508010a4e01084c0105f2a6a30112d804e405030089030502e901f1008215000855010dae8ee9013b8c08a5050300893099c3d50106809f1df317000822010e1e01030539da8ef10101f9e10fde050300890011000a12010504010305070300050701030502000b0101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block73 : (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨83,1,false⟩],85,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_22Block72 (.nil))
      19 149 0x30504000611010897020300051d019604020300062f010bf902000549010bf80200067c010561019304010300050a01090e0104950200061a01060c0103af0401000500082101fd0100082101029b0203000510019a040200052b01070100052e010305028f040500050c0100000000019b020100090005040103050800000001990200000305019804021100050101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block74 : (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩],83,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_22Block29 (.cons fangRankNineRaisedNeitherAt11At13component_22Block15 (.cons fangRankNineRaisedNeitherAt11At13component_22Block9 (.cons fangRankNineRaisedNeitherAt11At13component_22Block8 (.nil)))))
      16 106 0x305010400816d021a01896003e0770198090501020a056b02031a00061f01030500000000030503050de486edab0106ccd219e80503008900001b000829016902023919019d02cf01b901f7520a0428090c050200001700060a01010800810305040700180101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block75 : (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,2,false⟩,⟨23,2,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨79,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 140 0x728da1011c8304d9050300890c000c2c010828011326010c1a01071201070101072e01082c01288b91c9011fa604fc0503008952385d0192741c01d93001c245170118010e1f000531010847010108008100007f0201000a00071001080601080002000624010305080300060101071a0101c9c7a3ab013ce306f60503008903050305041300060101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block76 : (⟨[⟨3,3,true⟩,⟨11,3,false⟩,⟨13,1,true⟩,⟨23,1,true⟩,⟨31,1,true⟩,⟨37,1,true⟩,⟨79,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 154 0x19c01c00194481b01ca01b1018112130a00000001c92f072e1f5601a202fc6040081206010e2600053e01020100064a018b02211a304501cb6c481818260a2404090e0501890203000003051b000c4b010d5d01053501090003050900010800810a0006440101890200050801018804020005000d1e010a0a0103050803000710010080020006040102010005040103050803000c0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block77 : (⟨[⟨3,3,true⟩,⟨11,2,true⟩,⟨13,1,true⟩,⟨23,1,true⟩,⟨31,1,true⟩,⟨37,1,false⟩,⟨79,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 169 0x18d0201903e034501af2501950b01cc010a05018b0227018e47332414303c01904d43010c0504000003052b000c4e010e59014401dd6d1b01db313605450201010c0f000510010900010800810600083401030501890401000001870a00071701071301080d017f020100040005040103050803000c0101000187ceea9501a0af8e870256b5f65db60503008957dff1a2fb419ebcb6a90235aba48f06beb205030089000000002f00
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block78 : (⟨[⟨3,3,true⟩,⟨11,2,true⟩,⟨13,1,true⟩,⟨23,1,true⟩,⟨31,2,false⟩,⟨37,1,false⟩,⟨79,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 151 0x305019f04000625019e0402000400090601096701087f01890100062f0188040200000006000f7e0102e7adcb02de8e990202e4eb10e305030089018f1400051f01018e04020000018d020b4201961916422d019901900e0a010c05021b00053201072e010828013901f31124265848246c480190174c0a0e00000003050900000001830201001f0005040103050803000e0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block79 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨23,1,true⟩,⟨31,2,false⟩,⟨37,1,false⟩,⟨79,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_22Block78 (.nil))
      15 86 0x80c01080201030502000305010500810a00145a010f94a5c10120b805870503008901080081019f021400052a019e04020004001106010800030503050900010800810c00060c010305018704010600150101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankNineRaisedNeitherAt11At13component_22Block80 : (⟨[⟨3,3,true⟩,⟨11,3,false⟩,⟨13,1,true⟩,⟨23,2,false⟩,⟨31,1,true⟩,⟨37,1,false⟩,⟨79,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 173 0x66201055201cf010006520104050800040006020110019b010291a2e7f902bf92aad3022bdc05ef050300890e0297018e034803f26015030c0c2100053f010405090000000600050801b5040200053b01010300810400052b01b1020100000405080004050b000525019201ff1b312a048e01de3001901206010c000000140006260101a3020100000305080001fd88c104fec2eb05ff80f90301869d0af105030089030522000f0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block81 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨23,2,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨79,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_22Block80 (.nil))
      11 243 0x3050305587e01b4029002fd20673908018434200f020e1700050e010000010300810600085e0101dd040104001601a5010601aa010c01a6011fc8a747918d54a9af032190058e05030089030529e690a31ff6d0e11cd1bbcb0309c9d31f8c26000a01970103050edfd8b91488e89315ebedb1030882f31cbb14000679011702f901cb552f6c01e97f24250a000000010800811500063b0101a50202bf147602873f01d9303820040c010c0501a3020300000305041d000b0601030508000305018d7d0082030500000000110008230106dfefe8bd029ffacdbf059fe6af950302a8eba701ad93050300891b00070101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block82 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,2,false⟩,⟨23,1,true⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨79,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      7 260 0x30545bc92f7010f9503ba0b0006190108018d013debc559f197023acd06e60b00063c010acef89d188da2df0201a6e70bbc0e000844010285b3faf90110f8bb29ae0b000c01c2014cfce5f5010cda039509000636010305020300053a0103c5bae90690bea30203d68b13a10e00063a01030504ab01ab008201b0e78a9e9f0104abc714f705030089030502000305021f00057001030507a2e18702b6a0ad02018be00ac010000610010cb0c5db010e98e925ee0a000725018ba18d05bcf0af0241ba0797050300897198878325ddad810228b2fa3ff01e0006220104c7dbbea90106d2f519f405030089139ac6dba701048d96bc01e6a7050300892000090101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block83 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨79,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_22Block81 (.cons fangRankNineRaisedNeitherAt11At13component_22Block79 (.cons fangRankNineRaisedNeitherAt11At13component_22Block77 (.cons fangRankNineRaisedNeitherAt11At13component_22Block76 (.cons fangRankNineRaisedNeitherAt11At13component_22Block82 (.nil))))))
      17 198 0xe0201030502000c01010a2001000003052fdf98f335d29dd1020289d90ebd1200081d0106018d0101b7fc8bdd01c1afb99f024eff07f205030089130006360165be9ef521ea8aa70ba3ae8d0301e0e90da8120006140152ace5f13ae7ebfb0216eadb30820503008900000015000a3401bf2e3c01c5126d01d4036c610b3c0b020e0000004a01c20201c5205b01991818302e030c2400050a0106340105270197040100040011060108000305030509000000018302000003050182040215001b0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block84 : (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,2,false⟩,⟨23,2,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨79,1,false⟩,⟨97,1,false⟩],103,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 131 0x3050103008106000514019b04010300072c010a3a019104010000020301a4300198018701a401950502c802010c18000d37010531010541010a5501018b040100005e01a81f7b3c5f3e121040100808010e160007380103050400000000070006160105040105080102008103050900010600810b001301010003057f040100000800
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block85 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨23,1,true⟩,⟨31,1,true⟩,⟨37,1,false⟩,⟨79,1,false⟩,⟨97,1,false⟩],131,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      9 155 0x77018f1a5e2c066a01904824240e3a2401a80b0101121600057c01093201060100072a01a10100063801a00402000001bd01c001c83f04018d6c2401018e01010c17000708010b320108240191020200052d0190040200004d30029c6402871001dc3a541e17380c1500070b010108008104000701010519010191040100001277018f1948041423490606010c0000000305091a00060101000100
      (by decide) ⟨65, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block86 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨23,2,false⟩,⟨31,1,true⟩,⟨37,1,false⟩,⟨79,1,false⟩,⟨97,1,false⟩],173,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 284 0x12170382018d3401e74d01f001902808010c12000744010305020009019801e301000601a001e2040200050198010305090010230190028c02bf2401870978170113000527011c01b404fd029a1877290d080c00052e010000582c02aa01b201ef740201bf2f1808010c000015000a0190010700810300080101054101c3040100000305090002f44141019401f62d4201080000001c03c7018f01f47501516224012500056901030081000400076101054601c5020000030501c4040200003801cb073601d642140f44018e01020c00000001dc01a333162e1e731816030a0000000a01ff2d2301806808353b210a3c0009290101d6018101941301833c02ac2214130a0000000108008100000000030504050920000c0101000100
      (by decide) ⟨86, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block87 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,2,false⟩,⟨23,1,true⟩,⟨31,1,true⟩,⟨37,1,false⟩,⟨79,1,false⟩,⟨97,1,false⟩],467,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 168 0x3050305020500054101063d01073b01bf040100000500083d0105cb020300051601ca040200040005040103050203000a2a01ab04010300064701061a0107d902000a1a010e470105b904010400054d0105030503000a2a0104ff020300052a01fe04020300052a01800f01a9285a029e018b01874008090a10000b0101060e0104c30200050e010500000300050d01f70401000003eb020000030503ea040210000b0101000100
      (by decide) ⟨233, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankNineRaisedNeitherAt11At13component_22Block88 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨79,1,false⟩,⟨97,1,false⟩],131,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_22Block85 (.cons fangRankNineRaisedNeitherAt11At13component_22Block86 (.nil)))
      14 350 0x305010404000501c401f30100067701f2040200056f015101d70d019b2d32180b2501a801d83016030e0000003b01c9019203d701b33c7e1d0800000001ba181b01f401ce110198171c1401d02801d83c033b000501a4010603803f01f001e92b01b60c0a010a000011000f01f1010901e501d10100060f01d004020300054801ad0100064801ac04020000019b1a4801cc7402d3332802a5019048490c1700050c01020003050400094f01bf040103000517010700810300062f0107018e01a9020200053001a80402000007018401ee2501d82b400148091b6c4801906b02101a000769010000010800810600096d01a9040100002001ab2415018002875a3617020a00000063018e1761073d01850e019114333c0c010e0000001202d601390f2501a514640c0b020c0000004e606d01de70110b22420f01010c4b000b1201010700810305090700070101060c010305019704010600050101000100
      (by decide) ⟨65, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block89 : (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨79,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_22Block84 (.nil))
      13 115 0x18018c01d82f1b02ec01952401860b0a100005160106350101060081000000000800080b017d04010000000600051801730401000001814b261b196d2235370b01010c00001500150a010606010305090003050907001001010067022a226d271603012f3b1104010c05650203000000001800
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block90 : (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨79,1,false⟩],99,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_22Block83 (.cons fangRankNineRaisedNeitherAt11At13component_22Block75 (.nil)))
      14 74 0x30502000614010c22010a24010f1e010b1a010618010630010a2e010305000003050600061e0169025e0401d61a2e6168036c6c0b020c05020013000504010305080300120101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block91 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨23,2,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨79,1,false⟩,⟨89,1,false⟩],149,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 252 0x55601055001212b12028201a801ad11017b4c0e01cf0c110005019c0101a302a81301bc1b37029f3015040a0f0006060116500106340181040103000601ab01020003051103887601d4374401901e421206190c00000001b501a963029f104008680e030a25000506010201000f4d010b4901ed0401000003052921210309028e01f1018e360c03c60101010e000000038b01c141016b2414103502d724010c2d000606010510010900010700810600060101054c01ef0401000059018a204002b5019d1d01bc482d63490c0000000305030504000000291f334001a501f16602cf2a2907010c31001201010001cd020000030501cc040200000e00
      (by decide) ⟨74, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block92 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨79,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_22Block91 (.nil))
      14 254 0x200060201063801050101090282010789040104000901ec010701ee0106ad0403990201000305039604030e00063a01083601030547240a04eb4802010d146c4801e406110101100000170005040103050903000a2701b30201000003050080030502005401ad730201cc01bb24602f020a00001d000a2d01a902245201a002b41c7d0102080501a7020300002431032c01c001d5029001c612010a002400091e01ab025501ab69331b01bc3528482412060c010e0502001600073601019902053906011801c001b40606010a05019702270605019d5b1c18191718760101010e050400270005040103050803000601010003050195040100000900
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block93 : (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨79,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_22Block92 (.nil))
      16 115 0x60601085e010000000300050a01105001092e01930201030005580101ea048c13018c6701b51513010a000f00052001061c010200810300082501018302000619010305000003050900010800810c000609017f0201030007010100750201000002030081000b000504010305080000000600
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block94 : (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,2,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨79,1,false⟩,⟨83,1,false⟩],85,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 202 0x3050200051d01051701080100063101c30100063101c20100103101051b01b704010300097f01081d01af0100061d01ae0100081d0104000305080500082701a3010005080101a204020000030503050305090d00053d010000010200810600094501930201000400062b0106008103000533018d02436d2301a5290a02f53a01010a05018b02031400050101050401030509000108008108000701010521010181022b024501db3208244818010a057f0203001400050401030508000000000003057d040100000f00
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block95 : (⟨[⟨3,3,true⟩,⟨11,3,false⟩,⟨13,1,true⟩,⟨23,1,true⟩,⟨31,1,true⟩,⟨37,1,false⟩,⟨79,1,false⟩,⟨83,1,false⟩],169,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 314 0x305025301f201fe01890201e129164839031200062c01745c3c01c701ac0d019b5804050d000a6e0172019401ca02591b6501d8480123180c010e12000901c00101070081040005010106018501df02020005028001de04020000018b0d4a3b53010282640d0d0a00000055032b01c0471823250a0e301817020e00000073116001a23f08663c0432000d3e01391201e40180590c0182082e02180c0c010e000000595e01d90f0a4e12460116022100052b01028634019b0937300d0b080b00085b0105270101a23a01e613673302a6175e15060e00051201452e2c3803a74156482401a212010c0f00060101050401030509003b018a0c0502e0018f084901bf190a000000763f0701b202ec50181860010a2300052d01020000003201c404a9450301a8061218010a120018010100030501bf040100000900
      (by decide) ⟨84, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankNineRaisedNeitherAt11At13component_22Block96 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨23,1,true⟩,⟨31,2,false⟩,⟨37,1,false⟩,⟨79,1,false⟩,⟨83,1,false⟩],169,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 210 0x3050305020003055335444601a108018301a977019b3b3e1800065d0101db1f02d6172e3201be03080c000506010201000748010107008100000007000c4601ed04010300053e01860101861501e4011801bf02c45317030c00000001c80c094301d5474002841f4d48180c010e2600060601050c01090100070101055801ef040100003101de597a01a701ca01e501c012000612011802a00b050387018901d90618010a0000000305000000007e5a028901a918191801a001ad030a27001001010001cd020000030501cc040200000e00
      (by decide) ⟨84, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block97 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨23,2,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨79,1,false⟩,⟨83,1,false⟩],169,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 244 0x61701056b01a10100060801a004020000050006020103050903000d01e40102c50200061301c40402030008430102f3020300053001f20402030006300102000305080b02fe57512d5801a11f6018090c0000001600081801091201a50401000003050305090008370102a704010000481f02c5018f0e0501a1240190491f036d2423021000000001cc01e6514c5c0810327101ad2c050c00003000063401050900010800810700094d01ff0100064d01fe0402000001782f1101d52e3078201060180c060601101700051701039f4a7c02eb393443018f7849161404030e12001601010001f5020000030501f4040200000e00
      (by decide) ⟨84, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block98 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨79,1,false⟩,⟨83,1,false⟩],85,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_22Block97 (.cons fangRankNineRaisedNeitherAt11At13component_22Block96 (.cons fangRankNineRaisedNeitherAt11At13component_22Block95 (.nil))))
      15 221 0xc7a0108ffef0404bff9020100030504bff7040311000555018003050804000b500112a702000501950112a604051d275701ca0413684f090a050100030509930404000002814e5e76180101820e48490a000000019502ba06210e3a03434a741c010c39000510011001850109002a5323072303bc13018f019909363601a20135011000000004d9018a5b02e602c45809086f010a2900103f01082f01c1020200053e01c004020000175601a923306001022c1918010c00000001b67d1b361f061207082000070b010108008104000f010100030501a9040100000900
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block99 : (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨79,1,false⟩,⟨83,1,false⟩],85,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_22Block98 (.cons fangRankNineRaisedNeitherAt11At13component_22Block94 (.nil)))
      16 141 0x1000a2801066501067501b5113b02cc0d0c2b18018f01900e2e04090e0000000107008119000646013f2903ca240a3f2401c301b6343d320c0000001751082022246d03f72401ab0198020c00000001cb672d4441040301b54748083602862301011000003c000d18010105008103050807000504010305090300070101080b015702010300070101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block100 : (⟨[⟨3,7,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨23,1,true⟩,⟨31,1,true⟩,⟨37,1,true⟩,⟨79,1,true⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      20 183 0x2c3020005080102c20402000006001e0a0112720104073b18171a16192f18090f1e25110606011200000008a51602fc06bb03ef02a02f03b20800000006d907ae11028e029202a020010836000f660101c102251917112f30060a0a070a0501bf0203000001b9020100001b00070a0107240108200101ab02021e0803373d0110032c0c0c08010e050200000305030508000108008100000000030526001d01010010ccb0f4f901079f94da02b2810503008900001400
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block101 : (⟨[⟨3,6,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨23,1,true⟩,⟨31,1,true⟩,⟨37,2,false⟩,⟨79,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      25 209 0x30502001106010d47012a0a830bec01d40397019b080603822e018f020c00000028150b14172a02180147056b08010e2600104201df0100096001074e01049701fb0db803df0db601830d010800000001e84002b807bb02cc02dc400699082100054001056d01070081000001c1020bd63701f5049b02b803a04001080501bf02031b00080c0101af0201000003050305080b000b0d01030502001d01010006f1c98dc5011987bd32a70c0008200101bcd8810179e609e60503008901ec80a8cf014b96b7579105030089000000002000
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block102 : (⟨[⟨3,7,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨23,1,true⟩,⟨31,2,false⟩,⟨37,1,true⟩,⟨79,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      26 106 0x30502001106010c3001050401030509030005440101ef02029208e04f2402ae01820c0381080501e90203160007160108100108008101cd05000a0c0101b90201000003050305080b00121401030502001d01010002d7b0a4e7011df4a336fb05030089000000001400
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block103 : (⟨[⟨3,6,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨23,1,true⟩,⟨31,2,false⟩,⟨37,1,false⟩,⟨79,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_22Block102 (.nil))
      22 182 0x802010a01b7010d88d99b0167bb098409000a140108e8dbd10102b6b30fd30a000701be01180601052501080001e102010218182c2d341630070e4b1917183246140203140501df1d00064b01030501c30246300190045a022f18473d0b020c0501c102161067251e2628181a5d0183010c010e0501bf02050000030501af02362003019b0146012f18018407060c0501ad0203000003054b001c0101061401668f9eb50159dceb5f99050300890e00050101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankNineRaisedNeitherAt11At13component_22Block104 : (⟨[⟨3,6,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨23,2,false⟩,⟨31,1,true⟩,⟨37,1,false⟩,⟨79,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 206 0x76c010764011001dd013089fb831083a98102018bba0abe0e000a01960115d0e189208eeb830203a2ae12950e00087e012293d9cb0115e204920503008926cff4e130b091cb0241a80796050300891e0006170103050400000005cd080005080105cc02001656014bb1a350c5e10242eb07d7050300890f000e49011dd4ecc7ef09f1ceeda50228a7ed3fe71000064901050701e1010005080104e004020005001106010800030503050600060101061a01049aeaf7cd01b3cea7ef0278f7c96ec2050300891400050101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block105 : (⟨[⟨3,5,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨23,1,true⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨79,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_22Block103 (.cons fangRankNineRaisedNeitherAt11At13component_22Block101 (.cons fangRankNineRaisedNeitherAt11At13component_22Block100 (.nil))))
      26 179 0x1106010d4e0142482427031d05206b130d1c77020e0000001e104717304708105c0301010c1f000b5a0101c702322c1501920f0b0c222c0202010c0501c5020300170007060103050305080001af0205b01005ff14018002a34502e63203810a0501ad02030000030501a1020127000a5a01160101083a0102e3ebbdb7010bde9e22b60b0008230163afd8a501239ada3bd1050300891397f0deeb0115ddbe8f049283050300891f0007010100030500000500
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block106 : (⟨[⟨3,5,false⟩,⟨11,1,true⟩,⟨13,2,false⟩,⟨23,1,true⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨79,1,false⟩],113,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      24 170 0xa3e0112f3e3ad012e8807a9050300890d000a01bf01081f0101e3a0b70129fc06d9050300890d00060c01063a010879010ef504010400052801f2420d98049503ac049b04bd0881080f0009280107e1020005080107e0040200000305030507d4bdaa89012dc607ec0503008918001001010c1b01098cf7fad10103fea017c5050300890f000827010615010181ddeff3010c918d28e2050300890f00060c0109010100030500000500
      (by decide) ⟨56, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block107 : (⟨[⟨3,4,false⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨79,1,false⟩],105,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 381 0x30503050000030503051ad4bcad17a48c8f1693fc850301b491139e0503008920000501cc01a4dddfc703c0a1deed02da8cbf8f0304b6a021a914001402df0106878b9d012db708d30900065401030501e4a9ff870134c509c8050300897acc90e99501e1a789e38702019dd010c921000a180145f0c9ef17a5c3a50203f3e21cd90e000c7a0112afb287012a8607f505030089030534a1929be17eaee69ecb020e9d04eb05030089088483b1ab01019cbf10872d000818013b808694814085c7b1ab0203d5bd1be810000a290101c8c1dbe08d0113d805b5050300890afcdbfc8303d49ed481020c93f630970503008923000a018b0108abccef05e7e4a502018bc90f950e000816013da3a0cd679e9eef0203c9e31a0d00093b011b97c4d385014d870ab0050300893cb89ed901fabcb4f3020fed96351c0005160142b7d5b3dc8b1692c7919ed9022fc7c35ca212000a1c01229aeff4a10bb3cffc8b020193cffc019fe705030089000000001a0008080105010100030500000500
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block108 : (⟨[⟨3,7,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨23,1,true⟩,⟨31,1,true⟩,⟨37,1,true⟩,⟨79,1,false⟩,⟨97,1,false⟩],313,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 132 0x3051a0c22134e0c0a5b61050a0d00074201092301fb0100062301fa040203000569010565010108008104000b6501ed0100066501ec040200055d01091601f301000616010a3401053f01e5040100000305030509000c1812061701481007011b155d02240d101c00090c0103050903000e01010002d9020000030502d8040200000e00
      (by decide) ⟨156, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block109 : (⟨[⟨3,6,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨23,1,true⟩,⟨31,1,true⟩,⟨37,1,false⟩,⟨79,1,false⟩,⟨97,1,false⟩],313,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_22Block108 (.nil))
      14 175 0x3050200055e01970cda04dd02fa3f5e04890881080e00057a0100000000010500810800092901df0100062901de01000629013e200806761b70311b041a270c0000000011000a1d01c90100060801c80402000615010503050904000a4f01910100052e010390040200001f4f0603195e0707150947019046030e000000001a000d310102c9020000030502c804020000172e1d441801484729080a180008010105040103050903000c0101000100
      (by decide) ⟨156, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block110 : (⟨[⟨3,5,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨23,2,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨79,1,false⟩,⟨97,1,false⟩],243,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 181 0x5019d01052d0113ff0403c1028e039818304702be02841704c1130006290109ff020008290103050200082f010baf042a432b018e019921471204030a050100030505d704031900064b01050c01f10401030008310108c70200086001000007f1020500050c01f0040200052f01051201d9040103000e2f010793040100050007060103050305040005f7020900051601f6040203000f010100030505cb040100000305000003b1020000030503b0040200001a00
      (by decide) ⟨121, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block111 : (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨79,1,false⟩],99,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_22Block105 (.cons fangRankNineRaisedNeitherAt11At13component_22Block104 (.cons fangRankNineRaisedNeitherAt11At13component_22Block106 (.cons fangRankNineRaisedNeitherAt11At13component_22Block107 (.nil)))))
      18 144 0x5c0ac92e5016df92ca90c000643010305020012430109450105240150cbb9851aeebdd70238e008c0050300892be4fdc10105e1e81ed31b00064a010a0a010b5601090a010400020008020106400108320120a5d4b10ae1f1bb0201a6b90bba050300891200061c010a9cfe9320fdfdb10203f3ab13ec050300890000000016000a060103050200070101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankNineRaisedNeitherAt11At13component_22Block112 : (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨79,1,false⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_22Block111 (.cons fangRankNineRaisedNeitherAt11At13component_22Block110 (.cons fangRankNineRaisedNeitherAt11At13component_22Block109 (.nil))))
      27 184 0x60601071e01cd0402e7020100030502e604030d000614010a4101059f04010000060006020103050636135b11012f11115e413314090e0012000c550104b9020300051001076401091201ad0100106401048f04010400052b010502602c521f3e421c4e0c08010c0e0005090101080081000000000800093601c70100050f0103c604020000000002b90a0005080102b80402000003050800091201f304010000030500000900060c010305019104010600050101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block113 : (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨79,1,false⟩],85,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_22Block112 (.nil))
      26 185 0x3050400097301066d01168d04010400050701f5010005080115f402000811010693020300050c01920100086401030506df04010000080006020103050d300c17010b08280147272111130c0110130005010108130104b9020300050e01b8040203000912010504990401050006170106470103cf020005080103ce02000a130102c5020005080102c4040300051b010000000001ab020100090005040103050800000001a9020000030501a804021100050101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block114 : (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨79,1,false⟩],83,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_22Block113 (.nil))
      27 207 0x400060183010d950200050183010d940406d5050005019a0106ca0404040006500103050c1e202e1102062801183f400e021801101300050101090c01df01000b0c01d10100060c01053f01a9040103000a180107c104010400052101050080000000000700064201030505e70401060006320103bb0200061701ba040200040005040103050800000003a10800051f0103a00401d3020100030501d004040000030512000501010001c3020000030501c20404174410039d631001080501000305610404000000002100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block115 : (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨79,1,false⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_22Block114 (.cons fangRankNineRaisedNeitherAt11At13component_22Block99 (.cons fangRankNineRaisedNeitherAt11At13component_22Block93 (.cons fangRankNineRaisedNeitherAt11At13component_22Block90 (.cons fangRankNineRaisedNeitherAt11At13component_22Block89 (.cons fangRankNineRaisedNeitherAt11At13component_22Block88 (.cons fangRankNineRaisedNeitherAt11At13component_22Block87 (.nil))))))))
      21 128 0xa1801062e010a01010874011799040bcf02010003050bcc04030e00061801020002000514018001000652010aef0401040005280105030503000c4a0106ef020005110106ee04020400072701d3020000030503d204022c3c1c112757491f01a01e030c050100030501e904042000060c010305018304010600110101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block116 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨73,2,true⟩,⟨97,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 214 0x305040007650180030503000c01ca0108af020005080108ae04020400062c011c200386018f02c2093b0190141d0a0f000701a101010300810400091801ff010006180100800107008106000a7b0101d9040300050e0103050200057301b1020103000665010305000001b90201cb0e01d501bb6b6f030b010d0a0501b5025b01923518605a4730185c1c1404010e050400000108008101af02029e6b019001a8300b1c22080501ad020300000947013501830a0c3f246c2401b50c56000601010508010305020000000000019d020100000e00
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block117 : (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨73,2,true⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_22Block116 (.nil))
      14 244 0x30502000652010000030500005202da78100d2c01ef223e301a4618190e1700060e010700810004000901d80101970202be018001925b2059110402010a0501950203000018000901ae01051b01030522dc86af0bc9ace50228f205ec0503008913000601960103050cdbffd90107e4c51c850c000a510106a9dceba18d01129503e405030089058796e304a084a10204b3a1158a1d00085001716900820194cdaff7cd016b8809980f0008130101dc95c4e501659b86658d050300890305021200052c0107d4e3c6d7fab1010bdb0385050300891bbccad50103dccd13b205030089001f000504010305040300080101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block118 : (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨73,2,true⟩,⟨83,1,false⟩],85,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 118 0x100090a01020100061c018001000601810100010009280102db02000a2801000001dd04000a51010200030508050009260101d50403000537010305000001ca028f366d3c4601b1018b273303010c150006010105040103050903000c010100610201000500090801030508000305040000000a00
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block119 : (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨73,2,true⟩],85,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 268 0x300055d01e50100065d01e40402000400086101d90201923f0123240c6024310b0d3512010e050200150005040103050803000801990107018f0129f704010400061101078d0200050801078c04020400087601028502030005630184040203000c01aa0101b1021b01583a0d6d2318120501010c0501ad02030000030503051b00054201b5ac8b05ac9dd90223a8078305030089128ec7a1f7a50106db0388050300890589c89701028ede13ba2900063001053201000100062a01064c0101cace9dcbf9bb0103f301e0050300895dc5e1012a8e06bb050300891c00081d0102e7d4ffd30101e5bd0dba050300890f000604010305000000050005040103050403000c0101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankNineRaisedNeitherAt11At13component_22Block120 : (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨73,2,true⟩,⟨79,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      17 170 0x30504000901ba0108019001ab04010000000007000c0201030502000901010a6601b70100060801b604020004000a2101ab021938175001e501aa300f01c5050a051100061101055401051701c50100061701c40402000630010700810000000002a9020a00051401a8010006210109000000000500071c0102010005140101f5020005080101f40402000003050800050e01030503050400030504000000000057020100001300
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block121 : (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨73,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_22Block120 (.cons fangRankNineRaisedNeitherAt11At13component_22Block118 (.cons fangRankNineRaisedNeitherAt11At13component_22Block117 (.cons fangRankNineRaisedNeitherAt11At13component_22Block119 (.nil)))))
      19 166 0xab2aefa3da2bb04a5c4d10588b0c405eb9cb709d3becd0dbbe0e307f094bb04c990a60cdaf2d309b3eebe068ceaa902e5e69406ce88aa0e229804cb0503008940000a6d0103f704010400054f0107450101ff020000030501fe040a00051501051a0180030503050500061e0102000200050c01bb02010000030500000000010500810f000501010504010305040000050005040103050803000e0101050401030507000400
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block122 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨71,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 381 0x502ce01df019500820305070008018c0138b499ef0124ed05b20900082a0120e8c8ca81ed39b48fada3ef02139a03f21100061101078cdac8cb010ad3e020e60b00096e01084b01bb018800820305070006390102b0a18ca9058eea86e30683d7daa103369006c4140006170101f5018f008226a8ebc8fd0102ddb210cd110006250102000305020000000800052501ff0190008203050acbecd0b10108f6cd1e8312000a018901010700810000030501d90401000d00050e010405080004050305080003050080030508000294cfa5ceb502fbdc90e0e705bdcce3adcd03179104c2050300892ebae2ffc32ecac986c12ecfeb88eb0304949a15d64200064e01000100092b012ce6d1c5014ff507f80503008902b9aeefde950102caa4bc01b6d20503008903050422000801010003050305019ee5eaf101bfa4aefb02289405d01400071601bea4f89b04a3d4e5890203b9e312d50f0006160101aa89858501ad99a1d7026aff9867fa050300890015000504010305070000000600
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block123 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨23,2,false⟩,⟨31,1,true⟩,⟨37,1,false⟩,⟨71,1,false⟩,⟨97,1,false⟩],227,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 307 0x305020006640101030081000006000567019b01000802870102f41848038e125718543c164a1812070e000000001500063c019102210d760110210287505060100808010e05028f022001a06e1501f319401050412f0f01010e050429000569010504010305020300053a01028d0200065f018c040203000801a00102b21e05410181486e0c01b401d842071000055a019d019201c41f1c02b601ad21080d00081d01db0c02a801be6702c107026a0190242510000744010b7d01028f0200000305028e0402000001d03c0d01ba01e56f24028c01920b071d0005140101b21b7802b8018801e2043431161a010c1100070a0107350107310101ed040100000305008003050400018601c33d2f018b662f1805070c010c1e00050e010900030503050907000508010305040300060101000100
      (by decide) ⟨113, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block124 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨71,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_22Block123 (.nil))
      15 340 0x601010601e00100000003000902db010eaf040104000902c5010739010ac90405a5020100030505a404030e00062f0102010007290101070081040006110102a7020000030502a604020b0009028e01e30401000003050700087b01030501b6018f6b01c57d3a01d4019f0168061200050190015f029601b13d6901da7f0b2a0d0a000000019804ce019d36130190230d05010a000022000e019001c70201810768396601cf01923014050a0501c502124101d7447817018907460230060e050e0501c102050000030500800305020001070081000001bb0201c6672607022901c77714050a0502000065487b4a5701b56c1d02f50c12010c5d00062d010800810300052501bd0201000002c7018e600f01850b018c01a7313016030c170006010107260101a70201932e18471916611044010b010c0501a30203001700050401030507030006010100030501a1040100000900
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block125 : (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨71,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_22Block124 (.nil))
      17 192 0x30501bf020100000305000001070081000014390701f152483101ef0201887e190c22000616010301000b01a6010a62019f02019b0b5f1e420117185d332e3201b40a01021005019d020300000305030509000102008126000735018d020f01c32a4f181b2e304f1030019014050e05018b02495e747b7d027130182c4c190c050426000e230101890201000047404c2d0402ea30015f010a12000725010901000501010a13017d020100000105008109000901010504010305070000000600
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block126 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨71,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 198 0x2000802010a72010508019301000652010608010201000b4801020100065001e50100061701e401000617010305020006330102e90200063901e801000a3901040000000400052501af04010300062501065f01040100055701000100076101029f0200050801029e04020000060008040103050080040006410101c9026d01b13801c24d030764452424010c0501c70220028247682a2f1201dc1e2406010c0501c50205002b0009080103050800030507070006010100030501bd0461020200000b00
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block127 : (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨71,1,false⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_22Block125 (.cons fangRankNineRaisedNeitherAt11At13component_22Block122 (.nil)))
      14 300 0x305030503050291c39f5b96b50253b6098c12000e02a8010f84cdc701128a049e0900061f0103a701e7008206000a029501239defb50145f308a909000601cf0104010005360102e601d4008202b2a58d0101c6f80e8610000816011c82f6a9488890e30217c5ad32d40e00061d010a01be0132c794e72292d8ad0221a905960d0008290104b5d3ab01bcc6b9025fe208d80503008905ad9eccd901e4b4eef302089dbc1cea0503008925000b7e0107720136b597c68edb0110a003ca050300890c8398a2ef81010dcf03a3050300890183e5eba501ca869eb70203f7eb13f8050300893200063a012988d5c1011ce004e1050300890305000000000fbbb1970102b9990fdc050300890adb899bd3015ac49e5fcf0503008930000701010504010305070300080101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankNineRaisedNeitherAt11At13component_22Block128 : (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨71,2,true⟩,⟨83,1,false⟩],85,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 119 0x10704000878016f0207287701c061473001af03190d1404010e056d02031700055301f72e2116038b01900101be613f1b010c1000050a010401000a4101052701030503050900010700810a00081901081f016502010300081601090100070b010108008104000701010504010305080000000600
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block129 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨23,1,true⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨71,1,false⟩,⟨83,1,false⟩],223,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 241 0x8020103051e0299063b3e0293240293790e16010c12000601de0107008103000d0101063601af040103000501c7014c4101950a1501d701904206011f04244801904204010214000000204e01af01da2418207030010a0029000538010000004b0183245a028c490c18113701b41212010e00001700050a010750010800810000000007000731019501000631019404020000028f534e150f01b56b3701a14d018176492102011000000003050800030523000625010297020005080102960200063001090001af480197011d01c14d4748010a10001001010001e9030005080101e80402000500050401030507000400
      (by decide) ⟨111, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block130 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨71,1,false⟩,⟨83,1,false⟩],85,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_22Block129 (.nil))
      16 177 0x61e01062f010a019a01051501d304010300052701050080000004a9070005080104a8040204000c65010200000300084b01f301000a4b0106510103fb020300053201fa040203000832010400300c02db4e02e2181810455318010c1100060101070801070100051c0103050391040100000305008003050800030504000305080000001a0006110102f5020005110102f4040204000501010001df020000030501de047102010003056f040400001600
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block131 : (⟨[⟨3,4,false⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨71,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 133 0xa4d0109ebf48d0126c50acc09000611010fb1b1b38501018da914a50503008903050400018ddf848f03b8cceb8502d7c5c3970303a7fd23932800083b010e370105b103ca008202f2bdf6fbfd0113fe06840503008904c2fbb1df0382d797f50201dbef148005030089002a000a1201050401030507030005070103050200050101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block132 : (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨71,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      24 135 0xa0601062c010aff020008570103050d89040106000567010502181f07201826140e47601602010e0000001300062301092101db0401030006150106c3020300051001c2040203000c2401068102000a140108100104ef0200071001072001038d040300050c010000000001bf02010009000504010305070000000000030501b7040100001000
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block133 : (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨71,1,false⟩],85,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_22Block132 (.cons fangRankNineRaisedNeitherAt11At13component_22Block131 (.nil)))
      17 268 0x901970180010006018f010def0401040008130105a50203000501af01a40402030008740101ed0247019b3e0b4f116b080a1002010c0501e9020300000305081b000701d4010801000701d00101dd020000030501dc047102010003056e040413000501b101bce0f1bd02bef5d0bf021dcd06d20e00084701030529ffc1a90102948d12b30503008910000a0801086e0114d781b0deed0107e902be0503008901f7afb3028cef910201f2cb0dea050300892100064701030505a38f8b0101b3fe0bf50c00061e01068ba2bb0132a206a60503008931c8cd97b1010196e60af4180006110102b4e39995012bcbc342ad050300890f000c0601000000030005040103050703000c0101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block134 : (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨71,1,false⟩],83,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_22Block127 (.cons fangRankNineRaisedNeitherAt11At13component_22Block126 (.cons fangRankNineRaisedNeitherAt11At13component_22Block130 (.cons fangRankNineRaisedNeitherAt11At13component_22Block128 (.nil)))))
      17 171 0x3050200067901071c01f10100061c01040100055f010643010801920101db040100000600054d01063f010001000b4501a10201cb2e0191537401e91e0204010a05021200055f01055b010000019d02010600064d01070100054d010628010305030503050600060101051c018f0201a80c225e5801d33e7206010a050200000305008000000000010800811f000609015d02010300050101090801030508000305070700080101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block135 : (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨71,2,true⟩,⟨79,1,false⟩],89,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 145 0x1ec1c5102ba0101b3242501d2391005100006310101050200066601770201000003050700086901040100053a01250c7b1201bc65018f6a4d2001010c0f000f61016b02010000206003141137106c24018e050f0c070e15000721014b0421122301d7244847020a0000000108008113000901010504010606010305090003050900010700810305090f00120101000100
      (by decide) ⟨44, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankNineRaisedNeitherAt11At13component_22Block136 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨23,1,true⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨71,1,false⟩,⟨79,1,false⟩],257,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 182 0x30502000a22010305030504000f4901f30100074901800305020003055a165001bc377502b53118190a0000006e135a028701c6019059374b4203010c27000910010901000b0101051101cb040100000305000002cf0b00065c01ce04020000571a2301d00218530d5f486c2003020e15000514013701841a2901946c01476c1211020c0f00062601019a5701921001801a01be3e0802010c100014010100028f0300050801028e0402000500050401030507000400
      (by decide) ⟨128, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block137 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨71,1,false⟩,⟨79,1,false⟩],87,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_22Block136 (.nil))
      13 121 0x3050400091a010b6801079f0200062001071e0105040103050200000500081401c90100061401052e0107140105d70401000500051c01008002000820010491040100000305008003050400030503050400000016000a0e0103df04010400070101000305028104018302010003050180040300001300
      (by decide) ⟨43, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block138 : (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨71,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_22Block137 (.cons fangRankNineRaisedNeitherAt11At13component_22Block135 (.nil)))
      17 213 0x808010c100127b5040104000801a701051701d30402000d01ae0102bf020300051c01be0401a30201000305019f04040000030511000826010305029b0400081601040100070101051701fd0401030006170103050200052c01d30100061301d201000613010305000001c7060005080101c60402000003050900010700810e00052201bb0220236c60181818613001bf18190c0501b50203000003050000001c0005190101ad020100000000590201000c000504010305070000000000570209011611691a0c20090f08010c0553020300001d00
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block139 : (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨71,1,false⟩],73,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_22Block138 (.cons fangRankNineRaisedNeitherAt11At13component_22Block134 (.cons fangRankNineRaisedNeitherAt11At13component_22Block133 (.nil))))
      19 179 0x305020007290107550104c1020300054601c0040203000729018003050305050007019601065701930100060801920100067501030502000642010c0187017b02010004000504010305040300051e0165020103000949010504010305080300050c010501010710010bf1020006100108010007270109e104010000030500000000029b020f000514019a040200040005040103050703000515010305028b04018902010003050185040310000d0101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block140 : (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,2,false⟩,⟨23,1,true⟩,⟨31,1,true⟩,⟨37,1,false⟩,⟨67,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 61 0x30502000506011c2c011062010906010c28010e3a01010800810189020100000a00180a010606010305080003050807000c0101000305000000000700
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block141 : (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,2,false⟩,⟨23,2,false⟩,⟨31,1,true⟩,⟨37,1,false⟩,⟨67,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 230 0x3050200055c01cb04010300067701070201050392f3a71fd3b18d0246b807f10e000f01a70105160117af92fb010880c51cb70a000901b501053e010900030509050006018301b3010005440101b20402000001af0215039a1864033601fb307113050106010e0501ad02031f000a210103050305080001a1025403950260021102cf01c10805020000030504000305080002bf9dd56ab4c70271a80a800503008909c292aaa307dbbed8e10214aeab2ffb05030089450009010105260101efc6d70147d407c20503008908d7d995c70102a8948801acf90503008903050400000000002600
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block142 : (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,2,false⟩,⟨23,1,true⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨67,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_22Block140 (.nil))
      13 39 0x60201061a0114340103050200180601030503050805000b010106080103050200050101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block143 : (⟨[⟨3,3,true⟩,⟨11,2,true⟩,⟨13,1,true⟩,⟨23,1,true⟩,⟨31,1,true⟩,⟨37,2,false⟩,⟨67,1,true⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      17 253 0x2a02da0123060660241f05483c060501011012000701ef011202bb08350124246c6d2324010c0e000e01ae01c504010000019901b101c0602f010190012f0779353a020e18000701860101c10202c6284f52364c3f6c24303c6c23012401100501bf1800072b0107270108210101af0205743602a501222501dc20170d010c0501ad020317000a7501642a01ca79561624246c080f0e0c00000033300702fd07246c242450043902020e00000042731402aa2f056c1808010a3000090101070a01a30401000400051a01018d040100004101ce03fa0701bd67019904360a0a000000030509000000018902010023000504010305080300160101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankNineRaisedNeitherAt11At13component_22Block144 : (⟨[⟨3,3,true⟩,⟨11,3,false⟩,⟨13,1,true⟩,⟨23,1,true⟩,⟨31,1,true⟩,⟨37,1,true⟩,⟨67,1,true⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 225 0x1000801a101050401030509001001a21c4901c64001a878180a56120005140101a22a3701f201cc2001b47d040c03010c000000140005019d010901b60101c5020300056701c404020004000d1e010a0a01030508030007100100800305020500052b010305080300055601640e635101a950184806730a0000001a07451842019902800602010a1c00050e01020000000108008100000000030501a304010000018f02010000018b022d090c02c61201e50e01a8131124310c05020000030508340007190102829ff5f1950104c680ae028fef050300891200110101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block145 : (⟨[⟨3,3,true⟩,⟨11,3,false⟩,⟨13,1,true⟩,⟨23,1,true⟩,⟨31,1,true⟩,⟨37,2,false⟩,⟨67,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      17 147 0x3050220097a01e803c60194511e06241000051101327631344e140c0495171504010c0e0005060102000003000504010305090300090101051f01e304010300073a010d340101b9020000030501b804020000019f0254018d21028c019601944810040301010c05019d0203002700070601030503050805000b1a01019dd8e7b1010fddb52cd9050300890f00130101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block146 : (⟨[⟨3,3,true⟩,⟨11,2,true⟩,⟨13,1,true⟩,⟨23,1,true⟩,⟨31,2,false⟩,⟨37,2,false⟩,⟨67,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      19 86 0x305010700810600052801f5040103000d3901092d01090001070400062f01051101c30401000400051d0101a5020005080101a4040200050007060103050305080001080081000000000195020112001f0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block147 : (⟨[⟨3,3,true⟩,⟨11,3,false⟩,⟨13,1,true⟩,⟨23,1,true⟩,⟨31,2,false⟩,⟨37,1,true⟩,⟨67,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      21 168 0x3050305090500063101f50100063101f40402000400050a01020002000c0601062d0109000305000000000800055301c3020000030501c2040200000107008101a502010000030500801a00050601050305080003e401bc60516e01890e7711020a0000003801cb01c004e2301801470927534f06010e0000000104008100000000010800810000019502013d000e1d01029ca181cb0112e38d30ea050300890f00130101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block148 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨23,1,true⟩,⟨31,2,false⟩,⟨37,1,false⟩,⟨67,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_22Block146 (.cons fangRankNineRaisedNeitherAt11At13component_22Block147 (.nil)))
      18 203 0x301000501bd0102a7040100000600080201030502000305158c84af0140f908830503008913001601a5012d029c01fd3b2c0704ca0a08010a0e000b018101030501db040106000d6301095701090001070081000001b3025b4c060f2211015401a6260a0501ad020300000199025601b60e1207284830124e30019014030101100501970201957d4807042d1601904401d00b020c0501950205004e0007060103050305080500150101061c0102c2d5b1b902e0a3b393020283d78401a1f9050300891600050101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block149 : (⟨[⟨3,3,true⟩,⟨11,3,false⟩,⟨13,1,true⟩,⟨23,2,false⟩,⟨31,1,true⟩,⟨37,1,true⟩,⟨67,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 266 0x3050200055101c5040100040005019a010305000300086101a93001df3503c117018a31019072060c0c010e1300061d01af0c029901ed25019b3c01c044400c010c11000b3a0102b90200064501b80402000400050401030509003101e630231f2803bf6f604160210c00001500064f0108008103000b0101063501af0401000002a7020800052801a6040200000405080004050305080001c369018401df1802b601ae0196391b18010c000000030502280005510101ff024e6401d61b1e02a01201ae0190010a0501fb02030000030508000a8db4c50add9c9703c9dedd03019ea20be9050300892e9e83e8b32f9ae2d8910fdea0f2db031cb8a138d8050300894c000d0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block150 : (⟨[⟨3,3,true⟩,⟨11,2,true⟩,⟨13,1,true⟩,⟨23,2,false⟩,⟨31,1,true⟩,⟨37,1,false⟩,⟨67,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 232 0x30503050905000501870116018b01f006038c244601990d01b80b020c12000f01840107018201b3010006018201b2010016018201199defeb08b4cff90fd7c2d3032f8606b80503008944c489ec9d4ebed8b6df0189ba9d8cf50308ba9e1ef42b00066e010c6c010305090002aa02de01820b3901c3061a04010a000000010300810000010700812000064001028b0200050801028a0402000003050409000b06010305080003050f99e888fb2494f5b4a92b93a4c2e30304d5d316fc050300891f000b01010009f0e99cb10af8bee9bb0ba5dbade90302de80b801bc8205030089000000002000
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block151 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨23,2,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨67,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_22Block150 (.cons fangRankNineRaisedNeitherAt11At13component_22Block149 (.nil)))
      12 161 0x3050303000766010104008104000b4801b5010006018401b40100180184012b99beed4dffad8f59cbfcc50375b60a97110010018401093801b90401000004050700052e0105000000000500081e0119fff0af27a0e9e52bd6bcf7030ba59621e212000940010517010383020005080103820402000003050409000b060103050800030551e4def750e8bcfd50bf86ff0362b109a8050300891b00130101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankNineRaisedNeitherAt11At13component_22Block152 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,2,false⟩,⟨23,1,true⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨67,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 299 0x30520c3c0d3010e9c03e00b000601ba010c01bc0127bee0d90136fa07b1050300890d00062e0116edad9110adebdb02019cb50cba0e0008120115b4b69d0112c1982cf50a00075101090c010305020300074901030500800305020700053d011ef5040fbb0201070005590104030000798ec702b5c4ed02288906a7050300890ff3bbe08d0103b8e714f41f000901a601092601058e01d3008201db8cdcbd9b0104eaa916de05030089030502000305020000002000055301050fbaaba30cc1c3e1020193a40bb30f0008120112b8a2c7010fe68c298e0a0008290104d49fc509e3d59702599e08bc0503008905aaa1e18f03fb8d8b85022edadb45ae210008250103c7b39a8101099f821ec60503008901e2cebaeec30104eb9ea801fa8a050300892100090101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block153 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨67,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_22Block151 (.cons fangRankNineRaisedNeitherAt11At13component_22Block148 (.cons fangRankNineRaisedNeitherAt11At13component_22Block143 (.cons fangRankNineRaisedNeitherAt11At13component_22Block145 (.cons fangRankNineRaisedNeitherAt11At13component_22Block144 (.nil))))))
      18 221 0x107008101cd060006018201cc010015018201065f01a902132d393301b67d603d0b240c010f00050180010b170201f54c01e61c66240804010c0f000c018201072501e4bec4c70108d7f1219b050300890e001670010108008101cf060005080101ce04020005000c060107380101a90201993901916d0f025801d8400403020c0501a70229018968361a01874c5319246c2301010e05040000019302010000030503050837000f01010a320178f7b28d61f29baf027893a06e9405030089379a83dce74fcab4c9cd023ef28a8e0785d9050300892800090101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block154 : (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨67,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_22Block142 (.cons fangRankNineRaisedNeitherAt11At13component_22Block141 (.nil)))
      19 115 0x3053bc48da5012186058d0b00086901050701d9020200051601d804020300066001080100055a0103050200050e01b10401000001040081090005080197040100000305010400810b001101010b1c011bfcdab90109c6eb1f88050300890305041100090e01030503050905000e0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block155 : (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,2,false⟩,⟨23,2,false⟩,⟨31,1,true⟩,⟨37,1,false⟩,⟨67,1,false⟩,⟨97,1,false⟩],177,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 243 0x1f03b690b51019701db02fd5e560c010c0012000806010105008104000901c201dd0401000002af01984f02b254018e091c24010a000016000a01ca0108019a01cb040100003a081504f901d14b0156221404010c0000003401bb66577a02e6171b01be030a0000000801f847104e0801ba015f2018580f020e39000511019001946502c4283d021f020a0000003b01b8184201fd028901c02a06010a0000000022000c460105420101de020191183a01877304494701840d0c0000000107008118000501010b180101bf04010000030500800a00051c01091001090003050305090000090005080103050400000000000800
      (by decide) ⟨88, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block156 : (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,2,false⟩,⟨23,1,true⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨67,1,false⟩,⟨97,1,false⟩],135,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 187 0x1bd0200061101bc040203000701b901af0100061701ae04020004000501960101060081000001a70800067901a604020300062801000002000569019b040103000869011401fb4e20072a01904748220e010c0f00076901381e01d90f092d2002ab08010a0d00061601921f02a5031a03864601880c050a0e000501010b41010f3f010195020005080101940402000003050305090003050900132f201928297610040d0a000000030500000107008103050929000e0101000100
      (by decide) ⟨67, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block157 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨23,1,true⟩,⟨31,1,true⟩,⟨37,1,false⟩,⟨67,1,false⟩,⟨97,1,false⟩],187,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 239 0x30502000601fe010000010800810600097201fb0100067201fa0402000029018304900235061d24028d132413000501b60164040a01c27501f0601c0194110a0000004938260f23232401e72d0d0a1d000b28011003e42801ad24244834182f4b130e00074d010a0194010c4701d50100064701d404020000029d480d04050e244701587e0101010e1500062501e2381c3403b7363f2d01d85911030c0f00070a01094b01061f01d7020000030501d604020000600a7e29560a5d03470e0b010c190005120101cd65220191682d434701010a00000000110005040103050900010700810305090b000e0101000100
      (by decide) ⟨93, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block158 : (⟨[⟨3,3,true⟩,⟨11,3,false⟩,⟨13,1,true⟩,⟨23,2,false⟩,⟨31,1,true⟩,⟨37,1,false⟩,⟨67,1,false⟩,⟨97,1,false⟩],279,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 180 0x30503cb0400060801ca040200050b010305000002e702070005019801e6040200002101d3121103a53901a05804050a0000000a01a717028f510b028124082200072b01441e01ea018e6102f00b0102010d00062b010801c902ac793910050b4078040301010e1100085d017202a11101c7019d3f524a0b00072e0102df0a404d03d210403e221807020c0f000b22015721029501ff01c401a34c24080701010c1100061c0118010100030502d9040100000900
      (by decide) ⟨139, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block159 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨23,2,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨67,1,false⟩,⟨97,1,false⟩],187,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_22Block158 (.nil))
      13 285 0x61601084f0104910200084f01030500802c1801af17040e01bc1c0401fa019a190c1500052b010900162503e27301bd5d0183240d0009630103008103000e01010508018504010000030503050701d4018f02b82d0c2a02b5180a0e18000569017901974b421f3001ef01bf01a10c100202010e1300052901000000003902822901dc307f5401a104090a120006500105008103000f019501dd040100000107008102ab020c0005018401aa0402000002862652411e324a2c780e0a11000512010f2c1f164701c701805e021808010c0f00072801018e021263018a141b4f426601840a02100005280101cf75018b132c1d019015080c00071901050504a101a602357320018f112a0501010e12001a01010003050297040100000900
      (by decide) ⟨93, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankNineRaisedNeitherAt11At13component_22Block160 : (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨67,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_22Block156 (.cons fangRankNineRaisedNeitherAt11At13component_22Block155 (.nil)))
      13 202 0x3050104008103050400010300810e00093f01ed0401000001a201bb0194301a09741003b1291f010c000000001a000601aa010c6c01d90100061b01d80402000000000700050f01b10401030005510187020000030501860402000002018a2c1b01c0084d493a18011976490e00000001c101820e01c236362503c433212d0c12010e000000029001ef4101c8244701b50b7e070a4500061c010509010108008104000e01010d2001071c010816010106008100050007040104010005040103050903000e0101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block161 : (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨67,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_22Block160 (.cons fangRankNineRaisedNeitherAt11At13component_22Block159 (.cons fangRankNineRaisedNeitherAt11At13component_22Block157 (.nil))))
      17 228 0x3050400057601cf0401000003050502bf019201f95418019078181400053701293402af1801e401f409170e030a000000051002e37402cc019e0e09081d00092a015a133003eb01b96c30018202010a00000001041300060c0103050200063a010801010732018f01000632018e01000632010f20462201f701971301d03c01d801cc0b01010e14000640010700810300062f01029102000508010290040200050007190101f10200062301f0040200051b01030509000305090700050101091301e50100061301e4040203000701010001bb020000030501ba0402000000001000
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block162 : (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,2,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨67,1,false⟩,⟨89,2,true⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 240 0x30503052501f701c81d0278185c03e45907240c010e1600084101ef02235a364902fe547702b801010a0501e90203000002d502b14c67103a6b276a652a23000b01a2010000000300070196010401000801a401d9023701dd0d4b0d370f054001cc60240a030e130008240103050200055301b9020190773002090d4936594307018206050101100502000003050305000001af0201c7703624251c4f252b018841080c0501ad02033600062f010000190827135f642a3639796e4e12010e1100062f01bf080f582101a202a001018f018709010c1100050d01030509000106008108000f010100019d020100000700
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block163 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨23,2,false⟩,⟨31,1,true⟩,⟨37,1,false⟩,⟨67,1,false⟩,⟨89,1,false⟩],375,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 156 0x63401008002000759019b0401030009019101050401030502000000000700084101f904010300053901050100082d01048102030005200180010006580101fb6f7c060d01ae01815101c0010a0f000601010748010530019904010000193a1101ec12061b02018b1c1401ac0e050101101900060a01050100082001038b0200050801038a0402000003050080030504000305041100080101000100
      (by decide) ⟨187, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block164 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨67,1,false⟩,⟨89,1,false⟩],225,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_22Block163 (.nil))
      16 232 0x30504000668010566018048230a34029f2701ce02ba380404010c11000601c401ad029201bf5f1001b20e255b31010f0c10000b010105110109500104dd020000030504dc04020b00091c01f701000745018003050204000514010b2901ab010006290103051401ba2d285e01de01f02907010a10000b0101070e01910100060e01062201029304010400061a01019216530e5e101448330193040804030e110005080103050903000c010105350101e702331a01ae69180301912a06010a0501e5021e0c01962f131e3571010618010c0501e3020500280005040103050800000000000800
      (by decide) ⟨112, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block165 : (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨67,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_22Block162 (.cons fangRankNineRaisedNeitherAt11At13component_22Block164 (.nil)))
      15 146 0x1e1020000030501e0047102010003057004040000030517000501010b7f010631016f02750301b41159019b0c0901e5030a05020000000008017b02821d1a5b6d03d90c2d0a0c2500060e010d530104000305090003050305090b000a31010d2f016302010000282c018601b066060147642c6c010c1400070e010106008103050907000c01010504010305080000000600
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block166 : (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨23,1,true⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨67,1,false⟩,⟨83,1,false⟩],89,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 90 0xa6301010000000001803612113601a33512622e511a01010e16000514010001001134010e0a010606010305090003050900010600810305090f00100101005b0210052e14612f540507010a0502001100050401030508000400
      (by decide) ⟨44, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block167 : (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,2,false⟩,⟨23,2,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨67,1,false⟩,⟨83,1,false⟩],175,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 180 0x305030501040081000003910c00050801039002000d2a01066901d70100060801d6040200060701e70100067901e60402000400077d010305080300081e01b70100060c01051201a901000612010401000501010545019d04010300055901900802800a0183267301cf4a028e0c070c1100061f01f9242d02b2034e018d05222202010c0f00060101092101028902000508010288040200050005080103050400030508070008010100030501ff040100000900
      (by decide) ⟨87, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankNineRaisedNeitherAt11At13component_22Block168 : (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,2,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨67,1,false⟩,⟨83,1,false⟩],89,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_22Block167 (.nil))
      15 190 0x305030503050600057c01db0201ab0801a91a1053137712070a05100005019f010305000001cd024228230147240b12072606644801b42302100502000000006b2b4f504a02803855531206010c000000444602a66c0f19070103a40f5a280c3f00091a01030509003f147c038d038b195c1a01010a1100070101072201c10224184655182201b6300a183e1817020e0501bf0203000003051b000501010001b3020100060005040103050800000001af020000030501ae040200001300
      (by decide) ⟨44, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block169 : (⟨[⟨3,3,true⟩,⟨11,2,true⟩,⟨13,1,true⟩,⟨23,1,true⟩,⟨31,1,true⟩,⟨37,1,false⟩,⟨67,1,false⟩,⟨83,1,false⟩],273,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 179 0x30503050400060101055b01ed040100003a01f8530f092601e7134831130201021500062c012f4602935a121b51012522483c040701011012000515015a01bb4c482407164f7b154205010e000a2e010a2601d30100062601d204020000634a1f210f475814243d0b01d206010e150009410102a3020000030502a2040200003f3c28110b0f25018912010a190005120105400513564a0148304812070c0d00050d017b7201837c272e060800120101000100
      (by decide) ⟨136, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block170 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨23,1,true⟩,⟨31,2,false⟩,⟨37,1,false⟩,⟨67,1,false⟩,⟨83,1,false⟩],273,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 183 0x3050305030500800305020001b60384440e01a55c1202361a3001800e030e00000022000531018b01000631018a04020004000504010305020004000b3e01f90401030005360105010500810000000004810b0006080180040200056e010402e202ba01be32243a1502030a0e0010270199040100006b030603c7405601ea2001880b0d010c1500070a01081c010305038d04010000018977522c040c5e020e030a14001001010002f9020000030502f8040200000e00
      (by decide) ⟨136, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block171 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨23,2,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨67,1,false⟩,⟨83,1,false⟩],273,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 187 0x60c01020100092c010c01820108019b0109950404cb020100030504ca04030e000644010a04010080030504000000078f020b00050a018e0100080181010781040104000d3b01d30100063b01d20100083b0103052c7902c102d0651c6436020404010c00000014000821010e480106e7020005080106e6040300051d01030500000400071d01e10401000003050080000004c70d00062301c6040200000500051901b1040103000d010100049b0200000305049a040200000e00
      (by decide) ⟨136, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block172 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨67,1,false⟩,⟨83,1,false⟩],89,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_22Block171 (.cons fangRankNineRaisedNeitherAt11At13component_22Block170 (.cons fangRankNineRaisedNeitherAt11At13component_22Block169 (.nil))))
      15 135 0x72701c5020200051601c40402000005000c5f01050801b704010000030503050305020c00084d01e9040100006c4a01a05566018e064248190a1200073301090100083901e10100063901e004020004000b08010080030502000305020900070101051501cf040103000901010002910200000305029004018902010003050188040400001800
      (by decide) ⟨44, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block173 : (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨67,1,false⟩],85,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_22Block165 (.cons fangRankNineRaisedNeitherAt11At13component_22Block161 (.cons fangRankNineRaisedNeitherAt11At13component_22Block154 (.cons fangRankNineRaisedNeitherAt11At13component_22Block153 (.cons fangRankNineRaisedNeitherAt11At13component_22Block152 (.nil))))))
      16 149 0x3050305030505e502a0008201e9d7e301cbabc90251fa09ae19000e350102f2bbc6fb7bbec2a902cbf190e30312ca04ae0503008903052a82cabf0e80ee950201f1c50fdc2700061e01081c01030545d98cd10187bcbc9b0247e708c910000a3401030506eec4c9489ad1c31888f0c10301d2e90ebb14000816015387a3b55ab49fe70215b4d53492050300891200190101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block174 : (⟨[⟨3,8,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨23,1,true⟩,⟨31,1,true⟩,⟨37,1,true⟩,⟨67,1,true⟩],129,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      22 196 0x305000002bd02048904df5c02de06e701eb1b6e0c03810a0502b90204f50803fe08d23c0e18038108050400002d00070a010629010565010305020007330109018601029302000508010292040300055e01030508002f30190b023a4b26141c1d020c0012000512010a0e01ef0100061a0109010005450101e10200050601d70201000001d10700092601c90203a34605910d881801ea6601f501bb010a05021500070a01c10201000003050800010800810d000e01010c0e01030502000b0101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block175 : (⟨[⟨3,7,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨23,1,true⟩,⟨31,1,true⟩,⟨37,1,true⟩,⟨67,2,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      31 161 0x1106010f2301010700810000000002eb020b00051c01ea0402000400060601056401080003050400087a0102a304010000030501fd02020102080c180408010b170117000509010c02091904080c170107040c19250a18160102240501fb0203000001ed0201000001e10206f502c709ab03bc02d0028001b001080502000038000602011e1e01030502001d01010029a3bbdf0110a8c528cc0503008900001100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankNineRaisedNeitherAt11At13component_22Block176 : (⟨[⟨3,8,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨23,1,true⟩,⟨31,1,true⟩,⟨37,2,false⟩,⟨67,1,true⟩],111,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      30 111 0xa20010c7e01050801b904010300105001010700810000000002d50a0005080102d404020400082d0102a10200083901028d0201000001fd0208c61e038501920ba2015b05080501fb0203001c000b0601080003050305030501cd02010c0016280114160103050200130101000100
      (by decide) ⟨55, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block177 : (⟨[⟨3,6,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨23,1,true⟩,⟨31,1,true⟩,⟨37,1,true⟩,⟨67,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_22Block175 (.cons fangRankNineRaisedNeitherAt11At13component_22Block174 (.nil)))
      18 159 0xe1612350117180e0b2f1818094b0904101100090101050f01b904010000000009a90900050f0109a8020006600108fb0200060801fa040200000500280a0106040108000305030509000305090001080081100006110102d1020000030502d004020b001301010018f7caa2dd0108c59c9e02cca40e000823013989939d0130f9cf46a805030089208bdba8970119cfd4db04bfc505030089000000002300
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block178 : (⟨[⟨3,6,true⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨23,1,true⟩,⟨31,2,false⟩,⟨37,1,true⟩,⟨67,1,true⟩],109,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      22 249 0x50a010b59011701333803017761022d18770d0d0e000000110401ae3d53032b4c0718040c01010201102400050601061001090001070400063f01070a01a5040100000500053e018704020006019c0107320104018c175e5c0b2f5a1a10120d0c000f000606010657010000000002c90600064201c8040200053a01030508000701c8204911123c01473012070c00000044750b180f1040350c3f1912050e01021026000752010107008100000295080006110194010005110108008102830500050d0102820200050d01f5020000030501f40402000001ed02010000030508003beb8dd70101ff8312c80503008903052600290101000100
      (by decide) ⟨54, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block179 : (⟨[⟨3,8,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨23,1,true⟩,⟨31,2,false⟩,⟨37,1,true⟩,⟨67,1,true⟩],115,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      20 236 0x3050305370801083f380127391f11111e410e13000b01ea0104850200050801048404020400064201074001fb0401030007570107510106018c04ff11b154058803b00a73070c010c000000049001ee03cc03890ef85806030823000701a601061f01010700810400060101051901fb010005080102fa04020400076101083601bb0203fb038302b756059a0386302001d9575c02d430010e0502b90210242c4f111815320c440c0201020e05042d0008450102a30201000002910203f002c36602f503b001e72d06ed0805028f0203001e00050601080003050400081801101201030502000f0101000100
      (by decide) ⟨57, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block180 : (⟨[⟨3,6,true⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨23,1,true⟩,⟨31,2,false⟩,⟨37,2,false⟩,⟨67,1,false⟩],105,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      25 152 0x30502000506010d530116031501b033371d0b0d01c001a70118010e001300066f010a0c660b3d57604d6e05170190110404011012000509010a2501040100063d0104d804020400072001111a01050801ab010008380108000305010500810000000002d90e00061101d8040200050901000002bd020500050a01bc040200000000030502a70401000003050305030515002f0101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block181 : (⟨[⟨3,6,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨23,1,true⟩,⟨31,2,false⟩,⟨37,1,false⟩,⟨67,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_22Block178 (.cons fangRankNineRaisedNeitherAt11At13component_22Block179 (.cons fangRankNineRaisedNeitherAt11At13component_22Block180 (.nil))))
      13 115 0x3050305000003e98c8701718509e705030089130006010106130104ab9cc101428807a509000739010906010c4d0112550104ba999e830123a1f83bd70b0006120100000290a4c30101ca8e0cd005030089000003051ce3040100001a000e0a010606010305080003050807000e0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block182 : (⟨[⟨3,5,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨23,2,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨67,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 255 0x3050305030502fdd4a77f9c8d023483079712000816014ef4d3f51aa6f1a702019c8a0cb80e000c4d0112accb9f068eeeb50203d49e15c60503008912000a01d2010305068aa7850283b7d7022bcb06c90f0008160138f8a58f12fdb785020182e20bb20e000c1a011b88bfad13cdd98f020388a713dd0503008912000801870114a8caf92aa383d302519408bb0d00083d010187e4af5caee5024ee708ab0503008902c1b08cb96b908493020e94d128801f0006160102a89a9dab13d0e9b4b9022abdf545a410000a2d0110af9ceb0bafc4f9020281920ed40503008903edb0e88104b6d7e5ab020186ccc6788105030089270009010100030500000500
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block183 : (⟨[⟨3,4,false⟩,⟨11,1,true⟩,⟨13,2,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨67,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      19 170 0x3050305018988b8aab302bbfbf9be91020d9005aa0503008922818d970101aad2139b050300890305042a0005270106e6b8bb9901fac1faa6b3022ab8099d0503008943e4ebc50104a7e221a41e000849010e5e010c14010a68010840010a5e01030554b0ccad012c8408c20b000e350107cdf4af950103a49e19c7050300890f000826010614016dfeadbf010aa1c32ca2050300890e000a0c01080801050101000305000000000700
      (by decide) ⟨50, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankNineRaisedNeitherAt11At13component_22Block184 : (⟨[⟨3,4,false⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨67,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      18 297 0x305040009420182030511ee0af30082030515faebe113c794cb1efee8990367a014f2050300890499d7f0a304bccab9e104c89ba7cb0302b5e2249735001001fa01092e01a7d19be901609411ff090006140133c9a98b73c3ddb90202c8881f950503008912000a01c6010305030505a9b884d701648b11b80e0008180127829b8e8532dcf584d70202b9921e9a10000a180115d0c28f1eefae8502088fe434a9050300891200077c01f88eab06bbbfb902678510bc0503008914abad8106e3e4ab0202b5901cc30503008922000655010faac6bf66fff2950203d18121b205030089120006410138b2e89a9ab726b2d4c1b3bd0220d98f649812000a1b01208ab0eba50ad8e5ceb7026cdb9301adc4050300890000000019000e080103050200050101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block185 : (⟨[⟨3,4,false⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨67,1,false⟩,⟨97,1,false⟩],217,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      21 243 0x85c0165890200052b0165880432c50500052b0132c404040000000008000627010c019b011df90200053d011df8040f8b05000501d8010efc02000601d80103050305523a275b0148156f060b0a0f00073f010e018d0111bb020005080111ba040300060701910100060f01900100060f010f01000656010f8204020400080e010ed904010400060101050d01e9040100000df507000508010df4040204000514018001000a2f010bdb0200062f010621010ab104010000098308000527010982040204000d0101000305088504010700081d0104930200000305049204028d02010003050289040400000305000000001d00
      (by decide) ⟨108, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block186 : (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨67,1,false⟩],85,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_22Block184 (.cons fangRankNineRaisedNeitherAt11At13component_22Block183 (.cons fangRankNineRaisedNeitherAt11At13component_22Block182 (.cons fangRankNineRaisedNeitherAt11At13component_22Block181 (.cons fangRankNineRaisedNeitherAt11At13component_22Block177 (.cons fangRankNineRaisedNeitherAt11At13component_22Block176 (.cons fangRankNineRaisedNeitherAt11At13component_22Block185 (.nil))))))))
      22 178 0xc08010801bd01099f040104000801b501029702030005140196040200000500064a0108010007019601028d0401890500051a0101860403040006430101d9020000030501d8046d02010003056c040400000305088ae9b30138b906d62000053301130601030503050805000b4b010582c895d9011dc5f936d0050300890f00052501949c990101a9ab0bc70503008901f1bca18b0158d1ed5ecf050300890000000020000a0601030502000f0101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block187 : (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨23,1,true⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨67,1,false⟩,⟨79,1,false⟩],95,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 92 0xc0a011c600169020000030568040200000135650818220e01175b1b030c00000003370e240b1948242633371e05020e2a00092b0101c91f362d16521e2703010a0000000010000504010606010305090003050907000c0101000100
      (by decide) ⟨47, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block188 : (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,2,false⟩,⟨23,1,true⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨67,1,false⟩,⟨79,1,false⟩],195,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 272 0x30503050000060005018201a50401030005018d01e6028f187d141801da3441172f0101010e00000002880f01b5015c01952f31295610010c0000001e2c01fd264030018e740e4001b00804030101103b0009270128664c24028f02b8481632014c3d04010101100014000a019301080101083601028f0200050801028e0200061301052301f30100062301f20100062301095b010701000b5b01fb0100061101fa0100086a0101e30200064a01e204020000019203cc101d340f03038a13130a0000005401f94801904104570d5f610a000025000810010504010305090001080081000000000c00050f01df0100060f01de04020000000001d5090005080101d40402000003050800050101000100
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block189 : (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,2,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨67,1,false⟩,⟨79,1,false⟩],95,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_22Block188 (.nil))
      16 200 0x51001051401048f04010005000b019801050801af04010000030507000801820102ff0200066501fe0402000400056d012101b7130184025a267e018f30211f01010e001300054c010006018301cd01b42a0401f71274100e030c12000613019706028d5802dc78040201020a0d0005090101080081040005010109230102d9020300051e01d804020000030500800305040003050305040000001500080c0102ad0401040005010100030501c304081004170540401c03232d030d201809100561020300001d00
      (by decide) ⟨47, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block190 : (⟨[⟨3,3,true⟩,⟨11,3,false⟩,⟨13,1,true⟩,⟨23,1,true⟩,⟨31,1,true⟩,⟨37,1,false⟩,⟨67,1,false⟩,⟨79,1,false⟩],327,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 206 0x30503050400052e01ed040103000649012301887a02d101f01a0a5224010a0e000f01c20104d7020005080104d602000634010f5f2d4101b301d35801ba020c00073401010800810400056b010a3601cf020200053101ce04020000030502fb2a01b707019816124e060a02010c17000712010107008104000f5a01c10401000001905f130e4956251704010a000000300c0b481830180215012e0209280e0000002600061d01213d043f029f2e02101030080602010e10000816010509020010010100030503a3040100000900
      (by decide) ⟨163, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block191 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨23,1,true⟩,⟨31,2,false⟩,⟨37,1,false⟩,⟨67,1,false⟩,⟨79,1,false⟩],327,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 185 0x3050200085201020100086e01f90100066e0108463f2e035003bd400878360b0c00000011000627011601ad0105d7020300053201d604020000050006020103053e0184173f03e909050206030a0f001777010501000577010305221f0702cf01cc2101a91801880d1f0a02010e15000b0101050d019f04010000048f0200000305048e0402000002a97e011201bd111e0f02010a1f000514011d1401b11f01ab422f7b050808010c0f0016010100030503e5040100000900
      (by decide) ⟨163, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankNineRaisedNeitherAt11At13component_22Block192 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨23,2,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨67,1,false⟩,⟨79,1,false⟩],327,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 205 0x20006019a010844011f9f0200050194011f9e04013103841344018c0c1810061b6708010e14000501b5010fcf04040000000008000734018001000614010fe102000652010c74010dcd0406ed050005220106e6040300000600060201030502000a52010ea5040797020100030507920403000003050305000000001800051301c304010000030500800000078f0d00050d01078e0402000006d1020900051601d0040203000f0101000305069b0401c51c0801a91f115e213d284e0d0c0501000305038d040300002000
      (by decide) ⟨163, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block193 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨67,1,false⟩,⟨79,1,false⟩],95,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_22Block192 (.cons fangRankNineRaisedNeitherAt11At13component_22Block191 (.cons fangRankNineRaisedNeitherAt11At13component_22Block190 (.nil))))
      15 152 0x305000003d50800062f01d404020000201401bc3b06961e0310081000090101051101c704010300071e01a90100050d0103a80402000002f50800064e01f40402000000000700054201df040100002e3573043c191e1a018e10140b01010e150008010105040103050903001401010002c7020000030502c604184010106f0237071020061101090e050100030501a3040400002500
      (by decide) ⟨47, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block194 : (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨67,1,false⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_22Block173 (.cons fangRankNineRaisedNeitherAt11At13component_22Block172 (.cons fangRankNineRaisedNeitherAt11At13component_22Block168 (.cons fangRankNineRaisedNeitherAt11At13component_22Block166 (.cons fangRankNineRaisedNeitherAt11At13component_22Block186 (.nil))))))
      18 194 0x6010106400102c3c1020400054001c3c00401a1e30600063e01a1e0020006210108010005730100002ed10400053f012ed00417b70500051c0117a804040000030508000a480102d70401ad020100030501ab0403000000110005280101070081000001830800055701018204020400081901770401000003050700071801092801030504000305080700050401030509006b28571818312d1a0a593d0602010e13000701010811016b02000003056a04020900080b015902010300070101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block195 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨67,1,false⟩,⟨73,2,true⟩],107,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 122 0x6150101ab810455c5020100030555c004030f00061a01078504010400056501072e010a5301090100055d0103052f01f25501b00f01821b01a530605c050c1300073301030503050400080101081d0106eb020000030506ea04020b00071801e30401000400090a01020100060101000305049b040100000900
      (by decide) ⟨53, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block196 : (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨67,1,false⟩,⟨73,1,false⟩],75,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_22Block195 (.nil))
      17 206 0x78d020300065501800100050a01800100060201030502000d01010801ba010501010701a901078b0200050801078a0402040007150106540105018501cf0100061201060101053c01d9040200057c01010600810000019902412861019201d466743c0c010a0501970201911e0e4a2a06341a1377181901bd030e0501950205000003050305093700050d0103050900010800810800090101052301018502294f72036018271839240c010c050183020300160005040103050400000000006b0201000c00050401030508000400
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block197 : (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨67,1,false⟩,⟨71,2,true⟩],111,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 285 0x3055901ee754a361201fc482549018e1f4b01010110000000707501f518372f72301801cb3d1701010e2a00083d010600810300073301a10202d401a92956152103300c0606010c05019d0203000006160e4501b1028001a11e4f019e036d0c29000a60019b02531f02824e18018f4050241806070c05019702030000022a1e6b3a0e15303801b15c01d702010e000000123b603f2c3034383c1801a32f05020e00000003b532019201ae01ac641d47630908024f000c36010519018b020a2201802f117e01b30c02010a05018902030000000001cb4d2c295b3a78016c20034a25000c260103050903000731013301b819074701f601a302c36c2014030c11000c01010917017d020100000305030509000305090e00080101000100
      (by decide) ⟨55, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block198 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨67,1,false⟩,⟨71,1,false⟩],109,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      17 138 0xa3201062501118d0200050801118c040204000648012103ae01aa02863a0e480216190a0e00070101072301ef04010300082b010a8102030005100180040200053901008002000618010aaf0200061801030500800400050101051401030505ab0401000700050401030508000000000004db020000030504da0402b3020100030502ad040400001f00
      (by decide) ⟨54, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block199 : (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨67,1,false⟩],73,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_22Block196 (.cons fangRankNineRaisedNeitherAt11At13component_22Block194 (.cons fangRankNineRaisedNeitherAt11At13component_22Block193 (.cons fangRankNineRaisedNeitherAt11At13component_22Block189 (.cons fangRankNineRaisedNeitherAt11At13component_22Block187 (.nil))))))
      19 192 0x84601073e01b1010005580103b00401df020100030501d804040e00060188010540018d04010000000054028e01b72502bf01a001982f01010a170006010105040103050903000d5901074701810100055801018004020000633e01a101e901910303ac140b044701011700051401250c2b01a01f5401ad1d076d70370c010e00000003051600050a010300810300060d01010700810305090008000a1301730100051301720402000005000811015f02000003055e04020900070101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankNineRaisedNeitherAt11At13component_22Block200 : (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨67,1,false⟩],69,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_22Block199 (.cons fangRankNineRaisedNeitherAt11At13component_22Block198 (.cons fangRankNineRaisedNeitherAt11At13component_22Block197 (.nil))))
      18 167 0xa0180010840010afb040104000c01a10105019501cd0404ad020100030504a604030000030511000720018003050300050c010b4c0104c5040104000617010726018d01000608018c01000613010305000002e3020700050e01e2040200053701071401c10401000003050000000a00092b01029b0200062a016f021143192f3d0c17144c1206010c0502001200050401030508000400060b0103056d04010500050101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_22Block201 : (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩],61,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_22Block200 (.cons fangRankNineRaisedNeitherAt11At13component_22Block139 (.cons fangRankNineRaisedNeitherAt11At13component_22Block121 (.cons fangRankNineRaisedNeitherAt11At13component_22Block115 (.cons fangRankNineRaisedNeitherAt11At13component_22Block74 (.cons fangRankNineRaisedNeitherAt11At13component_22Block73 (.cons fangRankNineRaisedNeitherAt11At13component_22Block67 (.cons fangRankNineRaisedNeitherAt11At13component_22Block64 (.cons fangRankNineRaisedNeitherAt11At13component_22Block55 (.cons fangRankNineRaisedNeitherAt11At13component_22Block52 (.nil)))))))))))
      26 171 0x69be1af01fedcb8029ec4bf04dcd58504fcbd8c059ca59305bc8d9a069bc5af0852d706ca0504008929000606010305070300077301083c01058c82ab01d9abb902198004fd0d00074801c1ebdc85850105d10295050300890aa1fdb50105aac017f1050300890305021f000506010001000529010184dbab014ba907f7050300891581c2870107d39f1cce05030089001c00050401030504000005000504010305070300240101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)
end

theorem fangRankNineRaisedNeitherAt11At13component_22_closed : (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩],61,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  fangRankNineRaisedNeitherAt11At13component_22Block201

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H4 := by
  change rawFangClosedBelow [(3, 3, false), (11, 1, false), (13, 1, false), (23, 1, false), (31, 1, false), (37, 1, false)] 61 3 (10 ^ 21)
  exact box_closedBelow_iff_raw.mp fangRankNineRaisedNeitherAt11At13component_22_closed
