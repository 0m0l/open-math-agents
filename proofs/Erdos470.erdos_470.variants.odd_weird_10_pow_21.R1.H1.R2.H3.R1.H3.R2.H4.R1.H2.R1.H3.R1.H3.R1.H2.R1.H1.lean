import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
  private theorem rankEightThirdlatecomponent_114Block0 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨61,1,false⟩],169,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 422 0x303029e9fff0abdf3eb048a8e9107e1eab501ae84db09cdd8c70399f2ed07209706da0302008909d3e8c70104e3c01d9f31000a019c0118dbcedfe91586f79dbd139ccbbca7089ec4f5a306b499948d02dfc1d1e17595f0cb0701e1a511df0302008942ecab86cb43ceedb68744808ecde546a7d5dc9946d8f6f3f747bbb9a3b347ecdabb910721b8c44daf55000a0189010901cf010704010600030301f0e0c90299cfb302a79f81031cea06c7150005019801a0a3d70104a3e01ccb09000a0198010a95ceabcf08a792fcc507d7d4c2970301c9e71114000501ce013bc1df8dd332d99890af2ea4f4d1dd13eb9fd9f10fb6fc9b9f06ceb59dfb029a91dfa9071dfaa54bd129000601a1010a500104b6cea0cc9d0381a8ed9b8102a6d693c2b30397f493cedf02bda1b9f6910187fc86c4f52da9aceca7071b8406b1030200891189aded010481d91bea030300894000060a01084f0103030c8ced9da9e30af195a7bdff02bfb1e8e3cd0eb4998ee9a10682b5d08eef0ab2cad9b4d704e6dddaa38b0280e79adaa50bfce9a391d90996f2e3c8f30a1a9b06ad030200894700190101000100
      (by decide) ⟨84, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block1 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨61,1,false⟩],151,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_114Block0 (.nil))
      11 1008 0x303020306000207000507f00105edf6ef1a9e95bb07df96f10bc1d6f515d9e69b10959c830db2f6f71aadaba917cb869d07eeacdf0a26f90785030200890dc9d4d70105e3fb1ed93b000805800143ffc9d701aeb6d58301878ff69954ac869d2d85a7b373ffaefb0197bcb2df4cd8d0917095d3f525b1f1a70a54f50ab3030200893bc3bab92daa9acd269dcad7449fe4933d93949d1bbdd6d52ef9f4b114b186df27eda4bb0da4b6e90a0290cf12d0030200891cd8a9e1bb08b78be4b746abe7ecf509c88df5e947bce9fea7339bcc81a3298afd82e10728bbe1519b018f000a03b8012a90e3ddc531b29c8bc93582f8a2cb4ae7a1acd74eb7fdc3d955d9b5f1dd59aa9288df0720f606bc0302008911c1bf8301a0dacc9f44a5a9bd05eb95814db7dbcf3fc79e9738ceffbb018793e4e501809bc6892adec2830a01e6bd11905d00060189010197ccb7f7c56fe1fed1895bece1fdeb01cef1cbe2d701bafcaf8fb9019391f5e8fd7f9cd995df070ce504840302008971c8f1e701d4c7ede3028687abe1030fd8bd32c90303460005018101e497b1d73fe3848d830da9c9b5b91cb4adbcfd39b3e3ead32b8d8bcedb23f9dfc0df488cc1fcb140f995eeb515d387a4e70a6debae0185e738000801c80103030eb785d2f5178085bdb91ba4c5b2db188ae9bea71cafa9b3c918b98ae9a10883cdea8d1cddcadec30ca88ddfaf048daf9fe50a0ccdaf2da93a000601860105aa91a49501cccb93d905b3f3c5bb05c7b8888709aee0b9e906f0b1d9c105d19aa9ad0ad7da8ba309b8c2db8f0392ebc9850a04f2ec1ca0030200890ca68eeaa1e103ddebe1a49506b9fcaeb1af08e29bd9e8cb0bbeaca6f5e505e3bfcbccdd02f6899df89908bfd098d9f705d299eb85b30b9be0e5e7910a0680efc302e2810180001002ba01030312e095b710c5aeb30fb7faf10324ce06f4030300891591cad10105b7d41e9003032300060195010ae4d2c9cde90ed4f1d997bd01e8f2ccd6a70db9cffbb3a34dd0eef28d04bdeffebbe106b5ffc6a0cb074fea0a9a0302008934f0e78724fdadf341aacde911d0a2ad2dfdc2a323b0c6eb1e8a898f3fdde6e13ab7a98513bd8dd70a0280a512a40302008943b4d7c78511b3b2d5891cb5b5dfcb16bc9d97d721bea0a29937c2a6b79d42c4a9c1df072685cc4fda018d000a740157b69384bb43bbacacb739bdf980b55c9b8993e9529dd5e7e73ea2ef8fe334a5bbe3e1071efa06ad0302008901a6fef8d6dd019de8e0c0c101999dd4b5b37ddb8bf2df798fffe7d101b987a8d9a96ff9e7d1b501b4bc9cce9b6baedbc6a701aff190c38d0a01d8d710e8030200896e000829010203000044bba7994ca480ad5098acf7031cc68146a3030300890303060003030621000e0101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block2 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨61,1,false⟩],141,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_114Block1 (.nil))
      20 623 0x30303a886a707c3ceb347d3a90490ccbd069eb0c301b099bf03bdfdc5072ca6079d22000801e501060100050189013a88b5af208ec5bb1391cdc13ab29be52db5a3eb13bbb3f706bebbfd0760ca0ad60302008944c987e107a8c9950cffa6af2f87d5cb34deb2e50bf3b3dd408bed9911ca90f745e2cab317a0ee910a02b68a1390030200893382d89bb328e5d3848f47d9e5fbfd2982d6b69147f6e9adff3dd9e496db14c8cc87c9072e83ce53af018000063d0106029b01019af99afb6bd8e1b75488c4d56aa981b952d8e4d701a0c4af9f23b8ab930188f492bd0be88eb171a3f5db0a02869311ca31000601e0012cc095d1bb0eeadcc5e904f8f497a3030faa04a014000502b501030100055201cb020100004e4846495f02837d0914070b020c00000001be01032e58470904433018181815030110280009450101c102337e3807606001101f10061802100006230101bd02010400061d0101b702018c0196390b018c0577183018300c0c010e050200000303071c000d01010801e901309bbdb18f298997ec9b25c08589e1108994bb850cc081d8cb229c8eacb305addc93d71ed2fbc9f901e4c9b19d1b89e8e7bf0a7cf7c10189ac39000801a401030305b5ae8cfd01c8a2bee1049ba3edd301e78faeff04ba90ddf14d858fd503a086bec7070eab8b2ec32a0006720102d58a82e515d092e904cbfed4eb08b9e7f8f701c3ffc6f90b9b9ac5d10ab0dccafd04a5b293d303baf498ff08dbe0d5d50a05efa31de20302008903af8999fbc903849c82f49d5394fadcc70489eeaeeec301d8e7a6d6ed01adfa8fcfc103b49480dfeb0706eac4cd02ebb2030200890000720006080102030200050101000100
      (by decide) ⟨70, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block3 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨61,1,false⟩,⟨137,1,false⟩],139,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      21 452 0x3036dedd7ef0194a0b58b55b8ef8124cf9da50189e9c0cb6ce086a30c9ab4b72df8c09971b4d7dd019392e3bf0a02b5dd12ab33000602930142fdb8a7f32feeb6c5b129bee0cf9b0313d904d00302008903031a00100189012f5a062514262402c418180a0f0c0000003c466134018b331e01b7782a06010c0000001d0399750a21204f0d04010a2f000d590101e50201b70d01a0132b01205808010a0501e30203000001d90201000001d50202c42f1e0197330a2e24541206010c05023100060a0101cb0201000006000a0601030303030705001b01010601e90147c9be9cc310eaecdcbf1d97fcbf8d17edea89c1249af9ec8f1a99bec3973cf599b1ab26c6cea5e549a2a993f932f3de88b30a0193cddc018f9e3a000801a501030303c0b484f90286a1c98d05c3f3b5970195bc81d304d38deddd0398fbb1f106d6cd9dfb0710f89030c22b000672010acdb7a9ed04b4d9f99106feb6dae30b8cccb0cf02aa929ea105e1e3a0b907bdcbe1c508abc0828b0a87a8c3970af59ce3dd0a07c5af20b00302008901eef988e9d502f9c0d8c39901b9ecb1c3fb4fd382f8c70399eef9d1a91ac6abd2ed02e4e2a2abcf070889a08402fafc030200897000050101000100
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block4 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨61,1,false⟩,⟨131,1,false⟩],133,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      26 639 0x303068babb30137c407da03030089129aa98101089f9121cd03031b000601880130f7bec925eeff9d20aadfc732d4fbc32d90dbed22889cc11cc3fceb07798a0bb1030200892c97ada735e2ec933ac8cbc90edd8f8d13c2eec3328f968b1d8eadaf36f4f5c121f48ce53bdad4f70a0384dd14b2530005048d01ab84d7e529b9cce9e935c0f0f2eb35e79ea1f741eec2aaf911f7dfb5fd1dff83beff0739d9f758f428000a0389010303568be5dd67dafd911ec1d49353af9aaf0a95f1b10183a19cc91be588e53a87f3cb76cdc9970194f0b3fd0a02c8d212e032000602cd010387a3c5bcc50185be9797a901f9ea94f8eb03c9b4ddd9d753a3b1d2f94af4a0dcf102bbfbad95fd01bfa09ebeb303b0a7aaf7bf02b3cc9c9ff50a15ee04eb0302008903034500125601053a0107008101f90201000001eb025001ae0709053e7d0a460f01010c0501e90203000001e502351002e32401950f3f6130190a05023300060a0101db020100000600100601030303030705002101010802840107c98af7c332caf2e3ff20afae97cd02c383d2c13fe0b08baf27bbd4d0971ba9a6f2cb15a09083e5098de2a6990384cbb7b30a0199840ce6030200891494d7ed92c90f93b7aef59d0cd2e78fe6c718f6ccc2f5c316b5fca3e6ed11b4dbe5c9c10ef48bc6baeb07019ccfc40192bd6e000a018a0114b081dd168ef1f116fea9fb0311fcc431cf0303008901a1d4dcd50b94c4ea9904e1e5fcfb35f1c9c705afa9d0a904b3e58c8103f682e9ed09ad9d92e308efbaf0cf02fabea5c50a08af9f21ee0302008911fbb186ff59a0e583cb7cf3bf81f102d2e3daf7d502f6b6b4f5fb03bddbe8f2c703e1aec2f0ed0708c8acde0383c703020089018400070101000100
      (by decide) ⟨66, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block5 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨61,1,false⟩],129,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_114Block2 (.cons rankEightThirdlatecomponent_114Block3 (.cons rankEightThirdlatecomponent_114Block4 (.nil))))
      12 564 0x66f0107a3e1f10134ab07c40303008903030303061200054f0133fa87c316a7cadf22b68ced359dd8c10bbcd9cf23d9ddeb2fe89ff907728e0b900302008905ef9feb40e099f715caddfd0302eeae13f90303008912d882fcd50136b0ec56f8030348000c03d2010501a201c6eaa702f889cd7dadef03308f07be030200890e968a99010792a820cf03031f0006780104cbcc9f09ab9bb5038eb3e70368f60b860302008911ce95ff14b0d4cb15e1f3f11e89afd51fbacefb098cfb83229d8dc70abe9aa923ceaced0befb9cf0a02d0ed13e60302008923c1f68bed1ea0b9f7911bcfdbece30beba7aecf099ac9a4a103f98d8fc501a8af85970732809e56a87000063c010601b9010195c9c9c579abd2b9199be29b68c3e6a708b3f68962f6c2a1019097e8ad02e6d2833087f88f46d8cb950a029ce4122f00077f015cda9deeb54894838cd90199f0a3a69b5c9dd3818701adf9f39ac90199b3d8b8ed33919dbdcf0711ed04c703020089348888a10113b1dc35df390006540125fbd8d2912995cecba5038691859f0cd3f2f0db35fda6aff5388ecaabad39979ca98911ff8ce5a71387dee3833ba8c0a4c10a0187dc89018e9a3a00086f01030369fde4a5010fc9c2309603030089000009cbaaa3a509ecd289a909fda5fcab0ae19daeb70af1f1a1b907a48494910b939987bd07b4d887930ba3ecfabf07c5abfa950a06eaed1ff40302008901a1e4f492d90181c894e0f32b9886f5d10307b684c502f89e030200896b00080a01020302000b0101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block6 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨61,1,false⟩,⟨109,1,false⟩],111,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      17 689 0x3030ff1b8bf06f09fbb0cadc8b105a5e8950ae3918b0bb6a48301e1f88710f3ccf9079fa0fd02b58aff0a388c08b9030200890f8eaeaf0108a9e924eb3d000a019b014bea89e72dc1a4d31eacf289449be3cd3587b18376dd83cb16decbef67c8d18107ca99a558b49eb70a0184830cbd0302008931abfaef0ae3918b1be5d8d90303a7f016ae0303008942b8a39e8b25f5d59cc73bd783dfa52e94c4e1d943f5f3a4b727b3a5a2f33d94d3e5d1073ef5d561bc0302008975000a78010588959505ecf489069fa3c30303aa8a14c703031400065401076f01066701fd0401000003030df287c9e329a0f2d8bf36f8a89fed39cbf8c6e147a3ae8e8f24c7aa94b71399a897cb329edfdbe520f0dddef93ff695a3930a01e7950fb00302008943000e01d2010282c10401dbc1020100030301dbb80403001200070401070003030400073801e70401000001a30182019b1152412b08491010010c15000901870107dd020300051201dc0402000003030080090008770107ad04010000218af7b701b9aa90b33de3b091031c8fcf3cd9030300892791d7a7d0a73fd7baa59f9307d7bad1c5890d85f2b7f08d19a8e3f6d7c329d7a5f58c8b31eec6f4a6af35fa97b3f3c13e91b8b38de5429d88f2daf70a01c4edae01a0cb61000c01d3010801cb01030313a7a9c2a506e0d8b8a90ac5ccbdab0d92cbc7b710f7bfccb908c8b49b9104b0eec2bd0cada8a0930895e2c7bf10929ca5950a1a988b36b33a00060185010390cbc0f50b88f79bb903d8f694db04e9cbbca708e5e1a9c90aa7a1bfa105b1f6908d02f7a0b8c309ae8bfdaf06f3b6a5e50a0ed3f828d80302008907d0baa983d101e6f690b7c503e291effdbf05e5bcd5c99b07e0d8b58f954fd787bf8d01f7949cc38902caf2e7858703f2affc898304c68ec6cb810a0cbdbdd803a8ef0302008901830007010100020300000500
      (by decide) ⟨55, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block7 : (⟨[⟨3,3,true⟩,⟨7,5,false⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨103,1,true⟩],165,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      28 325 0x3af02000935010700810387020188321620252c0401d0100807020c050385021a080a2c2e01dd01841804010a2600053801ef0201000005000501d50106008102e3025422077e600f1d01840602040313000501b101e1025e7c3b6c34050b0a36101c0201020e0504000002c302207a0a1161612a260e030a050200006e2b09117501ee4d714d030a000000103c316702f80d01c7170141000501a30101de1c0d6e01a0200f4905040a0d000d01a50102bd023f06530b0d1601d3215c0202010c0502b914000b5c01af020100000297021601c01201c114080f39080404010c0502950203000002850232620215421d41311120302f01010e05028133000a1e0101fd0227085101c12c132040100808010c0501fb0203000003030303070002e41e6c08404f0d5318190a000000364801834f01837e1305102a0b040c3c00380101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_114Block8 : (⟨[⟨3,3,true⟩,⟨7,4,false⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨103,1,true⟩],119,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_114Block7 (.nil))
      20 263 0x3030200070a01c704010300070c01b90100060c0105520199040103000a14010ed302000814010a4d010aeb0200084d0106340107b7020005080107b60200061101000006e1040005080106e00403000538011006240b01b9018102970604010a0e0007010108440104e3040104000513010307000303080600062e01fb020200052901fa04020000290e029b018f3f0a14020190520e1818010e1700050901010600810400060c01030303c5040106001001010850012cdad28194ed1ef4e8d8c29138a581faa9e30ef3c680b1cf28a3dfa299a11f8ac3dcb7b91abdf5f9c6c538badcfe9f8b33ee8f9bae9711a4dab3e4dd0a01d0a99501a599030200894800070101000100
      (by decide) ⟨59, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block9 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨61,1,false⟩],105,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_114Block6 (.cons rankEightThirdlatecomponent_114Block5 (.nil)))
      15 746 0x20303a3dcc104a8b1e304d4ce990366ba09c10302008947fc96bb17fedce9289cb1d3030f9adc29ba030200892d000805c60103010005260106000c98bcff108099b311f487cd030c918827a0030300890203001b0005040102030600030301efc5dd02ba9ac10eaec8f3108ec79f04e4edd10596d0e905afc2b5118aff9b11a3f0e705e1a5cd0a39a407ea030235000a510147dca0a558edbaa916bca7ab49eff5b707bee2b976ecc99118cffcbd34bbb6936c92a9bf0187fde3950a0182ce0bc70302008906aab3bd21eab7d10ba3bd9b0303a3ab14db0303008903034b000802c4012ca9cfcbef238384c5fb43a5b4fb8127b1d3e9a547d4849eab3eadb998b714e4bdddbd0732d20727000501aa017693efe38964d3a6a9dd5bf381cd8727b1a5a1831ed180c4ad0180a795e8e50d90b78b8177c6f18c8f04b092aeab6ee6ccafb90a02e2c3138639000a01d1010cf487fb8d2d9396def13da2de90e304a6d7feaf14b69fb0a134d5ae948544e4f5c5f70718a904fe0302008945caf9aadb17fbf2dfd70194afba951798fde3c931babe8731b5d1e6cf229ba4f8a31ace8ec18d0bb3e1d2e103e6cb9bcb0a01aaa40d99630008640168b7de9501b1c3d68901d689d283031891b8389d030300891aeb92aacba51cdfbdf5a1a91dd9d3daccab23b6d6baceb724b0ec9ff9b90b968ea5a89126a597eacfbd0c90a48ad393279fadcffabf0d8ab9effe950a01a8fa8a0194e25c000c01c80103030ad2d8e5bf07aade948b05d6e0ebb11394f6f79511c0f9cebb0fa6a7edc30e98fefd870dd2aac4e90cc581d4ad0bfead9c8f0a13b1d732b23a00060182010990ab81fd07adbbbfe165f8a4d306e9c0d1ff21fdb6f10ab6f4d48909eba4e8d503efb1b8fb03a3e1cdc708d48591ed0a09a7fe22f60302008904f1fea2af83319889c99f03e6f0b796ad01d0d4e0e5810586ad8eb28f05e9f0cf98f745c6f5ccab099fc8fce68503fb9fa399b901a98ab6b3930a099ed6c70389ce03020089018000080a01020302000f0101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block10 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨61,1,false⟩],99,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_114Block9 (.cons rankEightThirdlatecomponent_114Block8 (.nil)))
      16 812 0x2030df786b90aa3e09917c4d48b0366a80a890303008903a0ddf19504d8e4a3a9038794b08b02d481adf70182b1bad933fea9a102bab7eced03bdd4ced368e7f9cf01ec84dbb50a0f98842bf50302008951000705ef010504010203060003031285ace51088dca905d298eb12ccddf708969ab90d93a1d10699c9fd02dcde930ed3bcff0b96d1950a368708d803020089030306aee0a5bf06e7d2bd8b07848bc8f108aee28fd508cb9b9bbb09848db38709a0c6beed0708838b25f362000c0198015dc3abed54979b9112ce9ce370afd6cf2ee6d8a128c9a2b925bac7c560e6908b5dd7b5971f9d91dd0a7eaa0ceb0302008912eab4c31ae698df1ee48aed36d7b7c13ad5a9cf27e399b742d18deb2be18bc546cefff92fdefdd30a0395cb178003020089289dfe97f91cf7fba28d17a4f9e7973db89c8cd337e59ad1dd2cbf97dbf126ec96a0fb073c9aa164a2030200890190000a018901030300001d850600050187011d840402000023ce9ed5c7258098bab307d9c7c3a90befb4f1ed2ac7ffcde32bf9f9b2cf0ed3a8bbc5073eb907ff030200890180e2a0fbf163e8f6aae555aca1829f0183e1deddfb75a589b5b561feecffad58abdee4a953c297d6e749ef89bbe34585c2aea10a03b591156b000549010e018901000011e102050005018001e0040200001db997e6dd648dff98c1229488f9d32bc9eb9fbf4ef49ef8b130a4dcb2b553cf908ba70724fd0693030200891aa080c7cb19a6ecfae740c6dbd7853ddba0f0d915c29ec7d714f1bc94bf14c98afaf33c91aaf0dd3be8f9d79113f8a8c7db0a0282f110a369000a01d5010a01cf01030311d896f1970bc5d397c311feabe2d912cad5c5dd05ffb9a0f30ecb84dabb12f0eab79f01ffe8b5d106a5ce92b508b8c180e70a18d4a837fb3a000801870104f2b6facd08e5a0b8f10588c9de8305b4efa4ef01d898ca8140d7a29905cb8288a5089097bbab01eeabadb704b3c0e0bd0a0ecda22b880302008908a3feff87fb01f7badd9af703af91f3b4b502e1aaaaada9049981c0c6e709979bf89e8f0788afecf9e301b380c097cd08c0878393a102ead7d6b18b0a0be0978d03b589030200890000018500080a0102030200070101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block11 : (⟨[⟨3,4,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨61,1,false⟩],339,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      28 449 0x3033f9ca6d10285f5d8b5019e8781bb02e9a2b1a70281b3daad0502eced1fc520000b1f019edcbea701aaffa8ad01af8af6af0302e6d31fb914000629010502fc01ddd6abeb019adcb0e701d59dffa902caa19cad0384e2eaef0502dcd41fa21e00065f0100000303060001b68db08ad34e85dddfff01c2aeb8f4d11a81f4cad5018eaacfdfa7052e8e0bcb0302008907a7b9afc508f9ef84f905eab09c9708baebfebf09e389efd305abad95dd06d3cb86f1029beeacfb0802c2e31ed55900062a010203020303030384f2e79501a6d5e38903aff7dd8737c7a18302c0e99b810502a8c81e822400087d015683dfdf01a8b9f5db01b698a48501d1d580d901dfb3af8305029e8e1de51e00077c01c4e2f396a535adb08ae341cbd187b75a889380df66a6b3fdb30527d30b9203020089088c9089b706cef393d30a85acd29d03cbfeaf8505f0a4d8e10782b7edcf09a6de97ab0ab8f1ac99080295c61dbe5000062501030302fbe8ad9b5efb94f703bb8a87e901bdf283ad3fa6818f05028db41dab03020089000001dd97f2b2bb019ecee4b9ab49dda690e97faa9dbce32ab8df94a10524ea0afd030200890104008100000303010100815500350101000100
      (by decide) ⟨169, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block12 : (⟨[⟨3,4,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨61,1,false⟩],283,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_114Block11 (.nil))
      18 853 0x1bddeea34edc8ecb099fa4e114c9c8b11a9eda996b85e7d370daf9bb25c8fde9084c8f0d9925000501fb01cdeeb1b104b18ccdf507e3adc3fb0787d0d8c306d9e2a2e702cbe4c1a9029df68bcd05fe85b7af080494ef22f62d000601910101e9cbaeb1e902ffa6b8e48d0398a0a5979303ca93fdfd9f03e38deab0a50517da07af23000502cb01bad59fc30b88d6eddf10ddc083e118a3f6f6b903d89cf9f505c9ead6cb09ad868ff70b9ed3eccd0801cecf15df030200896da6fef1812eec91e7a501c4d2f4d4c3019c88b3cac70fcedba2b741c6a6f1c101a5b5be8fd501d7ad89dedf080ba6ae39c56300086b010193fcfbf89f12c0b3b0fb31a9d3fdb52682d2e0ad6efc9596a944ebf3ace7018de5b5e2e363d593f9a10801a5fc13be0302008907a482c8a316ddd0f68f19a79dfde11cdeda87f91ebab88d851fa8a78fcb21848594d721f1f4979d084f8cc501989e0302008967000a019d0104efd488aa0af3efaecc0bbe92fdc805ccc0cb8503d1a58fc40987fa9df0078cdee2af0be3a4e58609e889a9c5019b8cafec03f6b6f782079fa7d68e05a48c9acd0d01defc179047000503870103060003031cd4d99324e182e71ccbbb890ca0abcd048ae3ef0540ec0ccb0302008901bfb5f2ad01bba6f2813fe7a68f01b99fb1eb3ddfe5f90503c5f421a83f00066b0103030200066701030300000fc7d1c9019abab1e10597f0c30196ffe6df33be90cb01dda5c14ad1a0cf18f0b5c5083fce0cc60302008908b4d897e302aec3b3bf02e6f2dda103b28794f903d7d1b0e503eab6bedb049080dac704a2e5e8bd0803bda8219a5d000b4301f7a9c30bdbbb8d02d2b8c12adad4bb21d1d1ef053c940cbc0302008935d2f8a702d8eec883028c9d8dad72fa988126a8ddab0503a58d20ff38000a620107cfad970185bdda877c89d1856fc49aad69a1bf81669091ab5fedb5ff5cdc88a90838cb0c9a03020089048be69ee105d8c69ba501aeccdfcb07ec99add301f2ecdeb703c29ff1f906e18698fd08b0b9acbf08038c8e20a558000a630121fef0a9298ab98349998fc1748282e90189b6bcbd019490d9a701a9c592fb01b49fafe50835fd0c8c0302008903b9bfd2ab1293f2e70193959bb908ddb9b3f1039597ecdd3187899304969995af01b288b1e50802f9ec2080030200895d00210101000100
      (by decide) ⟨141, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block13 : (⟨[⟨3,4,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨61,1,false⟩],259,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_114Block12 (.nil))
      15 974 0x1eefa68b1491809f0aa58cd926f6b5851d8ac1bf0556d20dd819000602ba010e82849d01a2f2b7a101978ce6bf0187affae77fc1c4fb7bcaaa8573dbf4996fe4d9a30804dec1249d29000c01ba0101d085c5f7068bbbc3d345acc1fd04c5fba89106c6a2db9b0501f296161d000506b6015ee2f498f1018fce98bb891fcbd1b2fb01cad487b0c32fefb2e9835ad1c0a8b501b095dba79901daf7e8e6cb080d9f9a3bd73200085a010293bb9cd32ad6abddff2198bebaf10e9ce3f4d504def6d1c70501c2c4149c030200891a8da59b8719f2d0b1c308d9e1dead148c8f9da508d0f090c102f3a0ca8f19e0ed95eb14839dcfb9085cdabc019df552000e03db016a96ac8b06e780f3c104ad89edf023b28ed902a2aafbeb02ebc2c5fe04eabbb3900893afbeae0be684f360e3d3f90688d0cca906ddce9baf08dcc788c10d02abd6199843000834010195ea838201fff3a28001ea82effe02d48c8efc55a6b68001df8ad6fd0393c292fa4aae9cff0802a0ef198003020089030306005ca3aaad11ded4df1ee18e8f638094c938e680ef7082cdf945e8ba9f7d8587a908518c0dab0302008905dec8dfff06edcae99b01f4edcad539e497ad07b58bede90399f3a8f702bcaecfa305fa82bac10804b7d423a6018a00060190017fd2f7b6af03919bd6a0f701cca0c0daf102a7b8e0a98962bdcae3830519a107b9030200890d99dfc7f50988a9b49104b39feda7168496a48712f68ff4eb11af8cdd9d0ea186ae810cda8396b30801dc8e15fd530005028d018ac8ccbfdb01a2b0d0cbdb7ea5e9acd501eeb2d4dce536909aeec901caa7edbddf1285b3cfc301a69d869ed9080c84e63a94320008680101e4e6b2f142dbcce9954ca290fb0f838e9d83169ec4a38766e4db87a96e80918dad24d5b0af8f0801b0e813d90302008917e5c68ead1480aac4811ee7df958f0af3b9d3b7128ddcdeeb15daeea4c51cf591aff920c2a2f5d30854a1ca0199f060000e01fe0121d7fff3078895a50b9daad113c7d5a917dcead5054fb00d9f030200890298e2aad348e0f2cf5dcbb8f10187a0c5b5019c8b8bd70504abd023863a00065c0103030aa9eab10197f3959d02dbc695a305e2ec95af07a6bf95b50501d7b915e90302008901aff7dabdc74bb3a6e3c33ad2c8e9ed01c4c295f6bd19918cf6c101b3e1b7fce708b0aefceb01a380da8391080be49039df5600085a011bcc93a7cd22908ec5e11ac5b5fdaf0bb084eccb03e5aca4990501ad8813c7030200891b8f979bd915b6dfc9dd14bdabd1b31ed3dfcebb12cac3e0df1ddaabd69111d18fe8b51ce0f7dde70852bcf40198e303020089560006080103030200130101000100
      (by decide) ⟨129, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block14 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨61,1,false⟩],441,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      26 582 0x5a485e9068cfe8d0adbcd8306c1ba9f0b90899505019ca917b51a0005049b01d491a2ab398afcaf46db8bb961fba9cd6fcbb8d70503d4fb28c71a000a61011195eaf3139e93cf21b7e6c126c1dea114a2a7fd0b92cceb22bbfaef19ac9fdd080193cb17870302008942a1c3a104a7eb90d903fed0d7f301d3b5abb703ac9be6a701aa9af2d1038381adc1018180b9eb0803bae127f757000a01a30104aeede580eb01efc1aba4f701baa4ccaaf905d9d8a6ecd14feb8eb6fd05a4bbc7f2d31aceafbcff04ef9ee8f8d50814c508d40302008934b2d982ad61d495e1813daad48e8f64d1bee4f778a4f490ab40a7fd928553fbb2bdb91bfebbbf9308018fe616f3650006340102a7d295c704a6f8b4c304d1bee4ad058a9ccee505a6cbc48105b4e2fecf05d191f3eb05dfa9aeb90803afb427d60302008932000601fc0120cdf29bdb0dfce7e7a701dedca8ecc904d4a2cd8d01d5b3e3d2af05138508c10302008915c6c5ebfd02e0b5b59125b7ff83ff1085db81db05acc980c9050185a516c24300065d010193ebf89b01038fef278003030d00066d01020301eaadaddaaf35f3f9cddb02a7a288bdc57ec5babef92a9793bfd305129008b40302008910b3f3d8e91afbd2c2ad24bda0f4a308fec6968f12c094c885057ef4169f44000621012584e7eb0180aac9ef63e89d812ae3c3a50ea196b70502fcdc26c303020089000000002cd2ddf10695c4f52d91b1db24caf3a320a7d4871e9684b919f2e59d17e195cf087bf016880302008901044e00060e01030302030303010100810a00310101000100
      (by decide) ⟨220, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block15 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨61,1,false⟩],391,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_114Block14 (.nil))
      18 649 0x148bb5891da095ed21eac69f031bf309ac030300890fa690ef01ad82dfcb52e49de575eacbdd0187ade2d91bcc89f72d8fa0f301aab490d10801c3a818de0302400005018801cda7b0d104b1cca8e502ee85919769a69caf04e3dee4ef04a2c787d503a097cda102defff0870804c9f82aec2c000633011280c2f11a99bedb12eabeb90301fb8e1c8603020089030309f692e0a70d91f7fc8d09a5f697af030ddde84a9a0302008931000601840104f3cde70101bdca18ce030300893e978edd0104b8df2ad0030300891c0006660100000ce6e59b1ae091c721dce7dd0301b5b818af1400054201b6db9bdd0299de989502ecf4a5f30281919bc70493a0c1af02d4a7a9a504e6b6cf8d03a7bdb7830804a0a82a9b2d0006640115b7c8bd0101e9a31bd1030300890303000012000868011f95f3ff18a6d8ab14ef8ac10301abad18820303008904dcb39fe501a2c8f5bd01c9bbdff703deb3a69b0297a1b4eb0485a690d502be949fa504ac98fb8f0804828929cd44000618011cc1fca91ef5efc31581f2f10301dca81b9e12000801ec01030306004badb1baa5429586cfdf3f8cf8ac9d0317af08f90302008907f7c492d302d2c1b0f106df90c7fb0301a3c917d731000618011a88a7f929e0dcaf2efe98c10303eadc2983120006019b01020300001090e1950ccf91a912d892a71ae493cf1eea94a320ed94cd24f395a126f695cb08019ff017c22a00053201ca81f7a90197c4d588cd75eea5dc8348fb91a0cb32c1c782ef27a4e1f48110eb97d6a505ceb2c7b70844c20fb3030200890c8489e7909f02d9deeaa0fb0fbc8780e1b509c9dfe1ffad06d0cc92cea9059482aaf5e7029aeedbc4e35ea4f3eca10803dfd228df03020089000000000104008172001d0101000100
      (by decide) ⟨195, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_114Block16 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨17,2,true⟩,⟨19,2,true⟩,⟨61,1,true⟩],573,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 328 0x20302030203060006680127d3b9d910ff98dd0183969bf905d5889f77ec8bbb0526f80dd91a0007019a01e0ccdca701ca94c8ff01ecd297b902b1cdb4ad02d48b82e70525da0dd1030200890192c7abc701daf584cb01aaa291e548fcac9918a9b9b30524b40dc03d000801aa0102030303030307c6ef98f9d508c7d7939ec902c2a588a8c709888b90b1830382d985bb8105218d0d980302008975ababba9901dfd9f7c2bd278eb993b306f3eafed7ff05bb9fc0a8f50520a90d894e000654010203029584ec8fa303dae9a0b48f079b9d83c4e104bddbbac6c507fe8f9dd797051eb30cf303020089020306eeb2d8a7e505e5e7d2bdd902a4e69db7f705a1c28fc8d301e0c0dac2f1051cf20cde03020089030303030ea4e490b393068fe1e2babf09f1e38694810285a0cbbe9505e7a1ef97d7050988079d06d8030200897f005b0101000100
      (by decide) ⟨286, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block17 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨17,2,true⟩,⟨19,2,false⟩,⟨61,1,true⟩],431,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_114Block16 (.nil))
      42 344 0x601a401000001d7c8debd01eda5c2b1019cb1a3f701f893f4ab01a79fd5f105199f09ac0302008919dbdfcf4de5bd853cc5a2f7034bdd109835000841010303000003031792eaeadb09f5e4d2a707dbcea3c903a7a1c68d018d8b97af0517a60994030200893381f1d93583fceb59ddace90345f40fef39000601d801030301ced4898758c8cd8301f7958bcd1dc2ef8101bc8fadcb05448f0fe11e0007018f0106260199dac5cb01e6c5a4e7339e9799028cfad4b559d3c6e7053ad60f970302008902030203030301fe95f9d301c39bd2f7029e879b8901a5debfc90280ca87db0534860eea030200895efbbd8955a9b9c30187e3ddc101ecd8a5bd029f92c9bb0531e20eca03020089438f99d702abbd8bcb7fd3978163e9d99901f3ea8ffb0530ab0ec0030200890303030302035dc182cb5795d9c31f95d69901f8eabab901c0eab78f052cda0e990302008901ab00510101000100
      (by decide) ⟨215, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block18 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨17,2,true⟩,⟨19,2,false⟩,⟨61,1,false⟩],367,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_114Block17 (.nil))
      21 170 0x2030eb30a9b00821efbf09727a2bd9d46fdeedf034fe411da030200891d0006140102030303030306000e29010fdb09e90082089d91dd2286a4c72ad480950351971183030219000821010303000000000203109f09d6008220d9d78101528310e203031900063d0103030191ffb8e101c9c696fd01d2e7a6d701e5a9c68b01eecad5e5051b8709c5030200893cdc93bd56d0bdcf1cf094c503519510c4030200893900290101000100
      (by decide) ⟨183, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block19 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨61,1,false⟩],351,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_114Block18 (.cons rankEightThirdlatecomponent_114Block15 (.nil)))
      19 446 0x303000003cb87e901238609f503030089199ccbc328b688ef36bcadc10dbcd8a51bc2fcf70501f5ad1a9d2b000622010189c1aec11ffb83e901abdab08349cba6ef18c3e2a50505e0882db703021e000c02f6010802ec0118dbb4cb0acbdfd7089ebc99109debb103c3f59d0df0c7f30196d1df0bc3a4b50820b909dc030200897aae8ccd7280f4a170cedaef01b6cb8fd76deaa88b01b598f6a56cb88ed901b3e6dcf30801e39119dd520006340104a0edbca703e5edddc301b5cf948d01a8c0ff8501a1f9f4c103c58aa8ef03bec39eab0194ebdfb90805a9b52cc72e000632010882c9e315acd1a119e5a98b0302a4841d9603020089030306fab8bbb502a8e893e762f886cd030ffc9f4d2b00053d010501010706010203020306000483cf8f011de809c20303008947ff9e9d09b8a8b130fdd4df358ecdbb11da99e90501d0d919972d0006200123ace2d749d595935086c89d5ce9aeb1639ae1bb0504f28b2bcf03021c00074b01cd03a600820500064501059ff1d107a79add01dffb9b02b7de9f08d6e0e5051ce109b80302008916a6dfeb0101c9ab18fe27000610011ec7d3bd0104dc812ba403030089000002030303061500200101000100
      (by decide) ⟨175, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block20 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨61,1,false⟩],319,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_114Block19 (.nil))
      14 682 0x1aafa96bf019ba2cbcf01b8c5fcad33e0eec551849fa3054b8412d21c00065a0106bd9aff13ffaf9b0294b3d508c1b7fd1ae0b9a914e7bae708f5bde302fcbfa10827e90a9e25000504c901b2c1efc901bbcc8e8d01bd8de8c33dc2f38b01c0919daf3f84cdc101c1d2f7e540c6a7f7080296df1b8b2a00063301048390e8cb44ffc0e701abdaf8990183cbeed902f991e6fd01eaa7a68b03dfed9eaf02d182ddbd0806c49e2ef52d000703b501aba78f0102e6b11edb09000601dd010dcc91db9104c485f3db06b6d094c90313ccda51a215001001dd015f94eba701988cd28b60d3e3bf01b4c8c5bd7d8fd6f1054cc512bd1b000656011ecfe4a508def9e11ed4b1e712fdb18f0d91f0e30a9c90cd04b0d0a101baf08b0825fe0a920302008959d6b0f326b7a79f5feed09101acb8b1a90ce7e2b51ffa9adb469f8ba759b1c3cd080289f21aec500006310101f4e3e5bd68f3f4d10285eec3836ecce99322fbfc9b028bc7b7c501bff6cacd03a8c285f708069dd62ec02b00062b010aeab7c50102d5ee1eb803030089030302bff2888b0ad597ded903c787f4f30312d98450c50302008929000a028301066d0106ff958f01bf8ffb09ace6e50480f59901aafcb30524d60a800302008939b8f9993fb7ba9d40b79ab342b6dadf43b6baf5050280e01aba370006220116ddc8b33ee2dfef0183a884e152e5abcd0197aad0bf050682a02de91c00064001020303030007018e010303000022c987ada30bc382b9e124f8dacae3030c8205e00302008960bdb4a1892094bc8b83589fb0c78103248709fc30000618010bf7a9ff17bfbdd511cbd7870301fcb11ab0120006340119f9af96db15c8becdc1148dc3dfe3036c9511a203020089018dd1bd98fd2f9b94b2ff0fdeb1bbd50305f5942dd9030200893200060e010203060300090b01020302000b0101000100
      (by decide) ⟨159, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block21 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨61,1,false⟩],285,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_114Block20 (.nil))
      16 631 0x385d0abf602cec2dd8d0181f08ed201f7f7fe816fc0f4af2ba5afc602a9e4a8c701e5c8e3de084aa90dac2b000602d0010601000501a90100000988f48307f7ab8f0382fc8102d2b9850796a5970529940ac80302008931e4beb53891a7a910cc94e73ba7dbe313e2c9a10502a08f1b3800090490013f98a0c3c9328e8e91cd2ff78b89a32bc984f8cf29b281f0a5050188f212a51f000602be0101eddcbac7df019295b9e9fb029df4d6f6f501a29dc3a4ad01ffb2ac82a902adfce0b1a75590e480e30183db98afe10807bea130b435000631011203ac016fea82af63d0eecf61ccd5ff5dc4a4df5bc08c8f0547b3139619000641010cf7b3fd09cecae9169a8e930328f20ac30303008969fcb7fb13939e8723a9bda938f1e78143d5fbed498886a353ec9b8f599ea5c508029ea31bed3b0008750115f08d8b9f09b085cdfb58b4c0fa8d01c1e5908aa5039081efa91dbc95d3af5294bd9bbb6cc0d0ffc1080186a6129e0302008902030ebf059f008272b0cefcf101b5f0cd9795018dbb91aebb01bef48dfd833cd099dd870196bed294a9149addf4ad6e8996abcf0807ac8f30a06d000a360109d2d8b513939e870eacf4fd030392f41fcb03020089030302e4bdded376e9f4f10a929582fb031684ae53c92c00073b01090197010303000007afa3950129ca0abb030300892cf0bcdf139df5bb38abaff506b4d1e92bc28ca30502a3871bd72b0008560175f6988b23cd929fff27a7b2d90bef868ad53adccfcff7057eff128f03020089049387aefd0188959af10386add59f0483f8b2e70282dcf99b01828f9cb50480f5b3c90380a7d6e30806f8ff2ff9030200895200060a01030306030005070102030200130101000100
      (by decide) ⟨142, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block22 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨61,1,false⟩],265,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_114Block21 (.nil))
      16 794 0x1b881c2d9028b9ac3d101ab9aa2ac019989828902b4e7848d3988e0e401d4e6e2e802a2d5e3ea0863f20ec5030200890303060063d886840aeedac246b2f0e14dfad18019fe9b800560a50eb74d00050383010306000199bf91eb41e499f7339585f915f6ddfd07a7c9ff053acf14b01d000658011794e8e902dbf0dd18c5afb30396ddcb11dd87af19809ca10ea8f3ad15cc889f0828b20b980302008977808a9778e1f793019498a7dd0182bfabd528a0d2b1019df5dc9f43d782fb16c7d6a908029adf1dce5200086a0136e0978dc35582fd88bf5a88e3b2a901a8cec7c2c96494b085fd01add4adecb3699a96afe701b2da94969d0801868013b131000503c90193bfd8852cf6a0f904dbebd39703efdbaabf03b9d39693039ecf8bfd02e8c6f7d102cdc2edbb0807aa8233a52c000a2f0109a9dcc1010481cc21ca0a000603ca010b9ede86cf08d4edc5c502f1cf9797031c8b9858eb15001003c90103030000018cbbed07e49df1039aeaf702cc89fb06c6dbf90528d10b8e030200890d97e89b34eaa2e716df89c911ce8bcd2ac8a6ef05029cb91db33b000857015089dfff34a782eee31ad8cad529dc80abe93ebcd49cb3050188d4139f030200890283dd8ad103dd84a0b50481a08edb04b1c5a1e304c9d7eba704d5e1908904edf3d9cd04f9fcfeaf0807bcd232f60302008953000802a9010cc2049000820303060900090299012db0bfd359cca6e37c9fb5a91deee2a140c1f0e7053d81149519000655010ff7e7af11f09afb05a7f7e505df91bd05fadea912fa9b971395e88306b1f8810828ac0b890302008948bcb4d94ec9addd4fcbc1f350f987bb51cfea9f51fb9bd152d1feb552fdafe708029ab81da64f00086d010181d48ebfed5781b1b1912b9c84eacf01ccf7ccfaa701afded9f5fb01a192a0b3e50183f9adafb975acf3eda3080187d9139703020089048abee5eb02bbadb7970383c09299028eadf0d10493e5c89d02d6c0cbd304dbf8a39f039ed3a6d50807b5f132df65000a2e010f8db09f0103e28f219c03030089030350dfaea10a85bc968b03acbedcd9031aaeec57f2030200892800080a0102030200110101000100
      (by decide) ⟨132, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block23 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨61,1,false⟩],243,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_114Block13 (.cons rankEightThirdlatecomponent_114Block22 (.nil)))
      16 701 0x6e0b8a69b29aba1aaaf02a092e28909f7f19bf10de3e0b8e50fd9d8879f13c5c7a49315bbbef2cd0811a4052c0005028301020302000503f0010501950105cfb9bd06ef9ff101efe8bf07bf938b02bfdbd90526bf0bcf03020089248995a316d3cecf2dcca0e1298fdec50ddaca9705028dba1edf3700080195011fa5b9ffdf3d82bad5e336eeddc7c52ac7a3ab8924b3c69ceb050182cd14901f00050195018acb93e103bbb398e50193e6b2f70307929f35a0030316001601ad010604930107e591d304bdb29f05a1949106e8d7f507ccb9e70527970bbe030200892a94ffc519b79ef930b491972aea9bd30ea3b3f1050292a61eb237000858013aab9ed7f919809fb7fd2a9780c9f308aadfe7ff19c1c0f9f5050185d813f21f0005019b019485ec8f049af193ab0186d7a48503c18ca5fd04dea6e6f92cf2b6d701ca8cf7d30298da98910807a7e834d1030200893000080c010303060300080e010d02ea0102b1e582cb0888abbfc07aa8b49e06d0eef19305cdcab7fd05fcaaccd704f98693c10693dad7840590b69dee01ef98e7ff0286c8f2ac07c5dfa4f406c2baebde0d02eaf91aff460006210106001ae1bca918fb89b118d4d69d1887eff517e1bce10557b30ded030200890303019ee3ba9b0182e6d6c734f6be8916a6fad174e8a4dd01a488f9e326f88c9f5698e1a50804e3eb24d34a000c01bc010693ddbaf105e6af86cd0286c9e8fb01f7baacef05c8908eb50501fdbd16e90302008901add4efd59f05e1ebb5830189ff9fdec1019a8b9b91d101a29198eb992dffdff4eb3685ddceb301b29d949ea9080deeae3cb05600085a0108dd9df78525df95cdf912e3c1a3971cb9bec09309bdea95b10501cbce14ba030200891cdbd898f107b3dfc79509c99db2fb17f3beb5c30df4998ac71a88fca1a91089d6f6ad1c9eba8d8f086184c6019fe0030200895600060801030302000b0101000100
      (by decide) ⟨121, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_114Block24 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨61,1,false⟩],241,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_114Block23 (.nil))
      11 567 0x203238d15eb008202fdeea504b5a4d108a8b6cf14eb8b8f108edacb02e2e7c51481ecc906d5f9c308249a0bff030200895afbb8fb63dbc787219ec2ad0301fdbc1fdf030345000667012eb3a4c8df0199ed96e5f30fbbe1c2f512c0e099b571e6d7dcc943d69ba69f01a2fc92e9b374ebd6b389087df914e40302008901ccc9e19901b38dc7bd03eeef80f33ec48cbb03e6b0a2ff02faa5c5f101a2908bd53685aec70806f1d536fe5f000a2f011193d785010491fb23ff0303008903030592e8c2ab0bc694c7b908e1ffdb93031cfde25f9f25000867010763010300000181b0aac370b2f29157b5e6ff368f82e725bbd0db1d91f7d50cbec5c90494ecc30855a80ea60302008903032bc693ab01cef6e5d70ec286b97c84d9c144fcf79d0197a291f3609aafcf01b2bfcaa50804d59925ec58000a01f70102bbb0e385df02bc92dbaef76990a181f569b0f3e4fd02bcd480f5870520c007fd030200890deef5d19108f4acaead12bbb5d18b03c2cfe8d310e7f2c5bf0d89d98bb105cda6979501ef8cdd8708029b9d17c8030200895bc3fccb44fc8692cf50ac9196a55fc1cac5ed678ca79dd16af1d5c9c372bcb2a1a776a1e0cd99080fbed03ead01840008690110bfcdb3951a9ab887c905bfef91874398ce85af6284fdbfc32ebe858eed4daab4c98119e3bc98ab0801e3c1158f030200891ce2e1a2c11691b695e51583eefeab088eec96f312e8e0cfb70781a4ffb911db99b7fd05f3dde7ff086cb6b001a4fb03020089650006080103030200050101000100
      (by decide) ⟨120, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block25 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨61,1,false⟩],231,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_114Block24 (.nil))
      14 479 0x3908494b302f0fee3cd7affcbef0315c806ac03020089020300005583d9d41cabf39c09b9a6b40303c4f51d8a2d00053d0105040103030600020321ae15f7008206f7dcdf0123d60c86030300891c8497cd19b2fba109ac87ef188aad8b0883b9d90501f9da1ff033000857012fbed299a114ad90f8c50fea9bb38b06e4b0a89702a1bae2dd057dee14ef0302008935d38be704bbc9caa301e79c9eed04f6e1fba501bec398e102a2b4cfef03ea97be8b04ce88f5990806f182379c030200895300080c01030306030007029a0102030000228a999327dac7ff0bae88b12ac2dfb50e969fe70556830eae03020089030301c2d0c4f5019295b6c901d3a6fc870197dcf3cf79f7efb301d8eeb98d01bb89b4f13eade6fb0804da9926804f000c01b80111998ccf02fff389ab05ddd9c57ffbd8b904f4af87930502a9ba17d5030200890183b893b6cd5ad4e1b3dd2be886bcef018dc7d7cd9f01beb7c095b75edafcd6b1018fcae59ec92feea1dfc30810a2963ece5200085a012c9ccfec8b0cd09ef1971dc0a2b2d912fc9289dd23ec95cb9f0501eef8159a030200892284f0e49f09d7d7e7bb16e4c9bef511afeecded0ed5c195a91ebce0a5a71be2b2ece309a0e6a4a10871ef9a01a5d4030200895600060801030302000b0101000100
      (by decide) ⟨115, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block26 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨61,1,false⟩],225,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_114Block25 (.nil))
      13 687 0x19f1bfddf315ca9ca4f708d0bff4d11c87ddbdfd13b6cac8b90f8e818dd706bcee98930294a4ddb10817db06c1030200890203000002b9ebcdd60499b28cd003ec9fc5a205cbe6849c0696a8999a04c0c6f490058b89898e03d5d6a1cb04a098b6c906eacfc88805ffdef5c301b5b2e7c301fff4fcc10d03f2811dec7c00056c01050401030306000203179416b400820785f0b104e6ed10a1fbcb1183c0db06fca2d70cb0d4a102a9b69d07dde7e708228b0ca70302008921fdcb87a73d94b58da30ba9eead8d35cdebc4c52a90e8a2e103e3a4e4af39c4a59dcb1396e1df990801eed020c8030200896600056601dda7b2fd2cc7bcd902e9e38bd701abb182a3028498b9cb78cbd99d01d1b390c545e6b0970806c4b538b42a00082d010de3e8c10104868224f703030089030306a8e0b1df028dcae5f505cf91e5a7031caa9061da0302008929000a02e901020300006fc482b953f186e12596d693118086d54687c8f560cbaa8517ad98a731f0f9b70853a30ed60302008905aaf8e4df05f6a59cfb01e3d2f6f502cef6b5fd069bfbb98904eb8ad7870289a9938358b8b1810804c6f626e95a00080190015daafff7db01d4819e92bb1f8eaad2c946d5dfb0e902a39087cefb0524ec0898030200890faacc8da503e0a2def112a28fb9c704ddb998a707ea86cfc3139fa5f2fd02ce829ac10e83a1bdfb0802c18c18960302008901adf4a38ba301b1c3acc7c3018a89dbc5ed01a5cabfb0b13b96b9c2c17e90eeaedb13dce8c0eb56d79dad850811c7da3ffb01880008690130f7cfbea102e4b3f48510a7efea8b4ce4c0e1d32baee7d6975aa7fcd7d938f2a3cc9d67ebb8cddf080281f715d5030200891c8480a59d078e95a7f114e4a3ff9f1bc9beabc70de7d5d5bb06f6e1aab51bbde4ace914ccf081e3087af5fb01a99e03020089650006080103030200090101000100
      (by decide) ⟨112, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block27 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨61,1,false⟩],211,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_114Block26 (.nil))
      13 777 0x9a2f2b909bcad9d09c98acf0301fb8521f70303008902b983939301e788f4cf01be8be5ad0305f18f3ae203032f000904d501ecbed2bf039cacb3d503d6fbd4870303abd72613000503a7010703f701a897edb90acda4ab930daefdeab1031b86e665e514000767010b03de012decb7cf34f4aae30fa492c52adc9eb538b8a4ad058c869712e88c8f53f0b09d0851c10fa40302008950ccd7a905a6a4cead048fc792a304c0f6d28b01e28c9a8f03aa9996814baede850293bbd9f70804bacc28b9550008018d0179f28793f102f1aad0a88528d0d7dbfb7b8e9ae2d701a4acfca6850529e408c4030200890cf6b3fe8b05c583ff9710b7cdc8b952d988e101ecabffdd0bc5a2d2830cdef5c8ff049fd1edd50802ec8f19970302008968c5e09901ceaba28a8550b0bcb7bf48d2d4cdcf44e3e0d8d701bb80dec1ad01b791eaccb53d85f8eee70813f4ec42d1018500086a0151d5b3848733e1ebc18369baa0d3ad3bd8e5b0e55fbeb3bd8171b19ac38f1fea9194ab31dcf89ab90802a4be16c9030200890d97a0fbab1e94edaaf71ba2fdb9b917b5e8a29115bf9dd6bd14c3f8b0d312cdade4ff11d288bf9508018bb1f901b0a762001502da0182379cbc99db12b49488c90691b1adc30320e80cbc1500053401d7c9b1fd47ede5ff069eb9acd50301e5da218013000836010cb5b0ab910cb3f99adb0491a8b3c90372d915cd14000578018a8fafedf72e858ff9fd0facaffdff0306a2ef399515000c01e20102030603000701df0102030000109985a305b381e107d486ab0353ff0eef030200893fbed2f560decaa74684b08d0304cbf927ac030200892f000601a30101fee8b8df54f892f51ca886a70302d2ba1812000501840101ba90e5c3952db89bc9cd3e85ccc1870489e8c8f35fa0aeaffb14d799c0ad6feddfa7b525a4cab7e70812c19840e82f0008510111d39682db05f187abc907eee3b6c303028fef15fa0302008908a8cc8fef1c89ffeacb19d3b6c0a521edcdfadd14e6a3ebd91fb784d0b712afdac1b31d80bba691080181c8ae01abbf030200894d0006080103030200090101000100
      (by decide) ⟨105, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block28 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨61,1,false⟩],195,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_114Block27 (.nil))
      14 484 0x3030303060003030609000501930110e90d9900823095cb8b851cdfd58eb910879983d737ee90e3ff2fb393b2932b95d4d99d22dad7a7b11ebd98cebb0801aca222f834000901ff01c698b748c2e2c301edc1bbe1030595903cc103031400081f0102a4efb7ab039ca1c9b905fed9b19303038ad627ce0302008919000602ea010587a79f850119beda68e803030d000801e701054c010502cf0166ecd6d30cd9d8cf22a49cf163d5a6c14db9a5b50bb6defb6383e9d72181a39d084dc60fde0302008901efb4d3950396a0fac90187b5d3c303049eef29d303034000065e0102dbe1cf9ab501c6f383fff902dccbb9a98702aafbf5caf363d3fcc3d1052ca608e40302008902032800054a0106a39c9ed308d8e9859d0bf5cfb8d50dc482d2b10eab9c9f9f0ff9cfb8fb10e0e985e90803828a19f729000837013ebaa4f8811ae28feaa564f6b1bfb727cbbed7b708f685a3b771dfe0acc9538aa6f8c901bbf48281db08158ec644cf2f000a6c010ff9dcb19365dd90bcbf2a9c87cab124d6f7fbc921f4b0949557f0a9b7bb558de1d0871cafa0c5ad0802c7e2179f0302008919adf6a2870fe2d4adc31faac4c6ad11e1c3e4a51c91b99fc121a9b3fd8f09b0bddfeb0ec8b8bdb908019c99de01b5c5030200896600060801030302000b0101000100
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block29 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨61,1,false⟩],193,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_114Block28 (.nil))
      12 550 0x2030de70db3008231e4d881a32cf5ce828f22f7f5c8e115d0aaa6f90efcc4d6850bd2d1edcb04feec9cd701d4f9b49d080199ca23bd38000902e6018cf7e1d5df51f0d1e3d3618ca8afad11938c99b57fc3d5c6e120aee2e58f018edfac92bb2fcab9b0e90856d0179c0302008901c8eadecee90795c29395ad05c9cff2bba305fd8ddafeab02b1ebb1878f04b19bbaa4a165f990ad8502e5a999ca970804deb53db967000a300111fcf50102f3f0289d09000602eb0103030586cce6bb0bc28ba8e903ebaeb8a30318c99b6ab717000668010802cc010201000502cc015ec4bfbf5695d4cd4382d08305fdb9dd1cdcc6ef5dade5dd09c9c2a54a9ae193084abf0ffe0302008904b28be5db018edbccd701bbaeccc911e799d10294d4ccad3eba99c302c1a7cc9f6b8d99b5080489bf2aa55400085e011af2c1f9eb01ccfcceebc701ead3d0fec102a681d5a4b502c3d8d7b7af052dd708f50302008902030ff58deac90bc9e2b0fd10b3b1d5f30698ad90f309b48cd4970b81fcb5e90e9ddbf98d0febcbdadf08038e8a1aaa5600083d0101c5d0e2cd930199aea5c7b701e28bc0c8c901a2ecc4f0c901839d8784c901ebc9dff1db01cbfaa285db43fe8bacc90815e2c845d603023700084b0138dc908536d69e9942928d9739e89d9f129cdfb345a48c9d1dd8ceb109f2efbb0802d1fa17cd030200891ee6e5bae91780eee9ad138df3c0cf0301a187a701b8ac030300890000470006080103030200050101000100
      (by decide) ⟨96, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block30 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨61,1,false⟩,⟨181,1,false⟩],183,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 277 0x746018203b8bff3b706888e94bd04bdabe8bf0369ca24d11500081d010eabf7a7b50bbfdd94bf03eac9dc950303da8e3fb90302008919000835010601000701d5010203020006230103030b87f0eadf03d7faf8f51efcb9c1e70303d4c62bd5030200891b000801ad01020301ded8a7dd0288cb888f0296c6d2f503038c871b981700083d0101c490bae18b76b1bbb3d30191bde3b7e501b5ce98e7fd01c7d6b3c08901d0dac0ec8f01e2e2dbc49b01ebe6e8f0a10815d4b247f903023700084b0105d6d8d116d6cdf519c1a1bb05d5e2a31f96c8c708c0b5e922819c8d0bab89af0802d4fc18af0302008919d1f89da51eccdee3d9218a9286f30301a2bf9601bead030300894500070101000303000000000700
      (by decide) ⟨91, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block31 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨61,1,false⟩],175,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_114Block30 (.cons rankEightThirdlatecomponent_114Block29 (.nil)))
      16 389 0x7adbc8909b589b8118898d20324c508a10302008915000673012bf9ec994580e4d94dade2990307f5a725ed120005350105040103030603000802ca018205c3efd2dd11f6f7bef101ebfac69f05fcfd94fb0885bebca9050192e523d4200008680130e8f0fb0104cec43de2030300890e00060c01030306030007028301020100050284011df9b6c311edc0ef09fde7c11db0d7a515c0fdf70549cd1088030200890196d8bfd501c291fdc901c9b0f2c701d7eedcc301df8dd1c10504839c2ac10302008940000601ba010aa4e1f705fd92af09a897fd0303929f1abc030300897af9c0d7815783878ae128fdeaf2ab01dbf58a988701bd9ca287e301adefedffd1018f9785efad7fead1e79b0815ffdf468548000a640112aec2db44ccefe71ddec4e930e397a116eefacd09f4eca336eddbaf29f3cd850802d5bf17dc0302008918e6f1ba8f0fc49bb7eb13dac9dbc50deae3c2fd1c87a6a2f9128191e6d7209dd4c6d31697c08ab10801a2df9601b9a7030200895e00080a01030302000d0101000100
      (by decide) ⟨87, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_114Block32 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨61,1,false⟩],165,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_114Block31 (.nil))
      13 367 0x2030dae08ec008202030a0005018201e4bdb29802ccdbb7b0018ecbe0f076e9e68803ba9cb2d20db7e4c502d0eab18f2fc3f5d002f2f6c29a02b988b6a702db94c7b202a1a6bbbf73dc97e60d09c28028c942000537010504010303060300052f0140fa25bb008223948ac085029cd88ac929d7eb92871edadaaaf3199c91f7a90502e4eb40f30302008929000612010eb908c4008203030609000701cc01020302000626015dc6d69701baedfda363d6acad0182e3b9b12bcbe8bb0503b38d2cd50302008920000601a10108e0cff90a83c3ed0ad4fde7030381ac1be80303008901d1aee4b3df1588afddc301e68096c08d6c86baf98901a79e84f8d94cd5b295af0187ecfc94ff2da4a9b1d5081589b849cb03024a00084b0109d08cd92cceb0dd32b8e1b322ccf3db3e8dc2df28b7a4b143f7f3b52ea1d5870802d5b618f7030200890ddde9b5ed0ae4f3b6811abceea2ab0301a2db8501c2da030300894500080a01030302000b0101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block33 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨61,1,false⟩],159,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_114Block32 (.nil))
      13 399 0x771018212f7a7c5d3088ec7e6ff06a7e2c1f12ea38bb4f902da97f7d52cbca68feb73b2d2c72ad5c0eadd0801b3c842ee2e00083801059ab8aaef03e093a1e501a086b5f70302aadd2be20302008903030cb3f4f8c90491a6fdc301b0b7d4c10310ab8e73e730000a01db010506010502a401020326b00fd8008201eba188f964e9ccfd03d1dfb29301b1d3dadb21cdeeff049ec9bff1038ec3d49502c6c0dea70802eee72e823400085a015ae2ab89d901a1c6b79ed57dd39cdefb35ece7dfc711f9cd9fed052bc509da0302008902030d94e5a9eb09d4d2afd70de2a7a8d93de2e9f107f4c8f2cd04cbb7e2f30c829debcf08d98cdbf50802f6871cd352000839010185dfeea1e15bd3bf98c17cd89fa2d708c3aaac8701bee1dfb78329c88ab69d01dfe6bfc1994acceac0b30814e09c4be803023300084b011cf492f73effd9d309d1b0fd09abb1952ccef7911aea949f3e8dda9b2ca8f7a90802d0b119d7030200891df981bf830383cfcaef17f1e2a9a50301a0a7c901c8cb030300894500080a0103030200070101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block34 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨61,1,false⟩],141,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_114Block33 (.nil))
      15 604 0x60e010802a50106290144e7bcd4bf04fcf1d2db33c4c3a5f53aedd9af8913cf9de5830501e79130900302008923000701b001bdbf85f5028daf9da10194bfd7a703c7ee86bb02cefec0c10502dbb21dfc030200890195c5ab8b9f01ebdfbdc9a70181fa88f0c14580bd91c5019ed88f859901cbc3f7ff8334f2daacb361dec3a69d0812ffde4fa655000a02f1010b8b97f7b110cebe9cd50cf5f7c0fb05c4ea89c701eca3aded0502bb9f1aee030200890be6a4afc51dc9818ab915a5f9cbd30301969deb01d1e703033c000c039901080391010303060003030607000833018203c2e8f6910196a2fcdb04a39c9a890301fcae2ccd03020089030305808dbbff010de6c27680030329000801e1010506010502cb0102031ebd11db008201c7c7f6eba701f0b9f895a3019cf2bad5ad0187edd187850284f2f8eaa134a693c78f01b1abbbaaab01efee8f9bf90802b6a52ef13d00080190012dbeb983cb01ffe8f3e99f6b88c4e2b555a2fbf8b501d49de2959f0528e509f20302008909868da0ed09d7fcecd9038284b5cf03949d9be7039da9cef30a85baec950a8ec79fa103afc2b58b0802e3bb1d99030200892dbeb9a3bb35e9dfabc301afb088908101b19d9ee79101b293ea92d93abad885ab3bb1a3b0f301b48180e9e90813b89f4da00188000a6c0116cb978fc954d2c0878d24d7a3f08301f19abc8b1c9bc082af29b0d2e5c143daf8abe550f08b8ef70802c5ef1a950302008902ecfab2e50b83c0f8990cb1f7aeb70e9abff6df0f8ee49af30fc8f6acfd10bd9ad19110f7ace39b08019ba69d01ccb1030200896600080a01030302000f0101000100
      (by decide) ⟨70, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block35 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨61,1,false⟩],131,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_114Block34 (.nil))
      14 541 0x20304000801a4010189ab9dab03d985a39702eff5f0d9019dd78bdd34c7d99f050291851ffb1e0005039301e7bfcbf3950185c5d584c501ccdd91b0af030ef7a454c903031900085c0113b0d2a49712df9a91d30eca868ddd069fde85f1028aca81fb050285fe1cd3030200890393eddbbb1ee2aff3870cbef391a90b8094ca810aa0e5a6ad1b85c3c0e31aa6949d8f08e286df85087cedaf01dfe052000e01db010801dd010195907ea8008207000801d4013f9332980082030365fdf8810394c6918d01cab1c2d302af9ef5d7658aa79d0502b1e21fa00302008916a7b2eeb370c6fcbb9301a7d385fea901a1809895e525c2a9beb101d88ca1d8fb5cceb381c71eefbbd5ed0810dcae52d95a000a5c010eaa92c4dd069287f8f104e3b0ec9f028682d2fb57abc6a9050297e91c81030200890ce4d7f5a90ab0fe9aad0fd9ebefa316e5d3b5eb1aabc7998f1c8ec18ae11fd4b4ee8521b7aedfd7080185ada001dae60302008956000e01bc010b06010501ac0102035fb731e90082030301cbb1a183018d8192f12f80b0fb0302bcee1f840302008901dce7fa94c501e7fae1e7e949cda8dc9701b6f1f1aaaf01edc495d1bb18c4b89edd4f96dcc5e96abfeed9af0811aa83528d54000a44010ae7d4bdef0afdf5b1a50b85ab82b703029daa1be70302008902037cc005b6008202a688e0f2f302c6e8c3c9d16cf896c39b030187fdba01d99c030200893e000a0c01030302000d0101000100
      (by decide) ⟨65, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block36 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨61,1,false⟩],105,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_114Block35 (.nil))
      17 323 0x2030000020333c3168800820303000010001801cf0157a31c8a0082020305988219dd00820f000601ba0158ad16a8008219c294ae9519d2b6f0c91fb1a3f58704dc9ef7ef08c692a5c30abb8bfcad0ea4ffaa811099f980eb0839f4f101f5a635001401ea0108aa82e7c10696f9838d08eeedecf306adf284f3058db490f30985e6eed907e5a8fad902ccb8a8f30801929f22cf2e000601a80138bd8780019bf29cd4369c9dce0199d1b3a233fbb49c01cbabfe8c060daef03bfb2100073f010504010303060300050801082f0119a009c8008202030dcb07ce008207b4bcceb10396bec6950187bfc287030dd1c555f203032500084201020301d7b807ec00820cb8cec0cf1deca5b6ab0fcb93b38513ba98befd15b1db84f9059986bbd70790c981d319a0e090f1087382b701e3a0030200893c00080a0103030200150101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block37 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨61,1,false⟩],83,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_114Block36 (.nil))
      16 163 0x50101030602000712010801b3010e20012fbafe9834d4fead020aef8445ed0e001232017ebbffe662acd5dc018cbad7a470abad9a019ab9aee262a3d895060bf080438b03032200055501050401030306000000020700074f010606010539018213d692b6e71791ecf4a306c7b0e7cd07a9fde78507dba4a6e11988adb2ef19b9d3f2cb08bdf1a699081bc9f901fcab030200893400080a0103030200150101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block38 : (⟨[⟨3,3,true⟩,⟨7,5,false⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨79,1,true⟩],271,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      24 276 0x54f010701da0104ab0200063601aa04020000156a01ae1d1977184818183006123c0c01100000001a000a2901050d019b0401000004950700050801049404030006660103070003030107008109000b018701c704010300073101c3040100003501e9036c2801e0320a7a0d1100054a015f70470102a4441e72010a000c000512010a4c01bb040100000303080001070081000003a3021200053501a20402000001ac38180189202e01ba0b0197070a000000025201cb5909050940601c04010c00000028000a4b01030303990401000001aabbd9c501dcc1a8c964a89e8b01fab98b970182a080d901a3ceb5b101b4a5cfdd2bb5aaf33c8cc59f01d5d484b50a028bed1af90302008903034300290101000100
      (by decide) ⟨135, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block39 : (⟨[⟨3,3,true⟩,⟨7,5,false⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨79,1,true⟩],213,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_114Block38 (.nil))
      20 203 0x303000008af0600050d0108ae0402000007ef0800060801ee0402030006350103030200075c01062501b701000a5a015c2c0e642627420201866a30301818181204031214000715013e01a52b5020463e6c1e4230310d000840010106008100000600091001ab01000610010000000300052001069504010400084d01094001972b2f0f01b07847550c010c000000030307002e5638354530029b7d48010a22000b2a0105910200050d0105900402000004ed080005080104ec0402000003030303070b00240101000100
      (by decide) ⟨106, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_114Block40 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨61,1,false⟩,⟨79,1,false⟩],173,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_114Block39 (.nil))
      23 588 0x3030bd681b49f21efce9deb2cfcb4d2d113a384a3b51eafead89b06b6ac8be711c392c0cd0737a109900302008941d1cdabd956a4d5b2ed60ce99b6b738869fddf342afe3e1bd5091e990f55782ebe8d15abbad94bf61acafec9b64e4f198890a0382ec1865000503c3010859013d83f1aa9b45d2a988d749f9c4f7f514abfb8e8918d396fda703f4c18fef21a1cedbe3089bdcff8d25c8eacb810cc2f8eeab0a02adea159c38000601f901081f012bc302000547012bc204020400081c0129e90200061c0100800200060c0121bb0401040008600120b90401000003030303070b00052b01148b020006500113dd020005080113dc0402000003033a1e594f31375858102632090c150007250101912f083578151f041020101020010e10000b01010a6a010bbd040104000c0101085001208ab2ffd7b510a5d9afcbf908b3acc7c69b0ad8e6aac7e702e6b9c2c28919b0acefa7e124d5a6c5dacd11be8087a2831ce2f9ddd4ef09cbd39f9ca50a01baa4dd01bcd044000646010601cc010303088df6fbef05e9aec5fb04d78aab810cbb94e9a50ba8f0ceab04f59f8ab30984a898b703e2faefb907f283fdbd02d0d6d4bf0a16c7ba3ff33a000801880104d8b6929d0899a8b18109f9e1c0b30990a1a8df0af0dab89101efe583a90385b5e2f503d09e92db04e5eef2a705b0d7a28d0a129cd338930302008901f5e3b9a3f304a1c2a88bcf05b7b1dfbfbd05af8083b6d106c4efbaeabf03afcfe9daa701e58081929b04c5bfa18e9502faefb8c68905dbaed8c2830a0b9fd7e303f38803020089018400050101000100
      (by decide) ⟨86, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block41 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨61,2,false⟩,⟨73,1,true⟩],339,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      33 156 0x90e01df04010004000a3701d904010300072d01cd0401030008130104ab020300051a01aa04020004000906010303070300092501048904010400071b01ff0100051b01f30100061b01f20100082a01050d01eb0100052801e10100060801e0040200060701d1020200050c01d00402000003030000030303c30401000003bd0253635a630181080718140103010c0503bb020327003f0101000100
      (by decide) ⟨169, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block42 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨61,2,false⟩,⟨73,1,true⟩],259,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_114Block41 (.nil))
      27 148 0xa1e010ad9040104000e3e01070100071001051301bd01000a450108850200050d0108840402000007eb080005080107ea04020400052501800303070003030303000005f90d00064501f804020300070e01ed0401000003030700070a01d704010000050005230197040100001f3f48019b061f0180211f7f3d050c140007120105810200000303058004020b002f0101000100
      (by decide) ⟨129, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block43 : (⟨[⟨3,3,true⟩,⟨7,5,false⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨73,1,true⟩],283,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      17 268 0x2022100301de641f2110110a000d00050190011a3e513f100f01450b10010c0c000d01fd01099302000508010992020006630103030700030301860a144e33641402821e48301206010e1700054d010700018c3b2c496d0191197d4719180c0c010e0000002c3d6858617838301010180402030e000027000b5c0106510106d70200061f01d604020005170100000200051101c70401030006370106ad020005390106ac0200053901f22c28310701d70c303001910a0000004d2c2b434d01ac14024e0806030c1e0005010108130105dd020300050e01dc04020000010600810000030305c10401000024c5a6d501a996cec901ebbfa2c30302a1ef1c840303008903032d001f0101000100
      (by decide) ⟨141, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block44 : (⟨[⟨3,3,true⟩,⟨7,5,false⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨73,1,true⟩],241,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_114Block43 (.nil))
      21 191 0x3030080040006780121b504010000000020b50a0005080120b402000c4401050f01f50100060f01f40100061c010fd70200050d010fd6040200000dbf0800060f01be0100060186010da902000508010da8040200050007060103030303070001b7151c49427e62300c050a12000728010185018601bf0401811f043c1010180107010e13000e0101071b010a85040100005008033101a435483e22100c050c14000507010303020008130109b7020000030309b604020b001d0101000100
      (by decide) ⟨120, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block45 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨61,1,false⟩,⟨73,1,false⟩],209,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_114Block42 (.nil))
      23 254 0x301000513010198a1044c9502010003034c9004030f000829012eb702000003032eb6043f0e2a26082d3002266a018e030c0501000303179b0404002200052e010701000b1001160100091001061e0114a70401000003030080030307000303030312000a100103030c95040106002101010007d2d79aed05d68fda9104d7ebf9e30a8eacabcf099088cba107e7d8f5b90793c18ac506e9b5958b06959daa9705eb91b4dd0a11bfef3ce10302008906a7dfd6a09502da85f0fbd90496fbcdedbb06bcf8dc908701b2a999f9e90196af8bb9c104ac94d3ddad02d3a4e8aba305e98ab0cf8f04909ac59d850a09fdb6bb0487950302008900000000018900
      (by decide) ⟨104, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block46 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨61,1,false⟩,⟨73,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_114Block45 (.cons rankEightThirdlatecomponent_114Block44 (.nil)))
      21 475 0x2000501010316db09af00820bafa3a3d102a3f791d504b39dd8af03e58be19b05f4b2a7f50a92ffb5a90ca2a5fc830703d1db2d8230000a0197010602ac010db89290b117dff8f29507f5a8a687031ed1ef778d030317000672010601dc01168ac5f0c917c6f59dfd02f9899da707ae97a5c31db8b2d3cd1ef4e281810aa6f680ab072ff209bf0302008935eee78ddf1feba2d4ab14e9c0b7d131c7fa819526c697e4bb5789eee28310c2d3ab874c888cc5a905c0f18ead4186aaa8cf0a02cfa1198f64000a0296011af5edc6dd0dbcc4e2e120a58ca2b32b83c9d9df0ae1d9b69130b2e8b5b51090f891e70728ad08d7030200890facafbaab15f39da48740f38cdbc5058ee593b9308ed4caf71a80a2e4ff36d5c2b4d34580929cbd129cc0e6f120c790cedb0a029abf16fb64000701a8010b310102bdeb04524b1d0a290c603e09192020100c0401100501000303019ef50403000003030303070003030080000000000303279b04010000000025eb020000030325ea040244000e560120ab98cfea831d9fdbc5d5df04dec4aa89ad29b2feb8d18110f1e79d84cf0eea93ebccb70de6aa92f0ab249fedfd84c5239c84a4a8b90bded6e1b8930a01a9d09b01c49d03020089480008010106080102030200050101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block47 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨61,1,false⟩],69,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_114Block46 (.cons rankEightThirdlatecomponent_114Block37 (.cons rankEightThirdlatecomponent_114Block10 (.cons rankEightThirdlatecomponent_114Block40 (.nil)))))
      19 605 0x182e389ddaf855581e3d1dbef0188a3a69be88776838ec8b1fb1ac0c2b18bcf7bc3ab86eafd0186c3e483dd8158e2bdf889eb1be0e0bdf0a3018c8480c296837ce3c993cfd15ea2dab6c2ed4f82a387fcbb0d09c002a957000601e10105baca98ff05dccb84ab05edcbba8106d3cdfc8506e4ceb1db04c5f4aa8b0786cf9d8704d6f4dfe10797cfd2dd04e7f595b70a6e820eaa0302008901988397ab6bf6a68701ebc98fcd0310aab73ebc4f000c03bf0107038e0107038a0100000303030304e78882bced05ffa8c4dc9116878583e303dee8cbe1cf04aaf8ecf1a16cedadebb905c399af90c501b8fdcefb8b068fa9d0a09702858df08add0a23de09f603020089098ad3fe970af89fdec30bef85ced90383c6d4dd03faacc4f305e7f8a59f06dede95b50705a7852ba372000c780104d6bbb8dcb5049ffeb484f937a0ffbd9b06aee7d5eee702c68aa1a789028fcd9ccfcd05c1edccbfef0756e20ed40302008903032085c4c5a117f7d085d513f0d5e5ef28f7d3f78b24f0d9d7a5019ca4a29d1ce2e597d92ac685d2b718dbeaf7f326bf8bb2d10a29ad8e72bf03020089700008010108018401067c01020302000a7e0115b3d0a30ab584a310d2e98d07919ae10daeffcb0dedfee702b0b3cb148be3d108ce98b502efb2e70a70a80bb70302008902d0a6b49d02d2ccd391699a8a83708ce6df02dbe5cee101c0fba8a902de8bedd503acd490ab74d9a4c701c3a1c79d0a10d5f931eb030268000b2f01050401030100052b0105e2dae9016ef70abe030300892cdaa2e70110bbd62ddd030300891b0006060100000003000504010203060300180101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_114Block48 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨59,1,false⟩],175,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 299 0x10300810303050008000702c4010b320101b4b7c5b7913c92c1e7db02acea84ffc90343980a811600144a01083a01048d9acdb7950d8c8eb6c6d901b28e9eaebb0c95afccfd873bafb4e4e909baa39df4ad0df9dd92bc8f073f8109df2e000648010c01d001030301e501d30082048a8e998cd557e5ebac9901bff48baefb01ae84ddd9c7029692fddca903e6afbde1ed04cebddde4cf071b8d06ba36000a780116f4fcefc3eb2b94d2efc5a71cddf3e89cc528afe1d9cdf919f982d2a5971789dff88abf2e98d8d2a6d308d380f0e1dd1fe1f9cafdf12ba9b5f88bfb0a3d8c09d903020089108c8dcad30b8aa8e9af08c9b6b8dd1d83fda0f11ac38af09f15c1a68efb1380b3dea90701bddb118b03020089030374000a13010203030306000303060900100101000100
      (by decide) ⟨87, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block49 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨59,1,false⟩],159,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_114Block48 (.nil))
      12 602 0x9bdfb8090cf0bbfbcb6a3eb05f4e0b283d10bf9a4d4bda506aec8d09d8b08b08a86b0a702e5ae82908d070c9803fe030200890194f3a70287b5d307a7a3c931d18d05d1bf8306c481af0296d5e50725ed078353000a62015986b9d901a19c80ed059ee6b71dd7bdf341e2a1bd71f0d0f50189f7e8d10195fbb4bf01ae82cc9b01ba8698890a55aa0ac6030200890aa090d10df7fcc50fe3f2bf03b5b09b05a1a69508f992890ae58883070288fd12cb58000603a6010602bd0101fd9bc5c28b0989e3b38713eb9bc7a554b3ecc0d95f95a4d4f76dc1efc59f74d894fdb378a3a7d9bd7fb9cd91d1018384dfeddb0a218b06c9030200897f9bddeb65b0fd9758bbcced0301e7cf11b1030300890000030345cc9d8901b49ba5dd018bbeeb87579c89832ebfcead019d8ed78174b29cab070fa09c32bb7c0006300117f8e4d2ff0694aec28b0a8aa5d7b107fdcc9bd50bf3c3b0fb13dfb1dbc717d5a8f0ed076ae1c40185c32a000801870103031c9ccab49b02f6a4ac9705a3e1949513b4ce848915e28aec8704f39c91af1abd84bc8307a0d8f9ad1ceac1a48109ce95e1ab0a0cd5aa2dff3a0006450156eae3890104caee1bd50303008904c8e9b1a8b9018ec1c0d6cd0489c6c28dd7038b80e3d89301adecebaf9d02cbddf4bdb16ec9fc94bb0705ebaadd02e1a3030200894300086c01020300004ddfb6f350a199af51c28acd031dc1f047ba030300891a00060401060003030400083b0109b79ad6abb70ae0aba4efe30489afa2aeb90884e18dfbbd01ade58bba9302d6f5d9febf0ad782ab8495074b810a9e0302008903030303063800140101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block50 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨59,1,false⟩],141,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_114Block49 (.nil))
      12 823 0x3030200082d0121d6aabf2e84c58b349bd2b11edf939524f6a0bb31a4bb8737bbc8ad07679f0b8421000601d7010801d50121838bb3dd2890dfb5c12bd7c9b6b34180c5bbdf44c7afbcd14bd583beb54f9bedbfa707288406ef030200890185d1cbfb65d8aad755dbda850199f1dfc90189f58ef774cef8df69fbedd364d2a88d59ff9d8154d5d7bb0a02989d12975d000802c50103030603000603f901eb01b8008207a4cbf2ad01e6c7fbd103d18d96a305bd9e8a8f07a7e3a4e101e9dfae8503d4a4c8d7070fa9ce308d2e000602860102ee91d2a3019bdfcdbf029ce3878d7a85f0e101fb89aaaf28d7a5cb01a9dadf99070688df1ea22700066f010601000b04b901030302030600020306000ca5d4bbcae90cada6b59cdd0cb18fb285d70cc8859efbb30ccbee9be4ad0cd3c095b6a10cd7a9929f9b070cfb04880302008905d997d901e2b58d04b792b701f387f304c7e59d5182d103a5dffb0728a207945d00063b01056e01a0efb4e701aba6eed35480a78973a6d4cd1c808d8322fab3cb26b7c6ef0184d8b581018895c8a52db1edb70a5ae20ae00302008903030a928fafef09daefa5fb17f9ccfb8116d3ecdda507fdeefeab07c6cef4b715e5acc9bd070299ee12f95f00077c010702e80101c887a883d501c6edd9d1b946a4cded9b42d7e2d6c701c287a088c96bf8d3b58101c0edd1d6ad01eba890e78340a4c5f28f6adf8582e50a239906d80302008920e7a5e3288ca39f2bdee1fd41cddab145a0998f4a8e97b74cc596cb4de0d6955097d5a951b394f30a01f6af11db030200897200054001ac98fcb72584abe3019abeccb97789ecbd33bfc49365afbcbf21e5949507109cc833b62300065a011382dae6d30171c7f901888603030e000601a801030301c501b200821ae2cdfda50fa7c2b7a91884aaaeab12c7e390b71ba4cb87b913d2c3ae910fe9bfc1bd1cafaba59318c6a7b8bf0897b7e8950a0dbccd2eee400006600101839bbff30385afd7cf3280ebbd02e484bad110d5cebf0292e9e69b0393f3f2890705888c1cdd03020089129bb0e8877accabc3f303cff3faf9e901c6e8c6fdad049c9096b3a342a2ecff8f0397cabcb58507069af7d202e7fb030200895e00080a01020302000b0101000100
      (by decide) ⟨70, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block51 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨59,1,false⟩],133,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_114Block50 (.nil))
      9 449 0xa0293011bfcc9932de3b2ef1bdf879d1ba483b1099fd7df1b86c1bb098295e90779fd0bc121000e0283011bd7fc93d914e9d7aa8d36d3bddfb72288cfa2d343f2b5d7fd3d8490eeb114ac85cfbb072fa60727000574015bbc8eaf669be2fb6bcbcda1018beacb8501919ab5ab2b83d293019bfa89f730b3bcb901a1a9f49d35e3a6df0a02cb8b12fb32001101ed01c401c2008207f8aab6e904a2c3c0bd02b7d085a708a187caa306b6948f8d02e0ad98e175b9ddcb07128dce32952d000601af0101eed7f1db02a289c7d751c5f6d501ebdaf8c91b97a7c74ec8fdc302d2bea4c10707e68c20f626001201d80103030200081d010de1c3af1499efe516acd3f70370930bb611000601ab010801a90103adea86cd018fa3acef0b9687ece5032bbe078e0302008923f086f55ba79ed97782eacb79a6c8c701958294b94cd0b3b128b7c2ed68abffa344938edf018487cb950a02b0b612e94800062901030302000651010303029001c0008261c2d5fd20c0f1ff01a6fdf8d50310d2fb31e703020089000002968781e302c3ce92ff70959fcd01f8ead3a125b1dfef52f8f18b02d3f8f5d9070788c120b9030200890303064e0007090102030200070101000100
      (by decide) ⟨66, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block52 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨59,1,false⟩],115,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_114Block51 (.nil))
      11 827 0x30304949ceb05be8da702b3adc506b0fef903a69f9704d08fd301c5aff10736ba07fb030225000a4a016dacecd536a4da9965dab0fb56b5b9c70185eb90a92f94c4814ee2fded5eca9ae37e98d4cf018dfff1c50a0185c00bfa0302008911ad899701039ec81588030300890343000605e6010604f101fd01d60082079e9d9f059f87fb049fbda90302fafc13d8030300891b000504d101cfb7819d07f6d893810acaa8dbf36fe7d5df03c3b89ed108ead9b0b50bbea9f9a70701b0870db627000861016aa59ac54fb8a9c94281f18b0187aede9779f8a5d95f8bb4dd51d4fc9f0718fa9539960302008909e7b1eaf9e302d4ba86e2ff18dba2d097cd03a2bba3d3a119a9a3ed87ef1296ac88f18b0eccf096e5d90701aed7950197a259000a01b0010501b401e501ce00820f87e0d0cf13e2bcb1db168feaa2a10ce9f7c5c50f97a5b68b0ac1e0cc9313f28197970cef8ebcd9169faf87dd0f9cbcad9f0a14dce4348d3d0006640101eba99ecb1afb8a8703879cf7e501eacbb2990182b4a7f70386bf8bb3029ea881910709d0b223c128000501a701a490cd94b502c39892f4f90292dbf5e59b03c4abbf86e70393efa1f78902b2f6e7d7cd0282bacac7ef0709c6e29603909d31000501d8010b02f5010303030304000861011facaab90bb7d0cd01bda3d72ce6ca9322ec9d9d0ef7c3b104fd96bb070181b60be2030200890ef8e1c0ade10ec7e4f2dc950eafa6cbf3af0d9cb0e2fecb0d83f2bc95e50cd2f5eec4990cbab7c7dbb3073aa507f355000c0282012db9ddb8eb07858bbfa73b8dfbe1850f939f92f9439c8fb4d71ce7bdbb9309cd94beb107329707aa0302008910e48c9d38e8d9f1019eebf5b372f7f4ff34f9a79118fbe2b95cfdf4e57efefdfb1effa6f74180b08d0a02dfa713b25b00066f010fe183c9b5019a8882f9f940ffbdb4db05a0abede74ab3ebc68936bee5d98d7bd2a5b1af07019e9c0d812a00086b01066701030302fb01c9008207efe7f6bb04f5becbb703b8a9f5f502cff7fce90192e3a7a7069f8484a304e1efaee107139b9333a603020089000003869febb325beb18f5faa8ffd03bab0c9911fe3afff0193baeddb01cda6ccc90708d3c722b703020089030306640007090102030200090101000100
      (by decide) ⟨57, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block53 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨59,1,false⟩,⟨109,1,false⟩],111,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 675 0x2d0b4ffb38105c1d2cdfa8506faa1b59dc706e2bbc09ebb089b8aa7c1fd02a0e995b4e903d9b7fcd8ab07118004f02f000501ca01b7dfe902b59a9d0690958702d0898306ab83ed70838104cafdeb0734e808cc030221000a47014ffdf2f727c0f2a313a2b1f91ad4d0fd06b690d36ca1b19b5ee2b0ff5882f0f14ac3f0d543e4b0c70a7fcd0cf3030200890fda9fed01038ca116de03030089030341000a019e01030302000601960121b50410dd020100030310da040300005af59fe6854db99b8b8946db98ddcb1ea78accd717c9889f990ecbdab7f10a8d83c49d07edd88ab303af8196df018fd5dcf50a3f8a08840302008901808f82f6834de8a6c1df34d4f8a7cd2adaabd28111c6fdb7ef4dfe9aef976c99e9caeb34eaecd5855386bbb0d91bd7bebaf30a03b9c615a10184000e01d40105070187010005080112860402000003030cb9d9dcd50bc78bb4d917f5f6bebb159e8bc6c707fcd294e9078a83eced13b8eef6cf0701ef800fd10302008935000a1e0100000303118704010800080e0110e5040104000a72010f91040100005493e1c76dedd3b37adacca946ff80ed53ebf9e36dc5ebcf7ab2e4c5071d89d23ddb030200890ce784c582f1129ff0d7b2e509fae78b829f04a2ac9780fb1280a1f5e1b501b68edd80a90f9484bbe0e30701cbc3c001a3a45e00084c010a01ac0103030aeeeee6d512f9a9a8990cf6a9fefb1185a0afc70b82a186a902fea1fa81138cdbc7ed118bdbe4e30d89dc9ecf0b88dcbbc50a18f49a389f030200893e00056a01e9e2959303adcfb5ef01e5a9ca9d03b0f1acb101e8cbc0df02acb8e1bb6492f5e9070dbddc29b00302008902e7a6e9919701abf18797c30297bad1e2d977e2a385dd01e3abedd0f327f68bd79f0193bfd6a2b5070bbdc89803b081030200895f0009010100020300000500
      (by decide) ⟨55, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block54 : (⟨[⟨3,3,true⟩,⟨7,5,false⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨59,1,true⟩,⟨103,1,true⟩],165,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      29 168 0x4b5020005080104b404020400060e01054f01f90401000005000906010e7c01d43b62330908295c03603048301502021000001300084f01ff0201d6175533091b1c2010510a0502fb0203130008270102e902253301a21e01922b301e0a090a0502e70203001600062e01c901000918010912010800000002a502010800072301071d0101070081029302695701915c1b02472708010a0502000003030303071c00360101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block55 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨59,1,false⟩,⟨103,1,false⟩],123,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_114Block54 (.nil))
      25 497 0x30304ab028b00824eb0aae0d742e287fd833cfaf6cb991a908ea09d14a8fceeb30cca90abfb08dada8adf06e2fefa9102f3c8d8f57bedc8a70a3fea08a10302008936b5d6b8e11aced89b950cdb998caf3ec7dc82cb30d49cf3e54ac5b2cfdd14ed9ed6993cd1f3c0f706f9dfc7b32edeb4b2910a03bee715ef030200897e00095d01f8dbf4ad28c7c5910aa8cfcba31388b6f98f03b89ac3e117b8aad08507e88e9ad707028bd410c627000b01c8011a060107000303030306000a450105bb040100005301c320181001801b1e01a82718010c0000180005040103030800230d02b110600190601b090d0a0012000501b601060081000005000c5e0104d9040104000e01010a40010ccbcd88e0db0ca2a2d4c2d70c8dcdbab3d50b91ce9dd9c90afcf983cac70ad3cecfacc30abef9b59dc10701d7b18901a7fc3200084e010601ae0103031fe001ff00820bf7afd9a701dabbe6930fcff6dcc903fd8ff38d11f2cae9c304de81a28b07d5d6f6af12d3bc98c102c79cfce50dc5829ef70a1aadf639ed400008640101c788e6fb01cca3b5f701cef0ddb501dec0caa901e18df1e701e6a8c0e301e8f5e8a1070f8cd12be5030200894c81eda4fd01e9f4fa9ae102b8eec0d5d319aba4b6ff68a4eaf1f1028697f7e7d502d591bea2c7070c9395db03bcb5030200896000050101000100
      (by decide) ⟨61, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_114Block56 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨59,1,false⟩],85,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_114Block53 (.cons rankEightThirdlatecomponent_114Block52 (.cons rankEightThirdlatecomponent_114Block55 (.nil))))
      17 568 0x20308ecb78f0abf8bc30ba8b5dd036e9a0bd00303008902ebccfd8b01deeeefd7038385c1c503b1f6cab9018181eb9701bfc6f2cf03c9af8ef302e3ddc4bd0198baafd132e8e59b0a10adee32d64e000c019c010001000602f801051801038ed0d90102c58c108203030c000602d8010203060300077a011282e1ed09e2809514dc96ab1a8effa706f487b901b3c6a91ce8b3e50caddcbf09cdbbf717a7f2d50a69e40a9f0302008904a9c8a5b303aaeef3af02ebc29aad04cadc9cf1048bafc3ef01ede79aa7038cd691eb01aebac1a502cda9b8e96f8de8a30a0fd9f72cd468000602db010e02d90101ce9afea8bb60b5cbb3f729c2f1f9d5068df5cbf0a905d782f2b68704e99dbfc1c304b2aae687a10710d805820302008956e2990133ea08eb03033b000a5f0149fd939d11f4a6816fd5dbb341a0ffdf259cc99179d1eca966f9c7f55dcdb5db4af591a741c8ff8d0a7ccc0da3030200890ac4e5f50ff5a4b912cdc3db0ba8f9a70e8198c913b1d78d1689f6af070382f317b153000632010a01010801a30158a5e8cfbf4a80dcfe8171e8bdf1837f8b88ecd90401f7c70ec2030200891e00060401050100050401030306000ac2e8d520db90b518f9a5cb108aa28308a8b79923d7a6951ec0def91bf5bbab16def48f1493d0c10a54c109940302008901a299c79b05b8fbb2d701d1fcdca502b1c386b904bcf3fc9705a5fad58f02e1a69bc301befbfedd04ecd791a103caacf4bb0a0cc5db27f503020089000002030076000504010203060300180101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block57 : (⟨[⟨3,4,true⟩,⟨7,3,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨59,1,false⟩],355,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      35 296 0x3030600030311829ac304b681e4af03b89deac108f5d2e0d901bcd5f6e507f7eee6eb3ef1fcf706fa8aecfd0802cddb1f97320006460102030203000601b501093c0103f1daa3a107faff9c8504fbf1ddfb04d388ddb309ffd1d8b701d3fb9fa90780c49aad09d6e8d7ef08029efa1dfd2e000e01ac01048db1e2e5089f93a1d908f7b8ec9709ed95cfbf0aa88481930ac5bb99fd0b80a9cbd10b9de0e4bb08028ac91dc52e000a350125d3f1890590ec959d03fef0c9b302bca18efb01daf9b1df01aaa5c39148fde5f518a9f7a70801fbe11d8e2b00083b0108390135e6b79b08f0b9d0a711f7bd8955a9fba10782b39bcd048dc7eac30abad18aef07c5e5d9e50801eaf31cc10302008900000303030305000303010400810000010300814300410101000100
      (by decide) ⟨177, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block58 : (⟨[⟨3,4,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨59,1,false⟩],313,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_114Block57 (.nil))
      15 470 0x1485f8e320b6e5ab06d7a8a10ae7ccb928d7addb0541e30ce10302008904c9a3c09505d7c8d6b907a8d6ffa706ccd9ebbf01f2c2f293089de894ad03c3d19b810196c5deab0803ccb521e24b00060180010590dcfbbfab0299ba90adb705dbe5a9fced06b3adf5ff815de8dae4bd09f5d98fceb704a093f4b3f301b5b1a6e6d1081597079f0302008906b197fa9f07d9efa1bb0290b2d3b508ae9af58902e4dea7830501b2c3158303020089259be6f98947a9b1e2950cb3f7d38331cee0838f449c949b950509e1d937d07a0005019e010502880102d402c800820600083a010801e60126c09b819301a4f3f1fa8702e78ea2c6d901e48dddb6c103a6a88e8393051483079903020089010100812a000801b001000025e3f0d131e5ee95209989d337e6ecf7269a88b5053ac00cb40302008902fe89ed870993efefc30487b4a18d29c0b5a50386cffac104b597dd8f0792a7a2ab08c0ef84f9080399c520eb4c0006580101040081000000001490839719ddc69b1ad591b11cc4a7dd1dbbf2f30537e70ca60302008905a7dacefd789fbac10880eba79f0889c7ba9703b79bd9fb05e4dfd3c50192b3f3a903bff7ecf3080386d320c50302008900000059000b080103030303050000000203060b001a0101000100
      (by decide) ⟨156, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block59 : (⟨[⟨3,4,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨59,1,false⟩],277,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_114Block58 (.nil))
      16 881 0x4e1f1c70989e7ef01cba5ed23eda49d1caee29b054cdf0dc819000506d5018de3b2f903fadbecdd03f7c5a18306bbcba1bb03f19889cf06b8b4d5e103ee81bdf506b59e8a870804999923f22d000801820104d6c9ccd5e706c8acefe8b7058dcdc8dfb906dad8eec0fd02988efacdbd059ff9c7b7ff5dafd3c4bf03e59aa0af81081b8007d903020089079fb7bcab05a6edcc9704fdb6cee904aac8d48d048191d6df0501e3c916ad030200891ddedddc9d01d5f3eb893dcc93b8ef1ab2f6868b08e6a7acd9050cb9833b917a0008029201018db0eeeda168c7bfafc562b5f7bacb5a9ec29ed35692e7d0d7548cfaa9d950819fdbdd4dfbb2b4df0801bd8014af030200890a80dc8baf01578f98019cbb3f000e04ea010603fa0103a6ceabf1bf03bca9fa88cb03bff99cb78d03c797e1949103cae783c2d3051ab607d22300073101db02e2030008310125aa9dfcfd2dddcc88912f90e989ff31f7a38ddb33aac08fc90501b8ff149c1f000703c7019602cd00820303060009000a02b60127aab3c126b5998d2ed2eb9b0ce788af1584dabd054b8e0db6190005039401f7f6f6d711b18cb37da7d29d028d9b84d502d594ddf102f991cabf03c18ba3db03e58890a908048de723c12b000801830102a8d3dbbf89048cdffff1fd04b2e285fabb04e5ba8e85e304fee6928bb7058bbc948ea105a4e89893f505b1be9a96df0819ac07ce35000501f601eee9c2a503f3c3a09903f4a7c59703f5f08f9303f6d4b4910501d5d0168e03020089159598e68b1f9c97ede720f2d7d9e1249fd7b1d525f6979dcf050bd7b23ac04100085c0119edf2c5af37ffd7b2cb71b5ffc7e520e4af85dd4788c9e9995a9ad79af70180bef1feb30193d0ffb0910801b1b514930302008908fcc6b9d507818dc9c902feece8c70683b191c3028190b0c10551e3e0019ae5030256000c01c00106edc78dbd04e7cdabb42decf3d10a9de0eaad05c9e981b308c7e9f69403f3f28d9a048bf3c4920bade9b3fd01edf8ab9109a7efd1f40bddeca1ed0789f4b8f30d01e6c417c103020089030306004e0005010103050002cdfd9ff6e502e9c598a3c96fa9dffcf778c1ddb6c302fbf59396e10515cb07a203020089020303030600000010a684adb317b7abb9df05b7ac8f911afffefff508ffffd5a705019790139c030200890484bcf6fd0145d4d50193d403030089630006080103030200150101000100
      (by decide) ⟨138, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block60 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨59,1,false⟩],469,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      29 536 0x1385d4b1c9b90df99dbeafbd13ecb79b93930bb38284e2bf11a69be1c69505158208f82300087c010ca69fa307a7f7cf048cdfe10bfb97c508dfffd7050186b816da0302008902dbd3a8f90284c4f48d73f18dd305bfe9e1cb04dfb1f2cf04af95fb9103cede8c95039ec294d7080393a927aa4b0009039e0182fb8abfb5389096e4a907a198c0f8e712dadcf6e306fbe3878ba105148108ea200005220103050008e5c6d70c918e9307e7e3bd0de6f1f109bdc79b0501808a16b70302008903fe9987fd01dad3f19105bfb4b0cf10b1d2af48f1a5db03f59291ed04add1e59901b9f0ccb30803809e26ed0302008951000601fa010203030354f3f5a8a901e49cfa8ced1ca6d1e2e302abf1bcbf8f63fb94958505109d08a40302008918e4a4b69f268298f4fb08a1b6e7b52cd19394a90ef0b186e30571cf15f4460006340105fda0e5f501d098dcb101ff8af7a704d58aa9c702dcefad930583fcc4bd038be1c88905b2eedfb30802d4ed25fa2e0008019f0135def4b1af48d1e696fb0185d4f694d501ffdb96908902bcdea68de3050fc2089203020089268ee3d7990295adb09d2de1f0aeb321e488f6df1be5959af5056cd015c543000654010825010ee7b6870486f8e304f7e7ad06d9c4c107cab38b0569c115b60302008901041f00063101030303030500020303e79bcf048384cb06ecf8a50cc0dfd90faad3b30561c914fc0302008900000000010100812d00330101000100
      (by decide) ⟨234, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block61 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨59,1,false⟩],403,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_114Block60 (.nil))
      23 620 0x2eac5db0bc0b08778ecc903eae5ad05a3e1df051ae609ae030200890abca0da9d24d282a0b10fffa2e2df0c9babb5bb1d8a93c5e90501bbcb18e33b000703b2018dfedae702e5fff6ab0184d4f3cd03e89d9ba102d280c48d0286f298c370d5c1af25c795e50804b2e22af52b000701e101a3b1de80df36bb9faaf504d1e0bd86c7031cce09d60302008919000702e6010568010a96a59d0101b19518b60303008901be80d6db059497dacf02a0b3fff501f2ebf7d501dc87f3c504a2a3c5ff048bbfc1ef01aebfeba5080493c02aa63c0006790102b7bba4b58b67e98c91d902caeaa18de3031b8309c516000a7a01020303030600020307d404de00820e000601930102030600000007e6c2870101a5a617f503030089028ccc8c9902bca18ffd02c499fba3648fe8bb02d48bd1ef6c88d3e102dc84bd957481bf870803eff329b63f0006019f0101f28f84f29105bab68783db049dd59ab08903199b0916000501f60106018401088d9cbac88508e9c0c495b90f9883cdacd70997d2c8fc930fc695d293b10518d309a60302008903030500030308d7cccd05d1ccb107aed4bf0ae8e4db0cc5ece9050198cb17b803020089019bb9f0d305b6dff297049cae91d904c2e3f1e501e7cad0dd03a8b291a74d98f09f028e80b0e90803c9e228cd780006740103030500000003030ae3bfef010194d617a50303008933beca80e7379af3d5e35ebfdcc7cd398988c0a160adf1b28b053fdc0f9f0302008908a0b7e987d10df2bfefdcb508e5bf9fa19b0e89c2acbaa310dbc3f386e708fcc1dbff890bcec3a2cbcd03efc18bc3ef0803be8428ab030200890000000001040081000003037e00290101000100
      (by decide) ⟨201, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block62 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨17,2,true⟩,⟨19,2,false⟩,⟨59,1,false⟩],367,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      32 34 0x6180102030200081c010c16010201000908010606010303030304003d0101000100
      (by decide) ⟨183, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block63 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨59,1,false⟩],349,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_114Block62 (.cons rankEightThirdlatecomponent_114Block61 (.nil)))
      23 505 0x3031199a488b105dde1adbb049defdbe2e9030da2068617000701b501070a010001000901ad0102030303060009bbabed079196c106dfbdcf05fc8beb05cab2f90521c609f11f0005029301adfeb4fb01889185c739ffbca961bc8881759aaded13aabee32788e4cf019cd6f9c50801eaeb1a942800073401c5c5f99102eacdf9b502dbb9f9bb048bc1f5a302bd91f9c703fcadf5a902adfdf9cd03ed99f5af0805c0c12da72d000601dd01039bc4fab9c9038bbfd4fbc30183eac6fec10323e90a9b17000a028f010201000506010303020306000ba4e7b284f309bbcf998b9f0ec7f3eec1d108c7838cceb50dd3a7e284e7050afc05e329001033010cbdeb9081a90a86bae2c7ed0f90c1dba6e308eae2cbeb8f0df4e9c4ca85050aca05dd23001001d00103d5e4ef06c8c89b019ccca50298988908bfdfe3051cec09c003020089018e9be6a97fc4d2ed7d8bbaa379e9eeeb7899898f77b0d6a175dff0c574f7bdd70801c9f71993440006320104a8bff3db03a2ddd6ff01b895a6c903fc9ce8f502dfecc8d10291d4b8bf75a4989b278c88890804dde62bc803020089000002b1d9dbe0930594d3c9d691068afc98fdbb031ee609e9030200894d0006330109a3d5bdd3bd0b9fa3c7c99108dfb88cffff03dfe197eddb019ff5dda4c90509fb05d20302008903030500030303030530002a0101000100
      (by decide) ⟨174, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_114Block64 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨59,1,false⟩],315,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_114Block63 (.nil))
      15 408 0x3030cc3bacdc1d10d84b197a0b50496be99eb9b0da4ecbc8fe704b6f9bedacd050e8606ac25000a019c01030302001001940101a3c3a903a9c8ad03d59ec304accaef04d8a1850522f90ab403020089019183aadf3e93dbbb7192aff574a9feed14dbf3e901a7a8d3a747dac8a317f3c2e10801f4d11bc5030200894900053f01f0a6acbd51faa69901ccb1e08b0306c2ed2fda030315000677010480eface6f5039480c592870186d5c1dbad032bfb0ae117001201ac01000006da87e305d9d2ef05c49fb10599b8b5058484f70523ca0aa803020089020303e003c50082188cfbcbc517cac8d2f90884a9999707ee989bd3179ea6d7f10501f9881ba64600063501053301bdc8edff01befad3db03fd8891dd1fed93e13fd3c6c902ddfad1e302fde184cb7fa0ac990806b8db2fa4030200890000000003a1a29fe58704e5cde5b7cd05a786fcd38f0329f70ad44900073501093d01030305d39dc4dab70cf492ebb4f306e3b7b2e0bd09998994fed10388addcaa9b050dbf0688030200890303050003030303053200070901020302000f0101000100
      (by decide) ⟨157, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block65 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨59,1,false⟩],279,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_114Block64 (.nil))
      18 467 0x20321bc14c8008209a9d6879fd507b2d0c088c90b8582bba9c706b78ddcbd830a89bfd7de81050dbf06de2b000c0286010e01a101020322d214bf008202e9bd950121a90ba10303008920d391cf3dc0e7eb79dfe6c523e2febd4bf7d2f96081fd97018896d1d3019ca0fbf10801e9a01de53d00083301039183b1f502eecedff10185d6bba77e83d3df7a9a9ffb02dbbfdcfd02d7d6a99972c7b8b3080696d733cc2b000901de018ebde0948503e8ef99889701a2fab382dd0338b80bd11600095d0109630120ee80f5208cbcd70afa80a75ee2adc949cff199054cec0dc90302008902030600020323000632010ab2f881b9db04bab3b7bda703bbd2d5e8c901be9192bf8d3fb0b0eaaf050def06b422000a01b701030302000c01af010303000006c690ab0887cef708a7eed908e8ae9d0988cdff0523820ada030200890192fafafd0ab9d39130fea8ff01a1d48da77e87d4db10aa8dd501a4ccaac936eee3c30801f58f1ca9030200894e00055901dbc984f301dcddd48303c2e5fff901ff91fd850398c29aa903e59aa8fb01889688e301d4ee97b50806ba87312c00051f010000000004f9e0ed81ff03afd58a9ee502eca6bed3870331b60b8803020089030305220005070102030200150101000100
      (by decide) ⟨139, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block66 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨59,1,false⟩],251,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_114Block65 (.nil))
      19 267 0x6b3c7dd07b2dfcd07c2d2cb08c1eabb08d1ddb90981b6b3067d8a0fec03031f00056b01061a018202030aea07850700182601020315df15a1008202030b9406fa00821000060801030302000e01b80112aa94e953e6c4834cff82af3fafff8738c8bdb30567a30ee4190006018d01060003030203060002031ef714db008205cec9c703c8e5b304cae69d06cee7f107d0e8db0520c90bb0030200890decf9fac1188daaace50d8c9bbeeb10c1d6a4f705c0c7b6fd0501e4801e8e03024e00061d01018adbb9c302f995dbdb0291ff8ad50306998b3493030300890000000004ac87fba39b02fcbfc3dbf97eeac19ed30338c70be1030200890303053a0007090102030200150101000100
      (by decide) ⟨125, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block67 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨59,1,false⟩],243,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_114Block66 (.cons rankEightThirdlatecomponent_114Block59 (.nil)))
      13 450 0x6cfefd6f901c1e699ba04b39db7d50885c7e2cd03b688d5fb07fa8fc3fd03aad0b7ab01bbdf92c705ccd3eeac06fcfae2a33ecab0ed01eef1a4e405ffe680c90d02f7a01bb946000702c90109018a0101e6dcb2b58362f0dedfef4cf490e78120faf4f5a50afea6fcb7051f8b07ff1f0006018d01059a02f9008206000601870125baf6c1f516edb89aa92c9cc0e2a727adabffe30d8f8ed5a10501d9d315920302008904f192d4f70a808c95b305a8ddbffd078386809102abd7aadb0564a9ca01a2b7030245000c7301030303030500000030fd99b5a502c98085d68902afe6d0b39701fdb3e5edb301e49ab0cac1051dda072900052b01020302000601bf0108f7bafda30ae4e2b78f23b9e985e12488f699850c82fcddd70501cff814f30302008905a3b2b58d015fecdc01a0c9030300893300060189010303000008c38289f801f6afbef509b8a8ceab02ebd683a8528feaa705d4dda5a203bb978ca10392e2efb9799cd6b806f586e7eb04b38cb28228b49ce80895b0aab40d02b5ea19ce480008340101e4d6addc01f2b8f8ef02e0cdd28702eeb09d9a50e8a8a50397d7fed37a9089de0187f2d4f10802aad519b6030200890303063300160101000100
      (by decide) ⟨121, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block68 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨59,1,false⟩],231,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_114Block67 (.nil))
      15 562 0x51e010504010303060300051a0109e007a600820303050900057e010e028401030302000601f4016493a3b3cd02faf7aadce101a486fa898f7ea7e3c9cb02afb8fdddd90524be082000057701020303030600000007aeedfddb1691a6eda702baa4d4c907b0b7cf8d1ffdcce2af0501ffb415f60302008904f0d19dd50175dda301a8b837001503b10182020314c10c980082109090d3a506f4d0a3d905b085c6b702a6f08bf362a5aed10501bea420a42700083401329ab19701f2e3d2a30191e6fee10191c9d38d02d388a2e930ccffcb01f28bcfa702d2eaf7950805b5c537f4030200893000052401beb1ebe2b76a90cecbbd01cd9fe9c68f0335d80ccd030200890303051c000702a8010203000013aaddd726f3df872382e3c51ba0ecc117aff0ff0549e40ec50302008901b299f69d03bbe5b3a104f6f8d2ff1794fbf70193f7918b01d2a89bd502cf8ab0e9038dbbbbb3080484c026bd4e000801810106eaa3a89fdf02f6d8a3c4bb05aeda95d39902b8959daaf97cf2e196e904f0978fb9d703b4f4d3a5c707a89981c8b50822df08a0030200890586bcc187019acb89b306938496cd02d1a6aea170b7ba8b0502a4ea17fb03020089388797cbd1399fddfaad12d7dd999b138ac9fe8f3a85b7c495051081ea3fb303027b0006460162fe86f0c550d8f9eef94dd2e2aed7769df8b7bf47c6b3ae937397e0f79d44c09bedf17091c9b6fb0801f39915eb0302008909d4eb808b01708ceb01a7de030300894200060801030302000d0101000100
      (by decide) ⟨115, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block69 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨59,1,false⟩],213,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_114Block68 (.nil))
      15 679 0x20308a107c700820303050d00057d0102030603000c02f9010301000602e90178d99189bd5cc08790ff0187afaff6d50329c208ca15000602ca010601c30109f0d7f6ab0f8d89f7b90584adfd930302a2cf16d90302008907a29489e909b8b0c1ad09e6dff5a30ac3bedd8f0af1ee9185050185fac601aeb003023c000a04a70105028201a9c7d5fd02d88099d96397f1ff08e4f1d4c306f089ace90518c206cf030200890203000005d8bdd9ec05a7f5a99802a3b2a3f801f2e9f3a401e2d1e38805efbdf6f205dfa5e6d66190e1a850f8d18c05aeddb68220b0a0b804fe9585ae04edfcf5920d0482f21eac6800053701050401030306030005018901119f0cc10082029fe39fb109fddbb5950ee3d0d6bb03a9f3e787088fe988ad0501aafe218e2500093601ecb3a1db02ec96d1f302c491dba1028ee0bd8901f487edfd01e6dbc6b701cc82f7ab01bed6cfe50804ff8839ae2d00087b0101a7caa1d9ab02fae0f7e0997ea0a7f5b303338d0cf71600052b01030502000702a8010203000003a7efab1ec2bbb30ed7c49517e0b2ed07f5bbcf0547e40ef50302008903d7a98c89068fffb7fd03acdac6b303f298b3db0494f7aaaf018ef3c29101b1d2b8e504dab597d70803f6be27bd0302008953000501c801defedbc0af048fa5a99ec3019fd4f3eae52d95eefec904a7b8d08dcd06a4ca80d58f01b7e89ad9ef03b4f9cba1b10827b108bb0302008901a690ba8b4799ab9704d6c9edb917dde3dd04a78ea5ff0502cbfe18ca030200892986cf9d9511cbfdb18941aee3f99705eed4bb8335d1bb8391051293f341850302790006460142ad91b79152fff6c2b5168f85e7db44a0c7fda31bd5a7c0e707afd7a2c95e8cb9f4cd49e6e9d6af080293db16b30302008905aaecf8bf017f8ba901ac8a030300894200060801030302000d0101000100
      (by decide) ⟨106, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block70 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨59,1,false⟩],201,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_114Block69 (.nil))
      13 416 0x77e018203d9a1869b0101818022c0030300891000066a0133ee13c7008203cde7e78ba52ebeb1d2d903fba3c0a3b73dd2a4dadf02f0eb83e5f3048ab7b3abbd06bdd092b6d107d79cc1fc9b080489963b39000b01e30128ba99ffbd01a2a699a4df01caf4eeb195032fdc0dbc16000601fa010501000702a2010203020006029d0139efd6bf04b1a0d9bb0487fdbcd501d6cd86ad03b5b7838901ada9e9c7038c93e6a3018486cce10803d9e029900302008931000501e6018b8c96b1f104e6c59894ad03ddfcf6aca302a7f1f3f6eb01ccecb2dc8f019fa9d28ee144a490f48516e1b0a6d7082bf008e93200057c01b4a3a1dd01bafce9f105868ed5df3ea9cdfb0489bbb9e90502f1ea19ce030200890bbeb0d2a3319cafa7af37c1af8af1448baed1f54ab0aeb5b705149ce843e040000a620105cee0b99702b484e1d328febda6dd5cb788d89566d6f5f10dd4e9e29f27b18fbafb349fa2a7a90802b8d417ab03020089030302cba6baadcd018dfe9981a106fce1afedef2faa88ab8b069e8d9f97d90501908ee101b3a2030200895c00080a0103030200070101000100
      (by decide) ⟨100, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block71 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨59,1,false⟩],195,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_114Block70 (.nil))
      13 394 0x3030303060003030600000009b9e4dc8301b7f09aef09a080bc8106ca84a6a50eb294c7b7055af423c32a000625012eeb80f28929c099d48d20a3db88c30deaddf1af04ce9fa5e50503a5863dc403020089230006120124ce0ab100820303050000000c00053b0103010006029f0101ae9d8ecb05a9fcd8d73a89da990583a0f1f101e3a9c89d13adf3b302b7f9bf9f67fdeab50803a8aa2aac2b0008018001029be4adb5e505a9d1ec86d95ecc8f91f704eac9e1fadf06f0c8cbaf931fc48585fd02a5c2eebab103a8c2a394cb082c98098a3300057d019ecbb4e102fc8eef85018a9991cb02eaf0cc9778faeedd0502f4b81aaf030200893ba8c5e1c745dc93e4e32dcebc82f54af5fae6b132e8a384c30514af8d45e240000a640130c8d3c7e304fff6f3cf10989beda168f4f483b926c8e5e0c505b2decf8b31e18ada9710cb83c8dd0802cbc118840302008903030b92a6cbb4d102a6fbe7a5b50f9fc2f8cc9b06c4aefce9e70296e4fef8cd050198e79001b8cc030200895e000a0c0103030200090101000100
      (by decide) ⟨97, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_114Block72 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨59,1,false⟩],183,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_114Block71 (.nil))
      13 494 0x601010601e201030302001201dc010601ca0101ede5b0899d398e818ab14fa1e5addf7bc9adf4bb0191dd9297e9052ae809a2200005029c0103030306040005390115f6899bcb22d9c892d7138eefd99917b084d69d07e5ac9cdf0502cac918c30302008905e8c1fce5010198afe001bcb6030332001202ff0126c5b3950ce7ac91890bf7be95870a97e29d8309a7f4a1810544ac24891d000625012ec2c7a6ff2fd3b9f19b1fd69d85a5309bf396a9209ed6aab30502e5973ebd03020089230006120122990bca00820303050000000c00053c010301000602950103ffa0cabd039fbca6f101aab5c3bf0492f9acd702efca958b029df2c9a57ac3b1d928ebe5f308039ec42b802c00087e0102e2939dbb930197e3d5e2bf7686b4beb10385faa3c28d32cbf1f69502e49d829dff10eed0d28702c2bfe0f9f1082bb1099c0302008903fae7ded7778380c304f38edabd028ce1ddd159cb9f9b0502edd41ae303020089028ee0d7a92290d8dae51ac5efd4eb0bb09dc8f703e5b4c2fd0513ffd146ec76000a5d0112ece8fdb5368cf6cfe94defeaeee749e3a1f5cf1284a7c5a361c69694cd29e79be4a10df7decc8b0802ccee18b30302008907a79ecab704dba09cf302b7dfc3bd08f9e3fbd106d6a3a29b050199b6e401bbb8030200895700080a0103030200090101000100
      (by decide) ⟨91, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block73 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨59,1,false⟩],169,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_114Block72 (.nil))
      14 310 0x20342f741fe00820a000501e4010901d2010801890101fba1a6d4ab01e5bea7adc301b2bed7bfed4cbfb7e4c119bfe7f6eb0529bb09de21000501ec01030dbf04cc00820700087f0118f4fa86a918b7f0cbad1380e5e5a30892d0998f02dbc5b3850502bc8f19e30302008909d7f8e0b302c8fc87df039da8a09104c680d0f5059aace9a7050191dba601c5fd030246001001a5016fd99eddb763af95e683019db2c9858d0311e005811500064a010501000504010303060300087301820303050003030203060a0007610102030200065c0103030500000029db91ddd70df3db9f9d59c9868bc7032aec09c30302008903030303062300052f010a98beefc10cfef7f0eb04aaa7faf90302c3e819990302008902cbc8d9cf010195a1ad01c1c7030300892a00080a01030302000d0101000100
      (by decide) ⟨84, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block74 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨59,1,false⟩],159,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_114Block73 (.nil))
      12 376 0xa02a901030305030007028e010203020006028b0155eacced8f17e8c9d2ab1cce99cf852699b9c8b92aff89c5930501e0b12ee51f000878010fa5d0a49106c6fdeaf5058cc5b6db0393fa9be30297d4cea701d9c1e7c95d9c9a8d1f89b3af0826f90a84030200890396cecacd08a28be102c999db8f03868ab38b018283bbd90502c8a81d910302008945c895b6eb28f1cfe69f3183d6ca8141a7e491c549b9eaf5a70511fa9d4d8b70000a64013f83e6b58727fdccaa8351c3e496ad2e92f69fe549ecb0e88157d98e8c8f18cee5cdab26bbc2f1b90802b4841ac60302008902030ba9a1ee8b9d02e9df9495b108c0a4b987df05d5e3c5e0bb0baca8ead2e905018dfe8901cbfb030200895e000a0c01030300000400095f01820203000000005acc88cf01b7f9c99503b1e8dda21e99adc53da8c3870388f8b0c803a887c68a02b6a1ef9702d5b184d914b896ad03b2dec59f71e5d6f30190f4ecb50d09eba529a003020089004e000504010303060300080101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block75 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨59,1,false⟩],141,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_114Block74 (.nil))
      15 349 0x3030000020306000601830147ac30f700825383fcf08723caecb0831bd6d4a5ad0beea4908103fa8c85ab0523960abf24000e2d010991ffe0e10fe3d8b7c50385fff5cb05a19dbd97149a93c6dd050297d91be20302008923000616010a028901080281010303060003030607000d01f301020302000801e50104bbafffbae30186a2e092e305c2cde8dc9903b5b6a2acf102aeeabf959d01ebc4cdc9b364f8eab1df21d2f8e5f50825f50a9c030200890389e7feb308ed97ff03f8b6c5f102f88dceb502b7f992d70502bfcf1dd8030200891ae5e4a4b537e48ecac908f7a1b6e746a3a3ddd317b6b6c9f10511bdad4ec678000a5d0137bce496f917e398d2fd4ce684b2d31ef0f8dc9b07f6b2f0ff53f3e4bbf13cf99ed0d531bbfbdb870802abaf1b870302008908a3b794a306daf4de8f06b9beffe105f6d3c38505d59de4d7050189fefa01cfe9030200895700080a01030302000f0101000100
      (by decide) ⟨70, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block76 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨59,1,false⟩],129,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_114Block75 (.nil))
      15 142 0xc4b0114ee0b98008202030b8807c000820e000b4501baed09b200820a95ede4c90163adb301e3c21200204501198309c404000f4501d5be07ea0082049dbeebc30170dfee01debd12001045010808010001000712011a9a08fb008203030303060b00051e01020301dcfa07b8008203c492a8f10173f0af01dcef030300891900080a01030302000f0101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block77 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨59,1,false⟩],103,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_114Block76 (.nil))
      18 184 0xc590113c9d9d606c39df2029fb9a8c50352c208b00302008916000604010501000c4f010b01b401071101820303020319f7aa25b300820c000f018b01071e0102032cfe1784008208000777010504010303060300050801081f0111d40bae0082030301fea0f9f3010aa28857ab03031500083a01020301a3b00afb008203030589e6e0f7890a8ad4e3d7cd05b0f9c3fd830786c8efc7ef02acedcfeda5055afb8201e7890302008934000a0c0103030200150101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block78 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨59,2,false⟩,⟨79,1,true⟩],309,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      30 210 0x2b60e19730e01b8091e1e0a02010c0f00050801070000000400051101b30401030006220104ad0200061101ac040200040005560104a1020005080104a0020006370100000200077001fb0100054301ef0100060d01ee0100050d01db0100060d01da0100050d01d70100060801d604020300111c010600810300050801b904010300051b010307000303008003030700010700810f00050f01a5020200050a01a40402000000000303039d040100000395023534180b01e0241c1c14180414181402031005039102032900390101000100
      (by decide) ⟨154, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block79 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨59,2,false⟩,⟨79,1,true⟩],241,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_114Block78 (.nil))
      20 166 0x616010500020008019501099d02000c01a3012b01e6019e56740f0a05136e48010c0f00065601055001010600810400066101078b0200050801078a0200084c0106c7020005080106c60402040009590109510101d80190311a03420123240a1a17010d0e1100081d0105140105d3020300051001d20402000400072601050e01b904010000010600810000030305ad04010000030300800303070003031d00250101000100
      (by decide) ⟨120, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_114Block80 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨59,1,false⟩,⟨79,1,false⟩],191,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_114Block79 (.nil))
      19 409 0x303649c95bbaf46fcd0b5bb7992d6a5c121b48793e553ca8d83eb6ba3cfa1f336aac7fdf71bee84abf968c0cdedfd4e848a9bff0a339009b80302008909daaecfc95be5cdfc9d1eaa8be4c747c9c68ec30a8e83f6ed6380c9b9a55c99a3a3c125c587a1cf1edde18beb4ecad6f7f90a02e5f118fc75000535010801d60198fd8abd12a382f1e109fff3c7d30bcde0c1ff03aad197f10cb4d6ff950491c7d58707029abd15ca28000848012cf98ecf0118f48448bf0303008909a3daa9ead30aa3bdadf1af0ae3aeeff4dd0de2d7fc88f10ea2c9be8c9f0fa2acc292fb0fe29e8496a90701aeac9f01bfe6030200894400070101054d0100800200064d011e8b040f8b02010003030f850403000003030513000535010f9b040104000c1b01000000000cb306000508010cb204020000030300800303070003030303051300050b01030309cf040106001601010647010285c0fab1011188b8398b030300891ca99aaac5648483f9c9029aa39ea18b01ccd0908e975e8bdfb5d901a5e6c984dd37a298ac9f070ac49b9503fbb9030200894100050101000100
      (by decide) ⟨95, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block81 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨59,1,false⟩],75,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_114Block56 (.cons rankEightThirdlatecomponent_114Block77 (.cons rankEightThirdlatecomponent_114Block80 (.nil))))
      16 348 0x30308b505dc008203035b94fefadb26b3dfdcd70c83908dd576dae6a3c95caa96d4c727c8f7b6c30d98a7e7c1071ddb0a8c3400054e010901890108f991bebee50fefb4e482e9099ad28ee8eb09ddd3afbcf70388f0daa2f977e5adfdd109ff93ffe6fd0ec2eba8dbd303aab1aaccff07ee88d3c1d50a4dca0f9403020089030303e6d4c0c707c9e0e6b309bba6f9a90692e88aed0884ae9de30be7bac3cf0dd980d6c50723e1a574b50302008973000e01b8010000000004000a2f01000006d898c2f901a49cf3e7029db2ebd3048fdedbab0588f4d3970504c2844db421000b69010710010f9c099e008203030509000b5501018dece6de01b587cdc80181decdce01a8f9b4b801b682ac86018287c2b8018f90ba86688a8dd17593859f01b6aba0f0019cadec892786acb5348fa4830d09dbb9449b03020089000000004b000b1a010b160102030203030306000303060b000a0101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block82 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨59,1,false⟩],63,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_114Block81 (.nil))
      17 692 0x2fdbafe9dd1586c0abc101c9d6def7970982e4dbe501bdd383a7bb01a2fe93e99f0380f6f3f701d2a684fde9019cfca681b10182a7b6c3950a0cde02d43d000504cf010302030600020306000bd0c2bfd6b722d3ea98a7a122d2f6f0ac9d22cbdcb0d3fd22cae988d8f90bc6ce888d8b0bc3f4909bff22c79be8ece922c6a8c0f1e50bc28dc0a5f70a09e902af4a0006420103031c8e0ec8008202a4e7928b69a38af701a19aa9c501c5b39ce901fdaabbb701e48df88f41e6b4a3029c8596dd79ddd2f128c9f0fb0a0ec8e63f3b000502c1010b03f7010504010303060300050e010fc80abf0082030308000621012aaf0bdc008203030386aecbf30117d8f6798d030315000c0284010484038400825fe7c5859929d499be8d4ac2a7bcf71ff7ecacb340e5faab9d44d3cabdb50ad2cee49165c1d8bc9f2bc0dce2fb0ec09ef6a90a2cc509e8030200893fd3d9a18f40e198d3fb11f3b4f2c1159bf38b854597969fab06da919db346a4d5d29736d5b4b1d917b6f1f0dd07e7d0d09f0a02b7e619fc030200897d00087f01029d97938d17dd9fe8f115d591f68309a4bec4ef079cb0d281038c94eca5018486f9b7070281ca17ad2900084801468196d9011690c54bb4030300890a8a9edeacb50baaa481d9f904c68c8e979b08a69bf89fe701c28484dd8902e289a88acd0ae6a6befaef07019af3e701c7c340000c01b00103031ee40491008201c08adba906a5c8f6fd08d8a884e709c3c39be30bf6a2a9cd0acdc1a8850396c189a10d80a0b5ef05c9a0978b01ede087d90a12b0b944dc400008640101a2a6fcdb01cfd4a6d701e6aafbd502eeb2f9c9038589cec703b2b6f8c303c98dcdc1070ffcbe3de4030200890288c99197f301c3a4b5dfcf199dcdabbd5898b0b2d101bcfabdaebf77d5e1f69b01dcb7eef28907098dffe6048ff20302008960000a0c01020302000f0101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block83 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨53,2,true⟩],159,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      26 293 0x3197b2a751edc0dd1ba4c09f0369df0bdf030200891bc5f6a4c513b4c4a0d706bc96e09d03298007a8030200897dbbdef8e301d8c1edc6b103a5c795d3db03029f8313ad4400061b0126c5ffbab53edf90cce746e7c0fdcd030fd99a3399030217000801820100006dd3fd93b77c85dcd2d129acc9c69b0de498c289044fac0aad03020089020306002be2d5c2df01caab82ffcd43b980ffef16bdd5d5a50447bb09ff03020089034200080c01065401072f0101acd3a2e50186fe9bdf2cffb3f5034bda0ae503020089138ad3d7010b9ebe2f8603032300061f010203030306007dceac9329efb9b15de4e9db0344c70ad017000a2a0108040102030600019388cdf901e8d187c301a9ace3f90335f909f403020089000000000303062300300101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block84 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨53,2,true⟩],105,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_114Block83 (.nil))
      21 310 0x20302000801db0179c7a3e128c2b6cb39b4f2f10364b40eae110006290112fdecc50103c8c817d50303008918d7e3d4db3a8fdcd5c913aff49cc30318fbfc3ece2300064601086d01269b9bcefb5d8b8181e16fb0a2e88375bcd8dfb90401ec8a0f1900051e01067d01060001908cd8db30849dc91081b4c30373870da7140006290108c7e7cf0103d5d015f6030300892df88393c1419abcbfeb2ed7b1f1f90319d7b43a8023000c018a01488697adaf4df8d0e9894ff48ed2a71ad1afc68d0401a2eb0d99030200891e00050a01090c0103030203000506010303060002030203060014ea83c906f8d6c341b0dbd90370bd0bfb030200890a80c3bd0ba8d6cf13dec7e50302b1a713db0302008941a4bbda8b15e1bec8d907a0bfc2f30310d9973495030200890000000002035400230101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block85 : (⟨[⟨3,4,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨53,2,true⟩],295,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      40 203 0x30303030600018995a88406a3ffafa6058791a0df0301b7de15aa1b000a3c01060049ce939118c4dbdb039986a8af0301a3b714df1500081d0108d1a8d49a0688c6f8e70282ecfdcd03019bf314c715000649010000030302030307000522014a83a7c9fb5e8d99e88901aa9cccc1c30301859613d903020089020302030303030312e3db82e106a19eabcb0198a1c4f9b10372c212f8030200890303020302032583bfe7f50cabeacda753ddb4e5890364bc12b20302008959001a01011a1c0103030200190101000100
      (by decide) ⟨147, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block86 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨53,2,true⟩],463,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      46 269 0x74bea6e90183b7b0c32be7e5c1031c8d0a90120008019201018a80df96e1058edb8ecbcb048acbe6fb990319b509ef17000701bb01e08183cd9d078fd792fbdf04e7dde4c4f503189b0915000501bb01077901eac2a7d4f50686ba8fbaa704c8fadbcd8d0315bd09c31600051b018de58181b306a8d4f6f691028dc6fcfcdb0314c409af1600051a01c9a4e2b8cd0198b6f692ef32e7d286a50313f909a815000548010525010888b7b8fba508a1d0f694b708aa848ac7bd0312b8098f170005440105060103030203020308e7afd0a3fb02f7e59ae1a903fc99ecf5a303108808e603020089030306aefff4afd50592acb3c1c707e0e7d5a3ed030fc708e00302008902034000590101000100
      (by decide) ⟨231, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block87 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨53,2,true⟩],319,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_114Block86 (.nil))
      45 199 0x4d4acd701c6e49d0792b18b0336bd0bfc110008190107c5d2c305f1cdd205aaf6d70333fb0bef110008019101030100071f0101939bfac901c3fb898341a98381032cb20baf1300083a010303030356ad89ff01bbd2eead018dfdc4fb0326960af71700063501020302033feca2af69c0b8c177b1eac70321be0acf1500063401020311cdfef101b5bfd7db3cbff2c9031f9f0ab303020089030303030cfebabb5fde93ed01d6dcdcd7031cec0a9803020089020334004001010c0e01020302000b0101000100
      (by decide) ⟨159, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_114Block88 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨53,2,true⟩],251,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_114Block87 (.nil))
      23 85 0x2030203000b0601030100070601060100051e0114f40d8a0082060006330103030203169a0cf800820a00061f010203030304fec3cb07f6fde308f4bbeb033d9f0ca8030200890203000002031f002b0101000100
      (by decide) ⟨125, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block89 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨53,2,true⟩],213,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_114Block88 (.cons rankEightThirdlatecomponent_114Block85 (.nil)))
      29 140 0x1836013dc8f3c002aa9e83d3058eeae6970302d5d618f814000f37010c018e0182020200061f01a9cdc89c05d6a2c8e606babef3d40302adb018a71400083c0100010018060107220101d0dba8de45c98dca02e6edf9990301ea9b16d614000e230106d5c8cfdd07caacd4bb02c3b9c6e90301dbee16b7030200890303000003030303062200360101000100
      (by decide) ⟨106, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block90 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨53,2,true⟩],153,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_114Block89 (.nil))
      23 207 0x57889ff11d82dffb299abfb50301c1d62e8112000638010799c3ee01038ca81e8f030300890e00072a0109740102f8f9eec77dd3a4ed03b5f6a5f3030185a71dc714000e730129acc9c69b0de498c28904cc889683031ab905fd1400081c0143b980ffef16bdd5d5a565aefabbe30317e905e20302008918000f06010f2f015ad4ab9f1e9c8eb503dec7dbe90301caa21b950302008917001235010201000725012dc0f191835ad193f2a143f8e8b1db0301d0d71ae0030200891900060801060b0103030303060500260101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block91 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨53,2,true⟩],83,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_114Block90 (.nil))
      19 86 0x8330108210102e3bb99c20106a2bb5fd1030300890f00061001099808ea0082060008400103030200063901078dd2b8f002af9bbdd00697aa889a0336a307cf03020089180016060103030303060500220101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block92 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨53,2,true⟩],69,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_114Block91 (.cons rankEightThirdlatecomponent_114Block84 (.nil)))
      23 306 0x1949bc49c01fdbf84f601bac5a3b3028aa2a4d3040890af18ad1a000b01b00105360101fd919a8154b0b3ab04eaefefd90301d6be1cf5030200893ebedf97c72de3bdb9ed289ab29acf030bddb74cc02d001901f9018215d2c29f0102aae51be6030300893ebdc6f59146dca8b5db30c2d5eec90310abc949c524000c01bc010701b4010930012fd0cbfdc70ff099a9ed37a0d2c9c72bb395f6a90403f2a413b7030200891e0006040106000303040008260151e4c4fdcb5bc2bdc6b15ee1e5ded31fcba1f4f10402ecaf118f03020089020306000203060017dff7b35af8b1d147e9d5bb035b840ee33700061c01030308da8fee8f02f3affa857be5a8d70303a7e318ac1600081d0126bcfad5e90ce9d3c7a31d9cb9c9e10317fdac40b403020089190006080102030200210101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block93 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨41,2,true⟩],159,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 914 0x3030200081f010186f88cc539eaa9f913a3b8d30302b5b214b913000803c701030306000eeff4fd015dfb0bbb0303008905aabeb7dd03cfcac2f119e2d999078dcde0c10795e994b905baf59fcd02858db5f52a99c189029ddfd1dd42ebdcf105dbe2efad0480eefac104898aaeb902ae96b9cd07c78dcc8905ec99d79d04fedfdce703a3ebe7fb08bce2fab706e1ef85cb06ea8ab9c3058f96c4d701d9aedaff08cd99e2a701f280f6e7178d81fb05b08494b703d5909fcb03ddabd3c30282b7ded7079baef19305c0bafca704a7a2a6fb02ccaeb28f07e5a5c4cb068ab1cfdf0692cd83d704b7d98eeb0181f1a59307f5dcacbb019ac3c0fb088eaec8a304d8c6decb02fdd2e9df0385ee9dd701aafaa8eb06c3f1bba704e8fdc6bb03fbc3cc8502a0cfd79907b9c6e9d505ded2f4e905e6eea8e1048bfab3f55692ca9d07c9fdd1c56ee4e68507e2cfedad04ace883d502d1f48ee902da8fc2e17f9bcdf5069892e0b104bd9eebc503cfe4f18f01f4f0fca3078de88edf05b2f499f305bb8fcdeb03e09bd8ff2ab3efa7079e9ef6cf06b0e4fc9904d5f187ad01a0899dd50893f4a4fd07a6baaac705cbc6b5db04de8cbba54f0299f213ed039a00065f0109d7f7910106cdd822b10a000a63011097f6e9ad010281b2138a03030089030306000aaecc9511f8a7ed0eddd8a316a7b3fb14c7938b17bbf0bf18f69f990fcca2d11186d1ab1795fea907dcd4e30b01fcc113b445000a02f7013dd69af50101ece712f203030c000802e30162a8b5e92ab288c57ea2d88546acaae101b6979cbd7ea0ef990eb494d1019a9b91b5019a97bfdd62a192b901b691e1f97e9bb4d52aa8fca901b68ff98d46a39ec50eacf1a101b68f84d77e98d7b30eabfceb019a92f9cf46a0c1a30eaa93ff629ae3bf2aa4b69b2aa0e4c301b687e1a7469b86df0ea4d9bb7e8fcb9746999df3019a89edb36293c08f0199fef8ab6288cb8701b5f99ac77e82eda32a90b4f701b5f7b1db468ad7930e94a9ef0e90d8970199f7d4fb2a8afab301b5f1f79761ffbeeb2a8991c77df9e1874683b3e32a889d9101b5ef99f54682bfad0e8c92897df783e54680d6c10199f1a68161faf8dd61f7a7852a80f9e17df1c9a145fb9bfd01b5e68dd97defe0b50e8385ed0199ea82d17deeebff45f8bedb0199e98e9b61f2e0f70e80a8cb0199e7a5af29facae701b5e1c7cb0199e6b0f961f083d501b5e0d3957deaa5f161ef8f9f29f8e1fb0dfdcba94f01e5cc12e60302008902dd001d0101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block94 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨41,2,true⟩],139,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_114Block93 (.nil))
      14 2844 0x13a490ff01018cbf0ce40303008906e1a5d1a30392b8c58f04c3bda8fb74d09ce707ecd8ab0587dec8ab06b8e3ac9702e9f6a08303f2b8dee323cbd2cf01d4d0b6bb06d4c2a6bb05e7dee1ff0298f1d5eb03c9f6b9d708c9e8a9d706e2b1e3cd0393c4d7b904c4c9bba575dcaf9108f8ead50588eadad506b9efbec102eb82b2ad03f3c4f18d24d7e4f901d5dcc8e506d5ceb8e505e8eaf4a90299fde89503cb82cc8108caf4bc8106e4ca88a10395dcfc8d04c6e1dff977f4d3e50b918fa9058b82ffa906bc87e39502ed9ad78103f5dd95e126f089cd01d7f4edb906d7e6ddb905eb8398fd029c968ce903cd9af0d508cd8ce0d506e5d69acb0396e98eb704c7edf2a37980e68f0c9da1d3058c8f91d306bd93f5bf02eea6e9ab03f6e9a88b27fc9bf701d980ffe306d8f2efe305ec8faba7029da29f9303cea782ff08ce98f2ff06e6e2acf50397f5a0e104c8fa84cd7a8cf8b90da9b3fd058d9ba3fd06bea087e902efb2fbd50187fcb5cb0687eea5cb07b8f389b703ea85fda30282cfb7990782c1a799059b8ae18f4f03a5bf16930391000603d60128aecce70109f0bd26ae0a000603d9010ec0bdcf0bfdcacb0adc91890306f9e8201100050bac01030300003bc2d3a6f90191f1e7fae50192a9a5efad3cb1cf90890193cfdfcd853dd888ede13e8fc6e2a90194bedbb6950197c38ce68d41cbb686e94282f3fbb10198b288cf9d43a9add9890199d8c2acf5019a9080a1bd4498a9c299199cbe92c76fcbd2e6b3708390dafb1a8bb9fbd771a9cab8d31bb1f3d9af1be9b1cdf77298c6a1e3759cf7d1db1fa5a0f2b71fdcdee6ff768bf3baeb218398c4d777b2ad98c377e9eb8d8b21f294ade70180f6ff9cf32affa8bdcf2bb6e6b2970181e5fb86832cdda08fef01838cb4e3db0183c3f2d8a32dcc9bf8ff30d0cda8f70186ffe1fce30187b79ff1ab31bfc992870188ddd9cf8332e682efdf339dc0e4a70189ccd5b8935ed0ea88c108d993a99d0990d19de55fbfe5f1d10ab78afbbd60e69fcfa9619dddc3f10ba686e4cd0eaab894c564d9cce8b165918adcf90f99b3fdd566b7c4bad110bfeddbad10f7abcff567a6c0a3e13caad4f48f0192d9e9c7fb019391a7bcc33d99d0dd9f0194b7e19a9b3ec08abaf73ef7c8afbf0195a6dd83ab6aaaf1d3d914b39af4b514ead8e8fd6b99edbce9409e828d970196cd96e1836bd1abb1b14f3ec8af60c6030203ac0005049001c491b9c50101bbd98e01a79d0c00081a014ad7a8fd779aa7fd50b6e4cb031dd1b842b912000807a80118c09ec5010181aa0cad0303008905c78186c906baf1fb8508a2d3e3fd47e5dca5058b9aa2d105ff8b978d07e6ed80850bfef8ad0493ccdae10587bdcf9d06ef9fb89507e390acd103d7e5f6e904cbd6eba506b3b8d49d07a7a9c8d907e1a282f706b3fb9f01ee95e49702e286d8d307a5bb9eff0899ac93bb01b2af809f02a69ff4db06adedd78f07a1decbcb3ae1b8af01aed2aceb05f286f39706e5f7e7d308cdd9d0cb72ebc8f303c784ffbf04baf5f3fb06a2d7dcf30796c8d1af038b9e9bc703ff8f908305e6f0f8fb06dae1edb70293d0d3d70387c1c89304efa3b18b05e394a5c701d7e9efdf02cbdae401ee000604fd0105a7adc1cf05e1a5fbed06d596f0a908bcf8d9a1628ad1c905a5bf97f50699b08cb1088191f5a926a3edd104adf1d08505a1e2c4c10789c4adb907fdb5a1f503f28aec8d04e5fbe0c906cdddc9c107c1cebdfd07fbc6f89b20d8f0c30288bad9bb02fcabcdf707bfe094a308b3d188df01ccd3f5c302c0c4e9ff02fabda49d03eeae98d905d69081d106ca80f68d0783f9b0ab07f7eaa4e708b1e2df854f0383ff15b201a3000603f6011ea1b2a901098bfe25870a0006340109abc6eb06f1ada70fdfd4ed0302918411f90303008908ea85ceebf105c1f6ddbe8509f5c6b5deb70306b38d1f8a2e000a07f3013ebbb99087729096a5cb2d92e59dc360e7c2b3870ac1bdb8bb3e969acdff01a5bfd4f9872cedc6dbbb4ef4b1bcb30182c98ed1f73dcbddc9ef71a0badfb31afab5e4e74ecf92faab09d1e1f2a33da6bf87e75790edd2c9018ae5cae88d45e899e08579bcf6f5c92396f1fafd56ebcf90c111ee9e88b945c2fb9dfd67c9e5fef5019b9ec394b956a1928cb10189f5efa1f533cfeaa7a967a4c7bced22a796b4e555fbf3caa90188bbd6d7cd0fe9c8ba81779382e58901aae7dffacd54c1db8081018896b895c54399878dbd76ede4a3810198f4cf83f920a2c0e6ad0187cbfb91b50ef9ecf3e964fad3acad0198cfb0c1f153d1ffb9e90187a6dccfad01a1918b9a8f28befcfcc3018fe8b7a7cb1796a989ff6d978fc2c301a0ebecd8875beebbcfff018fc398e5c305a39893ab38f7f5a8ef01a0a1afd3f727cfa1b6ab7dd087eeef04fdf9d1a36ca7b3fcab019ffc9191ef0dbfd4a9c14194b1bf8501a8bdebea8d2febddccc10185ecc485850d9ab5e7b974c3f092c101a898cda88515dc90bfd749b0edd59b04b3bccd93388899e2d751f2c8adb90185c7a5c2fd019fb1d48ddf4f39cbf85da0030203aa000504a301c5a38c9b0101ace3ea01a1c20c000829015ee4a88d6eb0ddd17696f8b30301b7e40edc030300895680fb9987011ba3fc4097030323000807b401030303030600030306003fb5b5a95fbfc9c51feac3970371da0c8403030089049da9d7b504c588a2a90594c5b89105bca483850782fcf9c907aadbc4bd07fa98daa508a1f7a59903ffc4c1dd04a7a38cd104f6e0a2b9059ebeedad06e597e3f1078cf6aee507dcb3c4cd0884928fc1089881b4fb08bfdfffef40be99c3689ce4b702aef5dafb02d6d4a5ef03a691bbd703cdf086cb07fa9c9fa308a1faea9722d983eb4ab7cedf029190c5a302b8ef90970388aca5ff03b08af0f307bed1f3f307e6b0bee708b5edd4cf0eeda3af01d5c699f301fda4e4e702cce1facf02f4c0c5c307a0ecde9b07c8cba98f089888bef708bfe789eb01b7e1849b01dfbfcf8f02aefce4f702d6dbafeb02eacad5a50392a9a09903e1e6b6810489c580f505d09df7b905f7fcc2ad06c7b9d89506ef98a38902cce5bfcd02f4c48ac103c481a0a903ebdfeb9d05b2b8e1e105da97acd506a9d4c2bd06d1b38db106e5a2b2eb078d80fddf07dcbe93c708849cdebb7c96d8eb01a3f5a3df01f3b2b9c7029b9184bb02af80a9f502d6def4e903a69c8ad103cdfad5c503e1e9faff0489c8c5f3049db7ebad4f02d58f14eb03aa00060480012a8af7c10107ffad248c0a0008410101bd01af0082168a8e80b309bb98a4df0393ddb6f50301f08511bd1b00061e0106f4dbedee9904d8e4eae3cd09d2c0ba95cf0305d0911ea4030300890000030300000195a38fde8f0189f8d6f58373a3e5a2eb67f9acb9df2fa590aca323fad7c3970da5e5f0ff01fbad87f30fcffcfbdb04a5c492cf0199f7bdf3c7018ecd858abb55f8e8fcff4aceb093f333f9bec1db28cf85d8cf798d9efdd16de2e694c5578df4c2ad4be3bbd9a1138f9fcbe507e4e6e2d9019db6e0c3d101928ca7dac5019fe0f7cead0194b6bee5a17de1cd938972b794a9fd39e2f89cc12eb8bfb3b517e3cde19d0cb994f89140e1bdbcd535b784d3c91ee29381b113b7da98a501878aa9bdf97bdff0d4ed658aff82d559e0c699c967b5968db15c8adda4a545b5ebd28d3a8bb2e98101b796dbc501a2b3c9a5c9018bded7d3b10180b49eeaa524cbccdc9719a193f38b02cca2a0f301a3c8d4eaf76af4b8ddbb5fc9fff4af48f58ea2973dcad5b98b4b9fa5acf33ff4ecc3e7299ffaf1cf1df5c288c30191c891ae9701869dd8c58b6fc8e6f2f3649eae89e708b5dbfbd901a9b28ec5dd0192dd9cf3c50187b2e48ab94edec7fcfd43b48f93f12cdf9dc1d921b4e4d8cd71f2fdfdcf66c8c594c34ff3d3c2ab44c99ad99f019587b3fea10189dcfb95952df4a987874f32d19e5aec0302008903cb00130101000100
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block95 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨41,2,true⟩],129,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_114Block94 (.nil))
      11 1575 0x11c39bc101368507cd0303008903030000028dfaedff38d0ede705dcdbe9cb0487b1e9b304abbee4cf02d694e4b707fa9fe09b06a4f5e08317e7d5db07919cd1d703e6c8d1a702919ed18f02b5abccab6081cc9306848cc7f704aee2c7df07ebbd85dd06969385c502ebbf859501969584fd01baa2809908b3d6fc95058982fbe503b3d8fbcd05f5a9edb9049fffeda175abecf107eee0e8ed0892ede48906bdc3e3f10392efe3c101bdc5e3a9028983bcf133d9bcd905d7e4b8bd0482bab8a504a6c7b3c102d19db3a907f5a8af8d069ffeaef512f0a4cd078ca5a0c903e1d1a099028ca7a08102b0b49b9d5b8a9b8505ff9596e904a9eb96d107e6c5d4cf06919bd4b702e6c7d48701919dd3ef01b5aacf8b08aedfcb8705848bcad703aee1cabf05f0b2bcab049b88bc9370b4bbe307e9e9b7df088df6b2fb06b8ccb2e3038df8b2b301b8ceb29b04f5a8f099039ffef08108c489ebe506eedfebcd0792ece6e905bdc2e6d10292eee6a13dc4e68903fa9fa48702a4f5a3ef07c9809fd305f3d69fbb61d1e1a507db86dda102c9829f8b4f03e6b416e80302039a0006340103030600000004ebd8dfefbd11a4e7aef9810ceea7abfddb0307eb02f21d000504eb01dcc0ef83010882ed21930a000a04eb0130d7fda6813c8cba8f9d52f5b3e1d55ea9f0caf10197b0a0d8fd01a2e4ddc2990da6ebe1c118dba8cadd0c9390d8d517c7cdc1f12eb0c794a939e583fdc572ebb48bd17e9ff0f4ed019588eac7a501a0bda7b0c101a697c5e58f05a5979b9b1c8e90edd327c2cdd6ef60c8fde4fb6bfdbace970182e6b4a0cf018e9af189eb0181d2d997e3018d879680ff01a3f08fd3b702fde189c33c849197cf47b8ce80eb5ea1c7d3a369d684bcbf38c8fffd8b43fdbce6a75ae6b6b8df669af3a1fb019fa1a3b08701aad5e099a31597eeb8cb20ccaba1e7148493afdf1fb8d098fb36a1c9ebb341d686d4cf7adcb6e2db018690f3cbf7019cf9ed9eaf01a8aeaa87cb01e1dd89890d9699f2a523ff93c4dd2fb3d0adf968ba80bc8573eebda5a1018ad7b6f7d901968bf3e0f50189c3dbeeed0194f898d88901abe192aac10aeee3e0cd43f593eed94fa9d0d7f56692caaaad71c78793c977a1a5c8970182d5e2b1b30199bedc83eb01a4f398ed8731d2ddc8833d879ab19f53f09483d75fa4d0ecf364feefa1c170b3ac8add01879ca5dd950192d0e2c6b10198ab80faff01a3dfbde49b01a9b9dc98e94f4899dd63ba030203af0005019401ffd0e8fd0101d8cd9901aca10c000846010983afe35b88cfbb47869cb50301e6b30fda030300896dec9aadd5012299d44420000704be0110efe7aa970cd79cc5b30acaf79381030589e7cd02aaaf17000804a10118b0ced1010198e60cf00303008907cadd819b04bdc7dbb3079eacc6c90303cab416a7230006100127e6fcd5010adf9e26d20a0006200102cc90c58fe501078802e20303008905c7a9d3a10107c7e120b51a000603c6010303000001a4e3c8858b0183d5d0ab8f41b9e0f79720abe99d9b278cfe8ebf05ff86b4c3708a82b3db4efc8ad9df0184adc187c7639fc9adcb2183d9f9d301ac9ccdd2e706d6f790fb0191efeaea8f4fd3fbb6972ec683dc9b7492bdc8e55384c5eee910e8d6baf1019c81ca948501a2e2df85a90181d4e7abad3fb8f7f7b51eab809db953dcb6cba132cebef1a5019cd9baf0bd7bcbc396c10182acd887e5619ee0ade91f82f0f9f101aa9be4d38512f0a8d099019e899ca9ad5bedacf5b53adfb59bb941c0ca8cdd20b2d2b2e1018abdceb1f969afd6d7fd019ee18d85e57dd395abe93bb7a5f7f11aa9ae9df5218ac38f9901aca3b6e8ad6a87c7b4b548f9cfdab9018ec689c7836db891ed872b9ca2b98f0a8eaadf9310efbfd0b7019c88b3a9cb59ecc3f5d338decc9bd76e9082c9bf4d828aefc30ae69bbbcb0195ff8f94df019ce0a486837bd2acac8739b6bcf88f18a8c59e935df4ff8add3ce787b0e101a6f283aff90185e48bd5fd018cc5a0c7a16bb7a8eda5299bb9b9ad088dc1dfb14dd9fbcbfb2ccc83f1ff0196d6fff19775c988979b0eeed6d0d5019a87caa9e933ad98e3a34f4485ea61a003020089000005bfe996ff0101cc91c001a8b903c0000829016f8dc3ad75b08df178c1b3930301d9920fad0303008943829cb4b301209ddb42f70303008925000d0101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_114Block96 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨41,2,true⟩],105,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_114Block95 (.nil))
      14 1625 0xceecc9da50109ac961ff50b000c04f6015f9e81db28e8a5a70dcdb78d0336cb08ab11000a04f60107d685eab504dca0fc9d07b7b69c8104bdd1ade906fa96ff990480b2918106dbc7b0e503e1e2c2cd05c2b9a8e102c8d4bac905a3e9daad02aa84ec9504e6cabdc501ece5cfad04c7faef9101ce9680f904b8d387f701beee99df049a83b9c301a09ecbab03dce49cdb62ffaec303be94cea744afe08f02a586c6a307fa80d49f0286b6f7ef07dbb185eb01c997db87079e91e98301aac88cd306ffc29acf06ccccbf8f03d2e7d0f706adfcf0db03b49882c305f0ddd3f302f6f8e5db05d28e85bf02d8a997a704b8fffdbb01bf9b8fa3049ab0af8701a0cbc0ef03dd91929f63aca48703bec1c3eb44dcd5d303af99dcd135b4eeb90390ca8e9d16e5a08502d3aaf1b508a8a4ffb102b4dba3810889d5b0fd019bcd9afd06f0c7a8f97cfdccc906d1f7dac53fdeafe10694d8bddd218ee1ad05f688efa911e6fa9305e6e1888f08c1f6a7f305c891b9db0884d78b8b058af29cf307e687bcd704eca2cebf07d6dfd5bd04dcfae7a507b890878904beab98f107a8e89fef04af83b1d70799c0b8d54f03fe8e1981030203890006120126fae3e1010dd9df2ba90a00085301030302eedae7e908d4b6838d02f1bcd6af030ab3a524ac17000621010601b2014ee0a3f8b152fdc0aff5558c8ecbd703699a866d8415000704b401e49ce7b30102bbce9401bcec0c0008460111c8dbe507c3de9902c19fb30302cfdc119b0303008945e4da9dfb0131ead44b852100061d0106d0c6ebd910bbd2b7cd0becb3e3df0307b2eabe02c78c17000807ca0164debfdfd56599c5c09965b788b0bb030798c01e9c1500061d0106000303060067fbbb8963f3bfcd21a6bfef0337df07dc17000807aa0100000594c1f39308bb81a89306b9a195ff019181ceeb3480dfc303dac094c301d8e082af04ff9fb7af0890bcb0cb02e89ce9b766bcd7a3048cfc8ca303affb9cfb06d6bad1fb04d4dabfe707fb99f4e705a78a919d08cdc9c69d06cbe9b48901a3c9ecf546c8fdcd03ed88b2cd01eba8a0b90591e7d5b908a384ced502fae587c17984f5ad049fc4aaad03c2c3bb8506e982f08504e7a2ddf1088de292f105cc9acdb123fb869d06f0f9f09d01c8daa9896bd9b9e1049298eee10290b8dccd05b6f891cd08c8958ae9039ff5c3d5019e95b1c104c4d4e6c103e7d3f799078e93ac99058cb39a8508b2f2cf8505dee2ebbb36c3a4a70783c28ea701dba2c7937ea1d7eb04a4e18ceb02a380fad705c9c0afd70bfeacdf03b2bde1df01b0ddcfcb04d79d84cb03fa9c95a307a0dbcaa3059efbb88f08c5baed8f05f1ab89c5498bc2b107968aacb101edeae59d0190e9f5f504b7a9aaf502b5c998e105dc88cde10387f8ea9706aeb89f9704acd88d8307d397c28304ff87deb908a5c793b905d1b7afef4f048cda17960389000603ec012ed485b3010ca68f289103030c000503dc01b58c8d85e90108dc02fe0303008912badfeeab0ae5caa8b71186b3edbd0308d3db21d523000603c50103030000018d8fbef8cd5beba199c901a5c9d18ed174a5b3afcd2a978a87c901a599d7dbd542d19c9dcd11acfebec910cd8bd8d1018bcfd9acdd29879deed501a489ebc2e159fbc29add28d7a4bbd972b5d4b0e14191b6d1dd7ed2ddbbe34daebfdcdf01978cefd1e765e8d1f2e31bdaa8cadf0196dcf69eeb3494bae0e302f09d81df0290aa9be77d92f7eff31acabcb1eb0195cd8a85f74bbee0ddf31a9ac2feef63f8f2f3f732d4d594f361d99ac28f30b4fce38b7a93acd89348ef8ef98f01ab87d1849b79e3b3a597179af7e78f01929dc5bb9b0191bdd2d5a36099b4f69f01a9f7e4eba778d3c78ca32ec59de49f01a9c7ebb8ab46ffaffaa315db929b9f539cb985a521f89ba6a16bd6cb9ba93ab2adbca5019ccaefc7b16ba6d1e8ad08de96aaa50183e0e3feb1018380f198b951dcd3b9b5019bbb83aebd6a96e5cfb92088bca7b5019b8b89fbc138c2cebdb9079eb0deb544dfd7c8bb13bbb9e9b75d99e9debf2bf5cbffbb018e8e8e8ac75ce9f0abc301a6c8a0a0cb75a482c1c706bebdf8bd0181c18bccc91ef8d08ec10199fb9de2cd2b95d999c301a698a6edcf37b2e2a4c54f4df1b6658103020089000005a4cfc0890101e9d4a401aefa03bf00083901589182cf5a8bccdf1e83eef50301f8c50ff9030300890303000010e6f7b3fb09f6cfeff71083a0c7dd0305bcfcee02af83030300893500110101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block97 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨41,2,true⟩],99,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_114Block96 (.nil))
      13 1062 0x4588c4adb906b2eccef538a2eb8fcf030b8cdb21e71500061d010600030306003ff7aaf12ab1e7b5548aafa70334cd08c917000a03be0106cec58def08b6b4e7eb03b7b59fcf059fa4f9cb05d7f4bfa307bfe4999f02c0e4d18304a8d4aaff03ead3a28b05d2c2fc8753c3b3eb02bbb38de702f482d3bf04dbf2adbb08abd1e1b301c4e2bf9b02b8daac9904a0ca869507f0a9ba8d0189ba97f501c289ddcd03a9f9b7c906f9d8ebc112e9c9a908a3c7bcc901bcd89ab1058cb7cea906f4a7a8a507acf6edfd4687cbe50495e6ffdd05fdd6d9d902dbe3e58104c3d3befd0893b2f2f501acc3d0dd01e59396b503cd82f0b1079ce2a4a935f3829108c6d0f5b101dfe1d39905afc187910797b0e18d07d080a6e5699184cd04b8f0b8c506a0e092c10794d7ffbf2de8dda703fdc8919f05e5b7eb9b069e87b0f30885f78aef0386f7c2d304eee79ccf04b0e693db0698d5edd70199d6a5bb0381c5ffb703ba95c58f05a2859f8b2385d6ef028af5b0eb02feed9de904e6dcf7e508b6bcabdd01cfcd89c502889ccf9d03f08ca99907bfebdd9158fcbaf901ccf4a7f703b4e481f30784c3b5eb1dd493d30191cc80d102f9bbdacd03edb3c7cb4f03e9f319dd0388000803da012fabd1eb010daab72cc80a000803ed011494c9e30eb3f4af0bc3c9d5030b80eb25b112000503c10103000000000585efbda501a089ebb4f17dc48cbde96ca19d82a515f2efd8d104d0809d8d018eb18cd9957d8e9d9dd137ccf08fa926aa80d3e503e4a1dcdd019ee89dd4a948b9f0aad5379780ef9114d1a1f88903aeb2bcc550f0b0b8ab3fcdc0fce71d87e285df0be4f2ca9b61ddb0d3d750bac198932df4e2a18b1cd1f2e5c70183b7b18aaf7294c1ceeb4fcee2d7e33eabf39c9f0194a4b1a5db018381c1ea9760bbe2f38f4f98f3b7cb3c9ec6fba72afbd7bfe308b5f8c8db01a3b9f4c0a74d8bc796d33be8d7db8f19a2f8e487088089a8c36ee5c7cdab5dc2d891e73afcf99adf29da89df9b7fd2c7e8d76eafd8ad934be9f9b68b3ac789fac701888987f6ad76e698bae954a0b9c3e142fdca889d0198f68891d90187d398d695658db9df8d53eacaa3c90ea99d95a101a9ad998ced0186e7ba95e575c4cadaa11f969db0cd0df3adf5890197d4bab1910186b1caf5cd27ccddbea316a9ee82df01a08afabee7018ee88b83a338b9ddd9cf2796ee9e8b04d18fa783019fd58b9ecf40f09de7a52fcdaeabe10d87cfb4d901a88bcbaca549a6ddf4fb3883eeb9b70185c5ecb59d4f6387c87094030203ab0006250104cfb7c5e70103b6ab13920b00055a01dbf5d995f10102e0dcdd01c2a20d000c660132cbedeb38c7f9ef3bc5fff10302f79911da0303008941cfb1e6ad0137d8df4d99210006390111d2caa0b50d81c6f8890ad985a3f3030aa38121930303008903bc88df85d30cc7a687a1ff09ad838cb3d50308a2969902d0be0303008937000b0101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block98 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨41,2,true⟩],83,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_114Block97 (.nil))
      17 655 0x30302000821010cebb1e6c117c5c8d0cd1cf2d485d3030f96ea26af03030089030306000303060002eaefd5010196df0fa72b0006039b0107c78eccc16ecb989104db82a7d906d19defbd07d1c8da9d7985a5ed04e5bcb5b506dbd7fd9907e6bcf5d5018df9c1a504fab0d0ed06f0cc98d107f0f783b10198b3cf810584eadec906fb86a6ad07f6948a9f019dd0d5ef058a87e5b70780a3ad9b0880ce97fb01a88ae3cb0594c1f393078addbaf70895c2b3b301bcfeff8305a9b68ecb079fd1d6af089ffcc18f01c7b98cdf05b3f09ca707aa8be48b05c089c701fbdbd1ab05e892e0f307deaea8d70ffa97a3028695df8705f2cceecf07e8e8b6b324eeb2db029b89fabf0687c18a8707fddcd1eb2fa8c0b702a5c4889b0691fb97e3088896dfc734c5c7a502aae18f890697989ed1088db3e6b53effd58102b59b9ce506a1d2acad0897edf49153f3f0b902ca8fb89d06b6c6c7e508ace28fc95eadfe9502d4c9c5f906c180d5c108b79c9da563cb858302d9e6cce706c69ddcaf08bcb9a4936e8592df02e4a0dac306d0d7ea8b08c6f3b1ef73a299cd02e9bde1b106d5f4f0f908cc90b8dd78bfa0bb02eedae89f03e9e8cc914f03d7971ac2030203850006120131dd9ddd010cf8ad2df60a0008210118ec92afa9010ea503f40303008901d7d9e6d5010aeae526c3030300891d00064d010000000001938ec2af8d3f869cb8e1158289bdcb036997ef73ca1a0008250108849797b70103d3ff14a90303008902afdbf7c3d70102e2d3ef01c8981d000c6001030303ba01e3008207dbc7cf850102f9a0129f13000813013499a0b0f30137ffe24fc60b00082e0102abf8e0850ed0c3a0a90b9e8486d3030ca2e7239a030300894ad9f9c6e50109a6b0aa02dade030300892a00110101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block99 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨41,2,true⟩,⟨79,1,false⟩],85,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 384 0x30300800303673d018e240d5001af1b5e1f0c0114000601d8015d011e090a1f460d17019002831d019010001101ea010291020005018701029004020000010700810000019f026108694e07100f2a402410150c05019d02032100052d0105290101d21c555157110b5c2448480c000561010101870802d64304123001a2018a11080c1100051c01070000000738020524019002a06c180d0a1100091101030308000106008108000d6301d50100066301d4040200004c7c10260b3e441a022c01010c0000001901b3322a310c0d05070f0e070c2300072901190290141101018e433e130a02030c0000007401ba04123607440b3635013402010e0023000e0185010189020000030301880402000008cc849526a390c90ce185c30302f5f51196030300891396cebffb0fb6b4dcc70dc6a7eaed0301e6e3e10198d63a0006390102c4db948f03e589d3ab01a1d8c6b90337c0bf4aef0303008902ecadd3bfa103bcb4fab6c503e4b8cdf2970322a0e7bf0599bd0303008937000d0101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block100 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨41,2,true⟩],81,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_114Block98 (.nil))
      14 190 0x30301876c00820303090008240112c6eb87809f07f9e4deb6fb02d3a1ca92a9032dc4c042ba18000c51010accd5d71089a9d312e7d3d10309f29c1fcd0303008918baabcee90101bbfa940189e303030089270006670111bdb8b0b7c70edf81d4bc830dafe6a6bea10321a6933ac8030300891c000604010600030377700082109ce4ad9106fa86b7f502a8d7bda70308e5cb1ed61d0006130122d8e5948f0101a78a9e0185da0303008900000000010600810303061c00180101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block101 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨41,2,true⟩,⟨73,1,false⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 294 0x3030200053801083e019d040100002901961921019101a80c4e1e240e1e64010e1700071d01029b0203000518019a04020300061801070002000a01cd010303028f040500055601030308000303080700087a019f0200000303019e0402000007e3c6a514d0c0f906f095d30303b5f412cb030300890da1e0ee8d13828ed1e115f2a5c3cb0301f9dfd8019ee9390006019b01019b02000746010542013051290e018e052c0192480124130c00000011018f5c0d2410022c402d090201970603011025000601010516010000019502010000018f020100000303070001070081018b021832590a620a610208050189020300000303008003030730000501010a260158d8d9c4b768d5fbb7f302d9fcb68ed10325899a8a05b4a5030300891c00090101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block102 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨41,2,true⟩,⟨73,1,false⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_114Block101 (.nil))
      13 321 0x3ef0cff725cececb3ea7e9890301eaf71ec812000610012fb293b5010889ed34f80a00082b01078a919cab012cc3098003030089038e9ecfc706aacebce3028e9a94a10319b2bb4cf52300081e0106d3d7fc854cd98acb8919c8ae9983034fccd601859d030300891a000501af01afb38f87010483ef1b810303008902f9fbf297bf0102a69ad701e6e11c000c6a014889a8a5970152ae0add03030089178b8399af1e87c3bbfb21c5e3cda1032efcc55bd92300083b010fe480a7c50c9ba79fd90ab6fadbe303119dd42ee3030300890a85c794efdd0193d495ecb107de9ee996fb0309e9f58d038fd8030300893700070101090e0107010007430100800303030300800000000002fb020000030302fa04021700061501193b1401be0b14060301d05806010c0f000b180101bf020100050005040103030703000a0101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block103 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨41,2,true⟩,⟨73,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_114Block102 (.nil))
      13 156 0x714018000000300071f01cd04010000030303030000000006bb021000050a01ba0402030006100106ad040100000000080008410105db040100000e2e381d751e20373c1d48361e190e000000010700811c0009210109350102870200053d0102860200073d01050401030308000d24180c072b16240e0d0901230a160301011217000b010106110101fb020000030301fa04020b00050101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_114Block104 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨41,2,true⟩,⟨61,1,false⟩],99,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      22 215 0x21c5ef8d08cea48110a9a78b0304f393169f0303008908b5dedb990bfe9c83dd03ffb4819f0302aaf0b401addf03030089000001998beff7048eea87b305c9d99391035d8bf760fb030300894c000c2a011b4c413e2e243b0d1e070a0b000e2801eb010010280143641f6f020a3e01080900080101061601d1040100000303008003030700030307001100050d01a504010000019f07000619019e04020005110103030800030308000000019702000003030196040200000542107c3001851f3d134712010c2500090d01019502010400230101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block105 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨41,2,true⟩,⟨61,1,false⟩],83,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_114Block104 (.nil))
      16 175 0x303008003030600072001050601062a010901a601fd0401000400070401070100053a0106018e010a010005018e010303008021029b2b0f39263b1c1840340511000c5f0108db020005080108da040300050f01030307030005300107c70200050d0107c60402000002a7020900054001a604020000077b170d180c070b36240f1524230101101600051201023b5c2b5a77402d061359010c0d000901010c120103030291040106000b0101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block106 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨41,2,true⟩,⟨61,1,false⟩],63,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_114Block105 (.nil))
      16 342 0x400051d01800100083801019bd3044def0600051b014de904030000030300003cad0c000551013cac041e970500051c011e96040404000e510118eb040cbd02010003030cb504030e00083b0110601728062e04025b630d430e030e0f00050101056501a1020000030307a004020a0006120106cd040104000c01e801030305e9040100002becc5ecfd0167fd39f51200062a0101ab93928be30118bd0ae30303008907d2dcbb8b0688f2d6d705a3fde4bd030bd59454922400081f0107fb9dddf101978cfb8af532aefeaea70328e2f10191df170008150106daa28dc30101b6ccea01fcb80d000a680102b8e4f094d7013ed30ceb0303008932eea0b3cb26d8d28ee720cdeafcb5031deded64a72400083a0108e79a9bfd11b388ba810c949b8f9b0311c19537fd030300894fb1e9d3c901cafcb2ffad06d88aabd5cf0308ac87bb03b59f030300893600130101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block107 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨41,2,true⟩,⟨59,1,false⟩],83,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 233 0x3030080040009018801070601030300800400053301e3020200052401e2040200000500076501051c0125e90412f70500051c0112f4040304000747010735010ffd040887020100030307fe0403000065244a365a2824019d2f090a00001e0005040103030800010700810009000a1801e1040100000303030307000303070e00076401030302c10401000006ea8cbd0ebac19112a2dbbb03059eb216ff030300890683a7df890110a1df28c30303008903030000000002a396b28702e3b2f8830383c19b810363c1be64a003030089459dc2f2b1012def97cb068287030300895d000f0101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block108 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨41,2,true⟩],61,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_114Block106 (.cons rankEightThirdlatecomponent_114Block103 (.cons rankEightThirdlatecomponent_114Block100 (.cons rankEightThirdlatecomponent_114Block99 (.nil)))))
      20 714 0x18cf2e6dea4df1ccbc084a194eb018cdfdac7e99ed903039001a81b00064101083f0141ceb9e094d8df1c8fab84d281bb09afe3d6f0d5e90302b50196030300890a94d395cb21928eeac318bdc8848d035f89b453a703030089030306000303060012acab8b13b2a9d73ca2fa9d036da610fb0303008904bda4a8ff059a9be9c706d48aead707b182ab9f02b2f8f1f3038ff0b2bb04c9dfb3cb05a6d6f49306ed80ffef07c9f8c0b73588c5b301928085fb04e2d5c8e305bfcd89ab06f9bc8abb07d6b3cb8303ddbfed9d04bab7ade505f4a6aef506d19defbd01d394b69102b08bf6d903e9faf7e904c6f2b8b1068d9cc48d06ea9484d508a48385e5329bca990482f18d8104dfe8cdc90699d7ced906f6cf8fa1029df6f5d902faeeb6a104b4ddb7b10591d4f7f913cbbecd70c2ff9502aab280a50387a9c0ed04cdd3ccc905aacb8d9106e4ba8ea107c1b1cee902c3a895bd03a09fd68504da8ed79505b78697dd01be92b9f7029b89fabf03d4f8fbcf04b1f0bc970882c5feff10dec3b301cacdc4c302a7c5858b03edef90e704cae6d1af0684d5d2bf06e1cd938701e3c3d9db02c0bb9aa303faaa9bb304d7a1dbfb5eadfe9501bba5bedd02f594bfed03d28c80b507a2e1c39d07ffd983e56ae988e101c7e0c9a9069dcbe7d706fac3a89f08b4b2a9af42caede30598b68c9105f5adccd901fcb9eef34f02c7f21db0030203df0006120117efa7b3010a89f132f2030300890e000601a90107e2a4c6d10cab959db508a8bcefe7031cd08849f81500081f0101a7c5fbc7e37984c1adaf61e3e4a095035bd18e018089170008150105cbebbcd90102b9b68601dde90d000a520145cbd291758382e14fd9d8970348ceb858920303008906d08dd8a502ebbcdcd979949ef30311bbaf2b9d0303008905ca9892c38b099a88fab0970b8281aea6dd030ae3d2b403809b030300894c00081501030300800303030307000303070d00160101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block109 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨41,2,true⟩],313,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      36 458 0x6bcfd99a8bb07d5d7d7d70990d18ce29d0294a9dde2e90b9da592edaf04e7fdd19ccb01cda9f0b4990730bd0afa2e0008039801030300000000029dccf2fb0cc7f885d704d2a7e39509bbddc3c901c68da1870ce5f6d1bf0bf0b8b3e304f0a6aefd03fae891a10a85bbf8ab0a06b3a92eb83e00063c0104e9ea80b1048ea693a503e0c49cdf01cdf8d5bb01a096def5059bc1c3e544d2f1e904eddfcd9f16f0fba304bffdd6d90a068dc52e8336000602960103cbf4b3eb17aae9f761d0f285049fb5a2d920c5d0d701b591e0f301ffb7e9810705f2d52dae030200893ef79acb01bd90c6893f85c2830305e5ec2d9d0302008928e0b0e90383bb87bd04b0e8b2e7039ab699f304c7e3c59d02cf9d8db903fccab8e30705d1972cfc69000635010ddb95b0e9ed05e8ded9fed10988bce1dca30e94fea9e7cf0382e9cb9ee109c2a5dada850ce283e2b7d70723910a8f2f00063b010639010af3e0a2ba9f0bcc8befd9cb0bf8a1d6a9a10e81a4be87a50eadbaa4d6fb0f85e5f1f6a70fb1fbd8c5fd071e9b09dd0302008933000501010307c1c8cedce77386fcd6fb05ebf1af818902c0c2efc9cd07b9ada1f3db6aebcfedef05e3d68297fd071ac109b9030200893200450101000100
      (by decide) ⟨156, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block110 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨41,2,true⟩],241,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_114Block109 (.nil))
      24 1042 0x1f89c95f305f282a2ef07eef5a9ad52dedcd102cfd1e38f05a0eb96b706c9b7f08b079dde9cf508c6aaf6c9099ad1a3b30a4fc20cbe030200895eb7cfbf45a692fb38ddb4d9030be6ed36b74c000a059b0109f7b3bc98d512828fcfb89b0edadc84fa8307dcaba285e704b4f7d7c7cf0cbfd3eae79502c9b98baccd0ad4959ecc9308b9f2ecf88307ace1d48dfb10c4cf8097c90fb7bde7adc10592bfa2b9eb0d27c108f453000803a10101bceb9deb02b1bcc08f0192efecc53ef989f902d296ffe714fdd8d302a89bcec10747950c8b0302008916f1d0a0ff22c7e0b38b28b2e8bc9107d0c5b5d50dbbcdbedb1991ddd0e71efce5d9ed0701c19413f653000504be01a9d68aecb96dc0c498cd01ed88829fd738c7aea49301b88eecab9d01f98cd3bed57bf9a5d7b13dafcee3df01fbc0e3debb01bcf78ceae90a0ac89234da3d000d019e01968c82a501ecf2c4a901d8a5e5ab5cd9abb7488cccb91ef38ebd0aa6afbf0743fe0bfa0302008943aacacc893ebfb5b8dd3c89eaef872dc8abb5832b92e0ebad26a7cbd88123f2818eab0701b8c613d80302008956d78fdfbf01b2f7c9cc8b43b5c591b11cf2aff59501e8d4ee9cbb53fce8a3c309d0e5a787029fdfa6cae901d5b3a3cead01b09da2908f0a0a8bea348d0191000603a0010703f401d6a9cdfeec957daef1dda4cb018ada95c0e9a701f5b4b3dd8f870282dfd7c0d3e329e4fb9f8c9951e6e6c9daad02b88ce6cee6d316e996a2879b02c5b88ab2abaf01fd8f96a793c16cbdae90e3e52494ba85cbf70d20cf08a703020089030306006aa0f4c38aad6dfca5a0f3e375b386dcc6cf19c1fa9c94ff20f8dbd7e7eb24d48cb5d1a13af8b0e8c9e53ed3e1c6b39b468ac382868749e5f3dfefbd0a1fb9089f030200890203060007ea89caef05eddec6ab04efc9848909f4f9ddf508f6e49bd327d0feab06fab9978f0aa3eda3c105fca3d4ed09a5d7e19f0a3de60bd2030200895188e6e33fc8f8af36e981950309969432e201f6000a01f3011ddebbf37192caf70387f8dfe501a7fcf29903bee3878737fefbb302cee590a1073cbe0bc803020089368acbb5f7448383eda373bbf3992adce5999d31d981b4f33fd1b9ec9f46cdd687f50701a497138651000501d0019ca6e3b8a179bc8feed50285d987baef019d998cde8b02a9b684aaa54081a08d9d0286cbb0e0d901cc9e97d9b757c3e5caf31d96ccc3d10a08fda132b4030200890000430006540148e2e9f905badd8bcd07f3da9cb718a0f8d302d19e89bd09d08bcc8507c398ab9170b4d8bf09fc95bbfb03a9b1e9a90a3a810bc20302008925a490ad49d0d6c15be6f9cb0308ce99329d0303008900000203000002030600020303f4c586f503f88dfcb903f9f2b79b0484cd97e70486b1d2c90489fac88d048bdf82ef0731b50aff0302008901010081018a002d0101000100
      (by decide) ⟨120, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block111 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨41,2,true⟩],183,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_114Block110 (.nil))
      21 1219 0x1e1dce3bd01e49485a143f991934b9ef6bf01edf18cb101f0a8ae95508dba870777ad0e83030200892996fd8c8119deabf3b52b9ec68b8f2fadd889ab0eb4ecd98531b5a188b910bcb5d8930702c3fb178d030200897ca7b9ca87029986beb7f301c9e3dfbde929b7e8c3ad0295b9ccaba301abe0cdddeb76f48eb78f5cbdeee3e127d1afbd850d9b8fe9d70a11dbe13d920192000601c401090389019fe2f99307a781b5b70481a7aab5079782dfa103f1a8d49f04cbbcfcb704f8c790c301a5e2f1b501d2ed85c105d2dbb8db0a768f0dfa0302008924cfaa9cbf6ebdea85cb0193b589fa913f96dfd8f5648dffcdbb2fb4b1ca831587cac8a754abd1bec939feeabced79a2f1b38f0a02c0cd167200050387010dc8e4e4f968fcfccd8d0196d788c1976dcf8d97d3019ba9998bdd6f9592db9501f6ddb0f3f1019cef9ecf9f02a4b7bce7fb01cac9aac3a90a11c4a13ce93e000601c7010801c50102030303060003ebec9bc505a8c6aae9028eb8faeb06c4c7a8d703aab9f8d906f8c7d2d104e79487fd03debaa2d301cd86d7ff44acf2d50a72c70dde0302008925eaf2c951ff84899d7aebd0d4c734d2d9b6c353000555015fb4d6aba511c69de7c10a00064b013ab2eab2eb13bbce90f90a02b6f816d110000503d40188eca1ff0282d4d9decb47d68ddaf101d2f0d0ccd517f284c8fb01c2f9f89c830298bdf285c707fbac98a95dbfa681ed0188a1a2f6cf0a1180cc3bf33c000d02b6018190c3f102d2a7e1e57af3b0df07c9abdcdb05f1f7abd506b799f7fd02c38ec9c904dfe5c6f76bda98c30388b195f10a669d0dac34000501b20198b0ade8a569868bb4a951b0fa9aab6abf8db4f752e9fc9af96afce3b59123bfd9e6fd53a7d29b930beac8ccff3bd2c181950a0295bd15fe0302008930a2f8b4c302b5d9a8f6df029ae29fe6ed7997e987c15ea0dff7cf3aacd3e2b728b2cdd7eb1fb5cad2c50dbbc4c7f904bec1c2d30a0f96ab3a957600067a010702a90182cae9f361ab8fd120b9859b035f820cfd030200890ea6abbaef04e28ebea501cbafbfb7030281f515b10302008901f299b3d3e702b7b4e3b8d301bcb099fa8950dde6c6cd0290fddfea836cf7d396cb1af4ccecef02ad97ccba8101db94c690a501b29382fbb70a0e8db738ca6d000c02f40106e395ccbadd08e2f5b6c1c70ce2b58acf9b0ceeeb9beab376c7a88f8302f6a79295ed0ef4e68ebee97ce2b0dccf03d1e293bb8704fca284eaa305d1c1fdc1f106fc81eef18d07d1a1e7c8db0d369b09ec51000501d60103060004f4e0bab769f0fdd307ecd99f9904d4aae8e502cef38ab305f7e8e1eb07cca3cdc703f2b183b905c6ebef9501ecf9a5870a5a930ce70302008923f8b1a357bbf8bf3ee4d6c5030db0ed37eb0303008953000601c501019fabc491cb0281e1a0e7f101bc9f8ffea701a5898ab0b90431a709cc030200890303060002e9b3e0ad02feccb99101bfb4cfa301fefed9cf3fe6efe154ffc8c502a9b08b970753c10cc50302008932f3c88cb134da85c7a535cda4a4df3b80dcd5bb3bf3fbb2f53ddab8ede93ecdd7cba30701e2d614770005410102a5a1d1dcd701b3e0b285837affe2999961e0c5f49d28fff688b301afc28db9fb01f2e39992df76e1bdce9101ba82c9a6f53e80ede2a70a0cb2db36d4030200890000000002034700230101000100
      (by decide) ⟨91, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_114Block112 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨41,2,true⟩],133,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_114Block111 (.nil))
      22 629 0x6260146b1b0f72cca84a3528fb3c1030dfcbd48980303008916000f04f3018250fea1ed3fc4b6a136e7c0bb030ea7be47d50303008917000c7f0115990fef008209d3bfc5e302b18efbff100005430110adada681050005430105b9e4b7ab01e8cc92b907029db61a95030200891c93f4bc9502a4c7e399d9028b8fb997bb72bdbd8a8759859387e9378fb0afc12694bf83ad1dd786ada30cdc95818f049edcab850a0fcdfb459c4e001003ce01030100052e0103031eae0fbb0082289ba1eb4af1b9b75c9cc59d0310b5c243b8030300891e00060601060280010203060006a2b3d880d905a3d2d2f8ef03a690c8e99b04ddbed5bfe302dffccbb08f01e19bc6a8a504bab4d6e39d03bbd3d1dbb307f3e794ecf301be91c7cbdf06f5868fe5893fb0c2c3f505f6a58add9f0d0184cc0db157000801c6012fd4d2ef028c95a4f301e89097b10ff1c6a50290b7a5eb01c8ad8ae701a4a7fda50774ab0e25000501c7010a93daa7bb118ee6f3972bba99dbd512cfe6b9c92cfb99a287069acce8c320c5ffd1810702bbe218a4290005019a01a0f7c688bd01c3bd98d2a1378de0c693019eded8a3bf12afa097b101fbcbaeb4c934f4f2e1956f9bf6a8bb01e3e9fdb787029e9180fead0a11a2b1409f3d000e019a0139ddae9587018c979ae5952edd88f7870188c1e3db95046ea80cbe03020089030306001cd5c3f909c796d30397dcf10375890eb4030200894de893ed19f886cf08d2d7c50302bde217de0302008901988a8dc7f55ec2978cb901dfb0bd9fdb32d8d9eda701b3c78080c9018d9786aea179ff89c58d028e85acc1c301faedafd8af53cf8ff2e50a11b0b03ee70302008901900006080102030200230101000100
      (by decide) ⟨66, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block113 : (⟨[⟨3,4,true⟩,⟨7,3,false⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨41,2,true⟩],645,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 102 0x20100193001074a010908010832012a0601060801030100070a01020302030400053f018201ede9f7b4fd068f95baa5f14fa3a7e6ff05daa8cab6c704c2fbfd93db1ab6b7f7d506bce8a7ea890294a2e2ce83082d8b11830ca5030200893a005b0101000100
      (by decide) ⟨322, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block114 : (⟨[⟨3,4,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨41,2,true⟩],265,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_114Block113 (.nil))
      40 407 0x50601070193010192b9adc613b6f2aaf20bb6f292930be7d0f4901cc98ee9c803e7d0dbb114c98ed0e91cf9edcbc50803bc9d4dc62e000701ba01b9b3e9a701cbd7d192069bf8cf8a04a284c78308f2a5c4fb0503db994cff1e0006340119c5b2adb314cfb2a9c308c1e68f911a9dbab9971294b2a7cb0e8fee9ee50686e68d990282a284b30803ec974cdd2e00062d01030303030600030303fafd8a8503bbff8f8509cb80e08f09b681b78f039280bd8505059989499827000634011091b3febb11ce999bcd1eaaedc1b722e99abdc812accbea960a8ea4c0bd1f89a0908016eaf8e6a70805a39d48fa2e0006250107c0e19f980ab88882a402c0a0b5880bf3dbb3ea03fbf3e6ce0505b4e748bf1f000634011381bcbae70de6d5bbbd06ab9493cd16e2d2feb11efeb2b3e30fa791d6c117c2f18bf307ebd0aed10805ee8146f92e00063401148ac686a525b1e8cccc06d8ecd7b720f6cae7d219f2c5d5cf029dcef2bd23bfb294db0beabbb1c9080682e046a703020089000034000c0e0102030200230601820100202201030302002d0101000100
      (by decide) ⟨132, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block115 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨41,2,true⟩],83,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_114Block112 (.nil))
      23 762 0x20321c71af600820303060045c2bfefed049ea5fce701bdb1f3d8b75c82d9eceb029596a7c8bb01d3f28dd5b50187f4f3e4ed46d0d9f1e758e9e2c3d301ffe4a7cdb717c5c8d0cd01bec08ddab10291fdb09fa30d06c0d2198f5a000c028a0113d699d3c107c588b2c76c9582f9e726f58bf3db0ed2e9b1e702c1d890ed36cd8dd4a52abbfcb3ab1299d9f1b70688c8d0bd0a05a19a17863800085c01055801e09db5d8c502cf92c9b2cf02acfcf0e6e31bcfac8883038fbfe7ac8302feb4fb868d0297f3f1a2c90286e984fcd368d8c3a4e701e4d3acb0e757cdd6fef101d3c8c08af146c2ead8fb0d04e0f016914f000c028e010fb19da6df1ca4cad1ab4bdccde99120b9fce3f54ff1fffbdb06c29abde30ae8d4a1a735fa9dd5c93aa0d7b98d13b5c7e8af0a0298c353a1030200893c00086e0110eeacd6971ba7d297b1098d9bb2bb2eb4e58691040480d214f203020089030306000323000501a40156929a93dd0fc9ffce8142fff7f2f31cdbb3b19f5091abd6910498c2e58909c99190b537cebb89fb3cff89b5a714aaade78d0a05c2b050f7030200893c000a01e6013ef2c5d38501c1dfff8eb703c7baf2859b0ac0b484cf02909ba6fbb3039388e0b6e501acdf97859902afccd0c0cb03de899d8fe339cab2acb36599c5c09901bcb7ebe7e501e886fefbcb0d038ac013e4500005440103060002030600000019b1d6abc115d09ef0f513dfc393cf08bb9ce3eb06cac186c50489c6dfbd02e989cbf90298eb829778adeed3288fa4f10a01d6cf1cab3f00067d019c88f2c725f1abd4b301e2c0bfe7a96189add0ed029dd8c1e3e374e6d8faab20ade4c5cf02b1b5ed8da101dcfcf8d8c501b2e0bebe970a0bdead4afd3c00127e011dc5fdcbd51aba8d99d907c8c78bfb20fc91dfc70e8acbd1e90afedb9fed1ae4b0fbcf0701ecde1bf30302008902a3fa90c39360f2f2d5ef019d81c5909d01cab4f18cb10286c3c3c6df0184bedaa8c743bca5d9bb01c0cdace2f57fcaf893e901fcdbff9da30a0cf99249e903020089700006080102030200250101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block116 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨41,2,true⟩],53,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_114Block108 (.cons rankEightThirdlatecomponent_114Block107 (.nil)))
      18 245 0x1dea8f6e49feb03c182a5e5aed302bae086bd85ad0309cf028d1a000501d201f4a1a4e30101d38d9f6fcd030300890303060003030600000019000611010fa102000508010fa0040300051b01061f010ca304010400060101057601eb020000030309ea04020a00064c0102b4d8d9e10108899355c70b000820016bc3acf3d70190c5ac85d301a386abced1031ec5f1019499180008150107e288b2f5010198efcb0280d70d000a4c01030330df079b008207a8e0b7e90119b7e765ff1300082f0109a2d7cd8d03fcca8ee101a9c3afcb031180e539f00303008902dcefca9cbb0107ebaef503bccb030300892b00170101000100
      (by decide) ⟨26, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block117 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨41,2,true⟩,⟨47,1,true⟩],141,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      26 95 0x14430102e9020005080102e80402000003030800160c01008002001b0a01101401fd040100000303030307000303070e00062001f304010000613428270e70081b060105010c1200050801080100050b01030301e3040106002d0101000100
      (by decide) ⟨70, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block118 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨41,2,true⟩,⟨47,1,false⟩],49,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_114Block117 (.nil))
      17 160 0x801850102838128c5008201a1fc95c6b70101ccc7cb03f2900303008919000801910111b9a69518e2fca908a0fee30305a7ce1cef0303008904ffdab2e70101f9c5d801c5f7030300890000000005df8981cf03aeaae8eb05a9c488f903018c94c17dec0303008945000c250106b3020300050c01b204020300062d010303068b04010000030300800c000e0a010606010303070003030707001c0101000100
      (by decide) ⟨24, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block119 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨41,2,true⟩,⟨43,1,true⟩],201,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      24 150 0x65c01080100065401970100067d01960100056801f10100065b01f0010010018b01655e092322241a2e11070402020202011000000054163c06050940230124240e16010e2300090101051901e104010004000e3001cd0100060d01cc0402000002c90700062301c8010006230114250102a7020005080102a60402000500090c0106080100800303070003030709002a0101000100
      (by decide) ⟨100, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_114Block120 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨41,2,true⟩,⟨43,1,true⟩],165,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_114Block119 (.nil))
      19 184 0xc46016e241e0648100d071b170b0803110d03030112130007019f013f171b2826553b35070d0a0b000f01a10105bd020006390100800200086b0136026a24030c01840f151704070d00087201064e010801000b680104d3040104000634010800000003fd0600061f01fc040200000f5b0a1e3e2e6407080e000a3901ef0100060801ee04020300052c010307000303070600071e01080038561402313b1910190204010c0f000d1301030303cb040106001b0101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block121 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨41,2,true⟩,⟨43,1,false⟩],45,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_114Block120 (.nil))
      16 196 0x66d011a8d048000821788e2d2d10103fbee1f1000095001029a80b78506f1ef81b902a5faab93030a8dd72fbc0303008902b79fb4a6bb0101c0848101cef727000b2101ccb7eca70685ed80a3048eff9de103018890b00189c7030300891a0008260102d7d10401abed070005240101abe804030000118b0900053901118a04020000000700051e010fc70407e5020100030307e304030e000c2301050f01df04010000000009a5090005080109a4040200000303030307000303070f001a0101000100
      (by decide) ⟨22, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block122 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨41,4,true⟩],47,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      42 617 0x2a48ac8a002ad8cc29601c49cd9e901cd9ed3df64aeebb201d1dfd0da0608adbb158523000602fe0100003cf8cbbeb1098ff6e8e325fed6fc9f03f4c59acf20e3a5ae8b2f9ad5b7e901a6ecb3c50fde9cbda30cf2daffe72cccfcd0df1baa8b89c53b84acdabd29e1bb93a30d33c205fe02ed03024c000804950102ce81b28706e68180af02a280aae50306d3f913e8030300890d8feca9e901ebae93e509b990829f0305e49b12e42e0005019301bcfbd2c301c7ebc9e709ada4bef503058bea12bc140005029701edbcb0e1019cd0de85349af4d70304b08311cf0303008907ae88d1c906f8a8c5d506ddb8bfdb030481ff118f2c00051901aaceeb8b06dffdacfb0b8ad58ad10303cdf910f1140005600192a8befd02f0fef7ad05b0aad0a3030396a5109d1400052f01bf90c1e301f6bdf7cf5294d2c503789b0992030300890cc3c0f2e105af9be88501e589a2d70366ee08ea2a000530018f8bc1b10d8fcef1ed04afefd0cf035ad208120005029a010bfac4d499058ff8ed9d01dad2f9df0355ae08a40303008904e0f0b4f6e3058ed4fc838f05a5c79fc9a50350c9089a2f00061d0102b0a499f3c10993bde7f9bd06ecaa9ae3d703488c07fd17000659010684cb99cceb0c86c5bd94f708b7c2929afd0335b007b21700050f01948491f1a30131bd07a30a00050f01d1eae380f1012ed0078e030300890284c4badbdf012af0078803030089058bc982f58d0127bc06e903030089030309f7e1f0d8990dcdaacf8efd0fb88efeaaaf0322d906d203030089010300814d00120101203e01048ac6e59fbf01949ea5fbfb01e28a99a7c90302e8d10fea05ba030300891e001f0101000100
      (by decide) ⟨23, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block123 (hcut02 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨43,1,false⟩],45,3⟩ : Box).ClosedBelow (10 ^ 21)) (hcut03 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨47,1,false⟩],49,3⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩],53,4⟩ : Box).ClosedBelow (10 ^ 21)) (hcut05 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩],63,4⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩],43,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons hcut02 (.cons hcut03 (.cons hcut04 (.cons hcut05 (.cons rankEightThirdlatecomponent_114Block47 (.cons rankEightThirdlatecomponent_114Block82 (.cons rankEightThirdlatecomponent_114Block92 (.nil))))))))
      22 549 0x59be6dcb4079c89c6df07f1bfea980483ccc9a904d982ece20aecd49d60a2f7d6068bd5939e06e18bb6d708e1aea18206b0f9faec08b19ce5970986d388d003b4f9dec9048ab082820598dfe7e105ee968b9a068ad2ecad07eeb8f5c5088af5d6d808e0abfa911525ef049f02836e00061e0105001bd8c6fe099dc2aa49dfd0ab18cac5b9040e8afe1da81800066f01060003030605000d02c10113039901050401030305030005018401388fb883d35cb8deffaf0a95fdbafd12dabdabf124ef90e9df5ec7e792a74998b7e5bb0ca585cdf55bad8ba3a91eb9d98be30a7df21cb503020089030322f7e3a3010191f31f9703030089034c000501ce0155b485d4e148e0bddb9542b6d9deaf1cbc81f1cb16929df4e509bed5fb990394f1feb3073a83e001daa22a000c01900103030ca209cf008208c3c0a08502d295d98905afcbefcb0ab3fa82d701e599a599099b93e9f107a085d29d4cb38cb309fdbbe8df03a9e9a2f50a07acec4b973f0008450101e0fca5c90108d58249f8030300896a84ad86a7418ec8e793019e8dbbdfc923ac8f828d0180ab81fac357b59ddbaf01b4b490d3e5070490c2a104c1be0302008941000a73010203020008670104e5b1eeb7dc02dd85e7a5b604a1ce9ea0af059bd0cbb8ed018af8bd94a104d7ecfba1c003d0a5daf2e601c7f9d3e0c002caffa387e6038cc28adbb942d39bf5c001849683c993048fc7da82df0d0ca902ce030200890203020306000203065f00160101000100
      (by decide) ⟨21, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_114Block124 (hcut01 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨17,4,false⟩,⟨19,1,false⟩],33,4⟩ : Box).ClosedBelow (10 ^ 21)) (hcut02 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨43,1,false⟩],45,3⟩ : Box).ClosedBelow (10 ^ 21)) (hcut03 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨47,1,false⟩],49,3⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩],53,4⟩ : Box).ClosedBelow (10 ^ 21)) (hcut05 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩],63,4⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩],33,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons hcut01 (.cons (rankEightThirdlatecomponent_114Block123 hcut02 hcut03 hcut04 hcut05) (.cons rankEightThirdlatecomponent_114Block121 (.cons rankEightThirdlatecomponent_114Block118 (.cons rankEightThirdlatecomponent_114Block116 (.cons rankEightThirdlatecomponent_114Block115 (.cons rankEightThirdlatecomponent_114Block114 (.cons rankEightThirdlatecomponent_114Block122 (.nil)))))))))
      28 383 0xec0b9c784a79702818a89c8c6f30abea5b3f399b10301d55f4803030089030301b6a1b79b01b49596f84a94dcd34888bcb001f88592e201d480f4ca060fc3bd1b810303008922e1a5a101dae9fcf901f1eb87f4018ff6cef501a6f7d9f001ebfafae1060cccbe19eb0303008901b49de8b15d82ff8e01f1a3e6fb019a88fdd801aeb5d2c60501b7c0099903a20304008902f197e98b08e580afaf02f7808fe5030a84c218aa06a10303008901ac001401ec010801e60102dfb7ba84b3a6cf0196cecfdda8a2eb329a9ac9e2e0f90364443a0303008917b8849a01b599c0db01fdf5dc89039bd798ca3cb395c90296c7e7d3060aa69716800303008945000801950106060105650182000002030500067d0101aee34be2008201c3bdccb3f31998b7d7d70185c1bedaa501918cdd84c530aef4ac970501f7f450c1290006280101b6b6d4f1bd129df68eb101c8d8b2f5df0191fae8d4db76cc83c4990502b8f84fcb0302008926002501010504010303050300080101050401030303000400
      (by decide) ⟨16, rfl⟩ (by decide +kernel)
end

theorem rankEightThirdlatecomponent_114_closed (hcut01 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨17,4,false⟩,⟨19,1,false⟩],33,4⟩ : Box).ClosedBelow (10 ^ 21)) (hcut02 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨43,1,false⟩],45,3⟩ : Box).ClosedBelow (10 ^ 21)) (hcut03 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨47,1,false⟩],49,3⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩],53,4⟩ : Box).ClosedBelow (10 ^ 21)) (hcut05 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩],63,4⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩],33,4⟩ : Box).ClosedBelow (10 ^ 21) :=
  (rankEightThirdlatecomponent_114Block124 hcut01 hcut02 hcut03 hcut04 hcut05)

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 := by
  change (rawFangClosedBelow [(3, 3, false), (7, 1, false), (17, 4, false), (19, 1, false)] 33 4 (10 ^ 21) ∧
    rawFangClosedBelow [(3, 3, false), (7, 1, false), (17, 2, true), (19, 1, false), (43, 1, false)] 45 3 (10 ^ 21) ∧
    rawFangClosedBelow [(3, 3, false), (7, 1, false), (17, 2, true), (19, 1, false), (47, 1, false)] 49 3 (10 ^ 21) ∧
    rawFangClosedBelow [(3, 3, false), (7, 1, true), (17, 2, true), (19, 1, false)] 53 4 (10 ^ 21) ∧
    rawFangClosedBelow [(3, 3, false), (7, 2, false), (17, 2, true), (19, 1, false)] 63 4 (10 ^ 21)) → rawFangClosedBelow [(3, 3, false), (7, 1, false), (17, 1, false), (19, 1, false)] 33 4 (10 ^ 21)
  intro hcuts
  rcases hcuts with ⟨hraw01, hraw02, hraw03, hraw04, hraw05⟩
  have hcut01 := box_closedBelow_iff_raw.mpr hraw01
  have hcut02 := box_closedBelow_iff_raw.mpr hraw02
  have hcut03 := box_closedBelow_iff_raw.mpr hraw03
  have hcut04 := box_closedBelow_iff_raw.mpr hraw04
  have hcut05 := box_closedBelow_iff_raw.mpr hraw05
  exact box_closedBelow_iff_raw.mp (rankEightThirdlatecomponent_114_closed hcut01 hcut02 hcut03 hcut04 hcut05)
