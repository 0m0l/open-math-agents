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
  private theorem rankEightThirdlatecomponent_106Block0 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨103,1,false⟩],109,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 647 0x10b8e3b5199683b90ce5869b05bdcbe71acbe98920b4d3e101e9eecd1483d6c316f88bef07d2d9a50a2ff506c02d000603d60124848cdd01078ec11cad0a000622010503c601ee019900821bc5909551b3a0896caaa8830302cfb9119a030319000603e20162e99ef0894b9dbfe2dd3fb7d09c8771c0b9888365dac9c1ad4e8eeab48142a8faedab0731e5cd4b81290006019201064e0104db80cd02f89b8105a385eb0301a7fa0c960303140005039301b2e1c70488b2c301adbbc103019edb0beb0303008903f28eb4bb02b596998704a5d294ad03018793e37bca03032d000601c70103030bdeabf69d12f8ee9d8102b5d69cb303f4e3fcdf07c285909105ce9ea3a90edcc7b6f5099bbfb6db12a9e8caa70ce8e0ca8d0a0997db209b3a00060185010b928be0f709bee8eaa308d597aef903dbaecafd02f1dd8fd30ebce98b9b019eba98ff0dd397cff134e8ddd50ce9c694c70a08d6ff1fa8030200890286f0ade5ab06cc9891dfe708eeec83dd850691b4f7acb908b488e9a9d70bb7ce81a5ff0cf9b0cda4930ddaa1f3a39d0f9c84bfa1b10ffcf5e5a0bb0a07b28ab702c6fb0302008901830008019e010203000009e4a3f90efc8ed511c88483030797e31e9a03030089001b00050401020306001cdae4ef2480c2fb56d28116c7eca51a9adbab058bafb321c0b9b708de9eb92593a8bd0cb18dbf0a23bd06833000066f01000003030195018b00822898f68934a4a8dd3aaa82875ecc9a8364d1f3ad6cd9bfe570dda68172df998f76e2ffab78e4f2b90a01f8ac0ff803020089000003034000083f0109becadb0ac89bd704b3cbd507d0bec901bbeec702c5bfc309e3e0c10720f105f7030200890303018c018a0082030306000000010400813700130101000100
      (by decide) ⟨54, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block1 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩],103,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_106Block0 (.nil))
      14 297 0x3858eb2f302a9a394b103b29de2fb033ef407a80302008941938f9915dbdab347d898f10309ab9c1ff32a000940010504010303060300064c01cd96c0a90199dceae30395dbf1b10339ab078e030200893dc88aeb14c2d8f947a598b30308c1b91f8103022b00063c0100000103008106000634010203008104000901010504010303050011c6b1eb12a694cf12d686810306e5921dae03030089001b00050401020306000480c3ad21f994d107d8f5a30f89d98f1e8681e124a29ff912e28b850a8280cb21deb3d718fea99d0a21c305ed030200890303000003036495d5bb71fab8b778ece9f521b1f1e928a4a3a706c4afcf368986a30db6e18d3cfbb7e114a992cb0a01ead60fbf030200890000030300000074000d14010201008102030507000c0101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block2 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨97,1,false⟩],99,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 321 0x203028df4e1016ce409ad03030d000701e60182a6dfb501989aa9f907a88ad3fb06aedbf8a704f9d5ddc9028fc9a88d5ac38daf074dfc08890302008930a1fdcf229f82cb7881c6e14df8d5d501a3db99eb0195d89ee731f2dfcd070bc9c6239803025000084501030302000501bf01de91f7ef6da2aec303f390d391069d8e89d501a6b09bdb07b28ce4f702bbaef6fd0745e207ec0302008935fae8c7010aadd4229a0303008900000203000001d085c1d0b902ae9ad0b1b303eac4edf3a70181c2a2b9df02bdecbffbd3039c81cedccd2b968bbdf50189ab9a9eef02c5d5b7e0e303a3eac6c1dd0a46bd08ae0302008902030600048586dc8d06f0a6fcb108a5f78cc307c48af1af08f9db81c102c1aea5e503f6feb5f70733d307a2030200890000000001030081030306000201008101c200170101050401020305000400
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block3 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨89,1,false⟩],91,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      22 522 0x2030fe484a50dbbbef10ca79c9703018eef0acf1400081a0116d0e4cd178d80d117ab8ed30301819b0a99030314000702af01b9c2d50da9a2e10ca192e7030ddfee26ad030300890203000016fbbdd10bb7b5d70be9bbb70ef9e9b70fabef9703e7e79d04fdf8bd10f486971195b4d711a68bf705d1acdd05e283fd11c7bab70d6ce50951000502db010303060009bfbca2d74fecdfb310ac83cbf909f193d0a505b9abeed306a0a186c310dddaf9c701e8b9a4f10ca5f397f511c4d091b70a52f008c63a0005019601d79184ad02d8b5d9e16ec2abf372b0ac8f02ddc8afb101c287d7f902deed84e503ad9fdb9b74f9d6f701c3acadad0a0ca6d825a4340006019c01020300000ee0a7e2e78d0ace8a80d4e702a9cebcb09b09e8c0e0e1ab01c4859cbcdf0feabb8bfff509b5dc90e7cd05a3beaed5a70c86a3e2a0c70fb7d6bc869707f486808ea10ba5b8d9f3f103e1e89dfbfb0d53dc098e03020089020306000f8f9ac19d16b7cee8810eaede91b30cede5b1df04e4f4db9109d597caa90c8da981f501cca6f3db0484b8aba710fdcbf18d0a3dad07f601960008480109bb8aed11bac7f115baa6b30308b8da228103030089000005d887b2e306dbfa8daf079df3bad501f2d7e6a102b4d193c703b8c3ee9303fabd9bb90735cd07d04000081b010c99baf701a0b6f9ad02ee99f3ef0331a407c9030200891700250101050401030305000400
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block4 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩],183,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 57 0x47e39501299e07fb0303008903030e000e1a01030300000000060012180106000101008100000009000b1001030303030505000a0101000100
      (by decide) ⟨91, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block5 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩],175,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_106Block4 (.nil))
      15 127 0x6670106001d9e9aa035a8f3f627c7dc9d0302a6a015a303020089030301031c000d6e01070401050003030400082501019992cfcd01b9c7b3d13ded919b032bc208971300062b0102030200082701030303030600030363bbb4bd02b6bf96cf02fceb8cd50327b30887030200891f000a0e01020100810400170101000100
      (by decide) ⟨87, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block6 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩],169,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_106Block5 (.nil))
      17 124 0x3030503000704010601000b080108300104dee8d29b0686b9ee8f06a2b2888d06daa2bc8906f69ad687052dc308af1e0006350103030200083101030303030600030305d083e5f501b081a58106dad896b702f0819bf37ad5ded105299d089f0302008929000a180101010200080a01020300810400190101000100
      (by decide) ⟨84, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block7 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨163,1,false⟩],183,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 286 0x3030697a1a6b302d38ea2df049fd3bf917184e0f502bdc9fda70531eb08d51f00065d01030302000901ef01ab89c1f301c888e1c301fe98d78942d8a0c178e8968705108d04fd03020089049fbfcc95108382d0dd0ed686dfef0cefb6f4870bfc8efe930bc2bb83990acf938da50a95bf92ab0830a908cf4c0006180120fbacd75bdbf5bd46f8858f030190fb0ef71200067c0108018801030306000296e7c301fb989f53ddb5032be008bf030316000a5a0128c29fa501ca85f7b901e4fbf0e7029ae7e3c302b5dddcf1050d8204e10302008903cec7ccbf07e0f9f8eb08b9ad809d09af9bdfb509ea938f810a87cee6e70ac2c696b30ae081ee99082786089f0302008952000a17010101008104000609010303060300180101000100
      (by decide) ⟨91, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_106Block8 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨163,1,false⟩],165,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_106Block7 (.nil))
      14 378 0x43b38bd102bdc8afb116bbd99b4e87c4db69edbabb77e0b5ab0193c6ab8b01a1b9a5fb080197f80eaa030200890103008131000c029a01028fc9a59574b1d98902d897afab26e5f383028acbc9a5053baa098d1c000801ee0100006f9de708aa93a309c9a6ed0c87ce810da6e1cb0535d708d5030200895eede6db06c4abc8a70ee09cb9c91f97fe9c8d27b3ef8daf057da00d9e0302008909dcf1aa910accd2e4f5089f95dcdb058d99d1e303c49bcca702dfdcc9c90196dec48d329fc1af0802f7e116f66c0008570123be8095d50f9ac99bc933bb95c2970588eddec329a9ba85910501a1850f800302008902e4cad6d30486c5c0ff76ee9cf10cd0a2c904d7c2f69501fcfacf9b01c7ebd28703eda4fbed0808e7a327da4f0012600122d6f8d130b2d3a71090f18d037eb30daf11000522010704010600030335ecdde90183d4a9872bf1b8ad03359208f3030200891a0006210102cbb8df0583919503e0da9703308a08bc030200891500080a0102030200110101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block9 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨157,1,false⟩],193,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 279 0x1a4f798fd6fb1eb9b01f4f7a08301e38ae68d4bd8f7af0510dc05890302008903f7e2a4df0fafbd9bc10e8add9fe10caf87fae10bc19da8a10b8aa7ff810a9cbdacc109e5c883a108329508e44d000618011a88dea156bbd4bb6accd199030196c10f9c0302008916000a0197010303060001ade68574e3d1019ccf8f01d1deb701eca68b01f9c9f5029491c902a1b5b3082db608d303020089010300813000096d0191c98cb70197ace8bb0198a88d91019a9ed6bd019b99fb93050dc104ed030200890cbcb0b58908aafdcb990b91afb6df07f1fda18b10de938deb0ad8af8cd113c4c4f9b10dbee0f8970828c508b30302008952000a10010303010304000c16010103008103030600020100810c00170101000100
      (by decide) ⟨96, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block10 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨157,1,false⟩],169,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_106Block9 (.nil))
      13 426 0x3030182d0e1ab05acb1b0bb0494a6b3f501e490bae94c85bea3053dcc09a31f000a03900106dbe1d906db8a8d0b97abe306dadea70b96fffd0537dd08ea190005029d01bba5dee522b6eeec9911bb8e8bf719b9d190b308bdf0b091050182850dbe0302008901e4959eaf0bbdd4b5cb05cca1d8e50ce0adf3dd08ea8c8b9906eefb96f702f8d9aeb37dc8ba910803868f17ad4f000858010af9f3e8e356c295bbe75082b6fdd14382fa81a53cc39bc38f0501a7980fa503020089038edfc58d04f485c58104afcbccef29d2cc9703a6d7dccb04e59aa4e502e29de4b904a0e0acd3080992ad28ba500006320105300109018b01010302000a01b7011cedac8509cf8ed714f9cfe20301839e0dcf120005240107040106000303018992fda3019ba1f4df01a1a6f1f30337960989030200891c00063f0104d2b3d903c6dbeb039893f10331f508d0030200890a9fe59add03b5a1de9f0dd5b2edb50374bd0d972900063801000001010400083a01020300000000030302a6addc8d02e5a580e102efe3c6ef0384e0d38b038f9f99990533df08ea03020089000003030000030000813400130101000100
      (by decide) ⟨84, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block11 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨157,1,false⟩],159,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_106Block10 (.nil))
      10 646 0x2db693a735f0a1d701afdca7d501b2c581e53bc1d5f70517ad05c21b0005048701c4fafef50c9d90a0d505f4d3dbf302f1d8b1e709bcdae7930ce29c81e903949ea2b106b9dfbd87084689092b000718015c89a5d360b8acd12092e49b0301d29c10c7120006018f011bd2f0e716d7f3c322c0c2ad25cef2b5149ab4f10bc0968f208383db17a8e4f9083fb3098c030200890297bafbcb44d681dad74fe0b895995ec3d68df165f5a58a9d69ce8cc8b370ffdbc4df74d8c382f5080193f70df20302008903c6a0f6e107f9e798850b97eaefcb0abfd595d302d3a2b2d70dddd8ed9905f1a68a9d01fb8cd8df0803bbe71888018900086d016384bcbff501e3c49be4a9018cfdbff59701f1c1f2a0df02a3e48bb6c3019afb96b1cd01cd9dafc7b144b4bac2bb0801be990fe0030200892aabf28302ffef95ef03b8e586c102afacacb904aad0e7e502e8a29d8b04e3c6d8b703a1988ddd080ab3b529d6030200896900055401cdcb88b90b9297af9303dbb2bab10351c10aa80302008932afbdbf019ef7e7a534fda2b70304bacd1ba42a00061d0103030cd8a5e8e910e189c6a3128ed5bae1031f9a9f489817000c0193010203000001978bb3cf01a38dc1af01cbadd4bd01b4c3cca936af95e501dce3dfb75ecfa8f31fc58dd1085a8c0aeb0302008905c0b0f2c8c305c7d7aeb7af01eae5d0edc14d8690fcd905cbaaccaee502bda8ceddab01eeb8eee4f704adcb8cbdfd08219806ca6600055901c0c29b91129dfe9d02ec8ec7cb019c869ed734828a9d0504f6d51cd7030200890021000944010186e39ada39e1b08201998ac3c5029896ddc913a0bad63383c19772c9ce990192acd4da08019ddf0ecc03020089010300810033000504010303060300080101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block12 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨149,1,false⟩],193,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 175 0x30302fbc989f303efa095a503819982ab01a58adcb73783c9bd0534ee09821f000a5b010cbffe9d0dbca8d108f397c70dfabdeb09b1ace1052fea08ca03021b000a5001020302000a6401030303eccbd8e5059ca1cdb903aeef9f9f05f48cc7e30486da99c9052fef08f1030200890000030328000814015e93dd012adb08d00303008900000e00081a01061201010300810400051001010100081001030303030600010400810a00190101000100
      (by decide) ⟨96, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block13 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨149,1,false⟩],169,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_106Block12 (.nil))
      14 221 0x7019401cf93b5c7018fc687c30cc5bbd9ed02e1d3bea505b087a6c10e97c990cf01e5ad8ceb0acceef6f908039b8817fc0302008931000801a8013cddedfad501cccda09d89149fa4d3c70197c4d0cbc301d997a6c7c10509d19829c30302008926000872010303050300076801055601030100065601064801050100070401060002000501010307a486c4ef0deba9c68b07b6f290a503f198979d09ced390d90cbdb0cdb7039a9bdaf30688f997d10802f09b17b80302008933000614010107020010160103030303010400810800080a0102030200110101000100
      (by decide) ⟨84, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block14 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨149,1,false⟩],159,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_106Block13 (.nil))
      10 474 0x30304848ac39d03f6a9e69d04e1afa58701a7b8ccdf0292be8bc90549eb09e80302008924000a01d50102c3828f069cf7db6bd6850289d2c908d8f0e30542e709aa030200890fcec4c5c301aaca8025000b310110e8fdb0f705019bf00ea10b000501de01e9de8cc90bc085f78d4df4d9c3018bd89e8b08eaf1f6af059a96ecc10cf9b0c4e509a8d5baf70803d3d118d92c000859012dadba89fd30dcd9a6b10f8f93adff32b4a8f4cb10e6e2fc990501c8b510950302008904fdb0cefb03c883828703a9e68ac904d6eadbc102edac9bcd04b8cde48302cf8fa48f049ab0ecc5080afaf32ae4030200895500060a010303050300056c010203000041f4d88b30ffd5ff2e96eafd28c594f925dca9f7055ef70b90030200894dc7ecb6bb01c3acb1d1c701b193c99de9018ce1f8b6ad7ac99082cf0522fc06e00302008901acd4a2a9028ae8b6f539c6e0e358f892a702c9cb99fd050598c41db8630005700109780140fbd5e50d96a1f415d3f1f726cf91fd2f8ce2800501a69b0efe0302008903c89195f302c6aaa08f0299ecd2b5019885dcd10292b7dae662f295f101dda494860283cdebc802fdffe9dd5bbd9ea201fc98f3f903cad398e15488a6d30d03f2d219fa030200890067000504010303060300080101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block15 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩],151,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_106Block11 (.cons rankEightThirdlatecomponent_106Block8 (.cons rankEightThirdlatecomponent_106Block6 (.nil))))
      21 128 0x303020008018c0122bef3d574f093df3399d3ec26fadbf55cb2a3f105018aad0df4030200891e00061601010102000a0601063a010303060064c2ef950295e3efd901aab5958b02ad89fcab02eeb4affb01c1dba1dd028385d5ad56acc78f0802b28f16bb0302008901030081380015010105040103030503000e0101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_106Block16 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨139,1,false⟩],199,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 123 0x30301fcf5f36ba9f4e101f98ec1eb0333a7099914000825010a57010284e7e5ef56f7f7a501ff8efa87032de408f7030200891700060a010740010738010103008104000628014f918af1028fdbd3d35ac99bf10328b008c90302008916000a1c0103030303060003030800060a010200008104001d0101000100
      (by decide) ⟨99, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block17 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨139,1,false⟩],175,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_106Block16 (.nil))
      14 427 0x303050004000803b50102030203020307cbbc98b10dfc9bfc9507c48481bb03f9a9acc309d4a3f8870cc1e19de9039c8bfdad0689c9a38f08038ad918a2030200893800063f016793ffb30187d1f8ff01f7dcc5b101b7ea90a903d7f1de9502a7f4dcdb04c7fcaac70397ffa98d0809a08d2a842d00084e0101070081040008018201010400810000060005010103089baaaf9b01b09984e702deb8e58909c6fddee105baf8a5cd0af59dbf8306e99885ef0ca3bd9fa50802f29417cf03020089330006420104d8b185f103b895be9504f2e6e2bb03c0fcdd8302e887daa704fbce81a904a2d8fecd01b69dd4ef0808d6bd28f52e001401a80101ff83969d01bcbd878301a6a5d7a50338d509ab0302008918000601860104808ce3039d85b104eeaedb0333a208f1030200890ed29df1f704f0dfa5fd01d09fe1ff0377d00dc8030200895f86cde50d96fe90990aa08ce1f706aca0a49f04b2aa85b303b5aef5fd01bbb8d7913ebdc7db0802e6f117c05900081d012ea4e2dfd90fb6f69ff325bd87a5f1030199e70fb10302008919000817010203000000000303030306000303060f00100101000100
      (by decide) ⟨87, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block18 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨139,1,false⟩],163,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_106Block17 (.nil))
      13 563 0x30320f799ed0afd88cf03d4adc5031ab105ee130006190101f6b8c5cf5292ecc501caa8eea7034f930a940302008917000a01cb0104aa88f10385c79b0181ed890347ce09d5030200891500052301052d0106f7ba97b50301a78b0ee1030200890791e4e8970599ffe0d302b0cca2dd08cf9298950bdeb592f105e5deda9f08f581d4fb02fcab9ca90803f5a319c93d00085f016acef3a3089ab3e723c4fbe147fddbd95a9a8bd563a8a3d375c4d3cf7ed2ebcd0801d6ea10de0302008904aaa7e8a503ffed98b901b8e2cdb70384d68fbf01aacf88933dcbc4bd03e3c68df102f6c2ca9b080bdfe92ca557001602a60114b291a110bdbeb30f96cdb90365e10b1000053e0156b487b8e559a999ecf71de388cefd0325be0613000501e701057b010b029a011bfd81d909a9d5f310e6a7eb0301b2960fc20302008903d3bfd4f726e086c257cda58f019beac6fd02d89df7d817e2fae001d496abbb02e8c2acc733f8ecff0298b3cda978968eed02dcd0ef972887afcf0d0496c21af057000546010504010303060002030303050900057e0105a09e95d90cfbfce8dd06e0a4d5f308bbe4afbb09a9c49c9f02a08c9cd1038dec89b50b8583f5e70803b8d118e92e000a36015283eb8b0390f0a59701f0d793f901f0b697f104b0a6c29d509d86d303908db0ff04b085c695080aa9f42aff2c0008380103030203050500052f01020300000303030302a9b2f5a102c0a3a3cd038f89bafb6ae18bef01b9c7a39d0504f2951dcb030200892a00130101000100
      (by decide) ⟨81, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block19 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨139,1,false⟩],151,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_106Block18 (.nil))
      11 386 0x30302000604010600030323fdb8d30bff92f122eb92bb031c8805fd1500080184012e97cd8d0fb2c4af01add5c59d0354980aad0302008916000a01ec0103e983af02e8b0d50482efa7034c9609ec03020089039cf4afe305f2b683a106e4a19f8b0301b1de0f85030200890dab9687a90ea592c0ed09b9a1fbe307fefbeeab0ee290ddcf03938ba9a109f6a098c50da7ead0970804959a1a875c000801800109868e92eb1dace2d1d9248efee6d30320d206b9030200890bbfb8c2eb0ef78cedeb03eabdc0f90cb08ec2c510d2f783ab01a3bf95d305c6a7d6b91998c884f70801e4c21187460006320102aaa5af9b7febb8e7048e8dc5c901cbe3c0a12acebdcd04da85cd8303b8f0caaf02e8a68985080cbfce2d912c00086201030302030505000559010203000013f6df8b06d29fd914efce8b036c9f0bde0302008952b5bca6db38d085cd8912f081ef830327f007900302008901be93ccf102d2cb8db501d5adb8f3039ce6edd7029fc999950505f5db1f88030200895400110101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block20 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨139,1,false⟩],141,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_106Block19 (.nil))
      11 352 0x3030203000501c4010601ca0108a59f9b06d5b689069093830301ca940fb81200076c01c9aeabd105b1f3e8b50aee9a819b0d93dcfea306e696c6e703cfb3ab890ca2bcdfcd098bd9c3ef0804debd1adf2d000a6a0104ea81d7e11689e9feed18f9e685af1ce4b68e871ed9de92b31fd4b294c921c9da98f522c4ae9b8b080283f511c12e0006320102b681c8b304ce81eaff67ab98915eb9a589039a8193f501f7e4a2fb04b3ac91e703918fa0ed080e9bb82eaa03020089300006019f01020305000400062e0100000303030302b285fdb142f1f1bd01fbfe9eb301aca29ab702e5aec7ad0506ddeb1ff12400086501020303a887c30102ce9713ed0303008900004ff8d0bb02bde2de8f02e5b4b5dd039aa1aac503b4d7e4f903c1f3829303dca9bcc703e9c4d9e10812a3a434c43f00061e010303098bb7de8b0383e7f4d904d9cf9ff3037ff780018afe030200891c0006080103030200070101000100
      (by decide) ⟨70, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block21 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨137,1,false⟩],199,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      17 130 0x30303c9a0cdc104e8c5f3c505838c8f9b05b898c6c705d2dee29d05348709a12000122e0104bf8da7a501f6bcc7d901bfd9e2b7529497f31bb1b2d1052eba08ff030200890000030324000701010a2a010300810303060051dae30128fb08d1030300891300081a0103030303060003030800060a010101008104001f0101000100
      (by decide) ⟨99, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block22 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨137,1,false⟩],181,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_106Block21 (.nil))
      12 473 0x30100067a019aeefe830c8bfaf0ef0188faaa8101b09ee299098498f4a505adee87ab0d81e899b709abbdacbd080390bb18b82d000a7b01020349d9f388c91fcb8cdf8d659e94d9830ac3d9caaf5096e1c4a50509b1b22aab03020089250008018a0106010007018201057e018100000300050101030ba5998ba106fddfa6c503e1ddd98b09bce68f930caaaaaa9706a0e4c1d9098ea8dcdd0384e2f49f0802f7c817e503020089330006420104ef94eae301afd1ebaf03a587bec10496f992b9028ff19485018cad94eb0485a6e7970381e2e7fd0808e6d8299b2e001401f3010196b982e304beb6ffa5048e8db2ad03adba98bd02fd90cbc50539bf09b41e0007460103000003abc88301b79eef05bbf4993d8aa504c1dfcf0511ab0595030200891f00062b01efd5fef5ad37cc9aa301bfbd84ce8f029effe0e88505348208f91a00065401038595b7f501a6e4cee90181dcbda737cc9aa312c488e10579b00dd503020089068fb0abdf06f4bde8bb0c85c5abf50df1b4e1ed07a784c6e90481ecb9a70cb88c8aa30992f3fce10802ec9017d64e0008270134cbe2bce326bcedc9a711c3f694a15798def4fd429fe7bff705019c860fbf0302008923000817010203000000000303030306000303060f000c0101000100
      (by decide) ⟨90, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block23 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨137,1,false⟩],165,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_106Block22 (.nil))
      12 291 0x10d8d9a92292c08305c89de32aefb3b00ea591900501b4e30fd0030200891c90f8ec03a7eb97b46ed2f9ff09b0a8a403d8cca7fe02a4c7cfce0282e6df8501cac5a3b601a8e4b2ed019dc48daa43c1e19238a1bbcf16c0cb860d049ea91b895f000546010801bf01067601057e010e99ccf0fb089dacadc70edea498a90db4b9b4810cdfc481ed04f4e1b2e3049fec80cf0bb5d99dc50803bf89198003020089320006730149f197b1038db1b89518d0b2bb04d2a786e304af91c8c701ddc6818901bab0c2ed03e8e6cc8f080abd9b2ba7030200893000060a010303050300052e0102030000030303030189c4ed833af8f7ef02d9e4e2f113d2fda502b2bee8a70504fba71de70302008929000a1501030305030005040103030603000c0101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_106Block24 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨137,1,false⟩],153,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_106Block23 (.nil))
      13 844 0x32d5cb011cbc068208000503b9018eb1c18901fde6cf8f0184e5eb8303d89e89b902df9da5ad0555b50ab61d000f03b901f0d5a505e5d3f10886e68701f79bfb0498ae91054da409f50302008913e9f0b94acab7fd25b9b1d331ceec9b37d9c9bf0cbde5f112c8c39543ef84870801b4aa0f9342000504c60190a39beb05d0a5f3f70185b6b3f904f7aca6d106f0a79ffd2cbce6d302a5b7dfff0ae29d92d508049cfe1a9f2c0008018a0110c0b6bec12183f3f7b505c09294eb29a5d2d3ef0de1f0f1a505218f06bf03020089208dfbe7f108e196969b2285e48adf20dfc989f90ecbcfbbbb1782bee2a704eec593e90da5b4bad50801e7ed119750000701df01c680cd8104d4ef91c56cd5c4ab048cb68ed3039ca5cbb7249cc1b904b48dcefd01bc84c4ff080cd6fb2dbb2b001603bd012efae2a32fdb94ad3ac8b7e50ff3dc8f1ae0ffc7056de90be90302008977d8a0c0810189c0c7d08527f2e095ab2deaed9ad70195b0e1dadd0528bb07960302008901b789edcb028fa3fbdf02e8fbe3895ab6d3f501b48ebb9f050680e21fa45f000e03be0134d2f7011ae205f40303008903e2c8a88504a7d898a902ea8491c304caa090bb038ccc89d50550a60a9e030200892e000702920105028a011fcf80eef13089b8e7c50ac580a4fb01b1919aa7f7018bcce1e5ad05189c05cf200006250138e6e69bc3028af4a7f4af0b0005290158fc8da6e57bfeadcaf70548d409de0f000657011d80f29fc716a5aec9c309d5d0dfed12f7ccdec106a7eef4eb0501a9c40eef0302008908ffb7c6d503edbcb0c9088082bbc708c39ad0ef01a4bee5c30cd5e0dbed05b784f0c101e7d6faeb0803fccc19e1510008640175dffaf132bbb4d501d697f38b52ce87b310e991c701f6aac5e901b4c5cffd0193d395870801d9fc10ee2a0005018501989ed4bf03c1a08ffb01888a9c9504bbef988d0195e085a90282d9a4a703dccbe2a304c9c581a1080bf5e42cce030200893100060a010303050300056d01020300001ad8aab73b94e9af08f2e3bd29feff813ac58ce305679f0bcd030200893ed7fafb9f01cdeab2befb5abf92e5f544ce90eaa901a288aec7e305268407850302008903abc2839d01f7bfa18902a4bcf5d702feb89ef303abb5f3c10505d2de1eda030200896800110101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block25 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨137,1,false⟩],141,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_106Block24 (.nil))
      11 365 0x30302000501c5010702e40107a8d7a11a9cd3c502b89d8b08def1970bf29b9d0501cd8e0fc71a000634010cadeffbe307b8a98dcf048fa5a9a104d8e5c7b90cbdedccc501afe1e38b0994e9e8970d87adeadd0804e7aa1af80302008932000602840116e4f9c3f704e1f0cff91ef88dfee107bdcce3c70da198a48521d3ea92af04b5ddb6d718e8afa581080287db11d12e000801a10150a2b8eee9648ef6f9ad01b48befd1a36e8595fecf01be828ed6c5050eb6802ed52100053a01070a01030305000400062e010601990102ddf690e30195fbe2cf03a0cac49131fecbc502bccdad870506eab6208f1e00086701020302030400067101038fe6b1d102fffcefdb03d083d68f0395b1a6c57ffefac903e5b88cf901d085e0fd45accaff0812c5b734f52c00062901030305bcbe9df11895e880d512e6a69cfb0887a2d5c702d7e0f1ed050181e687018bff0302008900002900060601000000000303030306000303060d00060101000100
      (by decide) ⟨70, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block26 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩],139,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_106Block20 (.cons rankEightThirdlatecomponent_106Block15 (.cons rankEightThirdlatecomponent_106Block14 (.nil))))
      14 435 0x30303030600030306002da3b3011a9705e30303008901def7b0bb02948f86c3029cfdd4ef02aedaf1c702b7c9bff3054ec50a33000502fc010a02870105dab48105dffc9509cea9db05e2e09f09d18de505478709c103020089239c91fbfd1ecacafa9117e4d6deff0a98eea8db03b2fa8dc90501a5e70ec30302008904a4bff7f70ab4c983b30bb79feffd0ce5beabb50dbccdc9910de89597ff0ebfa4b5db0eeaec84c90803f1b519956e000801890146cde787bd2caf8c99a917c4cd82bf50cfeeefd33be5afd8e9051eba069d030200891ccad38fdd20a0facdd91599b98ed1128fff99a3228c8eacd70788bdda9b1784ccedcf1f82d4b7a90801d59610bc50000631017bd1dbc503fe91f39901fec6b9b702d4b8a29f02ffb196d354ece8bd7fe5dcf103d5a2ffbb080bd4a02bcb030200892f00060a010303050300056e01020300002ec9ebf909fbd7e73e95e28f1ad2bcab08f0e9b90564fd0bab030200890195fbb0d8a540a2cbdcd901c3e09d88f715b6999ef30198f3eacb9105259906f10302008902fedc96cf01e4a5f2c30295c5d1bd02f8858fb103a9a4eeab0505c2ed1e80030200896900150101000100
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block27 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨131,1,false⟩],201,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      17 122 0x30305e9f797e705ea8eeec301f8d2b2cd05ea9ad9f101f8de9dfb0530ca0999030200892400060a010e4a0101030081040006320101be93e29551bfaa8902cda0f09b1b958e830296f6d495052aec08ea03020089000022000a18010303060003030600080a01081001030306000104008108001d0101000100
      (by decide) ⟨100, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block28 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨131,1,false⟩],183,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_106Block27 (.nil))
      12 432 0x5010103020301e601d1008202ca9dd4fbe304e58e8489cf02ca9384d9a103a8b8bf88c5018dbdbfd897050388e218aa2d000639010602ca0102dce68ee90195be86ad049ef8bae303abc4dacb31ea828f01b4fdbea103bba4b6c504beb7f2d708099aa62a932d000801b10101070081040006028501050281018100000303019abf88b103c8b7e8c5029790bdd704dfb498cf03ae8cede1053c9009cf23000a02880108b6b08b08fbd2a702e7bad902fec68d09a9e98f0536b309930302008912b4aeeddf02a7e9f4bb2095d4b5f50de4db84e904cc9eaca3057ef70dfd0302008907b79add9d0185a4cfb10cbdbe91df02dcdb8bc705acd1bebb0e94f4cdf501e49b94e90accbea4a30802fce6189a6d0008580134e8beff91358fcd95d535968fc48b35a394a0f735a9d6cfad0501a3990fec0302008903dac1c9b704b98adff302f3c188dd6c89bf9504e8afab9104a6c1b8df03a2e5d3fb02e0f7e1c90808f6b429f703020089540008430102030000000003030800060401060003037ae2d4ab02e2ab86c70293cc93a9768eaced27afb9cf0536b809bc03020089000003030000030000812d00110101000100
      (by decide) ⟨91, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block29 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨131,1,false⟩],165,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_106Block28 (.nil))
      15 450 0xfe2c29947a6bef305a0ebb335f1bed74e99e8a9051b800685030200890203000001f1ef94fc3c8af6d760dfd598039bf8a7961483d29d01f986eebb02e28f89e502ebc8bcca03d4d0d7f401acaaebc0029eecb9cf03e7c3bdbe5fcee8c50d04b7941bd7640006450103030603000601d6010901da0108c6bdc4f10a8c9882d507ed84bafb04ee95868303aeddabc702cf81bea9018fc9e3ed2fedf6cf0803d3c619c82d00085001459c809545b7feb554f8b6af1792d4e726d38ce10501c8b010de030200897e8ff2d33686e7ff01ffb0c191048be88da91282a2d5559095db01dbabfbe7029eb9eeed080afad22ca44800063901060e010501000801c001064301f9b0c8e903a2e9e78d0293e1e29b03b7c6b69f02a8beb1ad050598b41ebd030200892200060101064b01050100050401030306000203030305000303030302e4b0c4890198ddf8cd05f7809083029ef8bccb32f4d2ef06fd9ad481059196eaa50bdbbcebb70803a2e718ff3b000a36010388e8fefb01a8acffc70182f8aaa903fbddeec1388effed03d6a999a312daaacf03b0f4c4850809e8b52ba6030200890000000003030203063900050f01020300000303010300810a00150101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block30 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨131,1,false⟩,⟨157,1,false⟩],159,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      9 541 0x303018888819b1d9e92a72dadab894dcbdccd5ddaf5af051c8706941c0009029b01a08c9102c1e3b4c501bcbcd4ff03de8588df02d8dea9990557980ad50302008920000603d90106028f0108e0f9b7088ed7e309da8add02da9da104a5d09b0550e90a92030200892fc9a4ab56bcbbf70fede1b94bf3a5d13bd4f5bd05a4cb9351c8bfbf1b9895950801bccb0fbf0302008902a7e0b5f90ded8085fd04cf8081ff0304b5e21aeb03035e0006018a0112e9f0b4a30888e7848f239f8ce4b102d8a2ac851deec88ca70522d106d20302008914e0889ef308f2a88d9f1ea192f2b50c8880feb502fbb884b521b6ebe3cb18aaa2e9cb13e3feaccb0801f2bc11c95000063201019ba4a7c302d4ebd88f02898cd2e102f9b9919971cec88502adda8beb25efc2d701e1fb86bd080da1a62ebe2c0008018c0109fffefff2d307c8a6be9fa106e0b3d383bb0326ef07841700054c01030500030006690100001d86a78f2fd181bb1e9ab9b938f6aed127bfe6cf0572ed0c8c030200891efc97d6e35fddf3b68f018acc9db7a11ff4d192854ae2fb9397052aa807ab0302008903a5c8f8c901b4d68f8d018cc2fdc33c9cdaaf1489c8e50506a3fd1fff5f00085501020307cbd0bb05bdb8b707dcf8d904b6acb506d5ecd70502b7df13f61c0006310130dacabf02f7a1cf8501b5cefbcf01fe97d1fb02a2bbfd913cc4fec560e9a9db02eb84d3bd0811869e34db030200892f00050101000303000000000700
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block31 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨131,1,false⟩],151,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_106Block30 (.cons rankEightThirdlatecomponent_106Block29 (.nil)))
      13 494 0x30302000604010600030301aed4ffe501c3caae990180d2baf701ce8585b3018b8d9291051bff068522000801a80103f1878bd7049ef3e4f301a5d7d99d04b5ea91c101bcce85eb0553fd0abb1e0006018201030302000602a90106a3dc8908dd8bcd028bf48309f9e3af03a8cbe5054bfd09fa03020089058692d50ff0f5c941da85c7048bc6ef45a8a6c335f4d6ed178db7c107d9e7eb0801b1a50f9a430005028501cf9ab5ff078ff6d7db0ac5be84d50ca2d4cd02affcf2c903c1ea81c705e5c49fc306f7b1aec1080493f11aab2c0008018c0157b0eb928d32aaf3f9c11d90a3dbaf4cf4edbbab37da9d9d990520c806c20302008919c9959ce119fbc198b308c38789cb08ce9f88cf08d3eb88911a97bd95fd1a9d8995bf08df8387950801e3f9119f500006340102ce8e9edd03fcf4dff1049a85eadf02ebc6dea704d4a880bb0388d7e99504f1b98ba903a5e8f483080cbbd52dd02e0008018b0109cbfa98aebd07cbc2fdd8df0ba8a09585b50324c506f3030200890303051e00056901020300003c85d68922eebd851481f283369d858727b0ba85056bfd0bef0302008901acf398829d4a8ce5dcb139d18880df18d9ccc9bb089deeede90527e3079a0302008945a7b6c75dfd809b02c385d0dd02cba293f96eb686d30505f3eb1fb3030200896400130101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_106Block32 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨131,1,false⟩],141,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_106Block31 (.nil))
      11 380 0x30302000501d201055f01020301d101b0008216c5fce318b1aacf108da3a119a781c51182fa970501d6c00ff4220006330104e5b0b5a90286f096ed06ccd5b5e307d49790ab57d087cf0c99fcafa1059db5a6c501df91e297080583c21bc62d000a6b011594b7eff10e88fffd8f12dcdad9ad18f6fea9d51c849091e91dcad985f320d7eaee87229eb3e291080293e512842e000701b201fed7e49b04ed94c08704aa9eacc901fbd5cd8103a4b285cd01b8dfb9c302e1bbf28f75e9a685080f8ac72fdc2c00063901060e0105000200062f0100000303030301eef088d102e7bbf09501e5cca29303a3e1e3f702a1f295f5050792bc20ec2500087501020304bbcfe70102e2cb14b90303008900001c81e79d02a7c28cb901aedc859902d8b5c18d03ada29f8701dfcfb9ed02b4bc97e766e9b2cd0813b292368e3e00062f01020301b801a6008218aac0c4d314eeedfaff109daaedf106faa4d3d502a8e1c6c7050187df80018f95030200892d0006080103030200070101000100
      (by decide) ⟨70, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block33 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨131,1,false⟩,⟨137,1,false⟩],139,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      9 376 0x30302000501d5010702f901020301f701b8008218f2f3e719b2a6e308a6a6cd19d280a108c6808b0501fdb710cb220006340104d58194b506a4ce95a90bc7b5cee70dcafaa28f078cb4d5e303ed91efcd0caf9c8fa1098ff9a98b0805f8a71cdd2e000a6b0111f3b4c7e520d79ed7bb1da7ccaadb18e88999db16c8a7d19b15b8b6ecfb1398d5a4bb1288e4c09b0802c5ec12e72e0006330103b7c8969f04aa8dc9fb02e7edf7d564eeb4cd04e3b0a3e904a2d0b38703a190d1c302e0b0e0e10811e8f531e22d00063c01080e010632010000030303030500030310e3f8ad02c8c7adb902b1c4bbff0283bed98b01ecbbe7d10508b8b722a02800087001020306ab82ab0103a2f815aa0303008900000203028001b4008203030303061f00054d011491e3db9d04ff94d9f117d88886df0a93baa7bb03b193b7e905019cda0d8503020089169996c49710bcae9ed30fc29ceddd0dcdfa8bf10cd3e8dafb0501a0b0a50195a7030200894800050101000303000000000700
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block34 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩],133,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_106Block26 (.cons rankEightThirdlatecomponent_106Block25 (.nil)))
      12 328 0x3030203000501ce010801c40118da81ff19fda5db089e80d51acef7c908efd2c30501dee8108d03021c000501e801a1f8dcbd02d7e3dbd135fdc9bf07b3fff9a70af381919b059299e79508d19aff8902f0b3d58308059cba1bf22c000a6b0107c6c88ca3179f9ab9f719edfdc1c50680c6e3c91f8bc3d0e108cfa9eb9721daa6d8af0b9e8cf2e508029ebd12a12e0006330104bfb5d99702d284faf301bfe79ddd01d295bcb5049badb4913ff7df9f03898fd6fb04addbd2e9080fd5af30a8030200893100067c01020306000400062c0100000303030377b293f573b8bac102d3dec59702d2b5fcdb70e7a9c90507b5f421a00302240006440102030583a7e70102f0aa14da0c00061b0101a6ff9ac902e38a909503c18fcafb031492ab36e41500061501020302f0beb5f301018d80ae0190f903030089130006080103030200090101000100
      (by decide) ⟨66, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block35 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨127,1,false⟩],213,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      18 200 0x203028a9fd4e758dff1cd018ae7f5ef032eca098b15000645010203020012590102e893ccc5098bdf8af97886c49708bbdaddbf0383f583d3288296dd0da3bc89f10ac7c99cfb082c9808fc2b00061801599db9cf438c84c53bdbc897030184ca0fc412000b340105550103030600020303ca99a3d702b9b3ae930198dde19d058ace9fb103e9f8d2bb0528f808e303022600081f01052701849dc30295aeaf029df6e50374f90f92030300891400061601030306000105000708010203008104001d0101000100
      (by decide) ⟨106, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block36 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨127,1,false⟩],193,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_106Block35 (.nil))
      12 502 0x20304d6e8b1f906b89e8bfd06dde785d3078ff2fd9b07a8f8f8ff07b5bbf6f107cec1f2d507db84f0c7083e8209e22f000618011de2f1eb09f6a5f922e880d30301ba8710f6120006018d0109a9d0cf0eb0fceb1babedc520c0dabd10f4d2f9098ecf971defc3d31689bff108388e09a50302008916c1b2d6e32a8da980cf2dafa7b2a131dccff4b933f3a495c534fecea68b3795a2c79738a0ccd7dd080182f70e99030200892bc59ca90d80f4b1ed0ec1dee302f6e8d5ab04aafc90cf058585eea106b999a9c50793a38797080388e618cb0187000801cc015cc293dded01d9839a8ac101ede3b0bccf0289b8f8ffb70297a3dda0eb029e998fb1c502ac83f3d2f902b2f9a5e3d30801a8ab108c0302008903aadfaee303c997a4af0198b2b6e503099ab22acb03035000067601010400810400067201056e018100000303030306000303060001c9a2c7019ae4c30183c5c103389409cf030300895ef5f4fd60ccc6ff40d6e7d50301a8bd10d53400062b01139d9df902f1c5fd06b4b4d30b8dc89b0dba91ff0ed0b6f110fd80d51293a5c70832e70993250008580106060100000000020307e9e5e1c303adabceaf02cdf7a0c10cf6809cd9018f8ec4e50c96cbeeeb2fda96f70bb797c0fd08328e09ac320006180133f2e2c95693dbc361c9aec1030196ac1097030200891600130101000100
      (by decide) ⟨96, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block37 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨127,1,false⟩],175,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_106Block36 (.nil))
      13 596 0x2d2edbf1dd0fa9526d0a9870301a29e0f920302008945a1a9984db8ceae5095dae00303e6da1a9d280005240105040103030600020301fbe1ecf50285b5c6a701aff1d38d03449a0a8b030200891e000601bf0103b6dfb304b1fd9101bba9db033ddb09cc030200890ecbb4d7f709f88687fd0dbb95d7ff03018fff0ed42a000502a3019f93f3e5059fdd8a9907b5a19ff726f1ca9f0be0a9cbb302bcb5dffd0df5ede19104d1f9f5db0803afff19b12c00084e01078fc98a99109ee9d7b32192f0c5910301b99210cf1500057001ecf09d8f03aed5af8b04a4a6bfc5419184dd018fc78fd901b6e29597028598a09302acb3a5d1080a8ffe2bfc2c000801d60103030203000b02ad01149be6bb06decce9029fc4a30357d90bb8030200892981a1e88f4b89d1988556b78bd2d70320a706f80302008902032f000501010701f0015cfbfb8703fbfbe78301f9b99ead0383e3ed810181a1a4ab053ffc09e91d000668010303000006f7dfad0139f009ab0303008903cbe1c09d1ca7b0d2b11a9795eadf15f6e09bbb13e6c5b3e9050187850ea20302008907aaf99cd705a4e3f7930cb9b2fc9d0bff91e5d50be2819ab1049390fedf03f680b3bb0ba7e083e90803959118db62000857012a99d9f7934cccff8ebf0e88c8d2b15de6d1da951fa29b9e870501add01097030200897ffbf28503ffffb3d903d5aab19701c78de89f038080ac93019cb8e5dd02d5aba9d171e3e39b0809bfb42ae7030200895300060a0103030603000526010203000021a2f58922fecdcd3bbae78323ecb9ef3ca8d3a505529f0b91030200892100110101000100
      (by decide) ⟨87, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block38 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨127,1,false⟩,⟨163,1,false⟩],165,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      8 543 0x70a6894c9ccd019cc2ef031cf0069103030089039399fdf301ace6c89f09e5ffc8d103c8b38be939ccedb50c81cc8c9b08f2e5ede707abb2decd0856d00ad03f000601ac010bbc829f03e9abb51bf48be703259006fa11000603ca0108c902a2008206000803c20107e9a8a50c90fcd90cecf5b71886d3df0ea4e6f318e2ccbd0f80dfd119bec59b084eb00a8e03020089568edf81179884a55cdcf4ab19b28bb327ded6b75ef6fbb90d9fc7bd44b7ecbf0801b6f00fb90302008904a2b89a830cc687fcef01b692de8106ccb69a990997c7f8a50abd90e7ab0d88a2c5b70eadebb4bd0804a4d11ae0030200890185000601ca0101ec01c500826facceef01a4e09c8b01add3bea501b9c2c19d01bfba82d901c2b5e3b701c8ada4f301cba985d10801eb9011c1330006330102f1eabc8904e7d3aeed04a5f9f4c301f9828beb03a2c6ffef01b7a8d1c102e0edc5c575cf9797080cedf52e2c000c37019a9eb68b04f2dddcd909fa9bdef30364e20bbb030200896df3c4d2cd24d196f0ef0c9b87d0a50305c1b21eab2c00081f01030302ffb3fa9b15a68dfe891bb381aa830326c9e150a1030200891b0008710102030000278288dd2ba3f6f10d80d89f019ec78087018aafc0fb0180a3e1b56c8ca2a96280c2e3086fb00c86030200890393aed183a959efcfbced0489e3f4ebe30181ac868aab01dfcfb289cf04b1a0abb9a14ac590d8c5039c968a889708298407a80302008902036900090101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block39 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨127,1,false⟩,⟨157,1,false⟩],159,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      8 701 0x203000002bba5ffcd08a3d5f7a1099fddf5ef0ac5939ed70b97edf38b0bc19b9da50c93f5f1d90cbda39bf30856e80aea31000801ae0149e6c5a14bf5af8b19a78fd90327be078b11000603c6010ec602ac0082020300000a000504d70198f69b0d99cfe71491aa891db0f7e104b39acd06db8e830baaf4ef0dd2e8a50853af0aa6030200895991cfbf2699eb9b5bb2889526f9fe8d0cddf9895c929b8741f6968334e893c10801c2c30fde030200890db59ffbbd01bb9bbad10ebceac6bf0be8e9c6a70abee9869b09e9e8e69508bfe8a68907eae886830804c7ca1ba1030200890184000601c70101fc01c9008207aabad1789693b546db909b04e1e1a301b0cbffe701a08dd4897f90fccd6ed2d0ef0801fa8d11ec2e0006340104b3aac1b70195ffd9d301bbe3c0bd01ee939ef50287ab8e910293f785df02ad8ef4fb02b9daecc9080dd6e02f9b2e000a380102eda1dbb504faf5e3e701d3d1f6cd036b980bd70302008901a9e4acfff37fd5b8b2d12ac792e69b0305eea91ef40302008932000602b401059f90bfa501dfdaeab714f0f0a3bd032984a251e415000601cf0106029101020300005b91d7e340d2e8cf5a8ae4a104cbd0b9018cfadbc51e83cc8b01a6b2d79737bbc7dd0876bc0ca42b00053701d5d9c3f5970382aa819dd371f396d1dd7be8cef7950180e3ab89f1039b8fcdfb9f03a08aaa8dfb018ad8e3afa9082bd207ba3200052d010501ab0107ead9cdbbcf04d6fef6b1ff08e490a7b0cd07ddc7b582dd02c9ed91d69f0511dc04e003020089020308aa97ce9f13c7faecfb0c8dbefbb50bbefbc5ad1996ecbca90484bfd3e711dcb0cae318c8a986a10802c1c8149e5700063c0102cd84d8f5d9029cbe8d88dd0294b2ab8bf303aefe8b9fbb02849ae7929f03a6f2a9a2d101fc8f8595b5039ee6c7a5e70811cafc35c50302008900000000010700814200050101000303000000000700
      (by decide) ⟨79, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_106Block40 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨127,1,false⟩],151,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_106Block39 (.cons rankEightThirdlatecomponent_106Block38 (.cons rankEightThirdlatecomponent_106Block37 (.nil))))
      17 489 0x30302000801870101de8aae810184ddaee501f9a2b8ab01e5b4f1b301dbbe8df7538bbdb94994d9fd01c7d0c6ff081bed06912b000803af010382b9aec301c383b0d5019aca92ce03cc918583038ca9db8901ddd6f68a019defcc9002feebfbdc02bf84d1e203cfb6bec57fced3f4029080c0d701d09996dd0d04c9831c8f4600052d0105040103030600020370e9a3bd0383defed103b1c7f8bf048d99ec9b04bb82e689054c920aa82300067801030300000aebadab0699a7b70aedecb909a7eabd038da3bf0544f209e80302008905e2f9d38f1fcaeb91ab18c8b6f1850ac3ceb0b903c19a90930501a0e00eff0302008904e6e2c5ad0ce3acb48101ccf6978f01daa8b1f709a1a9b5ab05c4c281850d8bc384b909aedbd0930803e2a219fc72000852011ebd9de11aa8f3e90a94b4cb46d287cb36bdc8ad0501ced811801a0005019a01eef9e8e741eaeac37aa8cdcd01c5d0a78501eba493e101fe8e8a8f02a3e1f6eb02b6cbed99080ba6e82cfd03020089000000001181ae8a90890bd1cfdfe88303f0c59ff88103198b05f6030200890303065100054a0102030000158181f337fbf99f32eb8ad128c9adb523b8bee70561f30bd9030200895be2818ae709fce7bde31ecbab83cd47e8b28fa15cb6f5d58b052488078d03020089020345001b0101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block41 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨127,1,false⟩],141,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_106Block40 (.nil))
      11 474 0x2a8aab011d9206b508000502e10185cdd69503a6fdd3890381f08c8702b7d4fe830292c7b7810557b70b8f1d001201df0106c1e087015ee90ac9030300890303429aeed7479a9d931688fa9d06c38bd549d9f4b120abc8df18c8d1bb3a9485e90801dda110933500063301079884b88577f6bfb907b2f1b6d706818ae2ff05a897b9930cbc85da9d0be392b0b103f6b0e5bb080597e41bfd2d000a01fc0154d9b7b90785abbd60c08f934f9f9adb46cee0bf01a8d9feb101a089c49535adec8708029cbd12a8280006330103eabec98f03e4c08b8b01a3bfc38502f7c0b3dd01a1c083d936bfebd703e0c18cb302f5c0f4b1080fc7ae30bb030200893100060a0103030603000501c8010203000028cf83ef010186e00ccd0303008952dcc9ecef23b9fb8a8b1bc9c3a4a50be8d3d8d903f89bf2f30531d207d3030200890203360006530107ebfebf09ebba9b0aeb98890302ede114e20303008901aeb7fecb8101d8c1e6ada53a92d4eeab01b1e0838eb301edc6da9eb713b0f1cfb94f97c8dfbd02e59488bebf081480a936fa030200894d00063c0122a4d1a5872d87ccb9832385f4acad15d8fef0e50f82c493810bd7a6e48f0580ec86ab01d5ced7b908018c829f0191b303020089340006080103030200070101000100
      (by decide) ⟨70, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block42 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨127,1,false⟩,⟨137,1,false⟩],139,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 533 0x2030186b2e3b139cccf9502e6eabcbb1399c58702c0b7b2ad0551c90bcc1e001201e10105ec95bb0170840b830303008903033fe6e3cb2686cad715a2a19949ebc9f13ed3ae9d3987a0b32def84df28a2f6f50801f3ef10ec3500093601fdf9e2e10891d6b4850baab393cb0acb9499d302db9ce6d70de3f0f99905f3f9c69d01fbfdecdf080690a01d970302008931000601c7017783ac853381b7b96bf8e0d72fa8c8ff1180bd93689ff29d49f7e6b101a1979bbb0802d08d138d2700063301038dfcd9c30498a48baf02d9ffb8e102b1cf909904ddb7e4a573aabdcb039f9391d704b587bbdd0812b0e132c5030200893100060a0103030603000502920102030000089bae9a88a50db2d89b94d9128cebcc9db704bbc88986f30995dbba8fd10508b003822700082801019cd7c6ea835ab78ab8ef349d97ce81018ae4a6c8a564cab3ddb7053ad307fd03020089020326000601ba0105b1b9930c839ebf04818a950303b09115d40303008902a6ded5bead028c899df18103ad818cde8f02b8ea85d0f701fedec28aab03d9e1f4be85039fd6b0f7b9018ac7bafd930817d0fd39a84c000862011ee69e852bc8a49921f18df714fcf09f0ec2e1b30ba5d9fd04ebcb9101cec3db0801a6dd0dba0302008916e7c0c2bb3cb191e18707cd95c0e9088aa6a0c12bdfb4c0ad1a93b5e0a33de8c4808f2c9cc5a0850801a5b6ec0197d1030200895e00050101000303000000000700
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block43 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨127,1,false⟩,⟨131,1,false⟩],133,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 543 0x20301aed19693038cd6e7bf3a9b87b1029ab59b95038ac2a5870550dc0bed0302008923000601f1010303060300067501cadeb1016da60ba303030089030318fad8e135c3a6853aa4ddcb40d1a7d343e7ccd745b2df9948c9849d4a9496df0801ff85119d34000836010abbd6cea30af5a2e28f03bec7c4e10dcbe382f903d1e0f685069587e5cb0b9bd5c4d70ddefcb49d0805fd901dec2e000c0381017af5848f6f98daab28fcac8553f0bcfd69aac5b90dd48ed7238e979301949ed6b10802c7f413c4030200892b0005019801acb486c15c9689c501f487f3b703139cc233d8030315000802b20105d492c683e908defc95d1a302f4fedcc5e103399507e9030200890303061e0005028e01020300000fc2b8f7faef108cbd9be08b0cc2cc87aea505aee9decad901e4f8ca98f30508f2038a27000826010187fe9c8943a191d0cd68a2d4f48316b5db9aef3bb79ebea5053e9e089403020089020324000601b80105baefb90c87a3bd0482b6bf0303cac316930303008914b39fe5874fcfb7fb8301ac979886ad01829bb5b0e502e5a6d89d8101dee395bc8f03c1eeb8a8ab02bbaaf5c7b9081989da3ace4a000862010c99a5ef37eb86ab0488b7a51dc1889d2a9db0d930cbc4f73da7edb343d681d10801b0f40de1030200891da1c2b5b13f9392c99521afc4dcbb28f3ba8bc32cd5b4e3870b8fec9ee90ef1e6f6ad3499aa928f0801afc3fc019b89030200895e00050101000303000000000700
      (by decide) ⟨66, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block44 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨127,1,false⟩],129,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_106Block43 (.cons rankEightThirdlatecomponent_106Block42 (.cons rankEightThirdlatecomponent_106Block41 (.nil))))
      14 469 0x20363e0b4cb01a9e4e0997ceec7b303559f0bc10302008918000501dc010901d20178fb8d02e88eaf7884e50367810af90f000502e301030c99b4c90ff7db8d1d86b1c315c6da8b37a3deaf22d5b0c144b2b4e52fe486f70801f0ae10dd27000634010dc4aee9db0c9dc8c9a70ec1efc0c902c6fe9ea10489edc38d04eba595c306ae94baaf078fcc8ce50805d18b1cfc030230000851015f9b97a7019deb84a301a8a3818d01b698a7c501bd92fae101c0d0a4af01c7caf7cb01cb88a1990802b58512fb2d000601af0103aae2ebc95bbcb4ed01f3ea81ef0310f3a3329703030089180006420102030603000501dd010203000003ffbb8508f1edd7128a839d030192b10d86030200892dacbfd8b126ddeebdbb3c92d7a9e90335f707f603020089020334000601a6010a99f0e107cea08511d3bed703038dab15c00303008902f18399a1df02abf4a8d2bb7b8188b5f502ffa4b0bded0289acf0aae901ceb190a1a758b9d08ea31dbdf084e10815ddad38f3490008510108a0f9bce70a9181dbcd0788d7ecef030199a60dad0302008903cfb6829915e5e3d39d18e9c0cbb31ceebcc0fb1ef0fabbdf1ff299b99121f4d7b3f522f5f6b1a70801988dbf0196c5030200894d00060801030302000d0101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block45 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨113,2,true⟩],165,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      28 534 0x30303030600259dd1d82f9adf8430efcbf63499a5da35ee92cc052b9507e2030200890203000064a7edbd4eb4ca9b0183b3d3cc6dc0b0aa6699f9f4018baae3bf018484ad892be6c6c424c0908e6e9189e70eccecec589de6c550f7b08f0d078ac823cd64000a01f60116dfe6dc07caccf40ad9cca303028ed7148c120005039b01b4accfcc01998eaea901a3b5c7d2018897a6af3384e4e30181b2af902c9fedc436bcc2c601c5c3a4bb1181cca101aaa5839801d9fccebf0184ea8cf30d06ac872241000732010983a7fb0101fded13c8030300892eebc184932cc388e8df22d0cdfc910eebd8a2f504f99db6a7056ce50ce72c00066101000001a2d99ffe5fee9ac50199f4c4dd0301f69013bb0303008937d0abdc01dba1e4fd019f95d9ff5ecdefdf01e19c8ed50982faf1018bd199e701818fd4c01fc4cff54b89afc701c39689960ac1c5a7018d8fe49d0d05e2b021da5b000a7d0128f8ddeb7da8a0e7018bb096d1019e90898901a7c082a501ac97fef301b5c7f88f01ba9ff4dd0801deee13952c00062f0101c1cf94d96fc4e9d340c586f344c1bab101aab9e6ed15c1d7d17bba848d01aeb69aab0801c6f012ce29000618011ad081a712f7bbbd1ab6df9f0301b8ee128d0302008916000c0a0103030600040006340101b69ca9c40cf2d0e60188e799d701e1fa99d8019cb787f879d5bf883492ada811b0e4b80803d08c1e9503020089010300813200350101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block46 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨113,1,false⟩],115,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_106Block45 (.nil))
      19 639 0x629caf9118ed8ab548fcd19b38d5d7a330c29aa768e59e8960d1e18d209ba0af0850ad09882500096701d9c0a0da01da9bc38301dff5d5cb01e0d0f7f448dec18101afb6d4f517c49e8201e2e2deef4af0a7fc189fc0ab4bcbcaa518fae2d465a1cfa20d0d97b629c7030241000502d501a4decf07aafff5018c9fc51e8dc2ab17eee1fb054abe08f618000901c601a7a7f0ef6ec2a6c170c89ad337e2d0a501bcfca4c1018adbc4d32bdbf5ae71cb94dc12cbc5b701d78fcec101bdff9eca019eaa84933faab4ee0d0c9ca128f53f000603a90121dfa8f40ebb91c40b9fe2fc04e985ec01cdd7a405469908dd1900085f0166e7aaa332a897e956e1cb9b22a2b8e110e2dda34bcab7d93a8adc9b68fea4f457bec9b605cbc9e122ffb6fc01b5a5dae801a3e5ffaa0d01d2cd0f8f03020089030342000502de01ede3cf07c9a0e30f8cb4dd0340c608d5100008460101c3c2f1b87fc1f0f87781e0f03380e0b02ac0d0a81180a090060acbc027dc1f0006490113ce8ce623aca89a16a0aded2b9bb5f41e8fbbc7053bb508af1900085c0127fbf7df01b8e7fd8701caf5bddc77c89fc30189d5e09801bffea2970609dfe326ae2200065b01030303030600519f8d9c22e8e18c7eb4868e63c4ca9f0bcdcb842a91acda6798f0860185dcd1dc08349e089303022e0006400121c98ea865a29ba06dddacef01b1b6b9e701b9f1cbb601d3a380a30608c98225b003030089000061b6ed9955f8a4b95099808903318e0880030300890203000058a280a4018082d49501d9eecfdc1db6808c2ad69c8725a4a5ac32c4c1a70194d7fbdf01a1f897da5aa5959801c9d8ebcb018285e989018fa685840d0887a924d7030200890185001d0101050401030305000400
      (by decide) ⟨57, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block47 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨109,1,false⟩],241,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      19 207 0x1e1f2ddeb018494ede101f0a28ebd01d182e98f45d6a385050f9105b9030200890fd2d09bd106daa2b0b50ae1b692f10acfdfe1eb029e8bbae70ed6f3c4a706a59f9da3028cb589e1082db509b74e000618014af1c9b118fb98bb4beef799030188a110ac1200065c010e240153f4fb0128d309910303008903030e000d3e0105080103030600010300810203060051c0ae9b01edfcdddd1b95ba8901ae8a8ec501f7c4b8e30523a608e6030200892c000608010303000004000508010101000608010104008104001f0101000100
      (by decide) ⟨120, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_106Block48 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨109,1,false⟩],213,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_106Block47 (.nil))
      15 399 0x30304a9bbdd01bd96eadf01fae5fab50336a309e703020089190006720104a7818b01b7d5d903f4f7f303318d09aa030200890ac5e5fbef03c1f7a9a506c583e8b70372ca0ea00302008902aa889693cd0283b485dbef01f6c2d5c9a50302d7df18d80302008949000501fc01acd3daa11de4a5bc8b27a1c0dcd9030193a8109414001201d50107fdf38202ad89db8d018dc8c2b143e5bdbc01efa1e58a02c4fff8f14fe0ccae01a5bee095085cf30cf2030200892e000601ab0101a2e590af01aac7c8f536a1dae538ed98a701afdec3f905119505cb0302008903b89cc38108a08eb7d30bd88cf98f3adb91c902e084e7f103f2d9d385069883a9ad07aad894c10833bf09d74c000618011df9c1d52a8ab4cf2e9085cd03019abd10e21200062b0102b9adb120e5dc850d94d68324aee9cb0af79ed710dde3c91caaedad2291b29f082ecb099a030200892900083e0102010005340101030081000003030600030303a18292dd4e92f9c104e0acc9ff0284dc9fdb56f48ac9052fd909bd03020089000003033000190101000100
      (by decide) ⟨106, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block49 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨109,1,false⟩],195,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_106Block48 (.nil))
      12 751 0x303030306000303060022a1abf70ed7b7b30bb5e3fd04f2bd9101d0e9db0515e705ff23000505b50187e7cd8502ecbfa9f109eda5c3870a83d5bb9f0a8eedb7ab03a4b796ad03afcf92b90aa59dafc30841b70ab12c00061a01030330ade2af108fa0e56aefa4f70301c4a611fe1400080191010fd9c2c31990eaaf059debc115d2a2d91decbea501dfa3eb09f9bfb70e86cd9d083b9909f0030200894ce390bcc70492fec6c35cd7eed6ed2afffd9ba544bd93afc11ef2cfc7cf38afe5dbeb12e5a1f3f908018a910f8b5700056b01f197d5d50ce7e7dfc90bd0e7e4c70a87bd95ef09a2e7eec308f0bd9aed088be7f3c107d9bd9feb08039eb41a912d000869010db9e4f4c97bcff6a1ad01bbe9888d835a8a8ee18b299ad28b8f019aa3a0cce169b3e3f6e501dabcb2b8b70801b1cd118e030200890494a582bf2da1d7db04dc8db6d54599e98d03b9e1d38904f485c88702e8cbe1a304a2efd6a10809db9e2da2030200896500063e0106d0aa858d029ae3acaf5ea18ee5034c8e0b99030200894bfb8cd69b0193bd87afe901aba8b0a383030494e81dd12e00063a010c02ce010195ee95c324b2899772f3b1f918debda94d8a8395679fe68b019bcbabf701b5e18eed0854900be303022a000a02960168ccacbf01c7d5aeaf22eee495018ae89c9901bee4f89b0513bb05e9030200890a83a7999d10f9bfd90d87c3b7d706809e8c9309e1b499eb04ad96bd9d088eaccaf502da8eeea7083ab20a8b4c00061801569ba8831cdeb88144e09b8b0301af9611bc120006550114e6a1870484ddd312a7fc9d0ecb97f50cdce5e11ceeb6bf1b8084ab098081b90834ea09cc030200895ceadac11686d1e548a9b9eb0f9bc6f330ddb6f741beaef963809efd73e196ff0802f1e819b003020089000053b7a4fac57785cfc9d97cfdac81c70184f2a7a1af0188ece4f1a3018aea83d99d018ee4c1a9910190e1e0918b08019ebe10ce0302008902e3dde8eb3d83b3d701e9d781bd0308d5b82bfb0303008901a400080a01020302000d0101000100
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block50 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨109,1,false⟩],183,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_106Block49 (.nil))
      11 960 0x30302ece5efbd03de96c4d102b5aafbff0496eeef9b02ee83a6c9054ac40acc20000676010303000009f7e8ab08d6b4b706dfd3b902f291bd7bb0bf0543b70a8a1c000503ca01c790f08f18fab6a2ab16fecb90851386f4ebb9118b89d99305019dac0fb30302008907b98584ad05aae8ff8107bdf1d08f2c9d9ef70be482f2ab02bfa5f0850df78bc3b904d2aec1930803d8851ad64f0008510118d3f0810ac8c2a52aad8eab03c2ebb723a7b7bd0501caa611bb1a00055e01accb908749fbd083028eeef5cd02c0888ce518d3f0810484fbb2af01ddc795cb49ed8799080b888f2e9a2a000675010504ba01030602000904d30139d6b5f306f3d59f3ce5abd12bef8bb523b3fba7055fe90c8219000501b40180f5abbfe7538aee8ee301acef8edacd019dcbcfcaa134c3efee8b0523a707a520000504ba01edbbd1d502ddb9a6d1028fe5babf74bde29b26e9f68905059ee51fe61c000e04f2016980dee1019eadd7ed23809fcb01b98494b33dd6dc9105188b068b030200894c84cb890488af8c8919ac998303f7bca68705e6c4acc908b9b38101f7c1b9c309c4d4b9cd0848a10a48000701f60138bb9bcf2df2c89d45b9968f031efc06f3110005029301bcbee0893eeaa08314f8e0810301d8e412a212000801c80106d29bdf02ecb0bb029bb3f516999a9d79bae915c89dd728bea314f7a1910815e505e503020089048f89e99fd504b8fbced6c903bac3d9d1c7078e8783ef01bdd3efc7c305a997b5d3ed3f9bfac2c104aadfc0ceeb0841b00a835a000666010ce7dab4f113b7ebcdd504a2c8e6fb10cbbb898347c7e59ac701b698a2a938b2c2b3ed53f0d7bccf080198c60fa90302008906cbd38ad304fbf893ff02999bd8f108c0d5d2890bd4b2ced505ddf996fb08f1d693c702fb9cdbed0803c9d41ac56000086601018bef82ef68a4dcbf2ecfd6a5029892a29901f1d9c8dd01debd9bff01b884c2c301a4e895e50801c49211af0302008901dfedd0f90296e6a7bd029ffab5f302ac959ebb02b2a2d2df02b5a9acf102bbb6e19502bebdbba7080adcfe2dfb03020089620006350107aef9a50104ccb61e8b030300890000020303d8bdbfeb12d6b4fbf9069ce6fed3032096fb4fcf27000c018e01020300006af4addd7ee8d1f362d1b1bd7c87d3932aa2f0d15ff0b2dd0e8bd09b43d992a7085cf40bfa03020089029dd5e9dcf9268794849d02a48cb3c7b301ed8992a5bb01d1c7c1d4bf03eb8eb1e8d103cfcce197d5019ac4a0b2c708229d07a10302008956cd97bb03a6e0c8971cef87e9018cf5c2dd01c4f8e09705058aae1fd1030200890186000f0101000100
      (by decide) ⟨91, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block51 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨109,1,false⟩],175,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_106Block50 (.nil))
      11 351 0x3f1bfaaa301a5eab8e137a3bdcb031b8006960302008917000501f90190fedf3a88c09b13adc0890304b78a1ca8110005230107040106000303019abf88c37fe2828f01c38fffa1034fbc0af1030200891b000801b80102d69ff103d7aceb019d8ef90347f30aad030200890983eccd0d94b7ef04b1bda50301a7e30fe92700054b01c79f98a702e7e1f5a342b5888d0cbbf3e2c50af8ab99e10a96c6f5af08d2feaccb07f19a88990803f7aa1bb32c00084a010f9bc2ef058996a50fc7ae8b0301d7db11f80302008901a0f3ffb502d7a0908903e0a7e0a71785cfef72b5b08301a08da08d01fbbd80a102a994f0ab080be6802fbb420008600103030203060500055701020300000bd5a4a503f1e1b71297b1c90366970cac030200892af696b59528d8d7c1e742aae7f68d0325d207bf0302008945fccae702dfadac9b17a9c3cd028b8bae810384fca39b0505cba220d50302008952000f0101000100
      (by decide) ⟨87, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block52 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨109,1,false⟩,⟨163,1,false⟩],165,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      8 805 0x4382ccbb34d6fa9b018691baf10181adca912b8f98db051ad006d0030200890490c3be9103b0d7fb910591a0a0c707bcd5fd8f08d2b0ebb3099d9ea2c50ab2f990e90afde6c7fb084ff10bbc4c000801b00135dcd88528e5e9873bafe58d0328ad07c10302008902030eef02e5008203031f000802c80112f7bfd7088ed2930f8ecccd18b99ac502da9bb10584eeef09da95eb0c84e9a9085ba80af5030200891cfccc9b1a91b2e749d6ee892984e8e148dde5cd58caa483189fa1ef288be0a50801d58a10d6030200890cd7b5d4d10beef089b5099dacc09b0adbc2ada303faa5ade70889fee48901a8e1e4cd05b8bb9aef0804ff9e1cf00181000a02cd017084a1c13081e9e5019ad786e33e9db69b1080cdf701a8f2d3997ad5eaf563c7b6e3080291fa12f32800063301609c8a9301e08cbfff03cadfe3f10183cd98a902a084daf502eea0bc9b048ad7fee704d8f3e08d080efddc32822d000a380103a4bcb2a9018c9490e303f8bbefe10375b40cb00302008974ac9bee8f01a0f88cb7e572dcdb86e70306b5f020df030200893200062201078ce1c3d902aef5ebf364fcced1032cf99656d11400060192010602ed01020300007af0d0eb0781e0df0193bcdfb10f9b90a16ced8fad019bd68ef359c5a7ab0188aea6f1080181e20d810302008901fbe2d8e9d303899addb0ff53f69dcdf102d1a19efd8903cff6dfd4d51bfcdf99fb019ad29ff1c701d9fd809dad082fe707f2030200896c8881b901aeedf6ed01b9fef58b01d0a0f1c701dbb1efe505078cb222b603020089018a000601df01020302b6dababb16b88dd4a767c8e8e915f387e3e107bdaf9c8d22c2f8a30ae8a2b5df03cdb691f50802e09e15b72e00063b01039cbbadeab503a4b4dc84990189beb9f8e701bad0c0c19303a8b1b3918b02ca89fd8da5018dbb9185d92f93db81f30813a1d238db3500086a010680d1afd70fc5b1839320a1bc929d18a5d4ced541d9d2b0b12981dfdddf52b5ddbfbb39ddeaece908019eac0eaf030200892bb8b0a18b35b4cbcc9722e3b08f9909f78bbdf13ab2d9a1dd3497d08db327e1bde4df21c6b4d0b5080186ebc3019687030200896600050101000303000000000700
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block53 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨109,1,false⟩,⟨157,1,false⟩],159,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 825 0xd98d6c733e8968f708da4c9478ff5f30183b584ad051a9406e00302008908d6da8af103dc8284d506c1daf8d506cf94c8fb019ed681c709b4edbcfb0484aef5c701ac8fd1ed084ebc0bd84b000801ad010487ca932dba82810f93abab0327a207d311000503ee01030ebb02f40082030309000802f3010df2aae905fa92ad01fe868f0361910b8f03030089030309da94cfb73cf9ced5f31ddeafffbd29908480f52ee8ee81d109f4e5aabf0fcdcfab9b3a9ac28389084bc609e7030200891d92df808ca50cbef1ede0d909dbcaaad9b712f4c586fd9f0494fba4caf310919dc3f5fd01b1d3e1c3d10dadf680eedb0801e2d310fe7e000836010899aaa7ef0e9dcb958b0cde98d5a50adf80809d09dfb3d5d9099fcdc0b708a08195f307e09b80d10805a7fa1db62e000a02c7016edaeaab01ad94fb935fc98bf56db9c8c574b1e6ed1fedd9a726e5f7cf0182a2a3bd0802a3b413a128000634010286fac1ad01cc9095a102acfedbaf03ae928e9703eedbe7cb048f80d4a504cfcaadd904efef9ab3080ff7ef32fb2e000a38010a99d6939703b39cdbdd019189c99f037cf10cce1400056801b392e4c5d13bdbcc979b13f3eedd890306ea9d21ae03020089190006190105e8ebd9ef012fe7cf58a30b000602da010602d801020300000af3f4830188ce98ab36f8eb830197a595ab2dc4ddb945cfe88375e5fd97018df187e108018a840da10302008901aef497b2ad02ddea93ce8101dad2a2dcaf2bdd8c9a9703b5a591dbeb0389c7ec8ba502b28da0ea990286affb99d30832ed08860302008902fad9d8ef03a3b2a4eb02949a929d03b7decae902a8c6b89b0507c6a0238903020089018c000601c801020305c7a3a2b5108fff91c901ed8be0e70ef1f7a6af15b4ad89934f83f5cd0791b9d8b10ab2d4c9e30802f6d515eb2f00063c0101849aed848701b2bddc88bb01ba98eec99901c4bd879fc101c9cf93cad501cc9899e09f01d1aaa68bb301d3f3aca0fd0814bed839e5030238000651014ecd93fea921d7f6a3ed37ada2eaa3549f88f2eb0b9da7b6cf12b9e0f8e120f2d3fd85288f8dbf970801a8b70ed20302008928cdb884cd08da8aa4e11799a3bb8b03018fb6ed0198f3030300894d00050101000303000000000700
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block54 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨109,1,false⟩],151,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_106Block53 (.cons rankEightThirdlatecomponent_106Block52 (.cons rankEightThirdlatecomponent_106Block51 (.nil))))
      17 582 0x30302000801820101869799b539c0e6a901c3a9d98502cba8ca1395cce3018cb49ba6019cfebfbf34aa95950820ba06cf29000501be0103000001f0c493df03a7a4e1bc038ab2febb5096dbf502b2e0c5f501bdf2cfed03a0bcb9ed0183bbd4e902e685bee966a097a72be99ca3029d80e5840ecddee10d05a9d11ead4600052d010704010600030303bda3bde302d0d5889b0194b6bfa1029aadedb75e8fa4bd0550ce0b9121000a02c0010601cb0106dea4b902f1c6bd05adf5cb7b97bf03b7c6cd0550a30acc0302008910a4b9d50beaae8905b6e8c71acaf3831497adc10501bba7109736000501d801ebf18abf09e5b9c29b0af9daf69507bf97c28d0da29dde8908d3b8f6870eb6bf928309e7daaa810804b1f51c842d000801c8011cd9d2db19c7af8b47b7d1f146b1c68117bb97ab0501f0e912ac0302008904a4c788b5349dfee903bc8b8ae3030d95df30c60303340006018e0101cd81b991c30ae59793a0e10ded9eb1a5eb031d9d06b2030200890303061e000501c001020300001ac489dd23cb92eb08ec839f0beeb0f929cfee9f0572890cd003020089018aa8d5999d3ba3dbafb101a3e9bccb9f13e19ebabb7ca6ffd6a9052a8307d503020089029487cfef02f7b3d7eb5c82c5a503a989dbe9018dd8c9a305069ec121b50302008967000658010789b9e508cccfd109ae9ac70302b5d014e70303008966ddbbcd8b029fd5cfd38701b0af88e1c51bfbd4f4ed02fc91d9d68502d784ecdaef028ceb92e4c301e7dea5e9ad0810f7b13786030200894e00080a0103030200150101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block55 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨109,1,false⟩],141,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_106Block54 (.nil))
      13 529 0x3030281eb99d703a8e5ccf902fba4bdc902a0a29ee901f2e18fb9054d930c8020001201e60105b9f795016aa10b08000502c901030331e4ffad3a92c0813bc4e08f12b9fff73ea9a0ab13eca0853fdbc0b9159ec0930801f7f911b828000836010efddfc3870effb1ff8309ffbabaad0daad0a6e50f809b9d8108aad8e28f0a80a3d8ab03aae19db90805e7ec1e9a2e000c02fd0114fcd5ff54b5cfdf7ca9edcd76efacf91c91eff5019ee3cae744868de316d7afa10802bee513e3270009019801a2e9b2d5028ef6c5e904b6a49c8702c08a93cf0484fdf7e304e7b7e9ed01aca9fda1028ee3efab0812909a34a8030200893100060a0103030603000501a70102030000020308a1028d0082030300001eb8d0acd50d85fdeec96fd0baf98704acd4cfc366f791da810539ec08a10302008902f9f2e68f61d7b0d30293f7ebfd01b6c484e902e8e4c0930508cb8524800302008954000601b40109e493ed06fcf69d0fa8a7b70303aa9416b5030300890203029a01c400826ad0dffbd3d35da4c0ebaaef0192ca81fdaca156ceb1a396bd018bf3f2b597ef0517a7903ba944000a6401269796911abe8b953bfb8f9b21dfb3c338888bc7439cb7c912d883ed1decafef0801bfc90f84030200893c98acb7fd33f285afd114888ee7ff129c8690e711a681e59b2fa3efd5d52eadebaa890fb9f98e830801a391f1019cf9030200895e0006080103030200070101000100
      (by decide) ⟨70, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_106Block56 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨109,1,false⟩],139,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_106Block55 (.nil))
      13 552 0x30343bb90bd5193edfb1b86cfa90349bd0cb60302008917000e01fc0101f0b7ef01d9c79501d1f6f7036b8b0be80302008902032c8d9ab325a6fddf0ed9de9130fcd9e921f3efb51aafba9b0ba6cfe703e29acd0801f9ef12873d000836010e8efffc990898e6e99d0edadff1b303b1ec96fb0cde8295df09f3e59f91049fabb1f501b58ebba70805edce1fa22e00053501077f01019dfbedd543d9d3c901a9fef5bf47dad69716c8c6c301adfff88d7cede8b964a4e0cf0802c1a114bc29000a01b1017ef289c8cb0184fa9ddd972aa683989903d7b79399b1039aff81c0dd02fce2f8d4b302c0aae6fbdf02a28ede8fb50812d88a369534000673010802a701020306000400066501000002beacc5babd03d9bd92b49f048d9881b2950308fd039d19000520010303030600000030cfc2d9eb38e6abd0f93bc3a3f8d3033eeb08c6030200890391ecb3d96bf99b850185f9bbf301b9f9fdcf01d3fa9ebd0509a9f625a33d0008540102030ddaf58711819ff312d4b5a90303cef9179b0303008901d8e897f9c902d0c7f79cfd48a2dda8c30490f9f2a3038cb7e6eed701a69bbed5ad018492ccfa9d02c8a683b8b70819a8d43db54c00086201318ad8cf3dc2f5eb10ae9dc51affde9d43df84b934d891d716caac9307c3b9b10801d08e0fc80302008910aaf39ee307808ce8cf2e84e6bda110f3b39db902aad9cdc537f88cf28b29afb3a297228b86ba9d0801b19cd101a2c0030200895e0006080103030200050101000100
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block57 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨109,1,false⟩,⟨131,1,false⟩],133,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 620 0x3037ef7dfdd0382a5c4e92aa7f59f0180e1eca301abfee7e50544a80ce61e000a03f8010303060004000501a601fbc5eb016a810c96030300890303020301e201ce008201d6fa8cbb10c4bcd58747d3aee90cf2988ead1387babe8f0501f4cf12cc34000a360105cb90b7b102b2bdf39501eeb092bb0b93fdd9c36694d1870acfeff8e92286f0ad0a8be2988f0805e688209b2c000c0291017ba3c6d10180a1dbb963e1aad778b6a7bb2ae0c9935bf5f6d90ea098b13fb5c5f70802be83158b270008350104eef8a09303c1eaedff04faa995f11afa8a8902eba494f501d3b8b1fb04a3e2bce7038bf6d9ed0811ffb537e5030200893100072501d48adccea303eab9cdbc910795d4ccadbb033d9f08b803020089030306001e0006018401020300000fd1ed9ea99511c3b598ae89059ba4b4e38712bc9995b0c3069488b1e5c10509b303aa2700050185010301a701a100820303060a0005480129bacdebf311e2a1ae9f678fda8bd105f68b8fb55ba3c3ece70542d608e70302008929ddb1f101d2da86dd02b9ecf9eb469e829f01adb0f5ad0509f2eb26b33f000c01c801079780e708d2b79b0fb180a50bb0b78509b092b5128f808f108edbbf05afc995080496a017f40302008902e89fa9cfc15dbdbb95c902869aadb7d701caf6b1aae701ada4b3a4af02f3d3a3ccf502d681a5c6bd7280b797bf081d9be03fa203020089620006600101d6aba3f707d6c9b5b347b98bfd0ad6d8be9103c7c894db0501f09510841e0006360124b1edaeab20ff8197b70c90cf8fb918f3f78d911fa5cb8bfd0485c585930ab79983ff2c88f389d50801ccc2a301a7b1030200893400050101000303000000000700
      (by decide) ⟨66, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block58 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨109,1,false⟩,⟨127,1,false⟩],129,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 644 0x2032299dafd03f1b4bd9105faacceff08dbcce6e701a5e6e9db01fe8eefd503aedefbc904878781c30841ad0d2d000504e60106028d0102030cfe048506000802d701055901d9c8eb1289fcf70be2cef903ae91d113e296fd11d587d30dbae8ff0badd9d50866bd0cae0302008903032995e0cf3fd3beab38d580c504b3f8bd2ad884f93dea8b9723d9c79336ebcdb10801ef8f12f150000836010ec0e0dded0ac0c0a2c109eb9098cf03f98ae7b708c0b084eb03a3daddc507eafffaf902ceaad3d30805cdad20db2e000c03c3017b80b0a9018092d1f1019eab8bdb51a0dd9b2adbc5fb6fb9978548f3ffe5018dd1d0ef0802b3b715b5030200892d0005018f01bd80f7875180b3830294abc2cd0498e582851b8091815c8ec0ef01deaba0cb029fb9d0b90811f8a938d52a000c230103030198f4b3c305fdc0c6c104e4b7dceb0308b8df258c030200891b0008250110de95b8d51782fcf9c7198f9fb9ed033fe6b4629315000801b50106500102030000020308fd02bf00820c00063c010193edd1bca7029e85ecb5a302b589f0f48d4fffa192c502e391f9f1e16783a5d1af02fa95feb0cb7e87aa90990844e308f903020089020338000801c3010187a6e6d8bb02a5d5dcfaef04d383bf8eb102f4ed988c8905a29afa9fcb051fe105d90302008911f5949ec907d6e48d8d0cbbdc8bc305eea6dc8b02c7cc84af0ad39edac107acc482e50fb896d8f7081fc29c40a055000862011893cbfb14bcc6e737a4cbe9079dedc13687ca8d2a85f2c31282c3af0680ebe50802838a10a40302008919c6adc1bf13d2fcd4db1ce884c4d529848f84cd2f9294a4c9329996f4c738a79c94c33bae9ee4c10801dccfc701aa80030200895e00050101000303000000000700
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block59 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨109,1,false⟩],111,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_106Block58 (.cons rankEightThirdlatecomponent_106Block57 (.cons rankEightThirdlatecomponent_106Block56 (.nil))))
      20 665 0x1afdb198388292832bc8e3ad3dc5f88a12d68681318cc9b4069cd7ab24d39ade0860c909e40302008902032b00057e0181f399f70197d5a5bc61ccdea377aee9e87ecfc2ff59a092e460c0ebfb01b8d58cb701bff5e5ce76a2f7c001d5d7f193018c8583850193a5dc9c0d0fec812ced4000052b01070401060003035bd9c9d1019afae6991ec8c39b01bacbb4bd3e9991bf0548b30cc20302008923000e01e80101bae0c1016cd30bf303030089030320c2f8e93bf991ed20a7ede326b3f3ab29b9f68f0ae2cfa10de8d2852fc5fbd70801f4dd1297350008360107c498c8bb018aeceb870cc1e88ae90cdfe79ec105aebef2ad099692d2a301e4eaa68f05ccbe86850805f8c71fc02e000c0391010182dcf1e305dec4f701a0f4cc99018591b481779fe7f570a781ef62b5b5e35bbccfdd0802bad314cf29000834012387fdb103d896efb503b6aeb4fb01b3f7f6e302f2ddc08701928fbca902d0f585cd70a781ef0812a1d536c72c000501a001060a010935010203000012e9dbe4aa87059ecfd2b5b313bd8d9493cd08acbcbfbfa102e49495958b05098d03a003020089030303030630000501e8015ae0b3b2913af3a1be951ea09190db70ffc0d2c754acb0a58d0544ab08ce0302008901fb969b9f010a92c025c60303008931000601b401020302c5cae3b1018bc4cf9505c286a28b2ec1c58704e58397fd0503f7c017b12000063a013a92b9bffb01cfd39cd39b02afd0d2a5810193adb082b1459bdef18901f3aae5d49701a59994c2ef02d3a89ba5fd081bc4c23dee3400084e0144baa9f527baef893cb1d7c30301e2ac0fd6030300891c90c3f1f937c686a7bd09b096d0d308da8cbedb26e7f7bbff17b5fcf4b135c3e7f1d52691edaa870801c0dfce01a3d7030200894a0006080103030200130101000100
      (by decide) ⟨55, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block60 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨107,2,true⟩],165,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      28 160 0x8060107040109740113d9a2ed1698fad51783c2cd030292c014c60302008914919ad1920e8cd199b10c8b8e86e60375d20dba2a00063c01063a0110a0ded70101f8c7149e0303008916979fe70105e9d7238703030089000004fbd1d912de83ef17a9bfa10301dde713d430000e20010bf889ff0d9f9f8e16f8eccc0301c3cd12ef030200890017000504010303060300070601010300810400350101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block61 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨107,1,false⟩],109,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_106Block60 (.nil))
      22 228 0xc89ecb60483a49205e2f68b0363ec0aab110005018e01051c0116f8879311b2b8bc19a5d4aa0302eb9311f312000a018f0157c8a1efe101bfadf1bcbf01e1fab6d6890313a704b016000a210101ecf1baf2bd01bbe6efab8501abb8d6939d030da803e3030200891b0016060103030303060005a792860ebfd79c0b999b81033aa108ce1700093801ceecf8980cc99389d2109ccaba900301aee40ef514000a38010fedf8ed0bf29e8503fbb4d70336e208ba03020089020300000192d5d0f106d09dee8108ba8ba2b10301a4a80ed20302008903033400250101050401030305000400
      (by decide) ⟨54, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block62 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨103,1,false⟩],251,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      22 187 0x86201030301cab49ae956dfc2ad02b1fdc3fb1cf5968f01f89397dd052b8209b31e000a2e0106570105ada5e0f701bd8cfed303d8bed9dd02b38be3d104cebdbedb05298c09a503020089220009310105080103030600010300810800054a0186f9df028bbd9b028ddef90370880fd703031200062b010303020006250138c88e833fbbb1ff01c9f2a7a101cc98ddf544889fa705238808fa030200891f0006180102030600020301030800060801010400810400250101000100
      (by decide) ⟨125, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block63 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨103,1,false⟩],225,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_106Block62 (.nil))
      14 489 0x2ed91f4f7019cbec4b379dba6fd4bacaab53494ec9128c98cff11b1cedb05e5efc90862a80da1030200892b0006028c0101c0f3f98701929a84d3018ab5dbf57aed8ab97388e1db05129505e00302008901f2c7ef9502f9aabc8150eda5870cbf9887d70af9c4cddb0a96daf0dd08d187b6e107ee9dd9e30836bf09fa4c000618014e9182c756decead59cde7cf0301a3bd11a01200065501178fa1fb04f3fae71f86bce91ef2b5a10da7acad1682ed8304b7e48f0d93a4e50831a609bc0302008928cffbbd37f1f5d13ab7c9ff10f7c4a73fc2f2db13bd98d54288c7891682ed830802d98f19884f000637013ac4e6e2f101eed4f1dab57797988cdb3bc596bbc301b39cc6b4c701ef889eb1893bdeece6ed77cac4e3af080193f410b43100135f01030081000003030600030304a2899fef03a89ab28b04f1e28aa502eba2fb9904b4ead3b30532bd09df2900062301030300000ae2b18909eaefcd03cbbb8303a3cfef099b99a5052dd509a21d000c770102030000000001d5ecfff318e79faf47a4aad101a49ec19501d2dbccb705108205cd0302008908bfaddcc90ab0f789c50889ceb28b0fbe96b9a303bafd83970d96ede1e90193d4abdd0aefc58aaf08308809da53000618010eac91f344d2a99156df869b0301909910e80302008916001b0101000100
      (by decide) ⟨112, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_106Block64 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨103,1,false⟩],201,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_106Block63 (.nil))
      12 655 0x49f5a0991fd6e99d5cfaada30ac7cddf47eb91e50514cc05fe19000501ab01a7fde1eb04f6e8989709fac9f79902f186f481069e9db3ad07f4e8d3830ba1ff92af0cf8cab285083de50ab003020089300005039101b9f9aab13dfde3bb14d4cbe90301b9b011fc12000801910105ae8fdd19acfeb10cc5e7df069dac87139ae1fb19d9bcf506b3cba90cf2a6a30837f409ef030200893cd9bc8f991a81e2f49d35eda2c2b317dddaaffb08d5f6a6df33c999fe9124c1b5f4f54fb4d9cca7080182b90f895700056f01ebfdd1cb05c0def8d705f9c4bf990bc5bbebf106eb8fcc9d0bfea1b2b307a3f592df0cb786f8f5080387ad1a8e2d00086c0101adcdeed797019992f8d4d301f1cdcfe0dd028bd7aeb9d5018ef5bdd3b150c4c5a09f01e7b094dfbb01a8ff9caca90801a7dc118c35000502af01d194ed813588da85049b8884eb78af8cd301e783b8f704deaeb7b94d8192fd03c4ac91bf080996882d9d030200892e000677010ad78ba7930ca6cbe6b108bca7f9bb0347f00b98030200896dd2d2e885019885aeefd701a696a2f29d0303f7951dcd2f000c3a01075301bfc0cda50189eed4f90180f6abc733f58d9f6f85d8e32afce3ed668dafb12284babb084fb90be127000c01be01030301e5bb9bff01fdfe80d554d4d5c70339b70a8b0302008919000601a30101e68bf903ecb6d302f480f10333fb09cc03020089049abcaac506bd88ce970294adc4dd0379a00ed50302008903c2cef1ffcf03d6a7cdaac502bce9988e970302ebe219b34500084e0107c5929feb10b0d7b3f913a9eebad303019bf310d00302008902b0d5d9ed0182c9a6c102baf2b8ef0185fdc6972bc38ceb02bea6d8c501e3ec9f9903f6cfeaf30808c3a72bff030200894a00080a01020302000b0101000100
      (by decide) ⟨100, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block65 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨103,1,false⟩],195,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_106Block64 (.nil))
      11 516 0x30303030600030306004da2809d3cde90915a9aa5bf019592d09b01b2cee5c905178a06950302008901efb4afb704c285afb304fabdc4dd05c5dde19505ebadefb105fe95f6bf06a3e684db06b6ce8be908459f0ad7030258000602b20101c483d485028caafad759b8fe9d0301cfde12c003020089180005028201c4f4e10ec8b98515bda3cb0ab2dfd304edbdd711a7ca990be2a89d189cb4df083ed30a940302008928f3a8f68d3aa7c2ebe14d88e8c7af26d2eacc9713b7ebcecb39b490a7e5269991aa994c95b683b3080192970fc20302008908c2bdc2a703d3acd3a302ebbf968d01e182c4c5019be49be1799587af33f6decb11a7ca990803b6c61af101850008720177c3d3e3018ed48aef27ebf1a1748c94d9019a9ca6b50da3fb8b33b48ce701e6bcc9ed0801bbf911cd29000601ab0102b801fb00820484c5fff6f548e6e1e5e901ac97aad2a70183acfdf3cf02f2f8bcaba301e6ddc6e08d03d6a98597e102ca8e8fcccb080aa3d42ec83b000a3301030307e6c7a10104b3ed1ebe03030089000003030fe3b3d4df15e0a196f517df9b82a7031eeafe50d429000c6001020300002fa0e39901b293b9dd4d9491d37edbadfb3bb1939f19dc85f1018ecdbcf56cf8afc70859830c8e03020089020301ee01df008202c3dac1ff4abad8836bf3c0d501aee591f901d09dfacb0504ef9a20860302008958000f0101000100
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block66 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨103,1,false⟩],183,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_106Block65 (.nil))
      11 927 0x3031596cf9f02b9adc9fb02ea86deb503cbb987a903fc929be3054eef0a1e0007068401030300000686d9d90894d8dd02829df3099bd89f03899db50547ae0aaf030200891deea9a50ce691d916b988b704a285f30df4fcd10501a6c10f3a000502cf010998b0abef068ac4d98b0888aadda50adaddb89d0c83f6e5d90cd8c3bcb70e81dce9f30ed6a9c0d10803f3c41bb82e0008540156deb18b5fd892971cf4e5d9649582dd21b1d69f0501d68b11fb0302008902c5c795ad039de8abe1049798e7cf028eadd6f70189f88ecb0387de92e50283a8cab904818eced3080bdace2fc4030200895000060a0103030603000904b70126e3f1f13add81d5349cf9fb279ceac720dce2ed0565b40cae030200890b97d5ed34d5ead2c103dd9ccf4efb9490eb1aa986daf90525ae07c0390005019101b18b99a70bcfc6cb01d0fffd850199ec8c9102df9cc2cb0505c5ef20db1d000e04dc014885cec31ef08faf1881efc10aa5afe503b78ff70519be06a1030200890783f0a3910a9c81bb950ae084a9eb0bbaddbdb30be88a87970bfee0ac890cac8cf5ed0cc2e39adf084cbc0aec4a00062f0105bfe3a53583c2f711d6c0fd0320e3078d11000502a30196dcbca301f792b3e152b0e6cb0301e5b512e513000801890110edec871ca996a319a7d1ed0bb9b58513a4c98108b7f0cf10a384cb05b6ac990845980aa803020089349af2db57a4fca75d91a8c964f78ea168ea818d6ae3bac36ed6adaf70cfe6e50801a1b80fe10302008904ad93a5910edd83c7f501b9dbe1db03e0e6bee304f4abeda705be8ec4c906d1d3f38d079bb6caaf0803e4a91ba601810008640101ac8ff2e501cee69eb501a0ebfb9b01cb84f6c744f7b4e7019d8ad3ad16fd91cd6f90b0930801cfc811ef03020089038eba82f301aae2819f04afbf8c9101e0b984a938f680b504e5968f9b03bdd38ba702e9f1c9ad080bacfb2fa45c000a39010699e8b4e90288cdbca308d88cb8e10358fa0bd914000572018adcafcb9f01a1ddf8bbb56fd49cbaa70304eed91efa1600081f0103030d98b2fa9914f1f6a3b317bab7b191032286f351f317000c01900102030000419d9ba7019bcbc78b15df898d018d8c96ad6fb6cd81079fd8af019ca2aefb348bbaa90862a90ca62c00053601e892d8ed9363beef9cbf03c1d3b5beb104a0a1d0d1c92194fab49502d082b38cbb02ffa9c0d6877fe395c7ad08249c07bb030200890182faf9a102f9bef6fd2bd3d38b0293e6c6f70387f080ed0505b09f20c50302008957000f0101000100
      (by decide) ⟨91, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block67 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨103,1,false⟩,⟨173,1,false⟩],175,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      8 571 0x30301a0de89a5039dca8e8102f7a5a68702aadbd6930284b6ee99054bae0bba20000a6b01030306030006049001ead8b70154f90af3030300890da3b4a70ac5abe304b6bc8d1a93f2a1148582cb0501c69b10d3030200890a92e39fb5029a9f90a908b19183e706cf9eab8f05dea4fee30ce6909ecd0bf596f2a103fcb2a68b0804d2d21ceb58000a01f00175deac9979e390cd279fb9b301978a84fb28cbdaef44c6ade17cbbd3c50198b6a6b70801feec12f028000701e901dec68adf01bae7b4db029fc2c99504fb91ffad03e8f8f2895febc38704cdd486c301c4c6d7c1080df7f831f9030200893000052201bcbaf5b104edb8bc89fb06bbe1e790e9031ef706c9030200890303061c000502a5010203000019da86831aa3e1bf1ab086891ac8cf9d1ad4f3e70578db0cff0302008945c1a79cff05f8b4c1db0186bbe6bbd539d0be99c9139aea88c3052cbc07f10302008901efdcd2a501e7a4be894ff49bb701e388b3fb4bd891a90506cd8322b00302008965000601bf01020303f8e3e1a70489cdcae306f0c7edcd049282bfc106f8fce2ab0502c7d415b3210006380101e48addfec161e083dae502d8e2eac38b02a38cfac320cad6c8f701f9a5f3e2e90297cdbdb19d5d99e9e5df0811f5d138d132000858011d9eaab8910cc3edcef514b9a0cb9b0496cf9aa70c8c8296cd05019bf00ee103020089020301bb01b7008215a2bba1a0970cebe0fb88d318bdb786f2dd15d5eea4eaf1079ccfb6f8fb057db7bc0195eb030200895400070101000303000000000700
      (by decide) ⟨87, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block68 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨103,1,false⟩,⟨163,1,false⟩],165,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 902 0x66d495c92bffc08d5788dff30ed595af39deb5950519c206e819000503a201c8ce87bb09e7c6e7e707d0c5a68904dcc3a3e103a2c2a2cd02c5c1e283018bc0e0ef2ec0a0a5084cc70be72b000801b3011eef84b70aa581bd03b780bf0327ce07dd11000604cd010e93038a00820303080008038a0113b99e850bf3aff914ceb3d30360d10b9d030300890203029801d7008210bcce94e3129ab89ecf1fbff9e4a1319cd196b93a8afcefc53ec292dc8b47b0beb5974be7d4a1dd084b9509f30302008911fd9b9fdca90cf78bcdf3ed1297dea0d0e30cfff7a3c5ab1cd983c68acf12a0c9f6a2a121f9d698e7c517c19cc8ff970801e1bf11930184000836010a9be0f2fb0ae7cbdfc70db4aaeea901efaf968103cd999fed04bc8ea4e30699f8aecf0788edb3c50805a4bd1dda0302008932000601c80102e801f400821f8584973cecaaf379a48bfd5af6d8954bdffea10197aeb99f018897dfab2db2cab90802a1f513b92e0006330102b2f0a0f10183c2b2d50490fbebbb03a2f1bbe32bebbbc701b0a9a3e903b9a4f4ad04bde2dccf080fedb733ba2d000a3a0102f3a2f9c304acc4f2c101b9c1d0eb037ca00cdd03020089018adfb6b99501a1defae08701a9b491c2ad0306e5e121d70302008934000603b20111b8a3b2d316a79be0f107b7decafb032fc8a75990150008018e0105018a010300007ac89aa509af92b928edb3b720bdfd8f67e9f5b33ffc9e8d0187a896b15fbabf8b080189aa0db1030200890e829eaa9149b8e59af502bfaffb8cdb02cccaa7a5e302d397bdb2a76abad3d9c97187e9e68d02e0b1e9cbaf0832cc088f030200897fbb8cfb02b7dc84a701c0bacea10393ecbffd029ccb89f70507c1a723b5018100080199010288be99dd8904c0bab1f0ad04f4b9e0c8f305dcb8bdf9ff0690b7ecd2c50519aa05df03020089020305fca1ffc913b5c086cd11dcecdbc307ccf7c9cb0eabc685af05f4a49ec10cd2f2daa5049bd0f3b70802f4e016865700063a01019985e085ef02e1c3f9dd9b01b9b1c5ceb501e5f8a0d3cd01fc9bce96993de5ecc4e754899a87b302a8e2a99bb10814b1a33aac3400086a01218bab889f4f82fde3fb29a584dab551e0f0ffad38ccf5cea92c82f7f5e712eefcc4e306a4feeca10801b1aa0f9a0302008928b6b191f9098cf78ffd20d580f2d32cf29db49b169cc2f1ff0af1d5d0f12de4ccd4d522b9dfb3c708018ed8f7019aaf030200896600050101000303000000000700
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block69 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨103,1,false⟩],159,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_106Block68 (.cons rankEightThirdlatecomponent_106Block67 (.cons rankEightThirdlatecomponent_106Block66 (.nil))))
      18 496 0x63fbf7c101c3b2f99921a9a7eb65fee8d30188a9c9870199bef9a101bbe9d9d501ccff89ef0822ac06e82a0008680103c4afa2c25af2bbe201b4f9a7b402bcb9b0f71ea693f602c6b494f128a0f7f001e1fcdd9d03b4e6b0bf01afe181b34ba9c9df02b7a18af6198dedf50d05d1ab1f9c42000e38015aa7f10bf58db71baaafb5031cc906ad03020089020300004dbde6a219e9f7b608cdfd920304d88e1d902a00052101070401060003037f87ebe52aada3f70e8f8bfd034c900b990302008919000801da010203428181ccd932f09082932deabfbed10319ae06931600061a0101d7b5bbab22afcea2b94f8a92fe93034c8b0ad31400064a0107abb18f0ccca4850499b6d70301b1c610a30302008903fd99c3ad03eccd9a810baa93898f0ba6bafff70ba4cefbab03e3b1838503e1c4feb90ba0f6f293080494d31c984400084a0121bbfed126f1f7c328d99fe90301e4a312ba1200056f01aaa3e1c701a4b490e303e3b7d6ad37ba9ce503e1bd90e102f6bde2af01a0bf85cb35bfd799080cbdfb30ea2b0008610103030203060500055801020300000c9b8cfb048984a901add6e3036c910cd90302008929abfdc7e73fd692d4cd159cdbc6ef0327eb07da03020089019d85bef50183c9f1c102e0a4fe9702d7e6b9db72cce8c90505f4f721cd0302008953001b0101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block70 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨103,1,false⟩],151,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_106Block69 (.nil))
      12 867 0x30303030600030306003fceb58f0188af85d3488fabed60afc6d9208fecf30518cc06f80302008908cec18fdd06d08ce3a106a5d9b19709a3adefd705d0f2cd8308f8fabdcd05a6bf9af908cec78bc30849e40c8355000831013ca7dbe93de694e314ccdca10325ce07ef030200890193f9bebf0181bfe7d52b95a2c7030287a714ea29000a02d50114f997d30cb4f7df0f8087d10ab79d891496a7b50d82acfb16e1b7a70fcdbced0866e50bb825000603df0102aa01db00821de5d89738a29ed31e9dc4dd248ec695278786f10a89ec9f0d82acfb2cf888a90801efed11bd2c00076b0196aac50b909e83f905a8f7b29707caa3e2bf08daf9fad301e2fd90dd02f3d3a8f10afca6aafb0805cfc81ea20302008930000601c50102ff01f80082559c9889019bb0fa9d1cb4888319c194fb6ba1c3af40f7f2d10192d8a18568aed0a70802b4b1132d00070189017af7a7cf04d9a29fab03d3d3c3854c94d7dd01c8b68ab904c6c7cc9742e7ae9303c0f8eff10810eed934b72b000a390103eea3d8fd07e6d3d8ff02ccf19dd5030184950cfc030200894ac3feeeeb018cab92f1f92ee3dbd0d303079d9422a90302008933000603ae0106e1acc2ed12dfc9bbcf0ebfb5e6c50332cc8d5ae8030200891900080395010203000002030787029400822ebab1ff2da68d980fbe90d50185c9ddfa67e1e1b7050192890dd12700065b010184cfc6deaf02bcdbafadcb01c3e6cc97e502d1e386c0dd0398e1a3d59901d8eea3aaf7029fecc0bfb35ff9c095910835e808a33400054c01f297cddd5eb0a69903a7ab838f01b5b781ab3cbd80b90507fec5248a1c00080195010592e4bbeef301aae5ef89ab03dfedccd3b502bd98dddc9d04f2a0bba6a7051af905ed03020089020307d1d89ad709e2cebad302c5f2de9d0889acd1950aeb89cad16cd0f4df03ceadee9b10aec3bdc908038cbf16bc560006370157808785915eefeec7c502a9dfa2effb1edffcf48302acaf9adbb701e9cfb19cb9648fde9ebd21aff4dfbf0815d7bc3bb93100086a014898b69ca150f590d5c552af9fdf8b1a80a6969355a3bdf2971bbab59fd956ddccfbdd1cf4c4a99f0801bccf0fbf0302008931a6e7e6c704d7a7bcc336e883d0ed19dacbf7a527f898edc112a2d6c5cf20c0a3bbeb0aeae193f9080197e4a7019da503020089660006080103030200090101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block71 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨103,1,false⟩],141,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_106Block70 (.nil))
      15 640 0x30360b1cefd038df1cd812090c4ff0184d0c4ab01b6f0c4810548c50cac1e000a57010602a2010e85e4f9d90194e6ada49d73ddeaaab331cce4b6df10c4a1bcf50520f006e31f0008280174eaa9cb8b01a1c4beb09767fbbd97d901b7f1c8e2dd7ea8c7ca9f0562d00bdf20000a02d20127c8dfef22addd8b21bec7a520aaaa9d1fe09bd91fbb94b71ef185f31ecbfed10801ee8f11f8260008360107c6cbc5cd05b0d0ada107c2b3e5ef05af9de2d70be5fad78b07c1819ba50df7de8fd909d2e4d3f30805e4851f892e000c03b20117f3e4a101818dad953fb7e6db1faca3b362c0a9d701848aace920eae39d42b4e6af0802bd9414ab280008350127aa948701c7dbd6c301e2b9a1cd03dbb6cba50297f4b7e103f69496af02b2d282eb0490f1e1b90811e2cd35e82d0005018301070a0103030603000502be010203000009ede4afdc8112e1b6e094e50a88f3ddf3eb0d84e4c3b1b704aca1c190bd0508df039b030200890303000060cff7a5c7259db9c3018093daabed6085bcb2c14ffeadb5eb053d9b08bf030200895e92c59501a8f2b8b902cba9aaf701cea2b28b02f0d9a4c905098b8825850302008973000601c801020302a18edfcf01ffbed18b60afcac505bb9bd699049c8ccfd30503c2fe17882000063a0102b48e87ebf902eab38cfabd66da82ced3019fc7baf9cb0385c5cfc1df02aefda1b3910181ecc595f52ba49787a70818d4f33d83340008620136ff9c892be7fd8d12aab483379adeab269cadcf1ddd95a10cdee4c5049fcc970801d6c50ff403020089358e81879f2fb7b5d7fb24f29bc4b516eba3aaad0fe7e79da90ca68996e705a2cd89e301e0ef83a10801acd2a701a1ba030200895e0006080103030200070101000100
      (by decide) ⟨70, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_106Block72 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨103,1,false⟩],139,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_106Block71 (.nil))
      14 508 0x30314dc82d306f480f139e2c5cb0343a10ce40302008917000601e3010501b201fd87d502d897c701f4d2ad0368c70c9410000601e7011bfac3b11db0e39531f5babb398087c31e8bf38710d1e8e932d0caad2596c08f0801e79912c9030200892a0005019801a1feb29309c5e3e5bf0ae18a83b107aff7dcc90d97d6bf9508cb9dfabb0eb2fcdd8709e6c498ad0805dbf6202c000d02f0010197a9c78f019ff8b9eb01a1b0a2a56be9bdcd01a49ff3996da1a68701a5d7dbd36ed98ec10802a9a115872b000801d70101fce7e3b101c7e3c8b503eda2a3a70311f9a737dc15000e5e01060002000652010203000005fc8df2d89f04da83b4aeb504a3fff4f5e703098203a9030200891f000601f1012984f7b3d93487b3bff324c5acacd10342bf08e60302008901abf1a2ff0109efbd26ac030325000a01be01020302f09d94d102f0aec99b02f0b4b0890303e9f517f017000639012b9586acb701bfa1d7d0e30eb1d7b9bd02bc85c2f6f53fe0c7f0a1018b95c2dfcf02a1ffb8beab02edb4b3add9081ae5b83f97330008620145d3e4f73c9be793179bf6fd44adc6b51489a2b11fadd69f35f6bdfb419af1e90801e98810bc03020089148983a08108cd81b2a519f0c6f7ab30f5a3d3b302ef80bbb708d097d2b91492c680bd19f3dd97bf0801bbc68901a795030200895e0006080103030200050101000100
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block73 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨103,1,false⟩],133,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_106Block72 (.nil))
      15 517 0x30302f9c1d7b134b8b2e502fcfed3ab0290d0f1e701daba818505408f0cf00302008923000a03ec0104edf4930164c40c9f0303008903031daa84ab2faf8eb738b1d3bd0301eac912da21000801f1010de69dd58903e2cab9cd09ccf9eb8307afd98fcb06a188e1ef0d9a88c1810c8bb893a50483e886b70805bfdd20b32e000c0385012692c1ad3ff28ea17bd3a0af5cb2adf74ce1f4db019893c0850188c386e92dc182a30802adcc159b030200892c000535018b81c9bb72b7c48702aeabde8902d3c690c12692c1ad048fbaaac301e286dbaf4bacf3e50811ccdb3890030200892e00080c01030306030007029b0102030000020308e702bc00820c00060286017ed2bae7fb23ae9bd5c756ace398a937f683bced6af4caffcf0543bc08ee030200892b849dcd010a81f626d003032e000a01ca0111e7eac30fc3d09f129bf5e109c380990596c5b50c9ba5db07eeeaf70ef3cb9d080494ea1886030200897e97bbb1f56fd5a9c8b901b0b7b9b2b7038d94c9b6ef02b1fbd986b33ae7e8bbbd02f2dde8f0b17bc9f8a5bb081d91e93fd25c0008620138dacdd52cc6808912f3c4c708a9f98f26bbd9a335c4c9ad0ce99de11bf28deb0801fdbd10cb030200890fdef1c4f31fb5c1a99f059fd0c1d12f8dfc94e90abcc0b8b514f88bad9b29efa196e734aaec8bcd0801cbfce501a8b0030200895e0006080103030200070101000100
      (by decide) ⟨66, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block74 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨103,1,false⟩,⟨127,1,false⟩],129,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 702 0x20300002bacc19d1faba5df1baaf1f50301eab417951600086201078cecb30385c0df08eeb4910a9093a90181eaf50ff986db06eadea702a3ca8d081efb07ac0302008903c0d6f3a59978fa86a29d0195c7d18cb3159fd099fb01cee2e6e0df31ed9b849101ebb0b1caf54ebae5eea7085cf10cdc030200895e00076e018d01f4008236c9c2e528e4f5991298c0f730faf19f21f2ceb31aaebcfd0ba69a9103e288db0801e58713b72b0008360104918e8caf0899f1b3cb01b0afaee502a48cc5dd02ddfb91990abb9aacf70af588f8b303d1d8a8910805af9721d40302008932000801b60102ed029400826096f78b40fef5a757c3c2a906d1f3e10184ccdcad1d96c0e3019b91a9af33db8de50802a6c016842e0008340101d4b8f88d02edabb1c103f1beddef21d6f2f779e3e5eb01a5ea9fa501fdf7929902a9fdcbd30811cde83aa52c000c230103030688aa8ee10282e3afcb05f9e8e599030891bb269417000c02db0104ecf897a7128e8dad8d0684d9e4af033d869064fc15000801d801064f0102030000020308d302dc00820c00063b011d92939fad0cbed1b28101ffaaf3b58f57f1c6e3f70494f0bbab02cadde8e78501f78192beb901cd92e7aa930842c3099a3100052f010301000701e7019dc5d8d5e504f585c2fe9902dcd8d5dff703a4c3a3edb3018c96b6cf910529b906c10302008902ecaf9ac19d2cdfa4e1c102fdb5f89e8f0292f0d0fe9b04e3c7a4bae90521ce05ee030200890ade8dfca311e194fc8f09dc838ee10ba3e89cf90c87dae485039ed6afcb0482c8f6d70dcfbff29d0821ad9c428c7a000862013ccedee342bbc1cf2be9a3c13cef839945b1f385269ce58b2edfd4f70fcac6fd0802a292119d0302008908af92c7f534f784dae915fda1afa7138ba8cecf11d2ac9ea32dda96e98d2ca19ab8e10ee0b3bdcb0801e9bcca01aef1030200895e00050101000303000000000700
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block75 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨103,1,false⟩],111,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_106Block74 (.cons rankEightThirdlatecomponent_106Block73 (.nil)))
      19 717 0x2fc0a1ad5ab489bd30c380ab5adfd3e73ee9cddb30eecad514f8c4c906fdc1c3085ede0a24000603cd01060181018fb1f8d22ac6d1aa0194d1a4ee2fe5fdc601a6a8b2e471e9b9c10492cb9e01c9d6ced05bffe0ad0183c0c7b701dbaddcc61ed5a08f019597d5ad0d02b2cb11b803020089440005360107040106000303018fb5e9bb028ed4a7c702a3eedcc902cea3c6cd02e3bdfbcf053de90d950302008926000a04bc0101c1c58d04bcf4e102dea9ef05facccb049c81d90565f70cc319000601eb0137d99f8920c8f9cd12c8b58328befdcb33baa1ef1abeb98125b9dda50cbdf4b70801ebba139026000836010584f3f19b0cf0a1c6e701d6fbfb8901e0c4ace109a5d0bbcd05c7eecd830d8cfadbef09af98eda50805c9c521912e000c01ea015ec1cef740a3bfc31fc0c4fd2ba391c50184ae9fe10ac096ff63cba59b019090eca90802b1e715d8030200892c00055b01ef97aef141f7bfb502cfddd59b03e290828301eba8b0876ff4c78903f98ec5ed02fddadcef08119ff039b22b000a018201089b84c2cfd108a7b1afbe9b02e2bb8fea89033b9f08d7030200890303061e000702ad0102030000020308d702ce00820c00060298013195db8af11589a784d510b1f3d8fb07838d81c702abd9d5ed0542fb0988030200890282998fb301aef6efb701ec84cf8902e6a08ead03a3adedff0509f8a927c041000c01c701020304f5e386e926a8cfad05eea5a5a304a991e88f03c6c889c50504b5af18cc20000639010187858e8eef01e6d1dafafb02b9e0fac8c515bbdecacd4cf0c8fea968cafe9897019fffe8cbf301bbda9de5e1081ef5cd418a3300086201468fd3ff09e7c59b46cdf99521cbaaed32c0c9c917c4d38728b9f1e30dbdfba108028cfb10fb030200891efbb2aed936b1f4b3dd0aa990e4f32fc193f0bb25a8ecd39f03b8b0a1d132e8dacab510f89e98e70801d8b79d01ac98030200895e00060801030302000f0101000100
      (by decide) ⟨55, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block76 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨103,1,false⟩],105,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_106Block75 (.nil))
      15 745 0x5f9c9e106968ae70ab7e8850361930ad111000503f901061c01eab7d90b839dfe0db695b503038eb412b50302008915000505cc010504010303060025999f853dc299912fecafff14c0dddb06eaf4c90539ee0eb7030200890ebae9ef21ecc2e528a7e0b70301adcb1980330008018f01058dbac304caa48f07a4ada105a79fd90cd8bfc50881a8eb0fb2c8d70adbb1fd0855f10ddd0302008912ba87e1a737aca2a317cca3878d2584cbd1c511cbaf9ce107eee182af28e0a681cb1f83d7e7990801c8b314fc560005038d0183b5eff501a684e6e90681acc9a70ca5e1cccf37aca2a30280b9c38d0592d484e106dbe1a5cb0804d99a24aa0302008930000801b70102b302aa0082568dfbf90d90f2ed1cd9fed301a0b398fb3bec969f09c8d4f14bb5a2851991e0d70801ffeb17e4030200893100050180019ae0fb9f04c2aadc9b0488f6def503bcb1b7ed03968ee4a90382fdbac702dcdae78302c9c9bda1080fb4873ef62d000c2301020303af8fffbb03b1febae905d59cb4a30307bcee2998030200891b000802e40110e384cb9d0deb9eebdf158dc4f3f50338a5fb6cfe0302008919000a02cb010201000502bf010ba5e0835bd7dcbf1ec7f4950301a2c510af030300890aeff699bf018cadbc829b6d95929e9501ad8f9ad98d2ee4bed689018df6f0f5870fcc94f2836edec79181083bf109f70302008902ae86f4cd01c1dce3f901fad3f0e702ecc28ac303a5b997b10508f1e42ba769000a600155e3bed1e702dbb0e187b301d1e4ddeb9103de97b2a29902d4cbaf85f7052dc107830302008903030dc0e5d6f10eeaebcbd509e3dcc8db08a8adf0c30fbfeec68703a19eedc90ab8dfc38d0e84bfedef0824cff947ac56000a640142dce4b130ebc0d52dedfadb12a299c327f2eee70fa4d3c924f5a8ed0ca78dcf0802c39f12cc0302008927edadbdd708edd0fe9320bcd5819d06b2de94d516928bc1b11e81e297df2de18fc4bb35d0e69ae90802848eda01bce3030200895e00080a0103030200090101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block77 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨101,2,true⟩],175,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      24 496 0x3030303060006c0b98f0f9ed0cb1293addf0330b308bf1700083e0106b7b3f4be08a9a5b2b50f90dfa7fd0301919b0edc150006650100002de6f1b91ac39a9d1fadc6f32982a09f2decccf5052db208a21b000871017ff39e9e2eaff7da7c94b0ce2ad18a8a4ca59bd50cbbd5892e8fe6d401a386cd880e9b83ae01938c9bb57397b88f41c8f4f1639d86bc0d07b9a425f43c000702d30184f2ad8838fa93a85d889fa75cb8f4ac12fe86b80180c780ab378c92b712aedbbd082c81089d26000901c80190f7a39901adef86ff28ce9f8045c682e676e4f68c5481f4d906079ca025db030321000801da011884c1df768497b76cc7efad5ff7b9f559cf9f9956bb91eb5092f78f4cfee9e1080296fc15b80302008932d894d90180a38b852edccc987ca7c2c42ae183d701a38cfdda0606c4f4259203030089000036a8fbd772d1becb7cd89f8954e6cfbb0190e5e0855eedaff9019aecc0c368f490b70801f8f914e9030200897c0007220189c3b7b9018396bd9302edbdffb103218707d403020089020319000662010632014e8ba0ba3a9fa793018dd4d5f815cfa8e001878682eb6984d7c52d8280f90f80d5d30801dbc413fe2800062401030306000b96dfcf38c09cbb2bf987f512eadee906a3caa30501cbae13c8030200890000010100810000010300812e002d0101000100
      (by decide) ⟨87, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block78 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨101,2,true⟩],111,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_106Block77 (.nil))
      23 798 0x429491dcaf0183a6e2b85797c698dc1686db9ee52be2a0e824adbae2af0ed2c1e4b20182a1d5f3ee6cc6dcf5f165a8b4cbf22bb5f1fbfa2497c9d1fb0ebcd0d3fe0d15d504d10302008903030600398db9d93486e3dd1384bdf327aebabb31c3b8df06ac94d110c192f545edb5a70864ca0a927300094a0180e2b9f314c0a7b306fc858b5199cdf043d5abc81b88c4d00602addf11c90303008922000701e501d3d88f0d91caab20abb09904b0c3b917caa9a7055d9e09fe180009480183aabdc665c2d1bc018fb5cae471cddeda019bc0d88262d9e8d5060fa6852de32000064b010b81e8cf0ed0ede50f9e83fe10b8b0b01185c6c90557ef09e2190009019d0195c7b58c01a181fa8401a2b9a2d301adf3e7cb01afab909a01b3d18a87060eb5ad2ce103030089000007a8e0cb02b8a09905ebcd890350e509d93a00085a01030370b9cbed0ac7dfe3b725bdeecf6e8de3e108a2f4a6e304ece8ffeb0ca1cfc2ed08ebc49bf50801f2b110e62d00086901000000001ecedc9307ddfbec16e384c80f92e4bb1e97ed97054ab009ae1d000901e30186c7a7c27dcb8ba435e9a9b42ced8d9666d8f7c301a7eddfd72b99eedf11f8b8bc4be4a2e9229dd2c142e886cb19a1b6a3538da0d00d0c99f22af63b000c01e40106c185e024eac7aa0295d7a023b1b7ea33ffa88f5cc7e011aab885559b88d90841b109902400086f015f93cff62892b2a00193c7d6df5cc6b9894a9baf9725a098ee12f58efc6e82bbac5bd7b1ba0192b3cccb24d693e45bb2aef54987a5830d0add9729e83c0006700122ce95990eead29d0bc4dcb359cbee9704f8f0df56a5f8ad01d2faf5538082c3083dbc08fa2500096a019ccbabc00192938f803ed1ab8034998ec06dc6a3b732b7dcbd6be4f1b414f0b9804e9dcdf761acd4f443e5b1b756f4b8b40190a1cdab0d0a8afa29853c00066d0103030303060005b8edcb0eeaa0d51efcd8bf13c2fa9a23d5b28405368408d80302008902030000019af5faaf0184b6d2c30186fbef8870bcc79c2c929bc169c587b2259adbd72cfecfd8019f93ffa20edbb3eb0188d4d7b601aedbe7a46ab1bbc90d08eee527eb030200896b00290101000100
      (by decide) ⟨55, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block79 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩],103,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_106Block76 (.cons rankEightThirdlatecomponent_106Block61 (.cons rankEightThirdlatecomponent_106Block59 (.cons rankEightThirdlatecomponent_106Block46 (.cons rankEightThirdlatecomponent_106Block44 (.cons rankEightThirdlatecomponent_106Block34 (.cons rankEightThirdlatecomponent_106Block33 (.cons rankEightThirdlatecomponent_106Block32 (.nil)))))))))
      22 381 0x3030203000501d3010801c90101e301b7008205e8e2bd0dc4c6d1138ee9bf04c1c29b0a8be5890501e98310bc2000063301088b8bb70cf1dbbcf30582f3d2bd04c4f3e1f504a5f3e9d10bd6dbe3bf0bb7dbeb9b03e7f3f9890805bb891cc32d000a6a0106c7e3b1ef0ce8b1c1ff0297f6bba50bade2c5910ff8d8ca875da7beb705a89dc3ad198ec4d3f30802abcd12d62d000701b001b9c392e503f48bb69902bdeca19702a098cadf04d1afc7f369f9b5dd039b90b2f104b3dbf1bb0810b19c31b40302008930000601ae01020306000400062e010000030303032ab7bf9f0293a3d0db02ba8afea50387d9d9b903aec187830507e1b522802400087401020306e78f990103819a15960303008900005791ede30387ddf0b901c2b6dcdb02868edda702a7faddcd40e7c9c962d3c9ef02ebd2de99081588b638833d00062f01020301ce01ad00820cf8bbbecd05c5f4f6a114c6bec2ef01ecd1d28b10ed9b9ed9050193bb8001949d030200892d00060801030302001d0101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_106Block80 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨97,2,true⟩],159,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      30 282 0x11d4b4a322dedcb112c8c39318a1a5ed088b8ccf0542d309a9030200890203000001cd91f1c11aafd8b1f718c0fbfcaf14e3c3919f12f4e6dbd70501c7f9109303020089030300000049001506010704010974011e83ada720e081bf0a818f8d0af5ab9522c8b9cf0502aeb916aa030200891797aca233c9c28c3696f6f01ab88e9f36cebfd637bdd1a21bc3849e37f59a8808078bad26d6440006760107a5d3dd01028df315d7030300891fa3db9a17debde30206a9da25c70303008920000a2c010992e6b222b3f1f614eac0a92f84b7d821bb868b0501ee8114e80302008901030081002300050401030306002afff5b70ab4b2c62185d1a6169790ab2ce8af8b0501d1f814a5030200890000010100812800390101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block81 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨97,1,false⟩],99,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_106Block80 (.nil))
      25 394 0x7bcb1b6b21fef8692a202fec6fc941bb19bd8841788f2a98519f1f899fa15c9ceeafb08d0d2ddfe0824a105b32d000801c70110ebbec5079be3f90dd3e08b02b3f6d308ebf2e50569bc0bdd19000a5b0136e9b6c81cdbcd922cb0fbce12a392982eff98d8349bd2ec18e6daf136e9eff60803d3d014a826000676010501010701d00107cdfece15be9b9513c5f7a80fd5afce0ddd8be1056e9d0bb31900086c01000027b7d987269d89b40218959a34a01000066a012be194bbf32bfa97bb9d2dc2afb5ed2ddbb2b5972de3de8aa52ea6bbb3952eaee788a32ec7ea87cd0817bf04e92d00085e010be6d0f11aa1f79517dd8bfb12d3b5c7108ecaad056d860ac8190008760120c2c6b623bb81fa0211f28230b40e0006760104ba9bb2e39f01f4b0a885fb01be8990f6b551bae2d7a91b93cbc7e305109a04950302008925001606010303030306001feabec522cae5e52385c1d523faf9b524b5d5a50546f209c003020089020300000eeed9f232ed8990020bd0e22bc5030300893900290101050401030305000400
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block82 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨89,2,true⟩],191,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      28 727 0x9b1cba124989d850fd1d7eb0c8889d71d8580dd053abb09b1190008700129e1879e1486fc8e01829cc2e06cc2b7d035fe83fd5e9deae227d9b78f2bb496a00182e2f2b611ffabff6d88e7a6018a98b0d853d3fd850d09cbd72b833d00066e011fe1a7b10dcea39556b68ef11feac5d504c4e18768d2b1b14daccce33fd9dabc0838d709ab250008740155b89dfe29f3d3c077a8af8b4be3e4cd6cc8d1862ef7f9874fdce5c0578994fc77ee81b524989b824ca9b6f70186c6e0ad19b8bcfd0d09a6a52ae63b000801fb01030306007190c085419eaaf525daead70180eaaf63f6d6bf5ae096b548b396a13f9cd6970833a9099929000803d60114a3ad905db6de8331adfe9a7ac1af8d4eb8cfa45891bfd20608b5e72a931e00064e016bc0bce33feab5b54da2d48f35e0bd99689391c34398dbf375cbb09d50d0facd0802c0cd17d10302008975fdd6f91bcba88910a5829b43e5e39438bfbda616cccbdc0607c1e728f7030300890000119484d70bfccbcd10c082cf0302aa8016fe030200897284a3cb7dacf8d449ff91b355a7e6bc29e4a89c5db7fbee31f4bdce77a1e5d74bdea7b73d9d92d75786fcc048c5e7e01d82a9c00d06fe8227e8019e000a6f015de4ae943bbae5c94c9bce9d62c7af8d6ddd9fc573a897e17ebe889901848980b508029adc16d70302008965e08f9655c0fc8561baf2e6519bdfd57b8d899d0fb297a839a3c0f020bea6a24aafcfea2984addf3a90bcd918e59ace42d6c4960d06d09627a50302008900000303060022dddddf22fecd832aece6e50bd4ef8113c388e3050285f3169a0189000a31011f818cff35eac0f968f7e49b1f96ae8a419f9af652a3d1ac74acbe980185b0f4ce0801f9b0168e03020089010300810000030317ceedb211a9cda718d7968f27b2a7df2edff0c70501df9715b50302008907a9dbf7a904a5a7a8fd02b8c9a7e306e78cde9f04faaedd85051ebb0880030200890203000003030203010100817f00350101000100
      (by decide) ⟨95, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block83 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨89,2,true⟩],133,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_106Block82 (.nil))
      20 610 0x3d4ee9214eb80ff0a9b8f930ff7eae205a7f8f60571950b8a1900083d015fdeedb063bac0aa40b996df4494e9d92193c08e4682d3960612c8c332e61e000703ff01cd84b30982b3ad06f594dd0368860b8010000863010182f0f0fe1bc7a39634ad93cc5af6d5cd67e4c0f81ebb989f2ba983ca40e08be74dcdf79251f2c5cb7497b99378bc87cc0185a9f2f70d11899032b73c00066c0109b5e987089cf0f20391f8ad16a4e2ac1199e9e7055fe40ad01900087e0174b190a4768aee8f0183d8dce70185b2bad20185fb84cb0188fe8efb0189c6d8f4018abfd493018b889e8c018ba0b6df018ce1fbf7018cfa94ca018dc2dec30d0fdbbc30db030247000a02b8010afbbdda04d9bf8241b5c58854cec7a601c8bfd634d884cd3ea4c5dc14e1c1f408549b0aad250008730126e1c2a240c7aff90181838dc80cf5ebb615c2bad343b0b6c34bfd85e05aa7b4bb62f483d865e2f3b77cd9f1af7fc8e18e018895b0ab0d01fcd111f73c000a720110c3a0d53e8498c125c886ad4585e58954e4d4b72cc9d2f53ca8c2a3148dc0e1084f950a942500086c016afda6ce76e2958a4795f98152fae7bd56f1e1d13cc5e7ee40bce28276a9b2f17aa0ad854ca1d0be0186859bc15886befa5bfdb98e0d01edc011cd3b0008018b01084d0115e4d2f40e9981cf1df7d2da1bb3e2a30991a0e10545cb09ee190008450151c7d1ab66c688bb6995efad7e94a6bd0180e48daf0188d3c285060bb5b72d9a03030089000003030303060003e3b6f90bb68ad103e7ae9b033eab09d2030200890203000005d7eec79e06d9c2b1d1029debbb9b0301bb8110da0302008903036000270101000100
      (by decide) ⟨66, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block84 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨89,1,false⟩],91,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_106Block83 (.nil))
      20 640 0x1393dacbdc04a9fafa9f01edb4d8fb108882e28f01b8d3d3b54f91c8a90f849094a01ab0c2e3082fcf06902b00084e010b9bd9a5cc5ca3c4bca55080a9d7c442d5cdb3ce1ee196e9b71c8482d38556c293c3bd1ad5b8c7ec5593c9b8a44997b79fc747e8ed94ae3becdafbd117f8a4b1ba0d2b8905f146000801900126f3d8a93c9dce890cfbf2e333cb81c728b3dfff04a9a6a1368fd6cd12859cef086a9a0ce425000a019001020309800589008202bc89c18505e7ccf1fb04c2adcab50a9883a9e901f7eefba908f2e482a352cfd3e307cdc4dadd0802c8d0169203020089000000003d00080193010f868ccfb30a87b5f2d203ad91fbc60324a105c714000801c5011ec2eb8728dcd0c61fd6a29a298de2f70dc9c5c22087b4cb04c397961781869f086eba0cb625000a01c5017cea82934ed5a8ba0187898aad58f4b0d478e99884079ccab22791b1e25ca9b3b27c9e9ae20186efe7f24e89c18958db8e9978cff5c90d03d38415c33c000c028c0128eacfee8d55a9ba9ff85793c7c1e70dce9acfaf43e4c5ec8929fb98f9e16091c496bb1d86c2c0cd539ceddda716cc97a48309d7c0eaef438b81d5ee039d95cea50d1bf405a146000601ba0106003681958137a885e52b82d9eb01ceccb312b881f740b098f90692d5fd348aecff0871f10bc127000a48011988d1867fb39aa421e297c901888ce0e72abbde8c2daef5cd0615a09a34e10303008900000be7a6cf13e6e3d31591ade917e6c29519918cab0576ac0bab0302008902430005450126efd9a94a8fbdfe48a7c3d46bc7a8a918dabfaa37eb99b872f1c0a247b3c6bf0182b9eda9089e958e17e6c2952bbdf9e366c4a0cd0d02e89e13d103020089030341001f0101050401030305000400
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block85 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩],83,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_106Block3 (.cons rankEightThirdlatecomponent_106Block2 (.cons rankEightThirdlatecomponent_106Block1 (.nil))))
      22 232 0x2030203030305000309000501ea010cd4a4c90e85cac50ede9dc3030ad6c221e61200083f010299b9c78ddf02e19a8582fd02f98fc4aa8703818c848cb50454bd08bd030200890303060014c59ae711b5fd9b0feeaeb50309c6de20ed0303008902030000010300810203060016af8ec6951d8dfe8dd911b2eeefbb07baafc28719f4aea7e914acc9abc102be8febad08d1ba8da314f88ed18f1b8bb8f3850a2fd206fd7e0008300101c6c682d909e2ccf4cd03c1afc49707b782c7930195e596dd09b1ec88d10390ced89b072c9506f0030200892c0017010105040102030503000e0101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block86 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨79,1,false⟩],133,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 413 0x30308b4bae30128b406cf030300891adfe8d90105ffea1cf003031b000801ab0117b9af9755f3d5c346a4dcd946a39fdd36d4a6f34188b8bb17b6b59f31b9bfd107e7bcb521eac6e70a029af111c3030200892fb2eda0b502c0c388f91ac4cdf19b4de2cefae708ec99fb8938f4afcbcd50f8bab3ef0729feea4cb35b0010029b0103e3c0a501a195b735dcbd03259406c90302008910fab49106ddddc510bf93bf0fc8d29b19aa88950f8db1c918eee7c30705c1ff1cd536000a70013391bdb14bb9f19557ce8b870326cdfa4bec0303008916000a01bb010bbab3d553a099018d97fb03e8e6c704a2dea90596cded05d0c5cf07229a06ad0302008906d1a28f0ebbcd9b12b0e2e10c90a1c51085b78b17efe2971be4f7dd070589f11bd8030200894a00066b0138e2e3d356c3f6af36c8b3dd3293d3f11298919f45a0fb872ff9a3fb25a5b8b50ffde1a905a9f5e30a01efb710e70302008909f28595a92aedaaa0fd3baafce6e741a2aca1e351dffee7cd15e0e48ba1269eb6d18b0723c59b49a0030200895f000a130103030203060002030609000c0101000100
      (by decide) ⟨66, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block87 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨79,1,false⟩,⟨109,1,false⟩],111,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 601 0x3030200076d0106008101db020d2937300c4e02ab1e2e530e020c1400066f011e8290b7cb2eb9dfee8736d5c7c9a567fcb5ecd970989dc7f71d96f7bcdf0180cfecfeb325b2df97fd0188ebd4d9d12dcec6f39b0a01f6a30ff0030200893e001002c5010303070001d70262655a019019520d1830180505260c080201021205020000030321d0b6d1f918ece2848d47dbc0d4972db0c2ead35c9fa1badd56b293dc9553bbccecf11edfe0be9f1be999cefb4dcebf8ea90a01b2bf0dc2030200895d000e62010000028f02293c291e660184292c01d1070a05028d0203001800050401030307000c35252a35240b0185784f111d130c0c0110000000207c0f1a01a31d123f01210a0000002d0401ea7501394d42121842070c36000f780101d30401000077e6a6f502d9e5c9e903cae59ba30315dbba35aa0303008957f392edb08547ced7a2d18913b6bae6ffcb3ad585b3a6d706bce8f7d59936acbfb8edf14ea4aad9ba9d0294a2fd9cb31a8c8e9de8df268883ee8ef50a01988098018d8e0302008966000a01010601c901030312ec9bcbed11c5d9af9110f2b8a0e30cfef1cacf0cabd0bca10bbccefeb90b858e9fc50ae9adf08b0ab1ed91970a968ce1dd0a0fceca2a803a000601850106afdb81cf099cd4b6db03aa9fa1a10bf18bc0c505fed6ab8b0381b0d99308ebcfe0970be0dfa3d902f99acadd05eeaa8e9f0a0ba8c123e1030200894fe5e2f0a30786f7b8abbf0aa2c0a3898d04b3adeabae107cef6d598af07daf6c4d59701bbe4ce93cb0af6bfafb2e504d7adb8f19901c7e4bdd0b30a09d1bfea02f5ab03020089018300050101000100
      (by decide) ⟨55, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_106Block88 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨79,1,false⟩],111,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_106Block86 (.nil))
      13 1024 0x10b2ceccfd6fa9e4a104f2b6c89305bbc4eeff09bed1d2f106ffcdf2c911c4eb9ad50b82dad6bb15c7f7fec70f85e7baad0a3f8e0735000502e7010586aac08704debad8d304cac2e4f903d2f3aedd03befbbb8303a4b0f68b03978bd3cf0390b982b1038393dff502fcc18ed70a09af9a22bf030200893c000503b70105040102030603000501df019f871c98f6f311f682e9109fcaad05fcd6a302a2d0eb0fb4ae8f15fd9ce10591ba850bdaa8d70a2ea006f02b0005018d0103010006200130f5a9a714fbb6a306febce10302c3e5129a03030089030300001a000705da01d49bf102c7e4e50281c99f069bd3fb05d5b8b507b7cead04c981a906f1b2e70482e5e306ab97a10a01d3af0eda2d000601900150a78ae6a1019cc6bee2d501c2d698e0ef1ae2aea28b40f288a0a5018d91bc9cd901b3a1969af3070183be0bcc0302008903f3828dc9038197988d02c8a1ddaf030182bacf0182dd48000a02880112e1c7b39712caf1d1c306e4c3e0d906a0c2bbdd11f09acaf309f9dfb4bb11d9c4e99f15c9b7c3d105f396f8b509e389d2e70a0bc7cf26f438000601860109d594bbe703ada4aad307c29e9289039cb1becd07b1aba6830887acbacb0189bb94ef0c9ca6a281059eb4fca501dfbca9b70a0798b21ed8030200890be1d18ecb990b8db085a8ad0ae39fc0d6f708e6bca4eeb308bcabe09cfd0cf4e1cfb0b507e88ad6fa910ccad18adeff07bdfa92a8db0ca0c0c68dc90a07919aaa02d9f00180000601a5010a03da01030306ade5d301fdc2af04f8f9dd028fa1f1058ad99f5ab5fb03d5eda9072af006e30302008919bcf5cb0106aedc1dc3030332000802cc0144eec3c52ce486c920dee88b3697c9972a92aad939a8dfb11287eddd2da3c0f30682cf9f219ea2b50a02ac9411f6030200892bf28cd39f25b1e4eceb2291d0f9d10ed0d9c6b50bb0c5d39b04f09dece701d089f9cd072cc7884e905b00063a010601e5010fc1a2d513a4daa96797aaeb72c1d1e722b2b8f95bcad6c12695f0cd0bbbbdd37a88c18f5fae8e950a01c3f90ebd2e00066e0103cbdf9eab9f03fcead1eeeb01d8f8a195d102ec9abbe0b548a88b879b02bbffdf86a379b3becae7188daead8903ceb1a2e7cd02ed8b92c9ef0a10f004a0030200891ebdf2dd38c0b3c145c1d3f30193c9969f01a0cab6d101baccf7b501c7ce97e70711a3b230d36800077201a5a2c98b1debeda2c728cf92cfa502e1e0edd90dc5869ab7609fc3f4df238bd0f3f304c1d7b3bd2deef6a0d10fa4fce09b0a78f7de0180db03023a00065001030303b9c9d0a303c4bfbbbf03c9fab18d03eadbf2e103f096e8af03fb8cd3cb0480c7c999070adbcf26a803020089000008b1ebbcab0e86d0deb709c891bfbd0306cec69802d4c6030300894c00060801020302000d0101000100
      (by decide) ⟨55, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block89 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨79,1,false⟩,⟨103,1,false⟩],105,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 551 0x303020008019401302101d4436525591a01f9030a0d000501010b018401e90100060184010501860106008101f7050005080101f60402000003031f92a9ae9955e0ee83ad718890adf70ab0e38fb325d885b9fd4a8cb39db55ca6ca8f9165b3d5c7ff77cdecb9db0180daf7f2c90a0284d010aa030200894500130101050601070003030303000000000a000601d50102e104010000030300800303070001f30217647f0d217575083315181602190e0501f1020223011f631901af01b8160811020c0501ef020500001cc3c0d787579cebf4f3339db6fee960d1a3cead3cd1eed8a377ab99f68f53abe58085071cc705b3030200893d9acaf1b13491f3f8a52fcdc8bbdf14b3c3d0bb0fef9893f52bff8ee7ed06e6c19ae927bae3aba702a295dea322f6b7eee10a01c7f30ea60302008901a2000c01010601e80102cb90fcb101d3c1bc95038ba5b4870301c4f7e3019194030319000601c70103030492d892af11d0b9aebb05abb58cc107dcef80e50ebbdfceeb04b6abc6f308f5cbfaf70b959c94f90fd4bcc8fd11f48ce2ff0a11b9cc2b9a3a000601850104f4fcf3d70ebeb0cc830bfa98c8990bb2ec919d08eed48db34de892fb03e6a485df0cdbb3ef9101a28c81f50a979beba70a0db19325eb030200890690a2a8ab8104aba79d96b503b8e9d7cc8f09fcb1bc8eab0989f3f6c48503f5e497e0fd07a4f8ebafb90383a6d296d706b2bba5e5930290e98cccb10a0ae2c6b903808803020089018300050101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block90 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨79,1,false⟩],91,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_106Block88 (.cons rankEightThirdlatecomponent_106Block87 (.cons rankEightThirdlatecomponent_106Block89 (.nil))))
      15 626 0x20305c1d8cf016bda099c0303008964c1afe77eedcfb3018c83df9921c0bacd2ed6cab34982e9ff5698f9e5070ffeb2289732000a7d01057b010877019a93bd10bac59915cade871696e5971ba6fe850e83eb9507b2a1dd139484830cc2bacb18a49cf10a61b408ed0302008902aaefc69f03b1acdaeb03f4cba59102acdccaa502effb94cb37b591f303f6b8a9977ad3dc9904b9d6f3bd01bdf2a6bf0a0ebaee26cb660009029601050401020100050292010bb7bd9f0ad292eb16b6bbd11486bcb507bce99b06f9a2a306d7bee712ddcb8912bbe7cd0693f7ef0a45e9072c000502fc010ff8a7b7010aaedc21a60a000a038401030324a0a1b529f380f92cdcb0db3dd4cfa740bdff894690decd48fa8eaf0775c709f4230006610159b3c8d903a4fbed0789e1b71de6c2f321cba8bd07b4a7f52994f3d10b998dbf2cf9d99b0efdf3890a03e8e5149b030200893f85c0c59b32a1ab91975aacc0ab953480808f895c8b95a9874fa6fff5831ab7d5a7810748c789588e5b000639010a01f40102030480879304c795a901c2b1e303528208ad030200892f80ddb12ff2b1eb3098a3a9030c96aa2428000541010501c1010704010600030313df90bd04b4f1a109d0d8930f95d4bf14b1bbb10a95a6c905879c950fb18dbb0aa3838714ccf4ad0a3ebd07b603020089030315b9b9e5870dc4e3a7f316aebdd2e91898c5aead07ba94c6a3198dc99c8f08af98b4850709a39020af03026200084d016acf92ff09db9ccb19d5f1f179b5f1d508c7a5fb1deaed8328bcd0c72de5c2a938b7a5ed3de097cf0a699809d10302008939bce7a74e95cca358c1fee10340f5f155d303030089470006080102030200110101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block91 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨79,1,false⟩],339,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      27 155 0xa10010201000608010533010000030306001dd1c98733e5fe83658cf5ad01c7dae48101f981dbab051bd808fd03020089010300810000020302030303310006250108b4cead0281a68de101c88fb5af55e284cb1ccbac990517e708d11b00062d010303000004db9cd6dbf10492e0e085d506c4a3fbcffb03eec2e4dac706a08680a4ed05168f08c1030200890000010000813100310101000100
      (by decide) ⟨169, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block92 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨79,1,false⟩],285,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_106Block91 (.nil))
      17 311 0x1ffffd09701fdeabbc303a5ce808d03dd96a8ed01fcdff199018cc4d5af03a4c3b5e302b4a899f90839b10b2c00054c010203060002030600060192010780c49501239d09a403030089010400811100067f010a6b010180b5bdd115d6e38501c6bd96fb5587f7c71cada7ed05269a09dd0302008918f0bfb32894ebd14d90a69b0372cf10ec3000062b011bcac4f71189c0f315b9e9bd1ba4f4f51e9abad11fd59dbf22cae39b2485c6890822c809a025000c0186010203000003030303000001040081000000002dd8e6fb5a8ff28761c3dec970abb7cd77dfa48f0521fd09ba030200893ba8f2f135bc93fb11e9b1a90365f910b140000a3a0101f5fbebe945c0edbd01f9c7d2836afa90ef23d3b0a50520b509af030200892b9afaab0eb3d3b949b4ea930361a0109e0302008934001f0101000100
      (by decide) ⟨142, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block93 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨79,1,false⟩],265,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_106Block92 (.nil))
      14 819 0x1a38aaaaf02b8f5b9ab01c49084fd28b3bf950383eb80e902dcf3efaf028f85ccbb01e88ebb81084d900ce32c000503d7010306007feabedf36e4bfbb2ace94f512a1bfe9068b95a3054aad0cd703020089020306000197fcdec701b7a2978377c8fffd01c6f4f3a101879bdc9b05109d05fc030200890cd5bb839503b8de919908edc8b1b702968da0cf05e3fee0e307caf7c0ed0b98e981810cffe1e18b0830d90aab720006180125e986af28e9aaa50dcde3b70301928d11f412000658010af1ed8317a2d5ef03d0cf811fda82d91dbb8aa50c87fbeb09e983b718fd99bd082c8809ea25000566018dabc4950182abb4c9019bd1bb871acab7ef2bb991c333f0bead44df98814d96c4eb0802b4b91a8228000703b40186dfb3eb8901e7e0869c8d57cabbf983028a83fcbdcb4da08289af79eeb29ac101d38b92bce501ffd9c2cdf708018498118432000502ce019793acff019c9ae7fb0287dca9f503978981ed03dedfade90482cac3e704caa0efe304ee8c85e108079dac2d892d000801b7010fe2f8f301038cc91dc0030300890e000a03a0010303018a81c49102bcfdd48503bf8a88bb69d4c6d701ebe0fb8d052fd50aa21f000678010303000006988bfb012b9009e1030300892ba8d3dd0102adf419eb03030089000001cadbbf851bc4d4c5b93f9988a2d728c1d188d34c9684e5f1050181b110f403020089038afdeba302e091e9cf04aeab84a104ebf6e29902cadbe8e501ba8eac8b0498f583b70388a7c6dd080789dc2cdf72000801f9010104008104000801f50101d4d29379c59f01b6b5f5032ddb0a9d030300890bcc8d813dc1f2ab4e93e9b90301899311db26000658011783eead1cf0898112e1d98f1bba81f71fe696ab11abd28515d7e6b9079da2930829ae09dd2500056501a19b84bb458bcb8701a4cd8ce97dd3d3c11783eead36ef84a376c5b08f0196b0c6850802a1c519df280006670102879ec3d28701eac4a08f8357dfc19bad01b084c9fce54e96e085811d9feb898f01d7b2dde2ab01a6bbe8e6b9087c8b10ed0302008901d18180d159c9c9b5029b80f0bb049cf5a4c31dedede75eaafae901dfa594ed029fe2a1ef0806e4d02ccb030200896500080a0102030200110101000100
      (by decide) ⟨132, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block94 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨79,1,false⟩],251,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_106Block93 (.nil))
      11 504 0x2c69d84cf01c0dcc8d36cdf81c502ef9391b502b794e281029b95caa701e3979af301c7988399085db50dd9030200890303060003037ed2bfd902f0e5fe9d2a9bbff303e9efddbf01a3a59f950534bf0ade52000c0287010203018cdad1b59501d9dd9596c92ef3c5e7870192859aa18301c3ce84be810510f505f224000626017feca1a1bf36e5a0c59b01d6d5f3fb9512a1e0978901b292b3cd830532df0a9a20000620012491edb92ca1e9bd1ceac6d330a9e7bf20f2c4d50502e39a1b811a00065601089bb5ebbd1c8be89dd10a00053601268481b6db0cd6d5e7c90501989d11d70302008902bfe6f88b04d29affb70495a3b39919adc2b1039bb49add04dcb7c6f302debccebf049fbffad50808a9ce2ee541000a01d50102ab0298008206000c01cf01030302ed9acfef04aee7eecb02b5bcc6e502f680fbd97cd5d3f30535980ace1f0008019a010303000009dc958908cac7cd0a8e938302ee97ef04b1e3a50530bd0a8b03020089258fddbf08c69b9b1dc6bd951483a7892983c9830502d3ae1ada3b0006570140a8c8b79b2891b5b6e7508dd5f9894885faa3cd1881fe8bef050191b811bd03020089049ae9c5fd03f99bd2f104dea4a2bf02baaed6e701a8b3f0fb039fb7a6b5028dbcc0c90484bff6830807fa8a2ea0030200895500060a010303060300050701020302000b0101000100
      (by decide) ⟨125, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block95 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨79,1,false⟩],243,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_106Block94 (.nil))
      16 260 0x3f9caa1cc01ad8ce9f406eabce5d9049dffae8139d9cdfc03cec58ef408cad397a60598faefb001b4d58fab05fe95dfce07c8cbc08a03b1d8a7f608ade6b0a80d0298a01745000501b701030306001adbfed72ea2c2d331c3cdfd3885e4d13ba6effb05488e0c96030200897e8cc191018d8bb1d52a8495db0194cae9f731c3cdfd0503f8e2209a3d000a34012fc1e8dd0144f20c84030300893fdeb1a701f9ffa7e3159fbb8d01bb9fe2e1028e9ff6cb0503e29f1fea2a0009420109080101030081030306004391c7db01a9bbca9716b0c2c9019ac5f3917a92c6cd07baebc301ac83c8cf39abedc5083ecf0bdc030200893400060a01010400810400170101000100
      (by decide) ⟨121, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_106Block96 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨79,1,false⟩],235,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_106Block95 (.nil))
      11 690 0x30303a382c88721a5a68302b6abfaad02e0b7fc8175bda9ab0533d50b901e000a029d01000008b2c8b104f7ec950985d5bb07f28c8702d0d9ad053bc50acb030200892883c2d72bf691932cc99e9d2defb8b12ec2c5bb0503a0e91c8139000601da012896b9934889e19f3887cbd11883a0b508818ae70501b2d112ab0302008901d891f6fd01b887f5b103e883dcfb0309e2bc30c2030335000903ab01030602000903c40127b8f789218ce1cd0d92fd831df6d6ef09fcf2a50554cf0ccf19000603d00101c8dce2877ec1c38301e78e8b810304d0aa21b2030316000c03e60131b5f18315978bef0188b9cfe10787d9a57aaa9d9705118a06b30302008905aabeccf907bca3eaed05e7e2fde307d0dad0bb02bee1a3cf05fc99e3b16aa0b6c504a7d8f6a708339e0b8a4a00081d01030302e3c1f28b76c0d0d927c09af30301bc80139915000801b70116998baf05bbb08b07b383e513b6b99d0ba2ab9915ae8cf70d99fef317a5e0d10838d90ac5030200892a8189c9269fd0cd6cbcbdc36bd1bf8b6b9bffef249494c123ded5a56ab181b708038cf21bf24f0006600101f8a9bea9338dfdd952e394e302ff9190a301928dc2f71bcbdca101b1e2da813ba0f3ab0801aa8c12a10302008904f3ecb0bb049faf92e703a6cfab8930a4b0c101b58fdbcd04b7c699c33caff3ef03bee6b1e50809a6d830a95a000a360104e3c6bfe101cbeceacb43f9ce990348f30bfa0302008979c185c3a728c0acc18d66abe2caaf0303fea51fd103020089300006230103d38aa0910df3d1aadb0afd97b3c9031bf48953d815000c650102030000508c86c753a8aee31ad9aced08aeb2f554f6c2f17b9acaef1ca7c0fb42cbc8f90850c90cc80302008902034aceb1e11ffd838501d5e7dacb4eb090d30ad4abd702849ae89901c0bf839d019ed190df0804b48121a0030200895d000f0101000100
      (by decide) ⟨117, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block97 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨79,1,false⟩],225,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_106Block96 (.nil))
      11 622 0x7cd591ff01b7a88fd3018ec9efdd58a1c5953d8daff12fc3a59f14af8ffb06e585a9080180970f920302008903a0b3daa103c1e1c5a305ccd09db305edfe88b505f98dac8b0482e8b596048df7d8ec06d287c9bb06dd96ed9104afa5c3ee06fec4d89304d0d3aef004dbe2d2c60d0380c51a9d030275000804830155dec7d56e8699b9018ecdd6e724d7b393459ef0c10532810baf03021c000603df0101dbc0e9bf02b2ce9295669a86870301c5ed13d914000a03960103fbe6f101d9d0d50aa6c2bb15e2afc348c5c703b7c0e90995b7ad0c84b2cf0815b6069f0302008904d1f88cf7d302e192fff8ff03ac86f79ff102a9eda3b18904c1eee5edd502f4e19ad7fb058ce2dd94c703bfd591feed0840a30ae85d00067b0102032692bbdd1dddd3f119c39ffb0303c1fb1ccf14000801ad0101dbc593e15e8bad85499786cb01a7fca5ff1faeb9d7019387ffc50aba939d7e93d98b0801c0eb12de0302008901e0e0deaf02f2ceddab02a0a0e5850387e48a9d7bc4f4b902b5b691f72996fc9301e38899d1080ac5f131c959000a37010388b39cfd04d5d7bcff08ecffa5d50352d20ca10302008958a6f98deb76a3a6e3f953eca1bbd30304c2c320b903020089310006190110fa9dedc5011fd1d555ed03030d000a6801020300000190a58c8b6cb381f7308caed90182d3df815ab9fced46ad8be31e93a9cf0a86b8c5085bac0cf20302008902030298a081fd01f1c8de9101bbf1baff15ebd1e750c2f4db01fbc8ddd51aebd1c901c5f1bac30804ffb5228e0302008960000a32011a8af2ff08d8fbd502f2fec70374c90ee0030200892fbb9ca30102dddc19c603030089000003030628000a0101000100
      (by decide) ⟨112, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block98 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨79,1,false⟩,⟨211,1,false⟩],213,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      8 540 0x31858bf358cad8bf10acaed11dc3c89572f98bc70530fa0bec1900061d01030301bda9e19901aad8f9b302908985910301c2ca14c217000a02920107eb96e506f3f6990af1d9f71099b49f12eda1b3149797fd16eb85911894fbdb0848f20ba2250006029a0108be8ec3258cb3af2287b7c11e80e7d91bfdbfe51afbebeb18f8c3f717f6effd0803fe9f1de8260009038d01f7caacdf39d2f8b301c3cca2dd028abac7ad0184a4bbf94199b69f028e9de6a301cb92e0c90801dad613c2030200896bb7c0c902c0aae2ed01f99385e302efc9a4cb6ae3cbcf02a8b1c7c123cbeec501e199eab7080bfadf33d25a000a350114dbe2cb06f3f69906defeefb3035ddc0ce30302008957d09f988d1d9adfddaf62c9f3d3e50305908421e72b000a0187011188af9edb05d88fdfc901f2dacac30323f09d59b91500086801066401000032fefddd6bd7eaf17591a7df4fd58fa7018884a1bb598ecc950191bddea962c889830867ca0db7030200890203028ff5fbcb01edffedd701b98e8e9901d187f3f14faacf9d019c9694b31ab8efdf67a4b4f50805d58b23c55a00086e010203068e93a2e10cd6d8f38509ee8ca0cb0df6d6c7d3049cf2fbd70b8e89f59901b4a6a99d08a5bda2df0802999416900302008934deb2c6e7019bbfd2e1c378f8cecbed0299cc99ece533eac6a0c101f78595d78f11a3c28aeb01d4be91c1b9080fb08c3ac7030200890000000001040081000000000303000000007c00
      (by decide) ⟨106, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block99 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨79,1,false⟩,⟨199,1,false⟩],201,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 735 0x598cbeaf2697d1cb4fa3aea50cdd9b9935e8f7f3052ec90c9919000618010bfee08d2ccc99af0eeedde50301ba93159012000862010cc7a7c305b0ecaf0497e2c1129aaed901e5cee51181a4eb4cc4f70fe89afd0819a70623000501a80138a4f0a2c903c4eae2c18d12e1d08bc303b8a9d7e48b02df819ee0af06a0c5aec1048591868ae501acb0acd8f7084bf60bcd32000a01de012bc0da90d546f6d482c90ec09e85c724ee99deef308597cbc335d0d6c1ed40e7d4aec146b393a4eb0801becc11dc0302008907e29b8bd1ff068187cac7db05dbc4aab0d505a9bfffbccd0590bdea82c90583fcdfa5c704eafac9ebc304deb9bf8ec10804bbe41ed968000c01c201054601019dd281d701c1dcb4f9018794d6c10289f19bbd1400053c0102adfbcedf01cfa9bd850801f586148c0302008904a48bdbdd018fbbd2d1038c84b9bf02b28f8ce7028594b6bb04aed7f3d50481dd9da901ab9f89e3080db3ad359642000a370106cce59ba708c5c8d98d0998bf98af0369820d94030200890ec7ea989104eda3b2db5abadfc5c90305df9322e703022f00086d0109b29781f709bcd9a5fd03949de1ff03289a885c8d15000801bd01064a0100002fe6bda13cfcc5c50ff7bf8b61caf8d343c7c9d734c5f29916c2c39d07c0ebdf0874890dea03020089020354b4f0af019dd1d6cb34c5f2990306acc424cc03034200066f01020312f1a1b3f50ba0ebb4e9158792f5a704cce2d8cf12c1d6a0a30eb38a998d0695f28ae10287a683cb0802bb8816e503020089018ac0c5be9301ecc6e386bf01fcf2bda7f143faba96c9029dc9f1ead554a694b7fb02adf5cc8c8764d1eed9ad08119dba3ca567000869011ce7d4e98b2bfd90ba9753b498c1d919a393c8b133c7eea2dd40da9bcff35afef6aa9f6891a3d7b50801c3b511f90302008911c886a9e51496f78c9923b091d5f71a8efaf09f15beafbdb329a895b9fd24d7ca87910c9d98d7db0878ce9a019fc3030200896500050101000303000000000700
      (by decide) ⟨100, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block100 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨79,1,false⟩,⟨193,1,false⟩],195,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 642 0xecfa8c906a1ff8d6586e0a3028baaaf60f08bc5052dae0cb1190006180134f998db25abb6890cb992830301bdbc15ba120008019b010bdb9cbf1280a69b1386bd9514b9b18d1592eb8915bfc8871699828316c5df81084fd80be425000501a5010340b49effd31bcd9fc8ff44e6d18ff11d88daf9890999dfedd546a28cbffb32b391b4c728bbd3eeed0801b9f811ff030200890983dddbc6f90198ac98c2fd0691afefd7d303ad82f0b39b06d385aac0ff08a686c7c7f1029bd78e95d503eed8ab9cc70804adea1f9669000d01a70183e3c7e1019bd6d5b901be87ecef1cfc8cef0282ea9bdb3fada4a502a59bb39161debbdb0801fcd514b40302008902e1effab30197d4c6df32c6ecf5030de8d735ff030300894600085a0101a7cdb69103c1d6a6db049fd9a1c90373fd0dae030200892e8af3f2f70faea6d0fd5dfb8ba4ff0306abf023ac03022f000873010de9d2fec10af9eda4eb03d3a4b6f9032cb3905dc315000801c5010650010000020330aac28728ace6933df6ecfd5ad9cbb5698afad170a3d29f7ed581bb0185edd989080180980e852b0006540102035fecc5c901a2c4fb8d3696feaf030781ab259415000801c2010203020314fbf2b2b308fe9ededf06fed0e69112d2c486a902ffb4f4f510d2f68ddb7fe6fca70ed3a8958d0802dbf91792310006380178a8c295c501b8baebded9018fbbfebbb701c096d595ff3dbea3f4f3019797e7f2dd14bfb6d1d16e98facfbb081383d03d9c0302340006510117cdea888d3891f78ba107efa3adaf0f8cd0f59712dba7d98b4a9ba8fee54de9ffe2d919f8d5a0f30801d7e8129c0302008910b8c2d8eb13d9b5c4f715a9eefafd03018599b101a1fe030300894d00050101000303000000000700
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block101 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨79,1,false⟩],193,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_106Block100 (.cons rankEightThirdlatecomponent_106Block99 (.cons rankEightThirdlatecomponent_106Block98 (.cons rankEightThirdlatecomponent_106Block97 (.nil)))))
      17 290 0x3030200060401060003030000020308000501bd01e6dcd90143e00afb0303008902030b83dcb2cd0bbdf690ef0bd1a9b0a503019e8c10df0302008903de8e8797e706faebd7aee307bfd0cfb2cd058b9bf3cd8508c99abfbaa105d080ebd0ef098dffb7be8b0694e5e3d4d90803daa41d800302008961000601aa0121b589e32da2eca1209498cb0301cba112fe120005580183c0b39501cad2d8a956c0918704bbd3d88f03ee9cd3a303c7c190ed02fa8a8c8102d3aec9cb080b8eec329d2c000857010303020306000600084d0103b7edf908d9fed3128288f10360a40d880302008902035c89abcf029ab0f1eb01dbd0d8c529befcbd5e90a5f902869392971fb08cd301c7b2f8f10805a1fd22c9030200890000000002034b00190101000100
      (by decide) ⟨96, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block102 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨79,1,false⟩,⟨181,1,false⟩],183,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 418 0x301000501cd01063a010ecfd984a131a5dcf18b3ced88ead903188207831400081c013495e0bea345b48aa4e14b93c2f1cb0349dd0c9514000a01a9010c9ca3f50bf6fee923a6e9a7239ec4cf239ab2a30be2a38d0bde90e123928dcb0804b9a5209826000a4d010fdd86a5138dfe8b228da2810301fef615890302008964bec2bf0398e4ef9b03cc95f6d502bbac90ad04b2f885c902eedd97e704e6a98d8303a28e9fa1080df8ba37e04300062c01085e0106000200062001000002030fe785cb11c6a9b905ece39303018cfd0ec016000b340195ecaead4ecbc4810299c7848f028ce1fff778d5a6ab01bca99185289cb7b96bf0a2930807daf126af2900085c01020302030282d8fdc702cbed96ed6ecf87cf0302fed517f21800063c0101ec9ce6bfb101bdeb85b5d501b68db59edb029394b2df8301a6d294f0e7028bb6e2c889019ef4c4d9ed0283d992b18f0814f6d83f9c3600083d010cbceff5b90494a5a7930697bdf2f10301edad12e803020089020307aeb2cca9d702ba90eee39d03e8bf99f3df030192bee901a7a2030200893900070101000303000000000700
      (by decide) ⟨91, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block103 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨79,1,false⟩],175,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_106Block102 (.cons rankEightThirdlatecomponent_106Block101 (.nil)))
      15 463 0x18988db1088884bb14d481d90325a1071000051a010203000020f3f3c40afbfbec1eeadef703068eb721a1160005018e010704010601000504010303020005039401f898bd0150c30bec0303008902032e9cd18f2198efab1ad6feb90304b3d61fab030322000855010da3d18331c9f2ef48d8ed8110c3a6a527d2a0b70501ffa814c103020089039093e89504f4d2e6a904b087d8c701ffa380cf03a6f1bd8301bad7f2ed02e2a6afa1768ce58b080dfb9a36a34b00053401070a01030306000400065a010000020318f3dfd90ad696dd26c487f303c7b29f1fb5a3b50501849b0e8f1e00063201020331d0d0ef018eddc98b6f81d5a50281d4da9d2fc9edd901e1f8e6b70fedf9f301c29cf2d108079dc325ad2c0008530102030afce1c506dd94990bd8a1f30302e6f017a10303008901b0e3a2e9fb01fcfa9dabc73af6b6a3a901d5d5f9948102a385daccad13d2928be36181f3c48f0187d9e4a0a50813d0913dc54b00085b0120c2cff4b3229793a8df22bac99c912381b582f523a4eaf6a70501decc12a8030200892493a4e3bd22bcac86d10c86b6f6bf0bd6d4fea70bbee4829b21c4f79a9521ad869e890b8f828a83080189b0fc01a2ea030200895700060801030302000d0101000100
      (by decide) ⟨87, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_106Block104 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨79,1,false⟩],165,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_106Block103 (.nil))
      16 652 0x4184f6a11befe9c501839aabdb68d8d2eb09a5a3972bde8ec970cfe5ad019388d0df082ce407e303020089020300000182c8cefd37ccdcf003c1e7acce02f6ebbac101b898c4b101a1adaef703d3d7a98a0195f7e49a03c8a1dead0388dbb6fd02fda5eca002bddfc4f07f8ccee00d07acbd23d37400050180010704010600030304000804940105eef5af014efe0cb903030089020313cccbdbbf05aefc9f9b14d7c2999508eed39d8902fa9bdf830501b8a6138103020089019eabbcd2bd01efac85f5d103c4f4badbbf08f1e5d2a3a706f085a4a79b0196fc93c99508c5cdd98d8902ecc4c8af830804a8f320f6030200896c000803a40155b4ebad4cb0acad5aabafb719bae48f27b5e7990501ffa115c71a00055101cca4dc9769eaf7b302eee28efd4ad4ddd501f8ceedb102cfcbf59f03fdc684fb04d4c38ce9080dfaec39842b000a0182010199d8f0c5d907ee83b987f306acdedce5d10325e607c103020089030306001f00085d010000020321f094f32090d68f0ba5b1d10adaf2851efbd6f705018dc90eea030200892200063501019caeb0b51ac3a0a9348fbae7569fde8f67a7efe36febf8cd0180f48aa10189b8938b080888c227a029000a01c4010203020301cbbef6df01cccfdffb02d5e5bbb504e890f2a905f1a6cde30503ab9a18b8230006350103b0c19ad901b9ae9ddd68bed3bd932393b4a99b3de4df9f018a98d9c8d167c389fed501f19dfee8870817aeb840d52f0008620128a5fdc12fd1a8c50db7a9eb26d78cd30ff0b89704bd8df934c3c59d29909aff080288fc139f0302008922a3f782ef08aee6c48b28f9b79ea50acba6cd9d11c6a9fad92b95f7a7b705ece3a8f31fbcb0d5d10801a3c58a01ab8c030200895e00060801030302000b0101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block105 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨79,1,false⟩],151,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_106Block104 (.nil))
      16 734 0x303020008560126e784f12ca6a3f50cf7d6fb2f85f3b70fd7a6bd0535e308a3190006019901000001868de2f55fefe2e752f7f6b52cd9f6a71ffacbcd4cbc809c3fdcd5c219bed5b40808e9b125f62900053d0105040103030600419290c32dabcd8f3eaefea160b5e0c571b991d70534fd0dbd030200891f9b8aa90ab3d8e3148ec1a103019ef717ac33000801810111e9f0b507d1f9a90cac8be70c9bbe8f02c5fde310f5d0cd07a090a102b5b08b084dd20ce903020089020318a3a19b259682e72bcfb3cd03049fc121f603033f000a7101508bff9a9f68cebb93fb1ad9aab3b5018dbddbb1ad22efbeb1a93fc8cad0e778fae38fe30195d3efafa10801e3f1169a300008350104d2c58ad901a3afd4bd04f0edb9b301adbd8edb028be5e1df04fafaf3d159a1f5f503c8b787e7080de0bc3ae02d000c380163dfb7fb05bb88a5a901e982e1e30379a80ec40302008911e3bcc4dd05f6beec9f5ae8be83b50306d19c26bb030200893000082501069b99d68b08b584ecd902e781cef303318acf65e215000638010a019601000008a6bacd14948cc129bff68f6cd890975497c9ab0dead28569c3b2f92396bbd30801868b0fa42800066001020302c28ce5b9f9018a85bde1fd01e4b3fb9cd36ae7efd89b2e81e9f5ff01c596ad92f10188b0a7b0d5029fc4eacdc70837ad09a30302008901e6a6e6f0fb62d9e2f9c701aabff5eba920f3a0fded68d9b3efcf05089be728b8030200895e000801c301020307fef5c905b9c1ad0ba1dbcf0303e5ff1997030300890291dcef9ad702a6c0d0ae9301c2cdb892bd01a4e2aaf79502b0f2c0f7f140ef92dbbf01ccffa8dc9b029387b3dcc9081ac9fb42cf4d000862012c89ab8f31a0bc8b0ed8b9850febe7bd10b5bed93490f09734dac7b311c8ed910802adb813ea0302008909bebed6a12a82f881c511f69cd68b0fa887e4930e80fdab9723bfc3e4d92298b9abdd0bb2e8b99f0801ba85e301b0a1030200895e00060801030302000d0101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block106 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨79,1,false⟩],141,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_106Block105 (.nil))
      15 558 0x30302000604b9014cb0bfc7c17ca19dbca54495fcd0ab5490f1a1f71c85d0b5fd05149f07df1e0006240170b7faa4831ae09de2ef57bfb2f4813af7bedea577d6d3efb7053edc0db40302008922000601bd0108ceb1d48706a7878c830f88f981ad0ea6c0948104e295b1ab0501a2a214be0302008902d0f4fcd49503e7ae8da4890790c8a19c8708b7afead1af04b2cad5cc8302b0988b89ad07dbe4e9c48105d9b29f81ab0803e6e623bd030200895d0008038c0148a48395088fb0e1188c81873885a1d34881f1f90501ebd8179d0302008904c9fcb09f04e8ed8bfb0398d4d5d502d8b4d2ed04f8a5b9e901889c9cc703a88d83c304b885b781080cf1e83dba4c000c6301030306000400085701000013b0d3bb12b6dca71e89f58911f9e0dd1dccf9bf050182a90ffe1c00062f0102031db0f6cd5dc8c0a168a1e1ef1887a9d77dd4a58b22e0cba50188adc6d92db9ecf30807f0da2aa529000a01c9010203020301c7af96a705b4dfeea342bab28d01e6f5a4e102b992de8b0504cbff1aab2200063b0101f19690b4910298c6f0eff501b7e0c39afb0285b581e7c302ac9fa18de701a4ced492c901cbb8f3b8ed43e8a6bdcf082093fa45d73500086201328eee993dfbc89d28a9a8d33ad9dbdb43f1f59f2587bc912e9fd5d50fb59cc70802ecda14de030200890fb7a7b8b7269fa1c9f313f3eaa1bd0a9ba8a4f51bc192fcd1249488a8bf0995dbd49b11e8d180890801e18bdb01b8ae030200895e0006080103030200070101000100
      (by decide) ⟨70, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block107 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨79,1,false⟩],139,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_106Block106 (.nil))
      14 494 0x303000003f1b295df23bbc1abf51cf483b6a70312de08820302008934c2aeb09d39c2b9da250006550103389a0df103020089090007028801fefdcb9903b7fabeb303caf9ba91030197f4159a0302008943c487e1cb08a1ecc1e0d706b6e2cfcb9903fdaae283f102e0ceeba09d0292a0efeeb375c4f98adf2796fdd8f50803c7de24dd4b000c02ef01052b010530010de99c8edf0301d5a918860302008962cfbea10397feb6c520efea8b04d7b4b5b304b2d5f2d701e0a5e8f901bbc7a69d03e998ed9f080bd5a53fd0030200893f000802a001020306000400075301050294010db187d504bb82c7069af98d03018bd910c603020089020301ebb1cd9301b5edaebf01acf7a9b142c8bdc9019b8b9f9539d2b8bb0192959a8730dcb3ad0807d1f12be543000a5b010203020301b283f5b90199e88c9333a2d9b10304c7f21ba2180006390101e187e090ef01e5ace6a5eb0299dfc698e529c2b7bffd4cb9cce1f95df597b2f70180ecacd4f30192a7f7a5f1081ff7a0489233000a640128bbfe8743f9f5a3258dd8cd13ccb6a52ea2ab813bcda5af0fb68eab1ce188d9080386f815bc0302008917efa8cee91d9ad2a2ad07fab89aa326d589f4eb09de9bb68f11b4efece120e298da8528b8ed90d70801f1a4c001bef0030200890000600006080103030200050101000100
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block108 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨79,1,false⟩],133,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_106Block107 (.nil))
      15 442 0x303000003fdb8c7ed55f4b4d08128cfcae28f43f79ee4eb16d2b4f6f905128d0889030200896584ecd88703ee93c8834fd8eeb5ad5da8c5c8811f8dc1edab0536a70dfe030200894800065e0117e0b9e910efd1ad24eda38f0303b9b625800303008916000702e10194c9d2d501adb1ecc91fdca2c6c739e5f9c31ee8d6d3c10501d4e1189c0302008903acb9c8fb5c98b8a701f488d8ad030bd1ab408b030337000a6801030306000400075c01050295010ce6e2df0a92a6ab04a2a0f5198dfa99139df4e3050187a21019000501870102037d85f98901d7c585cd018893b8831ea6d0cb0284e4cbef01eaa9b28101b5b2fea5019af7e4b70807b2f22c8d2e000c55010dd2d0e309f2e58f0882efa50304d0b51bbb0303008928bdd4adbd69f98ff79101dc9c97ccff3ebfbdf887018ad6eddbfb01b0e2c5cdf501fcf9f5b1e902a385cda3e30820b2f648d549000a62010203498feee51688f8da9908d6e3aeb707add2f3b313b6d7e4910502efb915d0200008380128d9fcd2ab24b688c8b70dc8d49bb92a91d89a910c9282edbd13a4a3ed9321c8e5ecbf28db86ec950801ebb9eb01c0a1030200893400080a0103030200070101000100
      (by decide) ⟨66, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block109 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨79,1,false⟩],129,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_106Block108 (.nil))
      15 449 0x3030000049ae1810139a50ea60d0006110105b0a4c3ad010185d615ec030300890203039184078b008218000803a2011cae8194bf12b8a78f9b188fafeb9523bdc1a3892994c9ff830501c3ef18e20302008941c7c4f90389e8ddfd01eb98b1f303c2aeacfb04adf9aabf02a3de80f1038fa8feb501858dd4e7080adb8e41c550000a7e0101a8c1d7b0b902cab5b7a1936e91e7e0b1032afc09f503020089030306001e00075a010502a4010ef587ad0aec9ce104fcad8f18b3818b12c391b9050183bc118603020089020301f3a2e99b68a19ae7028e83ed8912dae1e122e0b3cd01b8bdb48301c8c385ef42ebd7a5080798a42d8d4a000c6501020304cca2e1d102d59885b501c48bcb9b0491b2d7e70380a69dcd0504c7de1c8b210006380112d58dbff760cca8b5f36dcaecf49d7ef3c89cd50187c7f5f0f1018bf28cdaff0194c6baaf9b0198f0d199a9081ff6964aa832000a6301020313b085b1af01ac94cacb0ec9ecbce510d7dc9c9905c7f489b30502f789168f210008380128c4fead810b868e9fa50dc1d4e4ab1fc7e5a4b312b8e1eeb72283abe9b914f4a8b3bd24bef2aebf0801ed968201c4cf030200893400080a0103030200070101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block110 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨79,1,false⟩],111,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_106Block109 (.nil))
      15 589 0x17a19ca909fbf9ed20f387db0d979dd303a9a8cf248eabc11aa0b6bd3b85b9af084bf10bbf0302008929000602ba0101b3afcce101a6cbbfac4fb5c0ad42d1b2f801cfd4d7ba01aeabfdfe0614a1f234d82200074f010504010303060300050282010de7a1c10ebde9e509ccd5eb0d8aa5f30ee98df7089991f909f7f9fd03a7fdff0835870ec3030200891bb2bdcf36c8f5eb449491f90302f3b326b73b00080288011fdae6e4c37ba798fdaf5ff3e8e1c110d9eff1d9298d88a9e575a6e9b5eb0dd9d88df759f3b999fd0801b6f119942e000601b80102edfbfebbd5028f90ede1c901ffa9d5d2c764f589ffef01dfdba5b4c3558df1f0ed01cff48da5c145a6d9e1eb080a809b42c80302008937000a4801030305e2ee8dc903fa8f84c305b0af81c10305a5852bc9030219000a740107d6a08eff02c7b5afd507998e8ac70329f79a73a515000801b301074f010502810116e8af9923d8a49d07cdbab31ecfa7fb2a909edf02c4be910e85b4f541928ca7087d8111a82500054801033f8bcef701bcfeaab301fbf7d8910306eb872de7030317000860010203048488ffc58503dea481d5d902f3ffc8b4b7019fb6d5f1f335929cd0d105208906d90302008902d6e6c8db03968488a70aabbdadc90180a8dfa10ac0c7988d0895e284c303c097ddaf0195b2c9e5081fe9cb4bbc56000a500136d1b09b2bd4aaa72695e7ad0302f5bc16bb0303008916a58894fd169a9cba9124f9e7ceff0caab4bee71694e6ccdb1b89ffd3d524f4b1e1c929e9cae8c30801e6c08e01c7d8030200894a00080a01030302000b0101000100
      (by decide) ⟨55, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block111 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨79,1,false⟩],105,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_106Block110 (.nil))
      15 462 0x9c2c08906b2d2fb08c9ec99034ea70c920302008915000601e0011ca8c8b21397f8f106b2d2fb0302fbff15110005019b010703b80105040103030603000801ab01820ca0a7dafd27e0f38091048ae2c8ff2584b1a4e70da0a6aadb01aea0edd511eb889bc905f982dec3080194c329bd2f0008320143bebb9b3688c693018beaba810188ecd8f10187ade8a92ece93ab2d8fa2e30184b087990805879947ec2a000a1f0104f8bda8b30591b4c4910599dca2db0303b1d72f840302008919000625010dd3ecd2e504c6cef0f707ee96cafd031cd0a27c1400096a010766010501f40123d4928346f9e39f25eedbb147d7fbd931d0cbe526ccf3eb10c5c3f705c1ebfd0859ce12d80302008902030287e2e6f501eac0e4e957f6a2a701aff1f8cf4e95cca31da7b68d01d6ffb8e101a691a2cb0804f3a231b956000a3c010203030301d1eed5d90b9281dddd08d58fc8f309b697adfb03dbab9f9f06f9a59991019eb98ab504bcb384a7081cbea551bc32000a50012fb496f914a8d2fd06e2f0ff0302d1c918a00303008924f8a0f4af22e7cefbcb29eaefeee515d78c95dd0bcd9aa9991cdaad88f712d0bb9cb323ddcdfc910801d0acd201d7c6030200894a00080a01030302000b0101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_106Block112 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨79,1,false⟩],91,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_106Block111 (.nil))
      16 498 0x2030f990db1008208000639011dc5a8f622a2c2fa0215e3d53db00e00104b0128b8c1b12b9883bd0eb2d6bf034bb00cee0303008902031700056d019ddbccf001b69a9cce30b2a28e48f0f1ec79c8d2d1559099db0615a8fd3af90303210005450105040103030603000862018246a1ecdc9d3380aab15ce0e5c2df2ac8899ec745bbec87bb1ef5ccc0f539e9afa9e913a38fe3a30802baec49f42e000801940101b8fd94b13dd4b1bb14c6e5e9030398ed30b113000641010303020316ae800bb800820b000601010766010502ab0146addabfc113dadac6a517b9f3bfeb1ef8a5b2f722d7beacbd0546a7139d03020089020301d5a687c9873ac29de58301e0ceb1a8ad3ea58184e560a1cbff8101e4b194c88f208b99aaab01a49ae1f3b90803ec9732ef56000a5f01020301e4b8e79af529b6e8ce894c92f7dea70191cb95fee301b4a7a58f810520b908a10302008909edacc99302ca85e6bf0afaf7ccb102f99ee7c904d9a0fc950baa90cdbb01c8b5d4870899a5a5ad081a8ea553e755000a640123ad8aab0583de973b82b5f93c93c9f119a5cdfd2ba595f308b799ff1ab6e1f50802bdb218f9030200891fe49584850dcfbfefb919adb9bad72980869eff04c595a59308b9e8be9d10a38ef0b11497e289bb0801c3f1ef01ddde030200895e00080a01030302000f0101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block113 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨79,1,false⟩],81,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_106Block90 (.cons rankEightThirdlatecomponent_106Block112 (.nil)))
      15 193 0x3030303000949010801b80119f689af63efef867bf1dd9a37f8b3880187f2d4a4050383ed19a403040089030321001201950105210103010007018301050c01030312db0401060006650102d7020005080102d60402000500050401020307000bbdafcd0885a6f906a9a2cf13bb9ea711df99fd0fb9e9c50ea791a90ddde59b0ccb8cff0c81e0f10a7ff80a860302008902e2ded9d1029e87a29501fbdbc6b70312fee82be50303008900000203520007010105040103030603000a0101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block114 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨73,1,false⟩],141,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 316 0x30306b0afb303ea80cf02c6e99d05dea9a104bb91ef01f4e38b51cbd907258206cd0302008903030303062b0007200135b0c8b954e3d3bd3992e7bf0326bb904c9a030314000a01e80103030203060002030600030318b6c1ab1689cdd703e4aac51efba2990cd5ff8721f6beaf0aa98bb30fd19b9d1aa1baf11fc9cadb0a20c506b8030200891887abe30104eaa91c8703034900060195010887a6abc2df0dd2acf99dab06a28fccc29102d7e28ec0f50fd38688f6db72cbafc0a70dedefa9f68d073ba508d8030200891b8fc8ed40ea9d9128ad95e342e8afcf2aaba8a126cbbfb95085fcc50e8eb88b37c8f5974ca693dd0a01e3e71184030200893894a7af9709cfe2a9c348abce83d912dc8d8fdd51b7f8e9f322f3b3e49f0bd191a1b50721e8a54a9e030200890191000a0e01010300810400150101000100
      (by decide) ⟨70, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block115 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨73,1,false⟩],133,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_106Block114 (.nil))
      10 597 0x30305c8fdf709c5c8d306c6839908c08ddd05c0c8a309bd92ff06bdcdc5072bdd06f20302008912f7b9c70106bef81e850303330008028f0132d8b4d107eff1c51de681bf4ad5fe9b09f7ab952794eb8d35e3cb893d8afb874bd9db8353818b810a02b291129d030200890ca1e19d8307a1c8e89f2fe0c3dcad20dffabe81499ef5b28f449edcfdab16dfc9d4b9072db8cc4fbc5b000c038401019eddc2e768ebe383019ff3e7e901a2a0b1ed35a6cda37edbfeab01a3b6d6ef11e299e136bcf2a548ea9ec70a01d8a20fa93200062d0103037eb0d3c946dfb4dd018ecbbdc701af8191c32fc3e9ed01bf9bfbc13fded3eb0711cfb531be2700063f0115aac8d2bf19998a9fcb1b90ab869126dbefedb528d390d3fb4aeabed9a32cc1d2a1874ce1dfbfe92eb8f387cd4ed980a6af0a7babf30182f8030200893d000675010791e48df16483e2e501e7eed79f07fef091fb4da4f2b502d4fadba903d8e5cfe3070be9f428c527000601a9010cbfcec2df0d8bfce3bb0db293f3e90306dfb3a802dab6030300891b000a01cc01030303889dd303f4c0b10498cbfb03289b06eb0302008903030303061c00076701249faeab48cd81e72fb9ba8545edd1b92cda89d70b95a9ff5187dd9348d6c59d37f495b12fc2fdbb0a0299bd128c030200893dc9d089b104d7bca7a5139db9c4df14c39ad8bb238997f5f5409592b0e94edb8fcea30729e4924ef35b000a3e0103033f9db8cd0184eac6c155d098e30182b5d98f539babb10181cedfa90198e8b9a552b4b1cb69ce8bc7239a83ed0a01c6ed0f9b030200893800080a0102030200070101000100
      (by decide) ⟨66, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block116 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨73,1,false⟩,⟨127,1,false⟩],129,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 831 0x30306efcee117a8a59511d5e4af0bc4b7cb05f1f6e510ed85dd16aacd990b9ac4f710d88cb305c884910a328707942f00066a0105048001ade8bd16e394a148f7ca934a8b8dbf7c9fc3b1018d94a0c94ad4ef9529b596bb7ce9a5875bc9ccad0a5b9909d4030200894beaffa72dabee931e8ca5c919a3d58d0a848cc34caee48b4299deaf3d8f9bc132fa95e52defd2f70a02deb412f703020089030365000803e40142b6b7ccb711c3a5cbe362c4b6fbb939a5dba9bd20ec92a99359b3dad8bf40fa91d8950723ae06820302008958a4f9e78169cabdd2b5209caaf08f548cf6b2ab0adee3d0854cf8b3fcfd1c84a7bbb903caa19ad776d7fe89935e9df7e8b10a01f7c60ff564000a02f2015db8bdd7f101aedbfc81a51ff4c89adf5ca5f09bdb0184f7cfb0b51ee1fadec947b3d9f3a30714a904c70302008957d1aef4b74ad3c4b3e34494cf93b91d9b8fd1bd16dc9ab1934da3d7ff9b09deaff0bf46e4e2def1039fbad09540a5edbec70a018ea50c886600080282012b3f7c11235f685201de0c0b020c000000377a0701b7697b01b41206010a000000002200064501c102380e010854343d2801da1f01010c10000543019252485f01840c174c2508483007050a01010112000000321302b7702e012a3901ba040a24000501a20108010005400101b5024f3a072142028d3708170b0a050200000106008101b30201000001a5024a28019c590187101010080602010c0501a30203000003030303073b000701010850014891a8bb8fc92fb3aaf6a09d2384ac93e8c737d3babafac32ba4bbd8c2ed5a8197a3e3a512c6be93d3c14dd298c1abcf0697bfb19beb41a399def3f90a018d978d0187ff44000c01c8010303148e82c18710a1d2c0f302d0b7c0e90ec1adc0ad7092c0a30df6cbeaeb14b9e8c08f25b0eae106e8cdc0850a8a9bead70a0dc4ec2a8e3800060184010abc90ac8108b5b2d7b54fb48f8f0880bacdab1abc85850cb0c7ddfd0bd8fdecb904cac995d703f2ffa4930aa9ea89b10a07e4851ff6030200890291bb858cff02a992a381cb0997cdcffbf109ded3a9d9d50387ef9ad3fb0397d483f783039fc6b8c8c70a868fb0f1a90a8e81e5c2ed03afaba1ebcf0a07dca1e002e7e70302008901820007010100020300000500
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block117 : (⟨[⟨3,3,true⟩,⟨7,4,false⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨73,1,false⟩,⟨109,1,false⟩],111,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 495 0x30303030080030307007d4d2b02b101a013124d770222030c0000002f4d07511602a62367503018190c2a000e02d4019b0401000023bae1838d5acffdeaf11bca92c9c30be8f5d6af27b3c48aa103f8a79ce51fc2f5d0d707299a06bf0302008937a488b99b5e89cee4f72affcdd79512b6d893896ca69fccc75796e0fccf06929db183248cdfeeed6081e4eac17dfca7a8ab0a02a0b61197030200896d001001d60106018d01029302246804550624019f51601809330b020e05028f023201cb27013801e7111b183048010c05040000030327dd8d83bf25ada387ab53c9f1c4914cbab3cfd51bedfb96db59bee3e7e319be919ac728f2abaee947dadfd7ad578ef9ebcf0a01c1950e870302008968000e5a010000000002f7020700054f01f60402000400050401030307004d01bf0b01d61b0a0612751506010c13000608010725010800241e018301ce019715114f48010a0000001300100199010303028d040100003edca6f501e5fba8b902b9cae99b02d2d5cda703a6a58e89399299a170f1ef8d018ce1da8301c4c1afef01e0b19ae50a17bff337bd0302008916dbfca496b334c6c4af80cf1adcd6b7e9bd22de8adf8fd108f49ce7f8bf1ce5f7c4bfa726dee4f2e2db02fc89cda8950cf4f6fbcbc93ad0bfcfa9c30a01a4bfa90192e5030200890189000f0101000100
      (by decide) ⟨55, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block118 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨73,1,false⟩],109,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_106Block116 (.cons rankEightThirdlatecomponent_106Block115 (.cons rankEightThirdlatecomponent_106Block117 (.nil))))
      14 1035 0x30312fce2cb0194a1970495a1a5169ba1f901b1e0b705b38b9f07b3e0d308b48bad0ab4e0e10bb58bbb0a43ce07dc2f000603db0104d6ebe1b108aecfbdf51683ecf3af09b8c0facb178ddeb0850392eafe9910e888b3d3070a84d921d629000c01f60101809fb9018ccfbd0192e7bf037b980ab60303008952c193c154f0f7e55688e9f70346a0f1598c27000a05d30104f7c0eebd3ceaa6a108a7dbcc930f889187bf02e2c999b113f6c8d2c912b8abe59507d180e4bb0692e3f7870fbbf28aad0a12a4ce2dba37000601820105dfe789d909b4c5eced04bca5c0b701f5a2adf30ac2a1bdbd0cfae0d4f551e0e4d10882c0a8bf099edff49b038a9ffc890a0c9fc825990302008962be97fce509dab3b598e908adcdc182eb20ea87fef70ac5c599b0f97e91fae3d107ebf9b184fd0ba2ed8c95d306bf93bceeff09f68797ffd50a0ab6f0f50384b17c001005bc0108cfb09aeb0893a594bf12e8eaf1ad11b4c9dea906a2f8fb8f14bfd5f6f705e6edf4e309ae8593dd10bcb3d1d11483caf0cb0a44a6089d0302008904d48ef6c1029ca4c4f50180afac8f05bdcfafcb04a1da96e504cda38f8d01e9efe59903b1adf6a74dfaccb30295b8ddc10a0a91e223f10302008976000504c00105040102030600030304cf8d95018dfed908f1d1db07f2c0c70691f9a902d0eaed70a3cf072eb3078626000503d0010302be01bf00820303060a00050189011ac7b8c10b968df503bdb8cf08ed92eb0194bdc525a6ecf91dce97d30754c509c1030200892f87bef32ba5fbcf54dfcbbd49bb81d11c9feebf19deeca718beab9b4398bc9541f7fb8915fda9830a02c4ea12d20302008945a385bf8901d7fff7dd35f0cbb187178bd795834ba4a2cead07d99d87813bf1e8c0ab07309be751a3018000063c010601c4016191f2c51680aca90194b9b2cb5786c9a731bde6996cddfdd1018aae89ad47959ac364e5a69f21ccb7b50a01e5bd0fd630000701c301a3b0e3adc920d39bd19d02e8d8fea9e704bcddfae98302bbaf96faed04add083848503828695e5a102aca19f95ef0180d7b1f78b2af2bba7d90a12a204b50302008915cff79b4af4db9765c78d9546e1ac8961b3de870196d8c28301b1aaf4810712d99332ce66000656011eaafdc59b35d1ddabc711f0c9e3ed030182f0860185f3030319000601ac01030301a801960082018ff3bbd301a0e0aeaf05acbbebdd05df82c3f101e493f99f01f580ebfb0680dca9a9070cc6ae29bb3100067301048bfafcb90cc1eae2cd0397c399d701aed3d49305c9cbc79d0294d6b8d53a9bf1b106afceabdf04d593e4bb0acac69ee90a06ff921ef90302008903d4c4d082ab01f4d3f9d0e703aecf82e08502e2e3e89bb9049cdef1aad702bcee9af99303f6e9a488b107079490ac02e2a2030200897100080a01020302000f0101000100
      (by decide) ⟨54, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block119 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨73,1,false⟩,⟨103,1,false⟩],105,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      19 692 0x30312e0d0c901e586dd04c9a9c715a2fac301c38ded14a0f1a5078bd3c14184cf09eff6ab03a5a7b90a3fd507f90302008909fab0d10109b9d522d203030089400008019a01068d01ec00823ea9fd851485bd890193d0e9cb14e3a9d70194aed6996a8a969d54f7f69f0773ff0add290008630112cfe6bf39cbce8b21df90b13ffde4952891a6bb08aba9c34f8d8e874793cee937a0d0ad2fa7918f0a03bdd515830302008929adcca6ad1cee8be5d116ceabc5a3478df8a08f40ee97ffe134aed7bf852e8ef79ed7074293d45bd45b000801da010602a60105cff3ef04939f8b03b4f4d90302f5d811d603030089001700050601070002000501010301cc02a201d31439040d1a782c04010c00000014001201990104ab020005080104aa04020000030300800303070d000501c40102c3040100000cf0d296a102829aeb9575bcc5eeef54f19fedcb4fba84988544cbccecf93f94b197b3071ef305cf030200891cf5f1ee8749e6dfebb301b68ff4a9299fd2f6cd3fd889f5a33e80a6a1cb0ddff0fcef54b8dda0a12498a7fbc50c888da9970a01d8aa0ef0030200896e000a010109028b01dcecdcb102cac6a3a502c1b386df028abfdbbb0281acbef5038baeaaed01ef8685e903829b8ea701e5f2e9a302f987f1e10a01d58fd301978139000801c501030301f8c1cb9f09b48db4eb03cff8f1d106fee7beb5019ad2fb9b0697daeca308d69ee4e733c6a98902f28aa1cd0dd3a6d5ef0a14b7ed2ee139000601840101b2edf9910cdcea9f850bcf98d3ff04fdaf91db03efddc6d502b2f0e2cd01d4bab0c901a59f97c746e8e5c317cdccc10a0ebdfa27af0302008905c8d2e694d707cc96aca183038de7aaf7990998b1fd9c9d04da82fbf2b3068785aacffb06ddc6c1fedf01c8d6a9a691029f97c0d4f5088ac8f0dca70a0bd3edc6038fc40302008901820007010100020300000500
      (by decide) ⟨52, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_106Block120 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨17,2,true⟩,⟨19,2,false⟩,⟨73,1,false⟩],367,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      37 346 0x1888da1810182d3fbc50181dfdffb7ff7a8e77f838d9d051dfb09ac030200893dbebfa314bfbfe14bf791cb0359f31097310006470102030203030303030800083d0101b38af69973eea8df01f29ba3e701dd91dfa949db9fe30519e208fe0302008922fcb8c956b1e8b31ce5f891034da70fc8030200893500066c010000489299ef01e8afa1b901d488e1e101abbbe2b1019795a2d90517f808ed0302008964f9be95489299ef658492f50347e80faa0302008900000303028ea586f3a302f782efd5cf5a8cacfbe103abb1e486e5018ebba1acf70516cd08dc030200890103008100006800056901e6e484bb018e92c28f4cf6d6e901f994c1d501b7f8d6af053fa40ee61c000844011bb0dfa101bfe1d7dd7292b0b90291fa93fb01c4aaecd7053ab50ec01c0006200102a0bf84937bd1efbf609581b1299ba5950ddeb7870538f50eb40302008903030303010100812600470101000100
      (by decide) ⟨183, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block121 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨73,1,false⟩],333,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_106Block120 (.nil))
      13 343 0x39e4958d01e086e79501aea1debb4ad7cd8718f2c4ad05238a09e0030200895ed08cad3fa395d754c7aaad03699f10f2300006750109e9b7a11eaec58d0fbdb093209fedb316a9dfb711aed8b907b8cabd02bdc3bf081fde09a3250005770184b896f701a9edc0b301bcc895910301de9718c503030089000038aff8d103e7db9bad12e5a89b72d2be9301a2c9898f01bac4aecd01eabaf9c90282b69f8708059ac62ac10302008949000801be010878010bfe89fb03abd7b70cafd4c905a6db8d01e29eaf051ed30992030200890104008121000643010845010203000005fdcee0ef01ff9aa0a5289696a6bf030a8505a1030200894898d4defd74cc88ceff0183b2c4c9d5031e90098e3100053201073a01082a01030300000891d88f0ccf92830b9e82b508bbe399078ad3cb0501cd8317fd030200892200060e0103030600010400810800080101080a0102030200070101000100
      (by decide) ⟨166, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block122 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨73,1,false⟩],285,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_106Block121 (.nil))
      17 690 0x57c4d88425c2819401b8dabfb702fcfb92bb0cc0d5dc3dc8eabd019fd993ff01d0e1a8e0083e8d0c9a2900055b01030600020305000602e101068bbc9f09868bfb0283e9b50ac3b3e903c191a305269009d3030200892c86a8f501028af419c6030300890000518f8a8edd4bffa0b4d13b8dd28cbf19aab5bc9b08b8e794890572b210dc0302008902cec1d3cb02c69ccd9702c4ebe1b90498ab97b102c28a89fd0496faabd302c0d99e9f0495c9bff50806a0de2c9f7d000801d00103030603000901ca015aeaba930183bfd0e166a3a2af2beac5cb0ece97990529ac0a8f030200894180bedd50d0a3ef38adbe8d037c8411c32f000702b401cc96e906fbe6e50999b2a317c1bdf30dd4c99f19df89b10ff294dd1bfcd4ef0825b409d024000502b4018af6c2d701a4cdbb936bccb2dd5cefeed501b1b8f7b123eee69f78b7eefb01a2dcb3a9080285ee19bb29000634010188b198ed01829ccaa501d4f79ce302c39ae08b02faacc1df0395f5b2c903cd87949d03e8d08587080691ca2c8d2e000e6b01030303030000058d8bbd0297f2d105c3d0a75da69b048983f10523af09c803020089118c978b21f6dbd72f89f8d90ba7c99d18bae69f0501f7cf19a73c0006210145b8b3bd35fed1951792e6bf018388aeef649cc4990505e6ee2bea1b000e01c80115e6bee909abf6ad53b29ee7038ed28f4d94fac90524e309eb030200895cb08cc71ee5aeed48cd98af036eaa11852e000659011bc293eb06d3ed87219386d914c2d3b10e9ab9dd0b86acf304de939f01ca86b50821a309ae0302008901a2be8cbd01b4dce3d13694d9bf0190cefda701bdec8f9b1286f3953fa4858955f2ce830801e8f618e1530006330158b8a8af02d5b9e9ab02ffcfb4950286e399f503d3fac9e902b0f8e4df03fe9094d302db8eafc90805bae22af203020089310006080102030200170101000100
      (by decide) ⟨142, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block123 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨73,1,false⟩],265,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_106Block122 (.nil))
      14 825 0x6e88e4d10380afb88f01a7e99fbe0a9cd1f501808fe88501bb89b38d02b0fcc99d02ebf694a50853bc0da52b000705fc010020f8e8c63492ae840afdcdc23ddf90e314cab0a10550bb0d990302008902030600019586bd01ae81e901babfbf0334da0ae0030300894b8ddeb13391ad931185e4b103019e8e12d049000643010ddfad8d0a98d7d917bcdca3032fd70a9d0303008932b0daa301a18fc38f10e5c8e15fd580b935dac185728fbccb4894fd970184c9f8dd0802cde61b883d000703e601ca96d2a09731f4cabbfb01eeea8f88cd0193ecadf38566adbda8a14fce8582ef228f94b88b0bafdc92d908018f8711dc0302008904ae8d978901ef97f7cd038fafcda301baa3b4ab4fdda7ef02dabb8a8101eff4fdc503fad2dfd70807e9b32ef161000835010ba4f88d11efbc8f0d81b3b50303ad951ed812000603e70108ab8b96bb08d2e2b6e902f0f692a30317bc99519a15000d03e7010704010303000008c8fda10590aadd09d2cbfb08bfdb8f02eac985052ed60a940302008933de84f706b985b323cbe8bd26ebfa910cf9a8db0502c6dc1af03b0006540137b4cb92d317dfd787ff4cb889e9a107f59d82d53ccdcfe3f705018c8311cc0302008955c2f6c502b6f8e7d903c797b2d703b294fbdf67d2f7f304c2b3c6dd01f7f1c2f152d0c0fb0807d4952ec603020089520006100102d702b6008203030609000902b8015f9298fd01b4a8c9a51fdbb2ff7d9ce8eb01abfdc3e10529e30ad21b000618011afff7d708fffd9d38a9dfbf030194b612b712000657011c88c68b1dcdf4d713ce94c906a3e9e11eb0cbfd1b8681a314b0ebef1186a195082ce10a8f030200897ecfd48d36a291e1019989a7af3f8ad897128bb0cb01a1f1ede574f2c6995eb2f2b30802b9ab1ae4510006690101ecf6a7a9d101d6909fd18501a6c5c3a2cb0fc3e7a5a347b08ac5d701e6d3adb4f917e5ae979d01b788d186bf080186a511c43300054a0191c495870287c282a304b0c2bced67969fa50482c1e1a1039096d9ef01abc0cb8b3995c3d90807ac832eb12b0008350110bacfa30cd8cdc10bb7f7cb030392ef1eaf03020089030306c5ba8df5029793afa70cbb99998d0316848a50ac030200893100080a0102030200110101000100
      (by decide) ⟨132, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block124 : (⟨[⟨3,4,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨73,1,false⟩],251,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      22 485 0x1f096aae803c09f9adb07e0b2b1bc5087b8f8048af18186028eab8dfb05c994d68905c0a288d11ad7e8a807999dc5fc01eae0d89b08f2cdb803c3dc95c60d02afa418d644000621010600149df7d108d5fcb519c490f902f1fee713e093ab054e840cd40302008903037af6f5ff01cabe989b01f2a1e9a90304a2a021c00303008939000802fa0117fadbf70aa2a7b32eb7dded03b68d9127cbc3cb054ac70cc2030200891ec5a2810192d98ee50a978bab30f384f701e09181fd050489f1218f390011029901090291012ddee78f01afe2e3af0f9fcd852c92a1c53acbcbe541e8a0f550a1cb9557bea0a50843e10c9903020089018091eeeb03dcff9fc72adba4f90688e6c1d1019effdfed02d6c2c78305c5c895af06fd8afcc50803daac20a257000a43013ba1b0b707e5edb728a4fe832bd5d5c90ec79cc30542a90c8e03020089149babdf389e8deb01e4def7d501f0dfedd9509ff9f30503d0a5208539000a65011fe4f3a3289ba8ab48d1e6cd73efe4a50189bee3910194a6a2c701a9f5a1b301b4dce0e9083fce0c8803020089048cacd1a5069fd1bcd906cdc2a3f7078ad8d89f07a9a3f2b307b8c9bfbd07d794d9d107e6baa6db0803bda31ff603020089000061000512010300810303060003030900080801010400810400250101000100
      (by decide) ⟨125, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block125 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨73,1,false⟩],243,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_106Block124 (.cons rankEightThirdlatecomponent_106Block123 (.nil)))
      14 368 0x2b5f4f4cd53f09c8401d9c0da883589bded018e94bcc501bad9fbf10293e4fac902c0aab9f508658c0e9f0302008903030632000b018e0108f4f0850136f50acf030300890880d4e3010380b31c8d0303008900001486d5f72ff4aaab62b5d4953deb94c570acbeaf0501a4df12b20302008904cfc9b9bd02d8fb91f1039ac3d8df47a3ac87049dd4e6bb0188ebf2f504df9dada901cab4b9e30809819930d668000b01c201b002c7008205000901bc010704010301000501b401038fd10111be0687030300897ac38a868f34c1a8f0ab01cbd8eeba8511c0b8a5b901a8d7fdef930534bb0ac02c00062001239de8e92cc5e0ad2e8cb4a33199dc8f32e0b0850502efa01be41a0006500177d2fedd5bc0f6d156e8cacf4db7f2cb48dfc6c905019db212970302008902ebf6f69b40c582c779a7d289039aabd78101eaecf18d03d38ea6c302a3cfc0cf048bf0f6850808cde0308f030200894e00060a010303060300050701020302000f0101000100
      (by decide) ⟨121, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block126 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨73,1,false⟩],235,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_106Block125 (.nil))
      11 639 0x30302000801f20107edefcb0140b80b810303008928e08a911eecd0f50dcad8db19f2f4a708d0fc8d0503c38a1d92270006520120fabab520b4c3c935d3cc876091dd8375b0e5c10501c1a9138a0302008904e6da969302e2f082df04f7c9e7f102e8bff3a904a0fbe1b504fd99d8bb01b5d3f5e70291f1eced080ac9a032bd030200895000060a01030306030009039c011f87caff23e482cb2da7a3f50bf6d69915b9f7c3055bc90d9019000603aa0170c6ec9901c68581dd01d4a4dad338c1effb01f0e48cbf46e1c8f101ff83e5b55581a1e70805818122de2a000a02a40101070081000006000601e1010000000069ebf5d35cf699fb5ae2cad756bbac8f54a7dceb0527a80bc41d000618013f9ee4dd42c2c9af2cf2acad0301a49a13fc12000801d9010d9fcda918b3c2b504b599e315badbf310efd8ef01bcb3a1178cf8b507d9d2e7083dae0afc0302008963e891cf67c0ffab50c0e38561899abd22c0aab94a88fe970bc08e933388e1f10803adc21d824f0006018201019885a9a702d5deb58701b3dffc9102defcd0d501f2fdd5b101bcfe97df50ff9cbb1affdee90801b88a12ff2c000501a601ae8acfe50293e09bb90486cbe9d3030a88c732a203031600083701039e80f1d70896e6c1dd06a3aacebf034ef20cb8030200893a93f5d2f165c88b8a9b21edaeae890304a89e20f42d00081f0103030ac483dec703c1abf4ed0784edabcf031e99d5578817000c68010203000029c2e0cb6cb6b59f42dad1e33ff9fedd018df09fc9169e9ba16494bc8d018b8fccc30857990d8903020089030301f293bec71cf0baa301a88d85bd01b2fbb39501b8b2ca813884acbf3dbbc3ab01c3a0f7d90804e2af22cc0302008960000f0101000100
      (by decide) ⟨117, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block127 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨73,1,false⟩],225,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_106Block126 (.nil))
      12 835 0x30303030605000506c20119aedfa14ed6c8c33d98d4ed1a9cedc108def9eb0525b30bea19000618013bf3a2d129c7dab30ded9e9103019fbc1411000903cd010492bbbd05aaf88911fef7ef01d2da9712b1e1b30ea6d9fd0690cb910285c3db0845c80ba0030200890ac9e8f2b89b08e1d087f0e70db2ca9bb78907edc3d2cd8d0cbebde693af0506d5034b000502f90124ffa5b8d147bc8cdcb5409ec58e9b36ccbafba331e3b5f1e72faef3ad892ac5eea3cd2891abdeef0801a2a8119803020089059dc6a2b4f305fae8e0d39f01df97b691d104e683e79ce901fea2f5c6b54ab2bcdb9b06b8ffdfbce705858fa6d1cd0803e6f91de2670006510105028c01ccc2d0f701c0e5fbeb01baf7d1a50301d0d813be030300890494c6add904d1fac1dd0386edaa9304a2dceb9b04f0d4cbdf02d7cfd3d103a5c7b495018cc2bc87080bb4eb33c846000a37010790fb82bb02b0a980e907c596a7e30359b80c13000519014ad4c092fd41fcf1fdcf3f8aada1950304f28921e1030200891900060384010cb1f8868b09ffdc86d903aac9acf303229ec259a80302008919000803a601020300005485dfe564cfc48b0180c0f4d373b8cb8521c596d9018fa9fbcd3db6c7a114bced8b0862ed0db5030200890303018ed3d3ab01adbec6e72fc6c6b936b3d1f139ea97cd01becfa3b301c285e98f40d7a3850805b3fd23be5b000801930101cfd6bfccd35980bfe9ff03c3b088ade91dd5bff8d503888588bcbf0519dd06eb030200890d9cb7e8e10cb2d8b9f504b492cdcb01cdd68cab0bfde8e2bf1195f28dc903ffa2f6950997aca19f08028ca8168c0302008901e9bb9adea701b680fcb4cb028d85bb919502d2d4febd019ca3ed9fdd59d793db8701f3a8abfca701b0dbd2b7d1080ed69c3abc018b000869015eacd6ea995effddb3dd49f1c8d2f303a6d6ccfb1fd59f919f6dc0c4fad10ac78ab0b558b2b099e70801b48d128d030200891fb597c8e10dbbaed68525e3e386cb01f79a9e9304beba9cd71a9fceced91ce6eecd9d09ccfa99df0866dbc7019ad903020089650006430103030000000005e0f8f4bb06a894a89106bff2e48303128205e603020089020300004aeab6f246f7b3fb73cfd4d30302fabb1aca0302008900000303063d000a0101000100
      (by decide) ⟨112, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_106Block128 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨73,1,false⟩,⟨211,1,false⟩],213,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 776 0x2be4abe512e1ee993f9a9e9306a0cfb332d8ffad0533a60ca9030200892c8acd9f22ccc1850bc495d7030199f315ac2f000801be0104b39dd315c983df098fcdc10fbed0890798abf5038599eb11dac0c70dc7aebd08468a0b24000501f8010ba9eee7c79d04edafbed5b10cefdd9389df01cf8fea9cbb09d1bdbed0e90506dc03d00302008910e9dbbc97079b82d0d335ba8592dd2babeec29502b3d69af111e8d7869f30d2d8dcfb4087d9c8a90801a3c311f4030200890695e8af80c502d2bf81edf90287a2e5809707879bf6e8bf70eaaba4d306bbffd9fadd25ce8eb6f105f0e3bd8cfb0803eacb1f82018d000c01bf013fbd80a902bdf9fc9d1594aae301bee3cbf369fdfedf01e998b5f10194b2e8dd0293cd9fef0801e2bf14a70302008962ddab8f039884aeab20f4b98504d7b7a39d04b2d7eff901e0a7adf701bbc7fad303e99989b1080cb1bb35dc5b000c03b60108e18fffbd0991eca3bf0694829dd50365b60da5030200894496d0d8eb68f3d48c994c87a3a6830305c5fa232c000502fd010602ff010ceebdb4ed1082fcc5cf0b9addc6c50326e9d65d8615000667010602dc010203000052da8dbf72ebbbeb49f0eed941caf2850182f4938118d0a4f359f9c5ef7ace96ad08708c0d290005310103035df8e6fd4ddb93a176d9bdcf01adaccbb701c8d692ab01d6aaf5e501f1d4bcd901ffa9a093080690d724fc2d0008018e010be1ecb4e902b2fbb7dbcd03f5f9bca303c6c89daeff0197c2df8fd5051d960790030200897d9ec18706cfcfefa329dfc0ad0dd288e5d509b8e8c6b107ac98b6df0392f897bb0186a887e90802b0a217830302008926cc85fcb939c28da9916cbcf0b7d70290848dd9a301d2b2b6d4e32494a5bd9d0285ad99e3a9578f88cbe30810d1ee3cf50186000869011fa6f79f8f50bcc0c1ab0ab7d2b58570d0fc86fd6987a592b92acc8dfad72382b7869359f3f7a9b10801cc9d12ee0302008905e0a8dd8719efcdab830fc990c0ed0fbeecffe523f79fd2810598b095cf19d0e2e7eb23ecfc90f90874bd8301a195030200896500050101000303000000000700
      (by decide) ⟨106, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block129 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨73,1,false⟩,⟨199,1,false⟩],201,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 662 0x55e39c915fdcb6dd1ccbdedb1ff4929f66ad9de5052fea0c18000501e101148b98cb06d9889915818fd303018fbf15fd12000801ab0112d2c48f07fee6ab0db7f4a506a0cbdd02d4f7b90bd9d9d7088e85b31192e7d10845ab0c892500054f010306ae03dd008226c9c2a1238d8d850bd9d9d70303e5ae1ff803031b0008600106ba9cbd018bf4ddc16ce981cf43aedcb72ed1c9eb24a380c50fc5edf90597a4d30801def714f40302008902ed98afdb02d3afbde779ddbac903d7c7878102c6bb84ed01fdf583e36ce981cf24a380c5080c98c137a856000c390107fccba5c108c3a2bbeb05e3a5c0f9036bc40dd8030200891ca7bb90d732c39afced10ebdea9cf0305f0e1249b2d000c0386010c9ccd80f10489c4aafb01adec8ea9032bc1845fe815000665010602e30102030000688be69f77c1c39b4eb1efdd6ef8f1857f9cb1d945e99dc7568cde9b1cd9ca89087dcf0eb103020089030349a1bf8101b599c9e518b5eaab01fca6f3c301eb95cf975fc394894eb1efdd01c8f386bf0806efa92689030200895d0005028201d6c6e7bbdd0290efebf881019cecf7e99f03a7a1cce0cb02b39ed8d1e90520d807ab030200890de1eaa3c30ed6caee8f04cba3b6c112b8f4dad904f298fa8508adcda38b0fa4b5f59712dfea9e9d0802d4fb17da03020089018de8cf92a50289d4b393fd2fa2efdbb7018ac4a4f3bf01b894ffbfc301cefdace5c501fcce87b1c90293b6b4d7cb0812d2dd3edc018d00086a0154e1c8c9bb43fac288871ca0c2ede95682fea3c13bc6fee7ad2ea8ff89a313ecffcd8f06ceffef850801e4ee13b6030200891388caf4d302a8faa3bf14819bf3b102d195a3890eb6d6add514a9b6f2fb208ef7fdc72681d8c2ed080182c38c01a5fa030200896600050101000303000000000700
      (by decide) ⟨100, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block130 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨73,1,false⟩,⟨193,1,false⟩],195,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 631 0x5f82daed28dccbc14c9488a50dc9c3eb318180cf052ec10cf1030200892ec4d48d33f89bbf11a8899503018bc416a82f000801c40110fc99a904a2d48513d5b2f31397878308b6f19f0dc7e69902e7d0b507f8c5af0845b60ca0250006550106a503e40082258a94e709d9dda311d6daa10303e5ff20b718000b02a801e1ed80db01b9bdc98f029a9caa9102b3ded6c501a5a5eda95e89b8db028684ceab01bee899dd0801e0bf159d03020089020314c80497008202c5ade190dd01c0a68481b101e7e4f3a2df01a18ddfb28702b6e2d1e5bb01c8ccced3b502dea1c186e901f08bbdf4e3080ca3bb38956e00063b0108390106eab9efa7058fe0caad01dacaee8f036ef00df3030200897b89d6edb1528ecef18b44baf6f2a90306889524e22d000c02d5010fabbdf197058ebfa5dd0db8a7eb9f032cee9461a515000801ca01064f01020300006cc1a2dd52eab2f54ec6caf91ebbabcf45fefb811a97c3d341db938515f3dbd7087ac60ece29000601930103037ca6d78f01cb89c1eb01f2baf79903078ad426d4030318000801e10101ee93839bff03bfb693fe8f01f0c6bcfaa902b6a7c2c5d967b7ebc1f305248d07ba0302008904cca0c909baebdd0bf291a70302f8c51889030300896a8cdafaff01a8b390b4d723aef3d3d5319affc485389185bc9d01cb81ae8dcf01d1f7b485e745fd91accd0814cbe83fd86d00086a0111aaadc2dd44e59aa0f14daf81db9f3580fd86c75ec2d0cffb3dcae4c0f5678cb88aa94694cbfba30801fcdf13dc0302008912ccd0aa8519c3a698f90699c5b8d715b2a2c8bf08c18cddd30288c1e89d1e92b4e2f117d9e9edbb08019092da01a8c1030200896600050101000303000000000700
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block131 : (⟨[⟨3,4,true⟩,⟨7,3,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨73,1,false⟩,⟨191,1,false⟩],193,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      34 335 0x20306b303ae008203030a00061f0175af979101a2d3bfa5369beab70307949326ee13000802da0106310104810200050801048004020400065c01070003db0400060d01da0100050d01a3020200054401a2040200000500054001eb024102a615022d32011642090a0502e7020300001500052401cf020706018313680502556b301028020202010101120502cb0203000002030303030302030203029d026d2117011f01a10a15205f01010c05029b02021e76191c01b53b28084808010c05029902054f00340101060181014a9681bd8901c3d8d0a09d01d7f988868b0193abb9aaaf0280b9f7d1e701a7cbf1909d0294daafb7d501bbeca8f68b08159ece408303023700064201128e8091e31c80ccc7cf11ec97aba120f9f2e2c516e5bdc697050284d813e90302008925f3c4eaa3168c9ee0cf22d6908ec5030194d6a701a9b2030300893e00050101000100
      (by decide) ⟨96, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block132 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨73,1,false⟩],193,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_106Block130 (.cons rankEightThirdlatecomponent_106Block129 (.cons rankEightThirdlatecomponent_106Block128 (.cons rankEightThirdlatecomponent_106Block127 (.nil)))))
      17 419 0x303020006040106010005039a010201000503960101fcafb701e883bd01e19fbf0347b70bb311000601a0011bd5b88112868ce5099cbdab1aabf4b322f3cff711c2a4f91a8a80bd08d8d5bf0803f4861e9526000a02c9011bdfa5a52bb0f5b70ebafcbd0301dbfc13e00302008904a8cf93c301eceb88af04e2f0e78103d5cc94b94ef982e501cbd0a2ab03c4fee1b704c1d680fd080c83e534a043000a570102030603000501f301020300000def80bf12cda6d50d98cae70368990dcb03020089030301def3ddf914d0c7dd01a1d7e5a357cde5bb01b5d2cebf01e4d583813cc69a956bc8ced70805d9b023fb0302008949000601a70101b2ba858b3bbe81d902abbad7f303029ae816b2030200890292bcc0d9f9019ecdddacd1029adb9d8fdb41df8ddb8301f48bd1aba301bdeccdbe8d51aec5e3e11b8fc1f6cb080fbbde3ba04b0008500108aeaaa2c308d8c4b3c10edaae8beb0301bdeb12ac030200890ccdd2c69b0ba0c99aa711edc98ec90d80c687e11f87c8f78d13cdc5fc8325d4c8ebaf1a9ac5f0a5086ca295019ce2030200894c0006080103030200130101000100
      (by decide) ⟨96, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block133 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨73,1,false⟩,⟨181,1,false⟩],183,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 427 0x3030203000501c10101f9b9a70113d907a7030300894494d998e546eb8494f717ceac86fd033b8c0cd4030200892500060180010ad098c30adfa3ef20b6fec120baabd920bc82a50ae7d4eb0ae9abb720bfafbd0803d3ca21be26000a4e0121c5f0bf26f59dbd0cfcb4bf0301daf715f60302008901c4b5eda9028b85a1ad0296e7ea8303fbebe5eb02aeacfbaf0487ceaec102ba8fc4850493b0f797080bfcc33a8044000e4e01060002000642010203000002030303080006360129b8c2fb01cd81d7970de896a91584bcb1019bdcb8ad5bfecdb301e2d6c9af01a2f8deb5080792df27f52a000c01bd010203018de5eef90292bbc1a302bed887b103039e8f18ed170006380134f586f5fb16d6deb2c701d0ee89eeb14ad4b4dad907c7ca90ed0284ebe096c301c1def5ccd701a098c0a7e10816d2ed41e232000862013cc9ebc9248ad4ad1498cec32e9ececb3ba1cecf1eacc8e12bafc8e50ebac2f7080295fc14ae0302008918cae2d991169ed1b0f50898f69ddb038fd4fba31588c8dce71e8582cdc90782edc9cd0fffa7baaf08019ec3fe01ae81030200895e00050101000303000000000700
      (by decide) ⟨91, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block134 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨73,1,false⟩,⟨173,1,false⟩],175,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 412 0x303030304000501ea01f0fef502c7f1b103b1decf0585b98b05efa6a90540e80cf90302008913d8b0cf0103c5dd22a02600083b01159f86ab23cf99ff2681f2cd2ae7a3e92d99fcb70501d1d41619000501c20102b6c9a0c903f2e9bc8d04d0f9c9ef030bbbcd3baa03031700087e01079995f2efaf09a69f8ac0c506c6abcaf8c70320d807e803020089030306001f000659010203000019eba4e710c0bedd15a4a4bf1eebf08323cfd5e50579bc0fb71d00063201030320e089e301eedecaaf01b9d7e4c101caaacda94fca98e50195a3e7bb1ac3b2f7609d81cd0807a3fc28ea2c000c01b20102030181eee8b137d4889502a8da87a312c6d8870283ccd7950503cea819b61f0006390101aedea8e89301c5e8b1e3bb0199edd1b0f501beedbfa6b141f890cbe90192f2def3eb15fdb099a366f7fec1a50819a49d43a23300084e0127c49da92597ebad2481d2af0302b6a914ea0303008921c4b4b3f902d5cae6fd0b96e6e6d32496e4b2db1c999ee5ff03dcf7ccf124dabae5d50c9e93ccc70801b0fdce01b1fe030200894a00050101000303000000000700
      (by decide) ⟨87, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block135 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨73,1,false⟩],165,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_106Block134 (.cons rankEightThirdlatecomponent_106Block133 (.cons rankEightThirdlatecomponent_106Block132 (.cons rankEightThirdlatecomponent_106Block131 (.nil)))))
      21 414 0x180fa958a4cfcf4b30190a5fc881fb7c6f07efc9beb62e0cec52aa9b3f90e8de6d30830bb088b2700086b0178f083da2ec6ebfa03bdf78ec002f3cdf6e00fc2a3fe028df6d18b039ae7eecc0194d2afc002a1c3cd8102d0bed6ec01d79ab5a1028695bf8c039386dccd0d07f9e4258b44000e390101c591a211919ba405db898c0328a907c6030200890203000039f9aaf02ebf99a30fbfdde10306cede22cd2b0005018d010704010600030304000601ef0106d8ebd704ece29306ed9d9d03f6ddb105f798bb0545940ca91900052501030cc7f2c2cb11e1e3e5d70bb4aeb69914aedcb79d0e81a787df0501a1ae12e92000055f01d1caa0afe101c7c4b2b98506ffb7c38acb05c8f89a94d342c1bbbdd702aabd96ae9905fab4cc8f9d07e2b0a6ffdf0803e48c20cc0302008938000870010fe2f18515b1ddb927b28ed74bb2f1935db3a2b10501ddd515ab0302008903eeb594c302afa9a6cf02fa92a1e103ddf3c5f9048fe4988504a8dcc18b04dacd939704f3c5bc9d080c8fd838bb030200895000080c010303060300070d010203000003030600150101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_106Block136 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨73,1,false⟩,⟨157,1,false⟩],159,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 670 0x24cecc8b0fd8c59730b7b8a3059dc1dd25fcb4e905509e18df190006510107e2948d089c829108b8f9930338b60dcb0303008902030586049900821187e3acab25f08b9ab705d7f6b9b9228ae6f49130a49f91bd01f2d29393108c8ab0bf1798e6bf9508038afb23fa4b000a6a014ed4b492df0ceac2dec31a9c91b0f5018dc0d5e0bd34ffaed5d908dedb90a742b0fda88b1690a9e2d90801c1a017c52f00055101adb9f08102dcd0ae8503e4bf85eb01eefc9ab3749ae4d702f6eaf29901fc89bcbd03fed9c9ff080ac8e43ea32c000c37010480f0b7f303d3d189b103c4c6cf9b0363810fb40302008901aaf1d79538fb9d8712feb4ad0305b58928e22b000c02a50107fdcbea8308c3cda88102ebef8dab032a80f96bef15000a69010502b801050384013bab91dd63b2c5c713e3db9f33d8c9d743d380f34bd09cc15bcad3dd63c7efab087cf210990302008903030193fb9be319fb92bf31a989a101a7ecedc96084f6e501bf9ae4ab77b2edc701d6c8db8d0806ea9e2aee55000a019b0101eed3fae7ab02c7a69f9ea701d2e7fcbaa502f3cfb1b9e501ff918ed5e30534ae08a103020089020306e78f9cc10c94e2ebc502a2afdeeb05a0ed94db0eebccd3870bc5bbcee904f999c6ad01d388c28f0804a2851ad85700083a01659992c4cb02b2b485830181abf4cfdd01caffdca59160b4aabac52b8ed1c59f01dfadeb859f01aa88928ff9081deea346cf03020089360008018401169cadec8109c381aea524c7d68eeb48cdf1e4f30396ab8fb70c97f284f91e9affeffd279cc6e5bf0802f7c115ef2e0008480102031fe102b9008206c3869a888926f4d6908bcd23f0fad1c6831fec80d3becb1de9c3d4baef1ce8a594f9811ae5e895f5a519e4c9d6b3b70801d694c501baeb030200894400070101000303000000000700
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block137 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨73,1,false⟩],151,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_106Block136 (.cons rankEightThirdlatecomponent_106Block135 (.nil)))
      15 576 0x303030306000303060069d394970d85f5db6eb6b2f54fc7a8e1408fe3d7055ede1822000741010fbdcd8b01c7c4f70caec39d033c8a0dab030300892782829539f0a5890d80d687519bebaf13a5b78324ac9cad46b9e78157c0ccab0803a4c923a43b00084b0158bac6e901bbedcbcd01edc78dff0301cadb178d0303008902a4dbb3bf02b4a7d1db61c991951df6abad02bc8de0e903cb99bbc769afa0a301f8bafb81080b8afd3d8f43000c390101b89bd88d02f1ac9bef03af8787e50367ba0f8f0302008935bbd9d5bb11e99df1e92f83e6c7f30305d49628812d000c02e20102b2d1eebd0cc4ae83bf0ff4f7b595032bce8769ee0302008919000a02c901020300004c8ed7df5e8585cb19afc7f529a688a967809cc1508eb2cf22aadeeb0bb8f4f9080180f50ff303020089030301f78793ad44b78ef101a9dea1df2ad493d76e98f5cb018ffba6c501d3c088b901f5a2b9b3080786b92a885b000a01d8017ff1b6fbc902a0afbebaad2ad0bcfec302f0cec299df7aefc0ddf50532b7088e030200890aacb3d70bf6aae30cdba6a903048df81a980303008956f4f19edd01c993c9a5c17ccabeede3768cca86ff0282a2f5a8f329c3bfcfa101b5d9eaf19501fbe580c28f081ce1ca45a76c0008620125dad5bf1094c99b3be6f9d517c3aacd05b1c3894395db873183f3c327faffe10802e18315bb0302008920c9e0cbf7088e83c8f30aedf5c3fd0ec38dbdb510add9ba9111a2ffb8bf138dcbb59b1482f1b3c90801c9ab8901b7ae030200895e00060801030302000d0101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block138 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨73,1,false⟩],141,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_106Block137 (.nil))
      13 415 0x303000002c0ebb90134800df90303008913def8d70102ec8524f403031d000661011c9893f6bf0c8aad8e9b289dbbaee50483b9da892096c7fad30501b2ad189403020089030302a1e9a9d3a901b188d9f9ad60cde39be301ebffead9ab02b1d8eeb88f019bc4f3fbe101e19df7dac54b89fd9e970809e0c13ff65900055b01090c0103030600000006000606010571010305af03e70082030309000639015ae7bdab01e295e78701cd84f5d901b0eeb3f101a2e392fd019bddc2c3018dd2a1cf0186ccd1950806cddc2bff0302008931000801cc01020303dfa29ad16fe389cd019fe0de9b01ffdc87b702afd9dc85050498e41bb22000083a010299e7cfa4b701cadd92f79b5df7efe1bd2cbf84d2d901a397f4e0cd01dec4ace7c736b2d1caef71df89d1e9081dadc048be32000a64012bd0c1c931888eed0ec5c0c30fe08acb10adafcf348ac88134d7ed8511c7f9d70803829916b9030200891deecb9cb106f99efdd509fa9989bb0dfbbbeec30ffc8da18710fcb5faa912fd87aced13fdb0868f0801dca0c201bfe4030200895e00080a0103030200070101000100
      (by decide) ⟨70, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block139 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨73,1,false⟩,⟨137,1,false⟩],139,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 402 0x5018f018204bb99f50128a00ec6030300890dd3a4c1a70889cae1a304c6b6eb8d0d89ace3e109c698edcb050299e626be2d0008590105fcbfd9b314e5ee86871eadeba4c106f7a4d7ad10bfa1f5e7050191f5199903020089048de4e5b504cf87c7a904d9f882a701bde29b8f04efd8f8a301c8d2d68d04fac9b3a101d3c3918b0807fdb942d551000c01b2010303060004000701a601050285011bcc97df109188a91da5ffa119bcfa8f08befe85056d8811ab03020089030325ab9e975af3c8f375d7dea10305fbbb2df10303008935000801c40102037aa3ac8502b6e7ff8128e18ed767cdaaab03b4c0b6a9050492bb1cc91e00083b0101edb3c29bbf01e0d685e7974f9196899501abf5a1e1894af281f7dd1ab0b2838701d897ddc4a701a7d68dcfd1081d819d4bcc3300062b010629010982db86b507c0bd86e913fddabfe713bcfb95a306befeb1e10502ef9f17b41f00083001020302e0ffbbfe9d03a4bae5e3b105e9def093df0af4a784f4bb0db9cb8fa4e90501d1b99001c881030200892c00090101000303000000000700
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block140 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨73,1,false⟩],133,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_106Block139 (.cons rankEightThirdlatecomponent_106Block138 (.nil)))
      14 363 0x5790182028ce5c3012aa80eb8030300892dd198fd02b08afcff65aea9d50302a89d269b2100084f0104f6eb85810dfcfd84cb10ff8384b90301999619820302008901ffe2d69702a4bd859302aacc8cfd02b2e097b502b6ea9cd102b8ef9f9f02bcf9a4bb02befea7890808b09a429847000e51010601000701ef0102030200053f018ee0c7016dad119b0303008903033489f5f5619c938968df97f71bb2838f77e5a1d322f587fd7fa8a6c12ab88ceb0805fdbe2dc60302008938000801ab0102033eff9bdf01c3e295950198d1f7d7030495d51cae1600083c0101e5ee82bdbd01ddb8a1accd028bebdddbc7018abed1a8b749e88b8eef01b8f28dd7b1789bc7bde901e7a5ca86ab081dbee24b8603023600084b013cc3f2f705d9adf31496d0fd0feed195319197911eabf49f3fceba9b2ce997a90803829d179e0302008927fffe87b716ffa4ffb322fcbcee910301dca2e401c6c8030300894500080a0103030200090101000100
      (by decide) ⟨66, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block141 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨73,1,false⟩,⟨127,1,false⟩],129,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 568 0x20310ee0f8d008203a3e5f7a10de4cc8ec51dfdc2fd8b2590d0fb931384ff9a9709ff96a9d9239df688dd1a988d989f0801bfb027fd380008690108e6e1a6c503e2f2ebf951efa0ca976b88888abf01a0fbced342e0f5ccdd4fada9acf11ab9e38efb086cb01a962d000501ad01f79cf5e5e301a0e7e9abcf7d89d1f7a14db6ddb1b935cda38ec529d8c5fd8b11ef8bda9705faaec8dd0805f6d3459f0302008933000803950104c3adbbcf03b1bb8ec50380eaaa970303d89e2daa0302008919000602f6010ac7cfdda90fa0d7fde310e985b3a1031ee6da77f71500066a010802d1010201000502d1012cd4d1ff4f87ecdb46e88ad53be8b2cd36a8c6c933c8d0c72e88e4c32ba8eec1085ecd128103020089020347b9a5e901d9efdcfd17e8b7a372ce9ceb01a0818fcf01b6dac98101e48dbbe501fae6f5970805969e2fd456000a018501018ca38d84850197a1e493b90283b7b6aad7019ce18fdb930288f6e1f2b10530bc09980302008903dcc1bff5872dd5d39dcb02d7e7fee9d903819699b9f10180b288bdfb051bee06fb0302008908cc9dcaed0d85f8dfc1079e80c7cf089ccddab708dbf4a3eb02b4d5c2c502f3fc8bf909dac1b6d3081bd2cb4ec27b000a64013de4d9e3069ea38f43eaa5e11fef95d931a893c516ce8ccb28878ab70dad83bd0802e6ce18a80302008914eca2e7fb20abcae6c722a0e6e6a917948999c1268b9ee5ed1989a599a32880bae5cf1afec199850801ccc2eb01cfde030200890000600006080103030200050101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block142 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨73,1,false⟩],111,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_106Block141 (.cons rankEightThirdlatecomponent_106Block140 (.nil)))
      17 508 0x20314980bfa008202030a000501bf018ce8e18a55e5a0a765fbe1912ef8a0ae68d4ebf86ca0faac01a5fdc5f66e8781c601a7e3cd906efa859370e08cad37f6c4b071d38ffa0d1391c036e83c0007390105040103030603000501950117950eef00820b99d8f6f50b97c5b3e90dd4f8fea703dd9791a3069acadbe10501e8c227ae2500080292011bac95f4891d94e6ecdd16d7a5a9f309dca2a49f039ee0e1b5057dc719e21e00053a01add7ffc703cab8d9a30198e89de10306eef1449714000a680101fd8af5c2af04cfdbeced8501c59ecef9d70320c20aa81700062d01060002000701ae01050299011492b7a710efd2fb06dbbd8d0f9ea0e5058a8af70565b511de03020089030301978ec3c501b18ed2a93b84f0e30305c5f82ef60303008937000801d6010bcdf1e70cbbc5b30ccde8d508b6f6a90cf2af9908c999cb0d84d2bb08dbbced080485f91d9c0302008972db9aad8901d588c8d09d01e5bae5d68b019bda9dfaaf02869f9fe1e701ac8cbb809d0296d1bce7d501bcbed8868b081ca9d24da75f000a6901020302d3028a00820fd5f3da9f14d18d84fb0dabe6cab5178ed9daa90fe9b39fe30502dbd517f82700083801268491879721edafd3931aaab3a49d1dfa90b2950ba4bac6b116b794839f03e1be97bb0ef497d4a90801d4af8d01ccc5030200893400080a01030302000f0101000100
      (by decide) ⟨55, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block143 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨73,1,false⟩],105,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_106Block142 (.nil))
      13 385 0x52401820100066f0117eae0d507f8f5c71692be830302e29615f00302008916000702ef010504010303060300063f018eb0c5b502a8d5fac702b1b7e1cd030289e630f714000601940110fea7a7d305d4e2b7f10dcfde9bfb030ec4d00181bb16000a01ac0105060105029c0102031ed213b7008201dcfae3d583019f88a69faf0194dff1abe10186ffaae6f901808f87c4c57cd6f5f3ab75e6d2d0f772aec0ffdd0802cfda33b83b00085d010180c5feeda301accaeeebc32aecd4f9e139c3cfcec101c9f8e4958305298309f5030200890303018feba2df06f5c7909b07f196b7e5099680979d09e8b586f90a91cfbee70ae484aec30b8d9ee6b10817b2eb54e003020089590008740125bef8cbf107afa5fa9520e5c89dbb2eb2d5f38316e0acd7c70af79889e93096cefaed24adbaad8f0802acf21a9f2e000838011493e4deb92085d4e2bd14afcf96d304e7c7dc9b25fecce4bf228ccaf5f11aa8c798d516b6c5aa870801b5c2ab01e09d030200893400080a01030302000b0101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_106Block144 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨73,1,false⟩],85,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_106Block143 (.nil))
      17 433 0x3030200095601a1d9fa608a8cb714f3f0e440dca3a14fa9dee06df5ec8d7cc3a7cc36a2aaef44efe6ae1ab8caa070d898eb46a0fcdd54eeb89c0d02d8cd1aa639001342010901970134dfdbd81ec2cdc7158cd7f03780c89a0a9699ed2cba9ca237e0ecb021c3de9f0802e1ad189126000501b60103000003000b3d010652018201000651017dd6f6c601b197939a5cafa992018fefc5e63b87dbde01a9cfd4900613d8ab3da9210007200105040103030603000601fa01d6d0d5c9010680e60185960b000a01e2010201000501e40132fcd9d5c93cbee1b4ed10fef39cc3419fe5a4bf15dff78c950501a4c134f51f00067c010182e1a4b8ad38858fcf810181fe98ba9f12d7859aab5cd08e85c90524a80a9a03020089038edd89c70286c4e7c0af0184f4aded01d1b48cfeb102b9cbd9a6d30519de08cb0302008901d4a49ff506e5f9b7e946e1b5a702f0b086af09aee483e307a4b1adcd038fcc81a1018599ab8b0814db935797030278000837012fe9f1a314bfd58f06eac785030299ef1aff0303008903bcded3db24ccd4d6a70c99c6f28d0301a0e0bf01e6d6030300893100080a0103030200130101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block145 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨73,1,true⟩,⟨79,2,false⟩],159,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      28 177 0x1a4018f21019103018f0303030187123006010e1400071201080100056c01080101050801c701000b018101060081038905000608018801000a2f010303080000000600070a01e50401000400061d01c30100052b01bf0100062b01be01000a2b01050e01af04010000010700810900050d019704010000028507000508010284040204000810010000030301fd0401000003030303070001f30201853c2045121d2b6c0c010a05022100350101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block146 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨73,1,false⟩,⟨79,1,false⟩],119,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_106Block145 (.nil))
      18 295 0x30301e9f0bcb709d89bfbe306a6bfebb94dfae9bd0bee82b99307abdcf8db058aca98bf03fa80e8b101d8ee889548a4d8870a16b9ba35b2030200893c0006430101a201ba080f01018c6a6610010d000778010d666701b30c2260310b24010c0d000d018c0110cf020005080110ce040204000a0e010b830200070e01062701c10401000003030700062e0106e9040100001105314b35028f0e6c244107010c1400051501070020162f3515227b01a56c250a0e000507010303020008200104e9020005080104e80402000500070601030303030705001a01010076dfaedbaf03f6af858bbb05b696f0a3c105f9e29df3e507b9ca898beb7e8697ebf301fdf689fbf702bdee8383f903bdddf593fd03fdd5ee9bff0a0ce6e28d03c89a03020089000000004b00
      (by decide) ⟨59, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block147 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_106Block146 (.nil))
      20 668 0x2030000020306000605ae010cdf0401000500050401020307000303030309eeb5b101fddaa50faff3df0988a9bb058ffbf50bb6c3ed0ec9e7e907be96a70ad1baa303c5e8e10a3798098903020089109cd0b1a30fddc7d1bf06f1b5858d05b49ae5e10de1a4d2af0da29bf2cb04b689a699070898d727c762000c79012ee9e3cd54ffe9f1399ee1834e88dbef32a7d3812cc3cf9958bdd9a510e2c6ab3cdcd0b752d9d5bd0a6ba60c9f2d00064001030322e0f3eef517cbbd81b92d8ba0c2db0bcafbfaa7218adfbbc92bd8e4eda115f5a8ce8d0b83cabec32bb58c8faf20c3adffe50a3fa8cb68d4030200893e0009018901050197015abd042d9f0500050185012d9e040300001dc3b1bfe711ea88d0d32cf7e0b88909ebe5eacd24f9bdd28319a094e2ef34adeccaa50738ec07d003020089069aa6aad127baabacc504e9e4f6bf0288e28e9b45f9adc69517e3a4fe8d58a0da895bd3f0b68744c8ec92833983aa80810a038dfa14976900065c010c5a0144ff0422c5050005018a0122bf0403000003034f868a8f971cdab0bbe332f9878cf959c887fe9d10fdd7d9d30f83c8f3fb3dbb84fbff25a29fc59153d9dbcd953bc0f696a70a02efde13b340000a01ce01061001259b040100000303008000000000030324d304010000000023b91a0005110123b80402040006019f011ce502000003031ce4040eb702010003030eb204040000019ac6dfdf01d0d89bab01ebe0f99133c29ff54ecafddb01e69cfee30184dcb9a70281a5dcc9019fe5978d029caebaaf0a20b69241960302008904abc1809699088b8e9af7ad09faf4e8a7f71599dcb8cbb31789c385fbfd19c9a197e7b51ae990a0dd911bb987e597ff1cd8f6ee8ddb1da8eeb2c8c90a01e2fb8201acb6030200890199000c0101080a0102030200070101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block148 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨73,1,false⟩],81,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_106Block119 (.cons rankEightThirdlatecomponent_106Block118 (.cons rankEightThirdlatecomponent_106Block144 (.nil))))
      17 371 0x303030300080e0105019901020302000a019f01060189010491020005080104900402000500050401020307001687f4c3118795e70ec6e6b916fedff914beb0cb09aabfc70fbdd1ef06ea90990cfda2c104a9e0eb0a0187e10ab90302008901b8d0cdb103a1f0f4f502abfbb08f3dc5c4bb039cdbb0e5039bed908d01b0f0a79902a5f7cba73afae2b301b08286c10a1493c32dc7030200897000064f010601010701da0105410107b78fa705a6a0f708efd09d02bd858d0686b4b303f5c68307bef5a90774c709cb030200897be49b930111a6cb29e62f000a5c010c5a010a82c7db15f8cce71bf3cfad03abc2c909a6c58f119ff397159cca9b179af5dd1b97cce11d95f8a30a69b5099a0302008902fcd5a0df02cfc1de9b02b8f7fcf9030fd2fe289203034800073b0107040106000203039a87a102d6f6c702c0c6a90358e108d8030200891b848387299e93dd0ddfb19f030d96b425f203020089000002030034000504010303060300180101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block149 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨71,2,true⟩],105,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      22 784 0xc84d0ed0ddb99d10ec6be830301aaf90c8803030089030306000ca7d6b308a2afbf069fdc85098bf7c50789a48b09af8fc70383fd9707acbc8d0181a9dd05a9e8d30a01829d0adc480005038f01daf5d9ad018e90f69167dec4c301ace2df9f0186b0add1029ae4998939cbcab501f4b1e7bb139998e701cdffb5ed0a13aaab2ede34000a01bb010aebfcd50dfbb9cf059ea3a70aa1c1f301c4abcb04d3e8c508b4c6850bc482ff0ad9f9c302e6ecd70de9b6bd05f6a9d101fce39b0d0183c60bb63a00053f01030600049ff7e5dd05a4a0dec10da4bda8f301b5a7f79f09b5c4c1d1058f8588e90ab9edbab50d8fa1d39b03bdf9e8e70693ae81cd0a60b40939000503cf0102938ef9e722e1c8b301d5fdb4895bdaa8cd028ef694a36ed7f3ab1ec8e2ef02a1f3df8101d1e4cec501a9dd86a70a0ea7ec2ba634000a69010497c7828104dacae2d504fc8cd2ff01b2c2abab01d4849bd5029787fca902b8c9ecd30759b009e30302008973f093930183fced9f02a1dcbcbd26d086b101c4afd5cf6ba7a5c701d4bcafdb028986f4e546e9bac97bb3ffd30a0da2912ad05f000a69010387d7ece303b3d6aedf03c9d5cfdd04cdd195d104e3d0b6cf058fcef8cb05a5ce99c907549d09c80302008901e2d089a168abe0d52b99ccaf029391dbab01d5ffc78520d6bfed5bdb9eb9028ef6eff71ec98a9301d1e4dbd10a0cc0b329d85f000a53012cd1e89701d6bcfafd01aba5958f034db909bf030200893ffce1fb57e1d6a701f9adb2d515a9cba901b6f5a7d762fd898f01ceda9c830284c8e5bd44f3b4817ae1fdbb0a0bbfc129b1030200894d000501b30100029e9995cf1682fc9b04feb69ab904d2b1f99503cea6ecbb01c690d3874285c6ad0747a5099527000842010303020306000984eaa4a707d9b9ad930783e0f1c90381ce8c8d02abf5d0c301b9d5818b0180c4d9af63fcc5c12aec9de50ea489f70a3ed608f73a00083f0104c9b89d810d90e1cdc507e8f3f3ef0ea7eba1cb08fffdc7f501f5c0d0ad11c7a6f8b90fe4d7dac70c9fb99ee30abcea80f10a3af608e20302008900000000020300814300250101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block150 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨71,2,true⟩],251,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      33 442 0x3031dc6cbd215ee94b809eceec61281f8eb0680d2f90502ded91aeb030200891ba7c9e31ec2f9bf1f87c1b92090d1ad20d599a70502cf861ac4030200890303020358dbf58c43dfd9da1dc9a7843084958239a1cc8109ede2ac138b99ab4bdcb9ff0802b0c419ed030200890ef59de915bc87961cb6abf1079482b20e8ea78d0502aa8919d50186000501f90103020302031ef78dcb23bfc9e724a0fec125e3e7f526c59ccf0501f3c118b30302008917e2e3d85e9085d556a1fed24be4cace46c5f0cc43f6c3cb3ed7e9c93c88bcc80801eef318a9030200891e80acba1898d2c424b9a2f815a4e5c921c5b5fd0501e1f418950302008926ffdac110dba6e55feabc9723d49cd705c98cf772e3b28954d8a2a945d2dab90801d4c017d30302008977b4a8d2218db18551fbeeb714cff2fc3599c6c845beb0ae668883fa76acede00801cad917b80302008905c5f2eb9d05a4acaee906afbb96ef01e1b9baa302ecc8a2a9051bfb08dd01dd00053801bfa487cb3fe1ad99028edff2db031bbe08da0302008902c8e6ece70487b7eda76dccf9cd01ad92cf8d0586c398a7051adc08d403020089010100813b00080a0102030200370101000100
      (by decide) ⟨125, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block151 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨71,2,true⟩],225,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_106Block150 (.nil))
      30 475 0x3030303060009a484a1359580a11fe4cb9603a484b24b8dbea143fdacc835dd89962eccf7bd083fbb0adf03020089020300001ab8e7c1ea0baad0f7d208e8a2c0ce05bab9f79e03e3c5d2c602f88bc09a01a1979bc235dd89960801beb212ce6000084b010601b50113b8bcaf1ddbe7f306bdbee513f1adb91acba4e305039bc41bea1a00052301dee7cebb09d8a0cc970ad794e1910cd4fd8b850dd3f19fff0501b0af129c030200890303000000002800053a01cce7ca0300054601fbddfb16eef7ee448ce989448082fc16d5abd4080387ed1bdc030200893dd59e9c1baeeab718d5a5d850f7bab645bffebf44f399f139bbddfa44cce7ca3995abd31795aa9516eef7ee4fb7bef3448082fc0d0997c9308157000a4b0138dad2f228f5f6b732a2b3f822bdd7bd2bea94fe47efcdc106089c8b2ebf0303008909c09097cf11b583f3ff17f680d79d05e781a6d50ca7fe89f305018fcb11af41000e4e0141d8c9c232dbf3bc47bebaec38c1e4e64da4ac963183b9e3060791cc2ce40303008903dee5dd871e8de091c517b5aeaa8b0a84cadb9703ac98f3dd057fdf10e703020089004500070401060003030488f6c5b501dfa0c2a90dcfbc809b4ab5c0e30cbad0fed50505dac32aa103020089010300812a00390101000100
      (by decide) ⟨112, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_106Block152 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨71,2,true⟩],165,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_106Block151 (.nil))
      20 648 0x283abae80fb6f92cac9c7099c9b8f83bd0be7ef95a2f1258698eded07aca4da988908d28edda7e302f0da9f8da1080ede04bb33000864010df0b2c912acfaf1138cb1cd14cb9f8515aad5e1056dac0cae1900085c011faf94ef1caad19132cc9ae62fc7d78845e9a0dd2e85b5990611f8af38d503030089000001e195eaf3cd01a4e3c896ad01eaaf8be78b030ca104943b0006018901060007c6f2b602c2a692048acbfb0361f90c8b130008490129d5bf8c46bed1b311beb6ae2ea7c8d553eff6930fb7edc70602a5ed14f803032000084a010bc7c9a10f9c82a513e987cb0589abb709d6b0dd055bee0be2190008560115cd949da302e583becf0799dc89e110838da08514b7e5eb97050293ca14b11f000a650142e6f78b07f1bdbd16a2a7d9119f81c03383fc911fcfebdc41b4e6ad2e80d5f80859880bda2500086b013993c3e8b73fdb9cbc8729f6ebcbde0cf0ffe0d242ff88e5ef3bddcdeb8c2d9ad7f5c625f99cfae308028b9814a32e000c6b01030306000fe189e106e0bb851e99f3cf24c2a48302a093d73bfbdccd19d9cca108c8c48b0850d20bc329000801c8013cccd8bdf738a5de9a8f43afadf7c50bb0ea9fe112e1f4de8516bab9fd971debc4bbbb21c489dacd0801f1f813fc2e000a01af0103035be2accd05cfb1869904afc2cbf706eba6bba701efe5d7b305cbb881854ff79d9104abc9c6e30847fb0b992d000644010203000049b88aeb50cf8ba02fbec68536d5c6ba3987f1a127d1bdb02a83e8974c9ac7d94eccf2c0319ae8cc55e3f2f538b1e9813ae493e80d0be7a733a80302008900000493ded105b09bab05e4afc90342f20af2030200890203000008da9e92b306d6b7dea109e2edfaab0301c8d712ee0302008903037800250101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block153 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨71,2,true⟩],129,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_106Block152 (.nil))
      16 538 0x55201820100064a0106690145dea9de0adfd9a7529e8981179fb8ca21e2e0ce59f4b68e09ef95cf1bb4d8ab25f880af29b98ddb45c1f8bb498385e753c6adeb0d0488ba18ce3a000669010603e90105fbb7a10eed92dc01febd8b0ad89dc30f858ddf056eeb0df219000a5f012dc3d1ea36c8e78e24a9c8eb2daede8f4ec8d2dc2ca9c2854dc3b6d248be9dfb0f8fca8556c8cbf61894dfa9058598d7269f8da40d0495bb18883a000a5f01068ad1e104c2f3a50480a9910373ba0de511000a01d0010ef3b39056aea5bc1889bcc704fbe6b05995929655b1bbe74f829f8a269bacae1fec8fd13bf4c8f30cdeb9ba28e6f2dc22b7d5ff0d03eac017f23a000a57010cccc4800176fe0da903030b000879013cda96bb1abbfce518a488fe50ceb7eb4599d9f944dbc09b39a6e2a944bcb3ac3987d5ba1788c8d316e9bbe44fb2f7c043fe99ce0d03c3c2178a3a000a790103030303060007a7f3b32dafa8ae29ede29f38f1a2d222ead68135afdcc31fa98ff231ee96b40878bf0cfd2b000a730144c995902df1c0f92dc5b0c716eddcb02dbe83944bccb49107d492b22dafa8ae43ffcf924bc586de2da7fafb34edb2c74bbdd9ab0d038cfb16bd03020089033f00052f012187dfff0e95cddb0b82cad51ba3f6af04dcc4c91890f3a901c9c1c314fdf0a308788a0cde0302008902030000000054c2f28130d9b8d121e7c79a58c6d6ad47d2f2e00514b4b03ab0030400894d00190101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block154 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨71,2,true⟩],83,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_106Block153 (.nil))
      20 573 0x30302000852012899b8d9900cc4bd93e819b9b3cbb52cd0c8ccf60496e9dbf826a3c7fb882cd5f9d0f308bde6c3e70ef09899d21180fe8bcb2287ad9b932498938d8c2acac4e2f70d5cc608af46000839010303060011abe9bcbe1097eafcdc06f7f6fecc05e3f8beea11dff596c602a7fcffc40ea3f9d7a00d8ffb97be084aea07d73100084e010fc59dc89e22cb95d7d3069bd8d08c19a1d0dfc10bc3dcc7f13ae3c4f6bb2d85d0deeb1693e4b7bb08b5f09feb03ebf497fb1bbbe8afa016f1eca7b00993f88fe00d43d707b046000a6a01066e0153b5cdb84dede1f021af85b01be799e838928e9138a8d6fc54d3cba50b8fd79027bacbb94f8bdfdd21f2dff149c3f4950ba69ffb0d03efcf1be13a000c6e0109befcefe40394fefacc0186ffd3c40338fd06fb14000701a001064d018201000601c3015abae6ba3ca3c3e05ac387d93cabe4ff50bc9ca206d887ac1ae8becf3caec5b450befcd75799e4b832a7d9fd3982c1de4d92f9810d0482f51afd3a000c01c30142a5bfb1cc0bd3a593821ac299adb82f9ae091af1cffacdcc120a69bf0cd0e8ae8bbdf21f9d3bad30fdea085e522e3af9fd624b6e6e9dc37bbf683cd25a0c2cedf0d2bec06cc4600067101060002be8e812a8fffa510e5f3eb2ef2cbf30e85aab715c8c0b924ceecbd2c9282bf086a9d0eb703020089022c000544011394dfc417f688d53e80d1dd42e1faee44ad88c910b7f6d7128384b25185f6a152d183fc16e4adc357b2ad8d1bc5d6d41d90e4af0d0498ec18ff0302008903034000230101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block155 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨71,1,false⟩],73,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_106Block154 (.cons rankEightThirdlatecomponent_106Block149 (.nil)))
      19 629 0x29294f387df01f7cb989aa901c2b7e2bfbd3fffdfd6fb0aeca9fc8f029785f9fcf777cbd8ecb35d81fdfefd39caafc2b527eec8a4911f80d4d4ff0da4edb6db04b6f9e7c90d07ab029001af0302008950000c6d010780a1dedb06a4c1c49f01cce0def5088da1bfd903b5c0daaf02f8ab9e8702d9e0bff306f4abe8f506d5e18ae1029ccb83cb0a5bf70d8d37000601a00101f5fcb7b701e9dda2e34df4b6a10315f1f5398e03031600080186010b03e701077a0101d3b5020000020301d3b40469e1020100020369da0404001800050401020307000ea79bbf0690e79b0285cd8903019fef0ccc0303008901e2a0f8c73bd698f30293e3adb94bb5d2ed02a3c2e7b30298a1e98b7cf887df01c4fcb9a129d2d7f571d789b70a17ddcf36f34d001402cf0105defbe90ec683db029bf38708afdfab0b81def304ecd6c90ce2d5a106cdccf708aef7a7099fccbf0299eefd038ac4950b80f6ef0d02dbf90fc603023c00061a010792a09d09bd82bd0394abbf030295d40ec00303008903030600069fb38504e8aabd0bcaeea70301e0be0da72c00081a0102d9d8e10dfec69d04d4ecdf0301cb850ce4030300890203060005e1a6e906c8fcf90ebaf08f01f5e2a309e7d5b90aace4990acfabc903a2c79303c58ec30b94baa90a0191c50b83030200891ecdb0b901d6ca83dd019cef8b976dfffca334a583dd4b91f9e501eca1d78111b7819f01b2c6debb02838ecd890a038b8512960302008904beddfac2ff05dc93d2ddcb02d787c3fff106afa8cccfd503aa9cbdf1fb01dba6a6e78304c7d2968cc705fde88ddfa901c2c687aeed02f8dbff81cf0a15cda7308a0302008900000000020301cf001b0101050401030305000400
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_106Block156 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩],63,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_106Block155 (.cons rankEightThirdlatecomponent_106Block113 (.cons rankEightThirdlatecomponent_106Block85 (.cons rankEightThirdlatecomponent_106Block84 (.cons rankEightThirdlatecomponent_106Block81 (.cons rankEightThirdlatecomponent_106Block79 (.cons rankEightThirdlatecomponent_106Block78 (.cons rankEightThirdlatecomponent_106Block148 (.cons rankEightThirdlatecomponent_106Block147 (.nil))))))))))
      26 406 0x7d7a2fcc7489de09eb501c9aadae29140b0bb97ab01c1bdb5db871889f5b4e701b1b6e7b7ed0883a791cd5e8bf8e9b5018990a1d5a9019ed2b68ba301c9d6def79701df98f3ad910d0aa502b601bd4f0006028301020305000203050700091f010bfdb35aae008207000810010e02ba010501010305020007029d010986f6b9e103f0d7ab850b9883a4ab08d6c9c1e301a5c7e3d703ddabe1b908ccf3dcfd0b84d7dadf0840dd0ba22d000844010601910102030a9c03e500820bec879d9f038583c0fd08d9d6e4db01fef3ae9105e2809ba507d3c6d1ef0bb6d3bf830da899f5cd0802c78e13c1030200893a0006019e010601920107bfaef9920fbbeedbc00593fa9ec0031c9404f2030200890303060023cfe1e93ed5d2a14396cfd511f19d934c98cabd16b29ac750d9c7f11af397fb0867840af9030200890203000000002ed2b6d043ef83b637948ec14cb0dba753ba9fc93cad97f243b6dc94018c86c1d901939085fb58d3a8fa01a8acd2e16deff5e074f9ba820d16a586329703020089018c000901010504010303050300200101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)
end

theorem rankEightThirdlatecomponent_106_closed : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩],63,4⟩ : Box).ClosedBelow (10 ^ 21) :=
  rankEightThirdlatecomponent_106Block156

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1.H4 := by
  change rawFangClosedBelow [(3, 3, false), (7, 2, false), (17, 2, true), (19, 1, false)] 63 4 (10 ^ 21)
  exact box_closedBelow_iff_raw.mp rankEightThirdlatecomponent_106_closed
