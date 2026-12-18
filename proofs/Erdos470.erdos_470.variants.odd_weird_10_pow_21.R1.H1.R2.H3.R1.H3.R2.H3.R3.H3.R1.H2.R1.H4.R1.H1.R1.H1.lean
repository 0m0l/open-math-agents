import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H2_R1_H4_R1_H1_R1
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
  private theorem rankEightOnceFiveonlycomponent_04Block0 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 204 0x103008104000701e601083301e41f018d4c1b08910a01c60e050a0000002504fb02cc018901049e247902ab0606010c0024000e018e0106982c01f301b002a401a703b003a802070a1200096e011e05e1028c1105af0a02ba6c2a0d0a0f00053b010601000d620167020100000000059e01dc5903c83b02bd08556b01c10a00000001a002c67e1702a75f02d002a108280005100100000000010706000a31010800010204000817010811015d02010000010600050c01060a01020500810400050101050401030607000400
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block1 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,2,false⟩,⟨23,2,false⟩,⟨31,1,true⟩,⟨41,1,false⟩,⟨83,1,false⟩],105,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      9 217 0x94913019401ff2e0492157b2e02190c00000001f601f401d65701db3c018c3048190a000000370202c903b8029b018203c3130397070a00000002c0048801ee7a03f2375f0759300190014b00081c01029501d963039a02fc01bf0195019001902e3e250c1500070101076a01030100056001063e0105d80b038401f12b0c02a10b00053e01a701aa6b03b302aa5d0190481c5012130c0000005401d3068b403f0d028e6903010a0000000306082800051f01059b01a15506a2514f4a058408000e0008060101070200080a010106008104000f0101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block2 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,2,false⟩,⟨23,2,false⟩,⟨31,1,true⟩,⟨41,1,false⟩,⟨83,1,false⟩],101,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_04Block1 (.nil))
      10 216 0x627017d4f01cc03911d07036901d80c000513016b039301e602ac02c32502a13b0c010a10000e0101050401030608000101b6217301dc3a0a01c0337548010c000000483302f04e224d0c6420410a0000003e02e401ad2416447e01cc0c320005720103d102a41e6001e501d606066047016c06070e00000021028701aa18039101ba1e480c01852500081401587902ed02bc5321100836030a0d000d400104d5028c01ac01e24728028b080901d8482448250e0000004302e203d103c802ab01b714321a010a2800070b010103008104000d0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block3 : (⟨[⟨3,1,true⟩,⟨5,3,true⟩,⟨17,2,false⟩,⟨23,2,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨83,1,false⟩],89,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 226 0x819011201e6020d0902b80a01f70701c048190c11000901010c7d01312301a27d028b01fd0878155748250c000000016b1d01e601c5786002ba2e1f00056c017062453e01f31902b806724801840d0c000000033d01b20103bd7e1101910800000001dd1901dd4b040501a318174a0a30000e780107008103000f6c010504010306080002d546019a029a03d701e4157f111200052c01735601fe03e901b4018d18541d070c0601a26c3601a310000000038a3c7806d4071228028201a3010a0000002f66038603db2102d8031409050a3a000f1301010600810400130101000100
      (by decide) ⟨44, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block4 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨83,1,false⟩],85,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 176 0x5029502927b27484849080000003403d9019e0c02d901d70d02a1080000001e01bf70028e0583049c2f550c2c000a0185010d2c0106dd01d4018201a3049101f60601080f001163010107008104000501010b47015d02031429018e19019d53181004043018182c02010212055902030000030192018c03c901cd1003010800000002d11a03df04b71213711c0180010a3c000701011216010102008100000007000504010306080300060101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block5 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨83,1,false⟩],85,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_04Block4 (.cons rankEightOnceFiveonlycomponent_04Block3 (.cons rankEightOnceFiveonlycomponent_04Block2 (.nil))))
      18 235 0xa01f0017702333f3a01b201dc47049c480810087048244822010212057102030000473601e701c511018f029404781840092e00052a01c004ab2f06a80f0701d13f0198020a0f0005170101a61a01f37a04be01c001c021019b02030c000000018d03a51f3902e903850601b401f9040a00000001cf01bc550b038d02f001f003a004050a3a000c3901e105cd02a33e0c2502e7250800000001a41902ee06c90b019602bc0297019d0524130c23000d01010a2d016f040200051401650200000306640402000000005902010000000001050081010400811c000701010504010306080300080101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block6 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨79,2,true⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 175 0x1104be04b45d1a03a702a93c420f03010c13000d510102f701f401e33e038002a8018c01d82301180d0c000000010700811b00062701028c06c22e3702fa126c36171f36370c0000003565049703e50606a51d4906010a21000c6b010d33016302010000553d4b05a012675d1508000000049302b301c60604f61201c8193667201a01010e26001121015b0209687a18018219784818490a0502100013010105040103060803000a0101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block7 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,2,false⟩,⟨23,2,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨79,1,false⟩],93,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 300 0x1c45601f304da03c95901b820040e000501f101010600810400080192010102008104000801810101810200050801018004030005028d0106540179020103000901e801075c017704010000018804ae023e052b01ad050800000001e55901f007544c2b01bd1f030a0000240007390101b71a02ff01e90b08054730480c0d0c100007160106a3244103810385222302bd58020a0f00060101065701070180010c750201f558049f7c4c080804010c0000000f018904028b018803db1d300c08019430182a120d10000000680287019105c90e018f656d0800000002cb03a101ec01c473653e3f5b4800071d01080100072d01556801dc07f7028201d302946018010a1000050c01000001070081000000090005040103060703000c0101006b02000003066a040200000c00
      (by decide) ⟨46, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightOnceFiveonlycomponent_04Block8 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_04Block6 (.cons rankEightOnceFiveonlycomponent_04Block7 (.nil)))
      14 137 0x50119018301c301ce0a9a02a3255f05080c1400093801053c01050100083c01690224475878170291240d59070a050200000000068f01b702951b6e01bd2b6d0821000a3f0105008103060800010709000637010a25015f02010300092a01071e015d040100005b0201000000000c00060a010104008104000501010904010306070000000600
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block9 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_04Block8 (.nil))
      15 82 0x10100810005000c4f0107530104db3a303e4203060800080c010700810300081b0101c94b04915302f301c001871b02a21012010c13000a0101050401030608030008010105040103060700000000000800
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block10 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,1,true⟩,⟨23,2,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨73,1,false⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 166 0x1d6a029d641902a6018162020c000510013b6302bc03970a4a363624010c0005018c01c207b62b657911036f5d5304010c00000004b401e636676d0103484c450a1e00072e0128471603e604d72b01e01804050a00000003de0389049201e110040202603e0c470c22000528010000000004000b0e010701000c31010105020007230106040106080003e35a5b028901826d7d6c07300a000000010100811800150101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block11 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,1,true⟩,⟨23,2,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨73,1,false⟩],75,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_04Block10 (.nil))
      15 169 0x3802e1196a02ab02991f511c1b09010c00000001df01e00a03872d2d018d020401c12600057701170196015702000003065604020900075a010600810300072001064a01ef01e2322402ac01bb5313080c001353017d6c163c3d06321847020a00000002ea0284555a060c01993a01d4010a1d000d35010105008100000397162701c7029a7f35018b1303b70a16000a010105040103060803000e0101004d020100000600
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block12 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨31,1,true⟩,⟨41,1,false⟩,⟨73,1,false⟩],103,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 234 0x1d8280401915a316031080000001402fc02882d0402417904030a0000007401fc01802a018903ef0f1218190a2d000501cc01061e010501c7447d039901aa52019012090603480187060201011218000f590101d602e6019e01831602555304080c010c00000002f203862763474e3c018412012100055d01a0080b090602a1018903034848240b1a0e00000001ef01a102a801861603c54401200123000548010b1601643f06b101f977360c07080b000b2e0112029e01bf01807403e401d7370c070a00000002f301a20702cf130d69049f02bb0a0a23000a01010504010306080300080101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block13 : (⟨[⟨3,1,true⟩,⟨5,3,true⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨73,1,false⟩],87,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 227 0x120288010c5e01b202974803019318480c0008019b010f01950169282a0c6d019b400801d80b00061201c33801ff3301b80c6501bb240c0005670101bf019501af110202980601b4461a0c100005019f010601cf036801800977150b1804020201c020011f3804020102161a000b1901327001c502bb5f2301a41401130d00071c010916013e5e03dc5101b4363a2012010a0d00060101050401030608006f02802f02d8661802ec03ce0c070a00000005b66a03b812134e019b01b508000000010500812a0006180155019802ac1a3d01a60e01990903cb1b010c12001a0101000100
      (by decide) ⟨43, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block14 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,2,false⟩,⟨23,2,false⟩,⟨31,1,true⟩,⟨41,1,false⟩,⟨73,1,false⟩],119,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 237 0x1e103e47c01a5082401d80a0e0d0005120106897a04a74c6a4a019001d2060d00052801089401c77d019c010201c2600b5103021000057701c102f901a14353018503aa350381010a0000000105150008300107f60102c27301c601b23304b90188090a1100080101055401030608000106008108000a7e01097801810200000306018004020000028302cb03a102039e4b4748281406070c000000028301e21504de019801c038040201820180010c0000000306000002f702a103e403cd1f019001840d084a000b310104a9160195019d01d902c10401c248190a1100110c010107008104000d0101000100
      (by decide) ⟨59, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block15 : (⟨[⟨3,1,true⟩,⟨5,3,true⟩,⟨17,2,false⟩,⟨23,2,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨73,1,false⟩],103,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 268 0x1502f6018e061650243c02f00404b40a02010e13000701ff010608010601cf010b01fd010501af01730401000048750302f9133b3c7509050a000000018256382d3d01de60010800000002715c1401b701963012062d000511013d018502ee054301a415130c010a00000032019529018008010302132f700c03020e22000e5c018c0c03b01701a31f1103020b00052a016c02c0018f5302c8019c060301d801852f12090a0e00000004be0a31018802d01402f403090d0a000000110392326f2401dd1802e402030a00000003063d000a0101052e01060081000400050401030608004401fe06260603ac1603ae2902f710030c000000010500811c00080801010700810400130101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightOnceFiveonlycomponent_04Block16 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨73,1,false⟩],87,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_04Block13 (.cons rankEightOnceFiveonlycomponent_04Block12 (.nil)))
      16 223 0x18642503b001f806224701010a0d000701e6015a7b01ae72363401c1154a01840a030f000526019201cb01eb018c01e101941819080000000c01fa01bd04ac2006024806018901200005019901019103c76e0198018002dc01843024060303600190240b01011200000007f623462602ad17725a0c012900112f01c20301cb4e0585019e02c0010800000007cf01c036018101ea7b0d0806070a1f000f3d01010700810400102f016d04010300081701302b03de019a0203191a183018010c0f00120101050401030608030006010100630200000306620402000000000e00
      (by decide) ⟨43, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block17 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨73,1,false⟩],75,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_04Block11 (.nil))
      15 133 0x103801000002b2565b1e5e0124120c032752080c03020101120000001e039801bd1001bb17725a12010a27000c0101050401030608003301c503029108020224242e16050c00000001bd01d3185701b6038301a213080000000f01f502981001a442060840490a350007180101a001d004814602890603337d1003010c11001e0101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block18 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨73,1,false⟩],75,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_04Block17 (.cons rankEightOnceFiveonlycomponent_04Block16 (.cons rankEightOnceFiveonlycomponent_04Block15 (.cons rankEightOnceFiveonlycomponent_04Block14 (.nil)))))
      18 139 0x102008101990204881002be7803f0220227029d010a05019702058602a1048c3f01cc01a01d0d080501950205002e000a4001053a010d42019304010000030603060800000046048203d402bc02e21a0407081a00060101050401030608000106008108000c0101080c01018702000a0b017701000a0b01670100080b0103065704010500050101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block19 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨71,1,false⟩],75,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 147 0xb01010836010901ab01106c6f1e01940d0807276d0a0c000b64010d02019c090204e26c294201890a0e00075701106b013a3d01b101d8481a2e25080000001a0f01af01c90c481801081900053d010521018901ce028d1c02de0d02030639019f040c000013000d3401010500816501d503dc39772b30030336643f0c1300050a0107010105040103060803000c0101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block20 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,1,true⟩,⟨23,2,false⟩,⟨31,2,false⟩,⟨41,1,false⟩,⟨71,1,false⟩],89,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 181 0x4201d811028b6101e42005080000005b0198193303f8090618000d01950138018304ca01e301890e0299029c0c010a00000001ed15078d01834702a511019301840d0a25000e0101050401030608001e01ad2c38029601ff48026c2004010c1400073c01010400810400093601a402e604825801997829020800000006f97c029b02ac1801a2016b240c036f366c250b0502122600070a010a1e0100000000010600810306080b0010010100030661040100000800
      (by decide) ⟨44, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block21 : (⟨[⟨3,1,true⟩,⟨5,3,true⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨71,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 204 0x306000001be3101f5038d1101960c010800000002b9080702a00603d2018e012d0a22000832010c01b0011903eb460a6e161f3309000656016002936002af02f3019002fa2d09010a10000e7401ae01ca03c302da074202847c34030a0000003003fb7b7f03a70303251501d701a2010c000000570c0b01d404b301af01a61504010a3500092f0102de5a0202f0029d01cb274c080000001a018d028d01a302b315560c0202632f4848018a0710000028000d1c0101060081000000070005040103060803000c0101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block22 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨31,1,true⟩,⟨41,1,false⟩,⟨71,1,false⟩],103,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 183 0x372b447c7003018e03080000005f4a01eb140202022010200c050c1b000901aa016001cd29018f1b01b60c0a000535010c09028c03df77491719018e030a0000003403d7733f01ae15018d18121d00096f010e05f122644501ad019901080c000801010b540101c02a028a2401b34901fc12090603280167246902021217000a01010504010306080002b019660401c801c0690f3c0d0a0000006d039b01c122020a02962442070a2300070901030602000f0101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block23 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,2,false⟩,⟨23,2,false⟩,⟨31,1,true⟩,⟨41,1,false⟩,⟨71,1,false⟩],125,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 216 0x30604000701d201a202c67801db01c0018602018e02018c041100052a0102b902bd2407028001f006019601b4038d0a0000000d02bb01ad01f42403df0301db1e3c12010c002800050c01087b010601850107008103000a62010187020000030601860402000001893109456f2a4356081700074b0102bd055901af1c27200804020260300c140e01021200000001c503fd02b80604024602560b2d030c000000531b07e3028f1715422160540c010c3a000d26010306000300050e0100010005040103060800010600810306080b00100101000100
      (by decide) ⟨62, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightOnceFiveonlycomponent_04Block24 : (⟨[⟨3,1,true⟩,⟨5,3,true⟩,⟨17,2,false⟩,⟨23,2,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨71,1,false⟩],109,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 184 0x198019b02a7019401a8190802026c01bb1e1200053d01a6019202bf6f029c187c6c18060402019e0182018d6f180604010101161d000b480105cd01e801c401016f48018f4c140c0f0005160104a05401ec029b01da0c030101a402b212010c00000001b23d04810801010201c02201b17d2c03020e29000c0101090801010600810306080000000a0010130179040103000d0101050401030608001c0402b601e8483019093e010a0000000107008118000d0101000100
      (by decide) ⟨54, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block25 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨71,1,false⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_04Block21 (.cons rankEightOnceFiveonlycomponent_04Block22 (.nil)))
      12 190 0x7101e802e04901ed01a90a02216f6c250c0000001c04c401a27401a9366d01d76c010a00000001070081002b00072e01010600810000000008000a240179040100003202bd0c01950189171b18301404010c1500050a0108680103067104010000000067020000030666040200005d0b1a6b2838181004023207110741011000000001019c653203f20d3401aa241e350006130102dd3402971d6c030301b4313506010f0008150101b05032606b0c06066f36366d0c0e00120101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block26 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨71,1,false⟩],73,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_04Block19 (.cons rankEightOnceFiveonlycomponent_04Block20 (.nil)))
      14 275 0x1983c02bc0b07544801080b000701b101513e01ca01bb01c6030f48590233030c10000516010901010d0184015904010000561301ab08050a235f010f0005210101c115018301d52f6c402406030a00000073083e7c6201991b1e01de1c0005100150136e02800173100185180b000501b3014b01c0018624060c021d081d70110c0f000f01a10101050081000002b2018601873d02f93601990a13000b120105040103060803000b6c015102381d0f4b04223f0208054f0206151e2209470e010c2530010c0504000032272d42251106000000271101a2083048183100060e018301d4020825724801080000000188792f1203020c364f1818010c0000003c039e130d3957200808010a2a00140101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block27 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩],73,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_04Block18 (.cons rankEightOnceFiveonlycomponent_04Block9 (.cons rankEightOnceFiveonlycomponent_04Block5 (.cons rankEightOnceFiveonlycomponent_04Block0 (.nil)))))
      20 34 0x1050081010506000b1a010504010306080001020081010700810c00250101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block28 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨67,1,false⟩],69,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 73 0x306008004000511017302010300057501800100075601141c0163020103001621011115010105008104000f1b01080100170101000306000400050a01030604060700040607000a00
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block29 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨61,2,true⟩],85,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 166 0x1a001b2485801a0284849080e00091c01028504e63a02fe01b30906044748480b3a040e13000501010e47011203f8018001ec35126e3601901002010c110011680169022701c80f01e3054a48180c010a056702030000030617000501010504010306080001ab7d028719380197062e0b36123f1b010e0000005a01863701dc038301c00600000002c5018e5e01b70280260c1842070a36001a0101005f020100000600
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block30 : (⟨[⟨3,1,true⟩,⟨5,3,true⟩,⟨17,1,true⟩,⟨23,2,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨61,2,true⟩],101,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 79 0x601b21c01966a01c70c01996c250a13001342016e290d01ef42302a13080a000a2501a23a0a5e01de03aa1b120601a501a75e040401011015000e01010504010306080300140101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block31 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨61,2,true⟩],137,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 280 0x1b90200060801b8040200000306010200810b00076801af0203a104018a02ee745148028e280806010c0501ad02030019000d01fb01029706d917643a6801c0540b020a000000029b0706c16a02da02b216611d000501a201b301c502d202b6032b018601b448010a10000901be01071601010100080182010d7c019f0202ae7701914e01d36c242423020a05019d0203000023737903cf01ab0603018f136c092409010e2900087301ba372702f824590c044a240c1824250e00000001ac03961b400197032601af36130a2200071c0102d201a105eb01812b01bb40010800000001070081000000180009240101950201000001af0601a101c702b413114824010a000017000c10010504010306080300080101000100
      (by decide) ⟨68, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightOnceFiveonlycomponent_04Block32 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,2,false⟩,⟨23,2,false⟩,⟨31,1,true⟩,⟨41,1,false⟩,⟨61,2,true⟩],183,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 222 0x52601d704010000316d4d09f110018301c35a1211000e018b01cd0202000501ae01cc04020000039d01d901b41702c501ef06040201905f3001010e000000034d03eb630599019b01dd02062a000539013d01911807c40185304603080c00056d0106380105d501d534028335175902a8080000007a02924201bb02a35d026001c0011e00052d01f203ca01ac0903890601c21701010a0f000b2601019001a07f3906f3250c01de30190a0000000107008100000306081b000d2701030601bf0401000001c14e05b7421d02ef021901a701a816030c1a000e0101000100
      (by decide) ⟨91, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block33 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,2,false⟩,⟨23,2,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨61,2,true⟩],117,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_04Block32 (.nil))
      14 275 0x6019c01766601a46009ab01d60602c43a330a0f000654010200810004000a3301ed040100003902b45610058d01be01da7a2812180d0c000000028c027803a503bc03aa0102d164010a2900050101052c01a504c9437602bd0303b003b1080d0006120104008103000f4401e10100060f01e004020300053501b70100063501b6010006350100800200053101b51506ed74710402a201fc180605020f00117d01af010005080101ae0402000500054e0101cb02a0029e01e503ad010190038e0d177e1002010e16000e4901a30201e2018f019e0701843f680c04026c487e040c0101011205019d0203000003060306080003060800493f5325480484110c01af1830190c39000e0101000195020100000700
      (by decide) ⟨58, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block34 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨61,2,true⟩],85,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_04Block29 (.cons rankEightOnceFiveonlycomponent_04Block30 (.nil)))
      15 245 0x18d020201a05f32654e02b402d50805018b024f0e01e5019d01a4028f230c046e785e02010e0501890205000003a2215b7f02f42424018a0639000512011902f806e702aa2f2d053103830d000501a401070a010700810000050005018301810220018601a25102cc3339163201910a057f020300006e04a602b64d1c080603080000007d05c802ff02b001c7424d020800000001fd1c04b602ca02c6392d070842000801010554010c52017302084b03b034305406070805710203000000006502054f023d773c481206010a05020000000001b601ef33505901a21b0b10010a35000601010704010800030604000b0101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block35 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩],63,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_04Block28 (.cons rankEightOnceFiveonlycomponent_04Block27 (.cons rankEightOnceFiveonlycomponent_04Block26 (.cons rankEightOnceFiveonlycomponent_04Block25 (.cons rankEightOnceFiveonlycomponent_04Block24 (.cons rankEightOnceFiveonlycomponent_04Block23 (.nil)))))))
      22 167 0x30601020081000001a302048c028f410180029a01d6630a02c6010a05021e000743019d0202000558019c040200056901030608001a06bc02a0020296086e1855460a0000002901a902f531019706b76901dc080000000104008100002c00084d01010600810107008108000c0101080c01018f0401000006000623017d0401000000006d0800050d016c0100060d015b02000003065a04020000000003060f00090101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block36 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨59,2,true⟩],89,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 151 0xb01f246551202f1063306070a0f000b0189016f021b28092f110181029a019708056d020300000015000f5b014720492112540196120c04081e482201021000000001ea3c4301926f18018a0a20000a3901018463614901e143026c24010c000815011e3102970502ea0301a216170a0a0e0006010105040103060803000c010100650201950186480153010b0108050200001200
      (by decide) ⟨44, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block37 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,1,true⟩,⟨23,2,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨59,2,true⟩],107,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 228 0x18f02bc04b001e12b1301c75811020f000501a001064e019902019d019601a902f13d04c3330a02070a050197020d4801805701ba2a03a81402c401da68030c0501950205000002a902e1123f02db01da01a40601850c09400005420103060803000670018b021b01d40d028c0299240c5d0f6d0a05018902030000104102eb6d682f241901b4250a0000000202bd01b006040248581e0101010c0000004f6d01e302cf01d74001e10501040a48000d3601061a1701ec7101d348120b01044a24481e04010212000000001900090801010500810306080700100101007b020100000600
      (by decide) ⟨53, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block38 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,1,true⟩,⟨23,2,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨59,2,true⟩],89,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_04Block37 (.nil))
      11 165 0x2202f302b3019e0294018f0202fa280701070c0000007f7819177103ac373612060301a2029d1e080210000000044a0202b61201f0127e360c0401924801a42e0401021244000f5b0177020100000000083602e601a722018f48019113000d380105040103060800018d2d380f6601970290120c046e01901e04020110000000166504ef5a1101b51b1c082700140101006b02018c433208700246154b010a050200001300
      (by decide) ⟨44, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block39 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨31,2,false⟩,⟨41,1,false⟩,⟨59,2,true⟩],149,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 143 0x52901cd0401000008b96906059701c302028740019f370a1500070c010d018001c3040103000c700108007c018901ca03ac01b60278540c0f0005420101be029d5b3f2703b001c1018f30610a0000001602822105b1039b01b4035201bc3669040c25000b27010e2901f15a04952001d7029e02010a0f00090d010104008104000d010100030601af040100000900
      (by decide) ⟨74, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightOnceFiveonlycomponent_04Block40 : (⟨[⟨3,1,true⟩,⟨5,3,true⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨59,2,true⟩],125,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 163 0x3060306080012196c3a3201da6e02c43b01f712010c16000523011e019d5001d901e102f0240c04026672366c3005010112000000010700811e000a0101052b018f02019d01965201ac0c6c0135122202010c05018b0201942b1301be01a82521026c6d0a05040000000001ad0902cc15533118230d35000914015101ef0c662d304e01b424010a0d000a010105040103060800010500810306080b00100101000100
      (by decide) ⟨62, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block41 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,2,false⟩,⟨23,2,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨59,2,true⟩],161,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 275 0x3060080030601d205fa480186018902ee160f0814000c4a01930100064a019204020300054c01b901e401a2028d03bf02a0019702992d491a010c0000000f05af02c301b07702820258380293070401020e2b000a010106018101810200000306028004020a00073e01f50401000002db01aa2801b726029701d303b102c61e4c030c00000002ca039704ee550d6c120c0401920190155d18040101011234000a120102008103000f5001e7040100006703b347018e01dc019801c006040192484701010e1a0005260102a601ba637b018b03ee060401c21b01a4020c000000010200811a00061001080100102801d70401000001aa01d602cd01e90a050196018808140010010100030601cb040100000900
      (by decide) ⟨80, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block42 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,2,false⟩,⟨23,2,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨59,2,true⟩],125,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_04Block41 (.nil))
      12 250 0x30600804d033435142604ce03aa0392180c010c000000018d01d75b02a802b0590e03ae02250005140103ee01891b049503895a4101dd01c80f000501a70102d35e029e0591029232345c090a0a0f000b28017968019f39039b0604796123493338020e1100093501030602000c7c01052e01c10401030006450102cb01da0203e70c6b018001a123020a000000010700811700075d01b3020000030601b204020000000002a812715f029601a46a3e6d0a0a1c00072901030608004501c4058501d86a044f01c201010a0000000484019202811c48560d0a0822001601010001a1020e7c5901b7034d7e55483c0c010c05019d020300001900
      (by decide) ⟨62, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block43 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨59,2,true⟩],89,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_04Block42 (.cons rankEightOnceFiveonlycomponent_04Block40 (.cons rankEightOnceFiveonlycomponent_04Block39 (.nil))))
      15 181 0x3b6902d51c01df6001ae3602a91c0a0f00076b017701e4028c4b254a01d4226e6d0a000000763d04029601a747140111131d000817015b334d02b401881601a013028e02b30a1000126801a30201c61a03ab3e5a147b5c0805019d0203000036029e3903d5596d06000000030608000901a12d02cd01960a4a1818190a0000001d02b601ea5a3c3f01811940000813012c01f0550303836e2201f1080c000d0101060a01019502010400050101007d020100000600
      (by decide) ⟨44, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block44 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨59,1,false⟩],61,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_04Block43 (.cons rankEightOnceFiveonlycomponent_04Block38 (.cons rankEightOnceFiveonlycomponent_04Block36 (.nil))))
      18 128 0x306008000000306030607000c3e1b0401e8019a090a081700073601000028485d1002cd211e091601bf03010c000000019f330c32504c600190220f0a210010010105040103060800245203a11d14019e01e201ec09010a000000018101ac03ad018e01840d0622001c01010059020100000306000900050401030607000400
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block45 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨31,2,false⟩,⟨41,1,false⟩,⟨53,1,false⟩],119,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 117 0xa0186010703d601c21e0a01cd3535010c00052701019f01a5314a630c3e0401840d0d000916019123267b2003a5029b019c06010a0e0008540106008103060806000f010105410193040103000a2b010f1a010504010606010306080003060807000a010100018902000003060188040200000e00
      (by decide) ⟨59, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block46 : (⟨[⟨3,1,true⟩,⟨5,3,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨53,1,false⟩],103,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 142 0x6e01a101bb5001bd6209000766010b620173040100002e171c1c2830180c08020202161812060c08020314000000140d2a5b147008240005310101975f020f0106490b0c010b000a49010547265102181b1518010a0000000e0b5101a60a01ee12011800050e01070a0103060800000000070005040103060800018163652f0a0824091b490a1000140101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block47 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,1,true⟩,⟨23,2,false⟩,⟨31,2,false⟩,⟨41,1,true⟩,⟨53,1,false⟩],181,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 260 0x537802e003ef026c2d14071c06030c0f00055c0145019946042604ba02ad08000000010710000601eb017f08390801b72702c565040248018f01010e00001400090196010801000a019601c1020000030601c00402000001cd59080b02c103385c04170006019f01de02b51e040c019f100102030a00000007018525019a5602f201d401f62d040a20000b01820102a301ef5f3601eb1401be4a304004050c1100072d01019b02bf01c002d1019a018f028e03663060310c00000023078c028b6b46206001082200070901030602000a3401019207bd02f30d192128200d6b06030c000000059602d066028d01f02a01963f51010a000000010300812a00130101000100
      (by decide) ⟨90, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightOnceFiveonlycomponent_04Block48 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,1,true⟩,⟨23,2,false⟩,⟨31,1,true⟩,⟨41,1,false⟩,⟨53,1,false⟩],153,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 202 0x901d101019d3a01a101d20201fc019a0296010a1000064d0107008103000b6901b104010000470c300f01811c2d01cb0c100005230101b601e2191f01c1411f0345190a0000003e01db01a96c019b3b01944106010a20000a5101e30301b9019b702001840d080c00063f0103008103060500072f010b420101a704010000355b545b026001d84602010a000000496107357f0652111d000a350101c50481018a5501d801da22180b020a10000801010504010306080002c4019c04463c040603080f00140101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block49 : (⟨[⟨3,1,true⟩,⟨5,3,true⟩,⟨17,1,true⟩,⟨23,2,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨53,1,false⟩],127,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 204 0x10500810600060181015d01a801c1440a038f02b413080d00093b010f3d01a10100063d01a00402000535010863011521276101d701b6640402010a0d000614010700810004000f0194010193020300053e01920402000002966d572b522a281503040a00001300071d0171434f01a3048201a203010b00070e0105040103060200083601030601890401000024565108018204023014400c010c000000204b5715401e1e05080000000d012b019f065637042e000a130111213b2b6001ac1702080a000e0101000100
      (by decide) ⟨63, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block50 : (⟨[⟨3,1,true⟩,⟨5,3,true⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨31,2,false⟩,⟨41,1,false⟩,⟨53,1,false⟩],157,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 211 0x29713142b0601cb02e302d836370a000000010700811600066501587503af5f02fa181e01ba01ea0d0a0f00080101081901e10100061901e00402000511010306020008710101d10200063001d004020000000004ca02a17d09061a0c6d480190012015110101101b000972010800000001c7020700056701c6040200000801cb750201b8020601081000064f01f702d502e3180c01c54a0d06040a0000000e255b23029a01bd0403081c00071b011515039e03ed27060301db24241c260302010110140016010100030601b9040100000900
      (by decide) ⟨78, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block51 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨31,1,true⟩,⟨41,2,false⟩,⟨53,2,false⟩],221,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 195 0x1f903ee23018c01c301f00c37028b0f000526016803f004a44503f5044919604806110f00062801744b06d25c270d02a0018a04030a000000049c5201d95f01e102dd02154b01902e0101010e25000d2a012801dd1804c002e7104a18029a0402010c0000130007390103060803000a0101063b01ff020200054801fe040200002a7502c401d81c1a1b12066f097359020101101800052a0108002234039f01ca01f30201d54308010a11000509010105008104000d010100030601ef040100000900
      (by decide) ⟨110, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block52 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨31,1,true⟩,⟨41,1,true⟩,⟨53,1,false⟩],195,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 143 0x3e6c018e01ed03804e1041091602010c000000456e059b0c304803161c00081201195401e703881a762a07080b000d7d0102f6019901ec1a029e283a30240a01020c11001001010a3301dd04010300101b0101d3020300051801d20402000003060700072c01091e0101cd0401000019018202b81c0241011010210a130008010105040103060803000a0101000100
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block53 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨31,2,false⟩,⟨41,1,true⟩,⟨53,1,true⟩],243,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 203 0x58d651f01e5493c7b03804f320a00000001df4c395e019a038c0402a108000000049b018401bf02aa018d01a06e0192481601020c35000516010a4b01010700810400094e0191040100003f1301924e039902e73c087804041300054e0104ea02cc02ad2c0e5a02813c0c0d000566010592314705132466070800000c0015570103060283040100004e019f01db666b2701c818140202010c1800052a014202cd02f503f1585d01873c2c1c482f01010e00000002bd0d03f001d860027a01be08010a2500140101000100
      (by decide) ⟨121, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block54 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨31,2,false⟩,⟨41,1,false⟩,⟨53,1,false⟩],195,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_04Block53 (.nil))
      15 273 0x51701d504010300052801040081030005029101bb0100061101ba040200000101008102c50b0006028001c404020300050286018502da1205f56b019d0190605f020a0000000105008116000801c2010f5a01b104010300075001ab01000550018a3b2e019501a875600e52610a00000021550801a20601b2580c026201b00c03020e00000002c34604960904066c146d2136010c34000f0101071e019b0100050e010200810300051001ad040103000842010553019d0401000400050401030608006c01bb028d01fe015a3c6c1e0711000615017003db01b50c01d504d701812808010a1000070b01010400810400080101081301028b0200000306028a04020b0007010100030601f3040100000900
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block55 : (⟨[⟨3,1,true⟩,⟨5,3,true⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨53,1,false⟩],157,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_04Block50 (.nil))
      10 125 0x7e01a701b102662a420900052a0102bc395e380c01d90609001358017702940c01ad7d010c07080b00060c01070081030008310101ad020000030601ac04020000216b3e561506043218191b1201020e000000029a791a100b051e030829000a0101050401030608001c02a431291057216f60010a1000140101000100
      (by decide) ⟨78, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightOnceFiveonlycomponent_04Block56 : (⟨[⟨3,1,true⟩,⟨5,3,true⟩,⟨17,2,false⟩,⟨23,2,false⟩,⟨31,1,true⟩,⟨41,1,true⟩,⟨53,1,false⟩],219,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 140 0xc01970101b001bc5d01d101c4281601cb49190a00000001070081000003b5039125019a010183310408010a2800115a0101ed020000030601ec04020000220701c7018070480801170006310102a3070702df4d02020180641803020c00000002b901bf01361d01d50301080000003f02c04918615f1120082c0010010105040103060803000c0101000100
      (by decide) ⟨109, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block57 : (⟨[⟨3,1,true⟩,⟨5,3,true⟩,⟨17,2,false⟩,⟨23,2,false⟩,⟨31,2,false⟩,⟨41,1,false⟩,⟨53,1,false⟩],219,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 229 0x30600800306010400810a00092b01e30401000002f224297901e9164706a91000056d01050100056d010501000f6d01cd040100000306070008550102c9020300055601c80402000001a34801cd134302de01d7496c1e061400057401069d3902b7345b0501cb632d020d00087b0133029e01bc01955603ab0e03b108000000010700810000010300811b000d6201b504010300075801a70401000004a7019401a51f02810957018c062a02030c0000000485774703e263464d0294060501010c2a000918015201c41f02e501b66601823d01010a0f001201010003060297040100000900
      (by decide) ⟨109, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block58 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,2,false⟩,⟨23,2,false⟩,⟨31,1,true⟩,⟨41,1,true⟩,⟨53,2,false⟩],303,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 148 0x30604d30685019051157b01a803900810000c018e018f01000608018e04020000030603060800010700810f000d6d01f1010005140106010600810500095901e904010000038c060d04f86078481c43020a000000029c03b40181028b018c01951f1b040401010c0000002602a501a902a851019f0101c05e030a3b00090d010106008104000d010100030602d1040100000900
      (by decide) ⟨151, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block59 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,2,false⟩,⟨23,2,false⟩,⟨31,1,true⟩,⟨41,2,false⟩,⟨53,1,true⟩],367,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 168 0x306030611063106851c3801d002a0019030180a3a050e17000739010d2b01b70100063f01b601000601830101f604b55602a4019729029c02a5080f000b0101051901a104010300065d01094401950100064401940402000002f601ee4002ab02e22a1d150201c248790c170009160106c85803ea350f0b0805080b00050901010502000a2101038b0200050801038a040200050005040103060800010700810800090101000100
      (by decide) ⟨183, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block60 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,2,false⟩,⟨23,2,false⟩,⟨31,2,false⟩,⟨41,1,true⟩,⟨53,1,false⟩],435,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 177 0x3060080000004cd0800062f01cc0100082f010106008104000b019c01ff010006730108018601049b0200050801049a0200087101065601096b01fd0100065201fc0402000047038504b901a101d6201602c604010a00000003a502b202fd371c0396027848190a2700095501010400810400092901f50100062901071901e90100060801e80402000003060700061201070e01d90100060e0100000000030603c1040100000306080f000c0101000100
      (by decide) ⟨217, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block61 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,2,false⟩,⟨23,2,false⟩,⟨31,1,true⟩,⟨41,1,false⟩,⟨53,1,false⟩],303,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_04Block58 (.cons rankEightOnceFiveonlycomponent_04Block59 (.nil)))
      12 268 0x3060200055201d70100066001d60100076f01e04801fb7004bc482415029d018e020f00067e019501a220166402a57101f0300c000901bc01048c07a701901b03b806028301dd1e0204010c13000775010d01b701a50100050f0103a404020000000002ef0a000601b001ee01000601b001010200810400074101e7040100007c01bf2605f50201fc1e065101c30c010c16000525010800373e05d50843018601e70c040e00073b010107008104000d5001dd040100001001bd01bd01df2729044040300f020c000000084d7c01ec02b040302f0123000915010601a5029203be20104f6908010a0e00110101050d01c70401000002c1070005080102c004020000030608000b0101000100
      (by decide) ⟨151, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block62 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,2,false⟩,⟨23,2,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨53,1,false⟩],157,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_04Block57 (.cons rankEightOnceFiveonlycomponent_04Block56 (.cons rankEightOnceFiveonlycomponent_04Block61 (.cons rankEightOnceFiveonlycomponent_04Block60 (.nil)))))
      15 254 0x30600800306008008000601a80105a904010400053f01062d0e06b53801e303a30101cc3001b40c010c130006790105008103000c01c20104c50200050f0104c404020400056601b30100050f0103b204020400052a01af0100062a01ae040200000295049101950180590190028b0204ae0a08010c190009770102a10200065301a004020000018402bc01ca1f1202a0263f1f0d0a00001600072601060101052b01910401000038464226576c04af02a01c380a030c001500080601010700810000028708000538010286040200001c6002f8255901a401d54706030a14000d0101051301f9040103000701010001db020000030601da040200000e00
      (by decide) ⟨78, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block63 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨53,1,false⟩],103,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_04Block46 (.cons rankEightOnceFiveonlycomponent_04Block45 (.cons rankEightOnceFiveonlycomponent_04Block49 (.cons rankEightOnceFiveonlycomponent_04Block48 (.cons rankEightOnceFiveonlycomponent_04Block47 (.nil))))))
      16 180 0x306000001e50600060f01e40100073401d90100062501d8040200051d010a018301050f01c904010300050f01b50100060f01b404020300056c01990100066c019804020300082d017f040100006e483301a0481a2c6a28010a00000002e6210127462d041c000822010f1c0101f7340d039a02920302a9010c00070e0105040103060803000b210101810200000306018004020000019d01da3b0e0e730616000b0101060b0103067704010500050101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightOnceFiveonlycomponent_04Block64 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨53,1,false⟩],55,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_04Block63 (.cons rankEightOnceFiveonlycomponent_04Block62 (.cons rankEightOnceFiveonlycomponent_04Block55 (.cons rankEightOnceFiveonlycomponent_04Block54 (.cons rankEightOnceFiveonlycomponent_04Block52 (.cons rankEightOnceFiveonlycomponent_04Block51 (.nil)))))))
      22 197 0x4f1401b5028a1637038101a8140d00056601257e01e002b51c4c1819080b00050a010d5401c10d3c01e5121c24019018190c000839010b5c01e9040100003070365602f00d0a624814020101010e150005120102ce132d486d018b5e322c050a0d000801010504010306080300090101071f01dd0100061f01dc0100081f01051101c304010300061101019d0200000306019c04020b000501010003066704010000030600003f02141c052b0804020308053d02142815273108080108053b020500002900
      (by decide) ⟨27, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block65 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨31,2,false⟩,⟨41,2,false⟩,⟨47,1,false⟩],199,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      9 154 0x30608000306080700052501028d0200052801028c04020000039b2703942b12454c019008000000010600811900083a0101fb020300053501fa0402000002f82d256101f16501b22501010a1300051201080001d92501910a48332e48080d00050a010b3a01ef04010000517e01d67079034901d8080000003e4f0193019e2c6701ad01801c1410010c240012010100030601e1040100000900
      (by decide) ⟨99, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block66 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨31,1,true⟩,⟨41,1,false⟩,⟨47,1,false⟩],167,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      9 157 0x602f65402a246170f4811140c00065e01093701c90100063701c8040200001243351d019c322c0d00076b01590c03ad0a32181504080a000c6901065001b9020200053501b8040200001e01b04d12028e02225a12010a1200051d010800625c1101a207041a0e0a2f01010c100008010105210101b304010000100c225c74201c05080f0005120101a41849421e0600050501030602000d0101000100
      (by decide) ⟨83, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block67 : (⟨[⟨3,1,true⟩,⟨5,3,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩],137,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 176 0xc5101592b0b01912e1502fe370a000601c7014d01963101c1019d03e506036c02a9081003010e00000001060081001c00143001af04010004000d018e015d7b396c05011c4a48010a00000d001247019f04010000010401ab6c2441430d0e0008470101ca0938381220045a12010a0c000513015701c3022405250618121101010c0e000a01010723010195040100002001981b1718041f12081000090e01070c010504010306080300080101000100
      (by decide) ⟨68, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block68 : (⟨[⟨3,1,true⟩,⟨5,3,true⟩,⟨17,1,true⟩,⟨23,2,false⟩,⟨31,2,false⟩,⟨41,1,false⟩,⟨47,1,false⟩],183,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 235 0x2b2275a02c91b02bb481201df01cd020311000a01b601055401a1040100003302c901b47b5801902f6123020a00000002a4424d395401c9530508000000181c0d03c5019c4802b8019045040a000035000d0197010a250102810200000306028004020000018701c64a029c703a046a0c010a1b000e7f01f7040100002c019e4b4a18050f4802030a000000524102d63b060824019d0800000028019601b201d50327150c0180040b020c33000a2401981d26019002c93808028108000000022c5d02d00201f8250219000a16010104008100050005040103060803000e010100030601df040100000900
      (by decide) ⟨91, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block69 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,1,true⟩,⟨23,2,false⟩,⟨31,1,true⟩,⟨41,2,false⟩,⟨47,1,false⟩],237,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 278 0x30601b002bd03c619019f680288120462297f17020e0000006f7e04bc02d1061237100101910a0000003502dd7638039e01890649190190181701010e00000000410008019c0105008103000b7501d5040100003a2901c001f25403fa16018d018f070a00000001865e03a76d690297603049480a000000500302c34702e6141b02bb020403010c000000131c01c304c931371001902f48000d19010a061d01d803cd127e01aa75020a000f00117001b90401000001800f0926019502c65d0908110006010109430102a9020300054801a80402000017595b018a3601ac16467810000714010d01b405ed153e019024018907010a000000001300050401030608000107008108000d01010003060293040100000900
      (by decide) ⟨118, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block70 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,1,true⟩,⟨23,2,false⟩,⟨31,2,false⟩,⟨41,1,true⟩,⟨47,1,false⟩],313,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 193 0x3060c082c01e001cf02dd019d01840a030a12000512010550010d018801038f04010400052301051f010107008104000b3601eb0100063601ea04020300061b012c04fc01ab01b80602484a210b01020c1000054601000002000e340102dd020300052f01dc0402000004827803bf1108010801b502010a1300070e0101040081030606000c3f01030602d3040100001704ba018c13351a750202010a0000003e3a26352c3f1f0220000813012806018a6401d3496001c3080c000e0101000100
      (by decide) ⟨156, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block71 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,1,true⟩,⟨23,2,false⟩,⟨31,2,false⟩,⟨41,1,false⟩,⟨47,1,false⟩],237,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_04Block70 (.nil))
      14 294 0x4e32a02bc077402d70212125a3601a30c0012000502b001a417018905b35401a203b0240c044a243601a002011016000f028201048704010400054601ed01ed0494707d04991201ce400c04030c11000516010a038902a701bc04ba1b01885001d6030a0012000f01c101cb0100066d01ca04020300054801a002dc4a01b63101900d029201850802144e01c10e00000003ee6b4a02fa3d45038e2f01018c04010c00000001d10103a010049301bc0401a60e250a3c000b4001010400810400093401af04010300072801a7020200052301a60402000001f5281306b401c0018130029c64010a15000d2c0103890401000003c07202a0102201b52101ca6e010a000000010700811c000c0101050f01fd04010000000002b9020000030602b8040200001400
      (by decide) ⟨118, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightOnceFiveonlycomponent_04Block72 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,1,true⟩,⟨23,2,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩],183,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_04Block71 (.cons rankEightOnceFiveonlycomponent_04Block69 (.nil)))
      13 128 0x3d1f02c603eb1a019001780800000e000e38019d0100106f014f724e01d71902f60c1502020a0d000c55010d37010289040100005a01d605019b7010175f09020a00000001a102c201812d5c0c771603010a2400143301fd04010300050101050401030608000b170e01d54f3f0201080e0014010100030601ed040100000900
      (by decide) ⟨91, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block73 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩],137,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_04Block67 (.cons rankEightOnceFiveonlycomponent_04Block66 (.cons rankEightOnceFiveonlycomponent_04Block65 (.nil))))
      17 136 0x125001c8714601ca0e264d200c00061201632c01fe018d023735600c010a0d000601010648010544010c3a03b6490901cc024846030c000a4401134001db040100000198122d6d01907d7903272448010c14000514010800019e430198095302110947020a0f000512010e0101050f01c704010000000001a7020000030601a60402000000001600
      (by decide) ⟨68, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block74 : (⟨[⟨3,1,true⟩,⟨5,3,true⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨31,2,false⟩,⟨41,1,false⟩,⟨47,1,false⟩],329,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 253 0x3060306634303ac53567b48360c0402019048482b1d420718000601a3010106008104000f019b01f10401000004a401e8530c60197201c5121f0a13000501cc01038703ef10081810017b0202010c00000001db787f01e9028201bd01a56d1e00080c010d6001bb0100066001ba04020000000007000516010e2f01970100082f016201c202fc302004060401c2071a0f3030240604031216000b0101051701a104010000030607000856010383020005380103820402000001ba0701cf2a02db6a1a1908010a00000001fe03f30d3b27214671019101d80a26000b220102e1020000030602e0040200003b1603b7330c082c010817000e0101000100
      (by decide) ⟨164, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block75 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨31,1,true⟩,⟨41,1,true⟩,⟨47,1,true⟩],363,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 163 0x306040008730103060800019e4e4602910180502602081000054001426e1b03985402023b2510280402030e10000601010e4901b1020200054401b004020000019722051802a1240c0202010a12000514015201d6641304b8350e06483011080c000000001300072d0103060803000801010821018f04010000134c0380171901b1062e019e0d0a1300050801080100050b010306038504010600050101000100
      (by decide) ⟨181, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block76 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨31,1,true⟩,⟨41,2,false⟩,⟨47,1,true⟩],459,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 162 0x306049a100d2f01f001c0180309080203018f18300c0c011219000501010c7701070e01d304010300062501051701c10401030008550105130197010006130196040203000838010489020000030604880402000001ed01e13201ee018f0414491002810a00000001ac02a32a6f6201f001902f2f030a2f00050e01000000000105008100000000030603f704010000713d01e56b40101001081e000c0101000100
      (by decide) ⟨229, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block77 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨31,1,true⟩,⟨41,1,true⟩,⟨47,1,false⟩],363,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_04Block75 (.nil))
      13 160 0x106008104a7020700050e01a6040200054f010620010497040100004a10690202f9650e018e02010a1300050801000100086c010568010107008104000501010e5e01e50401000003d7020800055101d60402000001b32801be130821220460010a0000007101bd2101d26d17134701b4250a2300082401a8029f02aa265d0c0190301c132e040c1000070e010801000a010100030603af0401000000000b00
      (by decide) ⟨181, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block78 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨31,2,false⟩,⟨41,1,true⟩,⟨47,1,true⟩],571,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 262 0x30605a10101d07a1b029f6056020602100005700101f9039e0390123601e801a950080e000910010102008104000c5501069d020008550105ff0200065701fe040200054f01093401c30401000002844402aa5f3d34029e0308000000524501940188300d01c8781b3c0c010c24000b0101051301b304010000030607000570019d01000670019c0402000002d70182620363019a156b5f220a00000002d92a4e01c20e0183270802a0010a25000b5a0102922940028701b83f02500190210e00071401a61827285301b8280195018b010a0e00050901010700810005000b2c01058102000003060580040200000f2c482b029d61061500090c0103060803000a0101000100
      (by decide) ⟨285, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block79 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨31,2,false⟩,⟨41,2,false⟩,⟨47,1,false⟩],571,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 179 0x30600000adb06000508010ada0200083e01008004d13f02e103ca0213352448180c010c12000f400109830401000003060000000008c3020f00056501c2040200057a010306030601ee029c01e715039f4201a56e46030a14000a010107380107fb040100000600054b01ed040100007901bd470193018701ae7801c05c050a150005110101c3019103c90110477901080c00050d01030608000107008108000f01010006d5020000030606d4040200000e00
      (by decide) ⟨285, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightOnceFiveonlycomponent_04Block80 : (⟨[⟨3,1,true⟩,⟨5,3,true⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩],247,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_04Block74 (.nil))
      13 246 0x50d01c90401000002e307000601ee01e2040200003a6602864e4802d32d01a818110005230102bb018d2d0201dd7e4a1020310a0000007701cf01b7391001b33c02c709010a2000125a01cb0401000001af0b01b5115728240802623003210b01011018000528014103b02501c15a196701b010010a0e0007600125363b02d40e1302b21502d6130a0e00150101054c01a1040103000501010504010306080066581d4f09192c3901810606010c1200051701018801c802af0201912f032e08000000030612000e33010297020000030602960402000001a33f25430f2b5d021600060e01281307091b0d0603080900120101000100
      (by decide) ⟨123, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block81 : (⟨[⟨3,1,true⟩,⟨5,3,true⟩,⟨17,2,false⟩,⟨23,2,false⟩,⟨31,1,true⟩,⟨41,1,true⟩,⟨47,1,false⟩],449,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 187 0x30601e804e803cf6002a016310178010a1100093a010593020005130105920402000001060081000004f3020f00052401f204020000642b02d001b5019901bc5b20383810010c00000019000b0e01c904010000050008190104af0401000003ff0800061901fe01000b1901061101eb020000030603ea04020a000501010504010306080034018501b41030401e12060206030c1300061001a77c0b2710162a01c1090006110101bd2d0701a404090701c2080c00140101000100
      (by decide) ⟨224, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block82 : (⟨[⟨3,1,true⟩,⟨5,3,true⟩,⟨17,2,false⟩,⟨23,2,false⟩,⟨31,2,false⟩,⟨41,1,false⟩,⟨47,1,false⟩],449,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 197 0x306008004000a2301008002000a3e010c9102000508010c90020006019a01052101800306038401e001ed02cb090601926030691f0602010e1700071801030602000e0101081c0109ff0200080c010306089704010600064b0100000200053b01e70401000002a75e7a4a03d9780a0c02010a120005100115185e03fb029f231061080b000501010c320107c9020005080107c8040300050901000006e90400062101e8040200000500051701c7040103000b01010006b1020000030606b0040200000e00
      (by decide) ⟨224, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block83 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,2,false⟩,⟨23,2,false⟩,⟨31,1,true⟩,⟨41,1,true⟩,⟨47,1,true⟩],1051,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 218 0x306030604000801e90111a3020005080111a202000647010826010fc10200062601610703029201e102cc1001a84c050e000838010849010de90401040005019e01000cd70300062c01d60100064b0104ab5901c8018801901e40018240010a1000050101081f010cab020300050c01aa0100083f0103060c910401000008000631010b9f02000613019e0100064201030600000bbd0600050d010bbc040200000ab90800061101b8040203000628010aa502000511010aa4040200000107008108fb0c0005080108fa04020000030600800a00050101000100
      (by decide) ⟨525, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block84 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,2,false⟩,⟨23,2,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩],449,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_04Block83 (.nil))
      16 235 0x4000507018101000501d9017b8002000e01f001448d04228b05000514012286040304000624012bcd0415e7050005240115e602000c54010c01b8011589040ad105000530010ac40200063001062e0106120126f104010000030608000a0188011eff040fc30500050188010fbf040300000306030600800c00086a0118d70401000001e202e301a303e801c47201e80a02010a1700074c0102bf01ad140c613520595f0c0c010c0f000501010a2c01129902000508011298040300050f010813010fb102000003060fb004020b00090101000306089b04049d0201000306048d040300001300
      (by decide) ⟨224, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block85 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩],247,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_04Block80 (.cons rankEightOnceFiveonlycomponent_04Block77 (.cons rankEightOnceFiveonlycomponent_04Block76 (.cons rankEightOnceFiveonlycomponent_04Block79 (.cons rankEightOnceFiveonlycomponent_04Block78 (.nil))))))
      16 263 0x3060306008002a506bb0e018e260a2501b4081300090101051301e501000a7f0107b5020005080107b402000647010601a50106ff0200060d01fe04020000068f0700052501068e04020000010708000d018b01fb0401030007019101bb010006019101ba040200050189013802a8030e03d601d60248243436030c00000013000b5501bb0100065501094501a3040100001a02ef7801bb04c53b010181019f610a000000029a2703854f04c73a01d73217490a2700051801000002000806010106008100000600082301058704010000030608000a0006110104c10200051d0104c004020400060c01030603cb040106000501010002eb020000030602ea0402000000001000
      (by decide) ⟨123, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block86 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩],137,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_04Block73 (.cons rankEightOnceFiveonlycomponent_04Block72 (.cons rankEightOnceFiveonlycomponent_04Block68 (.nil))))
      16 125 0x11486c01901301a11c185c010c00074a010600810306080600086c01e10100066c01e00100066c01056001cb0401000002f0020e371855019410080111000611011f794401c10430184205020a0c00063001c1481b0d018f17020109000b120105040103060803001201010001b7020000030601b60402000000001000
      (by decide) ⟨68, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block87 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩],49,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_04Block64 (.cons rankEightOnceFiveonlycomponent_04Block44 (.cons rankEightOnceFiveonlycomponent_04Block35 (.cons rankEightOnceFiveonlycomponent_04Block34 (.cons rankEightOnceFiveonlycomponent_04Block33 (.cons rankEightOnceFiveonlycomponent_04Block31 (.nil)))))))
      22 154 0x3060080000004060406060004060400030603130005018801018902010005000d0c01000000030005040103060800010700810800062b010185022d038d3e3a4101044a24600c010c050183020300006c71545519383039244602010c25000601010b3801750267410a0402a4202e490b0005120100005502340801821357080d310805020000030600150005040103060703000a0101000100
      (by decide) ⟨24, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightOnceFiveonlycomponent_04Block88 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨31,1,true⟩,⟨41,2,false⟩,⟨43,1,false⟩],245,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 192 0x2c90f0744354b01c402fa1b1803010c00001200080c01050401030602000677010b01ab01ef040100005705ad08230602053b0b01ad050101020e00000001ca03ae01d401ed2a064b071001bd03022a00081701082820104b2e01ac01c348019048010c10000e4601d10100064601d00402000001c46d01c40d2324020b0f00061f0101f2070931018f31066020010a00000002e004071818121a05081a0007010108130102b5020300050e01b404020300070101000306029d040100000900
      (by decide) ⟨122, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block89 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨31,2,false⟩,⟨41,2,false⟩,⟨43,1,false⟩],325,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 270 0x90e01d90100060e0106180104c7040100000306080001060c000801af010501ba01fb040100000c02aa01ed3601986e46060601b41300063c012a04aa332301d1545801cc040c0005110159018701e81301903e0a6c24010d000a01b9016502890291019c6001b43c1b57120c0f00051501404103f53002f601ae01c001b00a0402010c12000b3d0109058004ad2c01fa5201803e02010a000000610488018a01bc6001be022f4818250a02010e2500090d01010500810005000e4c01c90100061101c8040200050901000003bf0400063b01be0402000001b007019c01b5180b08021121305e01020e0000000401d15a231f30602e01020a26000c010100039102000003060390040200000e00
      (by decide) ⟨162, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block90 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨31,2,false⟩,⟨41,1,false⟩,⟨43,1,false⟩],245,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_04Block89 (.nil))
      12 137 0x56e010700810300054d01bf0100061101be040200050901000003b50400063c01b40402000002bc14353e0f0102d001c101ef12000511011e019c5504a035557d019303010a0e000501010b3e018901000529010388020007290105040103060800010400810306080b0009140102e3020300051001e20402030009010100030602c5040100000900
      (by decide) ⟨122, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block91 : (⟨[⟨3,1,true⟩,⟨5,3,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩],187,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 245 0x1817c03ae1e01b85e484601020a0000003d4b01b60383563f020190484501030c0000004c0702ac01826701f90189090800000002bf515f03880c450741040401010c43000b7a014a01b35c3805ca0201aa1601be030a00000001a63d05bd22404e724815040a1f000950010107008104000b4a01b30100066a010289020300053b0188040200000e01d8019602a2061e01d150080000003c7a4a433d403008060207390180300e0101011229000601010b20010285040100005246331c6359180d080f00050c01080000000400091601e50100091601eb040100000500070a01d10100060a01030601cf04010600070101000100
      (by decide) ⟨93, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block92 : (⟨[⟨3,1,true⟩,⟨5,3,true⟩,⟨17,1,true⟩,⟨23,2,false⟩,⟨31,2,false⟩,⟨41,1,false⟩,⟨43,1,false⟩],281,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 202 0x30603060080010600810a0008270105b5040100000105008104910c00063e019004020004000d01b201055701fb0401000004e40f40019e01f001c001be031200062b01010400810000000004830a00050801048204020400067001445b01954501ab03a27803890c00136601ef0100066601ee040200003d35700201ed01851e22080000001f02be5355018d1d1e02880f0d0a2100091a0102e51302060f01800601a402850101010c11000a0101050401030608030010010100038902000003060388040200000e00
      (by decide) ⟨140, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block93 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,1,true⟩,⟨23,2,false⟩,⟨31,1,true⟩,⟨41,1,true⟩,⟨43,1,true⟩],439,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 116 0x1ce02d8450a10600e030a000640011f01951a3001a5407c04205808010c0f000f3e010483040104000e5f01124001db02830a36131e080b00071a010f45010b2d0103ef04010000404b435a23150f3c48010a110007170178394201b8060c0e69090009100105040103060803000c0101000100
      (by decide) ⟨219, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block94 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,1,true⟩,⟨23,2,false⟩,⟨31,1,true⟩,⟨41,2,false⟩,⟨43,2,false⟩],589,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 160 0x30602d702b201ba02db018501ab6d0110000601910105d4300302e801d86c016b1c510a0e00080101094e01098902000e100108c70401000003060800082e010795040100004a04d3172c01a91601aa01910800000001e602db4705315a0286021802a10a250007280103062576510186762204ae01d80190010a00000001fd03f418373001f8018e030821001201010006d9020000030606d8040200000e00
      (by decide) ⟨294, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block95 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,1,true⟩,⟨23,2,false⟩,⟨31,1,true⟩,⟨41,1,true⟩,⟨43,1,false⟩],439,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_04Block93 (.nil))
      13 193 0x4f302b001c46b61500201080000002c01d602ea0282215f02a856020180156c0c000000039802b154018b786a0186015f0c0604026001840a0201123c000b41010106008104000b3301dd0100063301072501c30401000001d002f66702e901b7570233018d110a15000b0101051301b504010000030600000000059f0d00053701059e0402000003e801cf2828029e01936c2508000015000504010306080300050101051101d7040103000501010004bd020000030604bc0402000000001000
      (by decide) ⟨219, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightOnceFiveonlycomponent_04Block96 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,1,true⟩,⟨23,2,false⟩,⟨31,2,false⟩,⟨41,1,true⟩,⟨43,1,true⟩],787,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 177 0x90e01eb0100060e01071001ad0401030007420106018101b304010300052a0105750101d80183327001d3487819080c00080101093b01088f020300054f018e0100076a0100000007db050005570107da04020000621f018502be01ae01ec440201bd7f04010c00001a000a2301df0100052301ea01d902e201b75101c07504080d00050a01080100050101051101c7040100000107008106a90b0005080106a804020000030600800a00050101000100
      (by decide) ⟨393, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block97 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,1,true⟩,⟨23,2,false⟩,⟨31,2,false⟩,⟨41,1,false⟩,⟨43,1,false⟩],439,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_04Block96 (.nil))
      11 188 0x300100061f0130b60418a50201000306189b04040e000a540114b7020005080114b60402040008510112830200050d011282040200000c07000668010c0100096801051d010a4901ab0100064901aa010006490103060080040006600111fd040100000600063b01108b0200052401108a0200052401c32901954f4c019d04d801b508000e00081b010be502000508010be40403000513010080030604000813010ac502000003060ac404020b000701010003060693040100000900
      (by decide) ⟨219, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block98 : (⟨[⟨3,1,true⟩,⟨5,3,true⟩,⟨17,1,true⟩,⟨23,2,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩],281,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_04Block92 (.nil))
      11 213 0x3060800030608004f1b553b24741b020811000d5001039902000554010398040200003d443d018e3e027f350c1000052a01071e03947f39372e028b15040a0d000a2201fd01b101c45a02842c01ad1701c0010f000738010c4401d10100064401d00402000001cd01b552101329740d080000005c0b451368180c01ac50191e000a5a01135002df560301ca0609000b480102cb020000030602ca04020000060717303501b7304c02030a00000001a673075906030320105d02020c2a00071301181b621401a1103c0201020a0c000e0101000100
      (by decide) ⟨140, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block99 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,1,true⟩,⟨23,2,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩],187,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_04Block98 (.cons rankEightOnceFiveonlycomponent_04Block97 (.cons rankEightOnceFiveonlycomponent_04Block95 (.cons rankEightOnceFiveonlycomponent_04Block94 (.nil)))))
      18 181 0x306010500810600095201fb010008520105df0200065401de040200006b01c802d9162f2713764c01d803010c00160006410105b57101ab4d02c63a1c4401c2010a0f00070b01010500810400060101051301cf0401000003060000000005b70d0005080105b6040300050b010800000004eb020700052901ea040200004f087e4b352b029c020210306020010e15000901010a0e0104cd040100000600080c0103b7040104000501010003060299040100000900
      (by decide) ⟨93, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block100 : (⟨[⟨3,1,true⟩,⟨5,3,true⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨31,1,true⟩,⟨41,2,false⟩,⟨43,1,false⟩],475,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 184 0x3060306030606000c270109d902000627011f03960135018b03de2e795b160a010c1000102c01f90401030006019501020601d526039f60550b58090a0d0015650107eb0401000029260288702301f00c02020180200f4f030e000000210701ef02e201a4340f1f0227000925010a03c74b4c782a1403090006430101f4018c6c6501f51a3702a020010a000000001300142b01ed04010300081f010800541902884140204021080c00100101000306058f040100000900
      (by decide) ⟨237, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block101 : (⟨[⟨3,1,true⟩,⟨5,3,true⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨31,2,false⟩,⟨41,1,true⟩,⟨43,1,false⟩],911,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 179 0x306030604000a470114d1020005080114d002000630015f029a4301ab5e02f33c3d080c000b0101050d01c3040100000e8107000508010e80040300056b01008002000a3e010dd90401000004852d6637028501a23d033e030a1400051b012a01e0605607257e1f01180402635f2058040202011416000b0101050801f704010004000504010306080001070081080008200108cf0200050d0108ce0402000007ab020000030607aa04021100070101000100
      (by decide) ⟨455, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block102 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨31,1,true⟩,⟨41,1,true⟩,⟨43,1,true⟩],1213,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 201 0x83d0119d104010400062f0118dd0200060d01dc0402000018e7070005110118e602000801af0117f9020005080117f80200063901061a0114d904010000018b3c018d26550222102e030a1300072f01080002000823010fb3020300051001b2040200055d0100800200060e010f8b02000646010638010ddd040100001702b301980f0801d3018010101804050c00000059028801b62e455514182d040a0028000623010107008100000600050f01c70401000000000cab02000003060caa04021200050101000100
      (by decide) ⟨606, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block103 : (⟨[⟨3,1,true⟩,⟨5,3,true⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩],475,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_04Block100 (.cons rankEightOnceFiveonlycomponent_04Block101 (.nil)))
      13 220 0x3060306030600800a000a320117f504010000030600800000100d000601c9011001000501c9010fc1020300051201c0040203000e7b010f890407c7020100030607c4040300000000078f1400057101078e0402000001b301d1307201800180265b080000000601c43901883701a32701b501da02a024120f040e00000001996404863a4575600738000c1601492005e44701ac303e03080b000701010a3f01030605d104010600052001fb0100062001fa04020000232502ec0d24540a100c050a1100071201048b0200000306048a04020b00090101000100
      (by decide) ⟨237, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightOnceFiveonlycomponent_04Block104 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩],475,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_04Block103 (.cons rankEightOnceFiveonlycomponent_04Block102 (.nil)))
      14 208 0x400086b01094c0193ab0449d70500052d0149d50200064c01062b0121f3040104000a70011ff902000540011ff80410850500051f010ffc04040400080801084e0101bff1045ff906000521015ff804030000030603060080000000004aa51200053f014aa40425970500053f01259204040000013f6f6e01f202fa502e4a1e08030c0000001800080e0103061bbb04010600081d011aab0200051d011aaa040d9d0500051d010d95040404000701010009bd020000030609bc0404df020100030604de0404000000001a00
      (by decide) ⟨237, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block105 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩],45,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_04Block99 (.cons rankEightOnceFiveonlycomponent_04Block91 (.cons rankEightOnceFiveonlycomponent_04Block90 (.cons rankEightOnceFiveonlycomponent_04Block88 (.cons rankEightOnceFiveonlycomponent_04Block104 (.nil))))))
      20 302 0xa32010501d801a9e9040194fd0600067f0194f40403040008440153bf020005250153be040204000a3d014ac10425af0500053d0125a00403000024b908000502820124b804020400081a0123ef040104000501fe01800100106d011aad040d9d05000516010d960403040008570103db0401ef05000501c50101ed040300003d01b057019601933c0c100005780101a8691a018b0223029f3f01010a000000019401841f1e7501ef0d12090603246306020210000000002900102c01af040100004f0501b41201d34d6c25080000005963042572095e030800001e000e1e019904010000018e0701b210161604010810000d12010285040104000a0101051301f5040103000701010001bb020000030601ba046102010003065d04040000030600000000030655040100002300
      (by decide) ⟨22, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block106 : (⟨[⟨3,1,true⟩,⟨5,5,false⟩,⟨17,2,false⟩,⟨23,2,false⟩,⟨31,1,true⟩,⟨37,1,true⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 253 0x6f024a482a02a5594c01d3069f300c0c10000a01b9010f2201aa7201e3029501fc02b8060196301830190e0000004f02bf018e317903960602b90800000004cf1001c6028a018c3d494001bf010a0000006601e901e401c001902008044d171f0138040201010112000054000b018f01010300810400080180016b02010300077801d902ba24021c0282250186751209096c487e090802121600075c0104010005040103060203000535016d0203a3654403b90b0d48582c0606010c0502001400050401030607000201a2051701cb01e001ab02d702c40909010c170005130101d94f049504c609137f255a070a0e00090b01030602000f0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block107 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,2,false⟩,⟨23,2,false⟩,⟨31,1,true⟩,⟨37,2,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 266 0x3060200052301010500816f025c2c01ca07ac02894a5c0308050214000a550175020103000601ca017302018a03cd01fc7801b92330190805710203000002d901f206162904ab24016b4801902400051601166d02e0029101914d01d002c602c44725010c0014000761010d5f0103060306070002ae079501ad02a7122a4e3a2648244824010e000000018d185501e804a31801d90190090a04010c000000068302d201a701b51e2c7b02903e000c130171020100000306080000000b000a4b0173023e6703b102cb01d15a0c72481557250c0502000003060700010700816f0202a301b27c1c090297306108056d0202fa6e02d30518019e041504010a056b02054100090101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block108 : (⟨[⟨3,1,true⟩,⟨5,5,false⟩,⟨17,2,false⟩,⟨23,2,false⟩,⟨31,2,false⟩,⟨37,1,true⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 176 0x30603060700790201000073020b0759723b02e702e8786002e90a05020000030603060224000b7c017b0201000003060700770201000002cc02e1320496086c28446b020a00000002b160028601fc776b02a2035d010a000000792a038102bc01f40198019048081006066c4801840603020101140000000493790c6e02ab03aa04019e022058090c0000001d02be0804da01f0029a018e09087100111a017102010000010700810900110101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block109 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,2,false⟩,⟨23,2,false⟩,⟨31,2,false⟩,⟨37,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_04Block108 (.nil))
      12 174 0x30603060181022406951303fa019a69046c48018408050c057f020300007b02012100061201020100114701008003060700010600817d0b000564017c04020300062c017704010000750201931a7902ba3e02ef01b41b09010a057102031a001059010306030607007502010000010700810f0006090171020103000a310177020100000306070073020000030672040200006f027301bf100303a8044c2c045804050c050227000f0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block110 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨97,1,false⟩],105,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 68 0x2920e02b22537030e24600804010c0000000107008116001701010504010306080002f17c0283038a049a01a8019a050800000003060000010600811e00130101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block111 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,2,false⟩,⟨23,2,false⟩,⟨31,1,true⟩,⟨37,1,false⟩,⟨97,1,false⟩],109,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 276 0x102008104000655017702000003067604020000018e7a01c36d01830191060000000d5701bf19430491200808240005210102a3018301d501a1064201ae0108000000714601920701ca3270310c011d00065f0103060403000957017902ac4002c3040401942c04010a00000003fe60432b02ef02946c481939261f0005019c0102b101ae01922202871b02a01209096a02014701870a1000000003de24018701da019d59018e023c0d0a00002c000823019601e62f25039a1e4919080000000e4d01e90581260e0c452b510a1b00071801019301a64301bc0671028c337818301910000e320102bd4b01883404b42202b92d02f20f0a000000069302bc01e302a1135901e148180309010c2500140101000100
      (by decide) ⟨54, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightOnceFiveonlycomponent_04Block112 : (⟨[⟨3,1,true⟩,⟨5,3,true⟩,⟨17,2,false⟩,⟨23,2,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 282 0x1880c02b202d664436c0c01c008040f000501e00101a702f002aa01a93d4f04010800000002f40e04bf7a02c40a02a90301d81e000501d0011902bb32071a4602f301906c01b50a0f000801e801aa02ff6e2e01d602ea06038c1e070e001001c9012201c93e028705a70301b00602a03d2f246c1e06011000000019000e4f0101e201e1660301ce6402018c566d0e000e0184016b020701bb1a02c7024108044a2e580404010e0567026d01872743311301e0010805650205250005010105040103060800344d01d003cc14144c492f4818110005250102c7018042018d01cb01d8481e06010a000000244a2b2b04fd0c066c48018f01010c000000642005e47301d6282e2c08210a32000f13010107008104000f0101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block113 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_04Block110 (.nil))
      15 254 0x3060200075a018d2701d401f102df30028f02030d0006019201933801f73603a501803301f060010e000601d1010b01d701ea5301ea3c56049f0a5a01875319010c0000000105008117000501ad010601000901ad010504010306080001b23102b2700a1a44050e00051101ad4701a42a01d950019001d90800000001de5e01996c0d7502ae6c2424231e0005240150105c01de0301d83d02876c010a00000001f4575902cd705001b80444205f020c000000028f019d01eb029624563001083100114c012103fe029408e0364e0f13080000002601d403ad02a43f610602f307070a1e00080e010401000c120101020081010700810800110101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block114 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_04Block113 (.cons rankEightOnceFiveonlycomponent_04Block112 (.cons rankEightOnceFiveonlycomponent_04Block111 (.nil))))
      18 197 0x30608005306c41701b1049b02a0120608050a13000501830102000102008106000d0183018701000501980101860402000002c36e185004e4019049321801da4615000515015f01ee01ea038b6b0103b66072480190100005250101f96e01d52101d604d202b903080000004e4472068202ab02fe050102a61e06010c000000049201bd543301930597676308003300083901081a010a0e010103008101070081000000000c000a1e017b02000003067a04020900060b0103066d04010500090101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block115 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨89,2,true⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 175 0x221d018c04028e01b55518060196246006040102101900095401010200810000010700810a000641017102010000018101c46506160b2703212424250c14000562010621017b0304630294019c02a01b09010a0000005b081901b902bd183019081c000a35019003801001b00189270184019d080e000b1701567701de441d714e24531a0b000f260106040106080003960a7201da7701f0126c0190250a12001801010065020100000600
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block116 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,2,false⟩,⟨23,2,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨89,2,true⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 225 0x3060080010200810000018d022c3c02c003f301d74f24010805018b02030000030605b005d80f02d135019201b85a12010a3200074a01030602030008019401870100064f016604f601f33f0601ad60480c0d0a00000002e57b03b4110201f00c7818012f190c0000000306260007250107008103000858011072017b02010300073b010500810000000077020100000000028f21018401932b1801dd070800000001a6038904f83a515a6c019024010a2d000d2b0101030081000500050401030608003b019b6e62744801b67042480190010c1400100101006b020100000600
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block117 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨89,2,true⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 121 0xe7702c75b02c169264c482103010c1100070801050c010700810300095d01050100055d0105040103060800000005de02c51404be3001a8362601852e1500051301d201da01922b5f038d714f02e1010a0000000197048a01884801824802e803b00182570a2400131701010300810400150101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block118 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_04Block117 (.cons rankEightOnceFiveonlycomponent_04Block116 (.cons rankEightOnceFiveonlycomponent_04Block115 (.nil))))
      16 95 0x30600800306060007010107120108530104008100000105008109000c5f017902a9204f651c2c250800000001c505f73701a3090a1c462d029403010c1e001001010504010306080300070b01010200810400190101050401030607000400
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block119 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,1,true⟩,⟨23,2,false⟩,⟨31,2,false⟩,⟨37,1,false⟩,⟨83,1,false⟩],93,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 319 0x606f1d02c601f108666a0c0b00052401791c01be01c0019c0202480f2114050c00000001b647606301a14824029c28010a0000002802d62f2a01a8064202018e070a000000019d5f2103d401901301050841000e028501bf4c01b5711501b81f06080000002305916742370702bd4701f40602b50909010e000000255c019c01b502c901a603c4060401fe1e070c0000003601a502cf6902c22e1c1806040248018a050101104f000501b2010701aa01d27501c603b443090302a10800000006d34101ac029c0338163f6301c10a1e000a24014c1806eb03f8040262740c0d0f03020e1000135b010106008100050005040103060800019b02f00301f93324486008024a01910c00000002ed02bf5808039301ed01a2240c04584c320401a224110212000000010500810000010700813e0015010100030667040100000800
      (by decide) ⟨46, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightOnceFiveonlycomponent_04Block120 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,1,true⟩,⟨23,2,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨83,1,false⟩],85,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_04Block119 (.nil))
      14 205 0x257a116f02be2b3c0d0800000001e901e6018a2b028402c721040800000050019001db3f03a11e0c2a0c2a00067f01fa019538038504e8182001080c000f1d01496a3202aa39410602f40901c40a0e001101840102bc347a02ae1d01826c01ab35020a0000002078038d150196624e01c612010a20000a010105040103060800028f01ae306704c53b161412010a000000029d02cf01ac01bc6601a812010800000002931c0c01b201bb01d848480c0802024818481402010101143f00051c011901010003065d040100000800
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block121 : (⟨[⟨3,1,true⟩,⟨5,3,true⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨31,2,false⟩,⟨37,1,false⟩,⟨83,1,false⟩],95,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 179 0x28267366f09040d7057050a000000244c661a34424502df060196246d1d0005660107068a30530601840606010b000815016a71019704ba7a15028020276a0a0e00107e01ba028c2a02d5123401da5913370a0e000801010504010306080001a40e028e1701a00191470190242447020c0000000e3603eb6c02906801843636012600051301ce2401f6019c3401f8123c0285040a00000001c97a01a8141551029a05081e0018010100030669040100000800
      (by decide) ⟨47, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block122 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨31,1,true⟩,⟨37,1,false⟩,⟨83,1,false⟩],109,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 145 0x30602000f0101050401030608001a48793a02a03018131d0315100006510102fd0801ee602b170288180c0c0d000523012803c6521b01c1377901be08070a000000091102d1028f443903502804041e00051b0103060200062a01206603fa01bb622412064201cf09010c0000003301ba01e65a36780c060135183c0b020e0025001014010107008104000f0101000100
      (by decide) ⟨54, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block123 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,2,false⟩,⟨23,2,false⟩,⟨31,2,false⟩,⟨37,1,false⟩,⟨83,1,false⟩],135,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 393 0x102008101b70201cb058724028662028c380902af0804010c0501b50201059f19029048049c01b4018e02010a0501b302050000030636000601c2010901c601af0202000502dc01ae0402000003018b0905920402b87e03c3080000001f06b905df01b0152148220221000525011203e746470904b7694870070c0006280104e6019502f5058336264902c3010e000533012703f00194028d6102c62803e05c0301010c0013000e01ed012103d76e08eb01e2240603a775010a0000001a02fe121f078b03b34903981004042100056b0102bb018f07b601a77e500a3014050a0f000501b5010000000004000806010106020006018d0105018901a1020503c401e23401a54420029808010a05019d02030000039501f801b81301c54b7501a92500052701fa018840038802ff01aa4818050601010c00000001c402af0282019e69059e0e01b52200053001e903cf01d101a501e17c01a501b30c210a11000d2a0105bc0206d001a20e71018d04e5080e000b08010107008104000d0101000306019b040100000900
      (by decide) ⟨67, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block124 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,2,false⟩,⟨23,2,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨83,1,false⟩],115,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_04Block123 (.nil))
      13 307 0x601bb0106117101da02d902e8141801a8050e00055b01f901ce1040080c01c0341802a10a00000002a77604a802a502be0601906c0801882422000501970101c90199018a2f01ee4f073401d81e3001910c13000e01eb01a2029960018f0191030303aa30610e000513018907f7018f01be660601ae1c56250a0000000101008116000a01a50105160102008100000107008109000d019d0195010006019d019404020005019501030608030005390101be671604f004641907102e020d00055201770b05db01c01f490424032d12070c0000004601d503bd036901a9171701010a20000b310104a1029e01861902ac202f1801010a000000039305018a2504c203853a01d8481107010c2400050801030608030008160106008103060806000e010100018702000003060186040200000e00
      (by decide) ⟨57, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block125 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨83,1,false⟩],95,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_04Block121 (.cons rankEightOnceFiveonlycomponent_04Block122 (.nil)))
      13 205 0x3060306080001010081030608000e000739018501000561010184040200001c1303a46001a8100424202018490c0000005902c2029c01b93602ec1f1f06010a2700052801070a01070100080a010102008104000701010d4b01790401000000006d02000003066c040200004f6c2520680403018e080000000e741f6b01ea061c4a183c06070c00000001b80d0601b202c00c0718183c000934010606010000000300050401030608001f1a01d2580d01f0060000003701af01b15a5802dc353601a2010a1f00180101000100
      (by decide) ⟨47, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block126 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨83,1,false⟩],85,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_04Block120 (.nil))
      13 129 0xa650112018f5102ba01971e0205080c000f0184015214541e183a0589696c370a000000019204cf0101cf0c019b06010800000002a027019a1203f40942577b0804010c00000003fd1e39018b58020201b028490a40001601010f1b010000776b4e4a02866c0445080c000a010105040103060800010700810800130101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block127 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨83,1,false⟩],85,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_04Block126 (.cons rankEightOnceFiveonlycomponent_04Block125 (.cons rankEightOnceFiveonlycomponent_04Block124 (.nil))))
      16 191 0x306080300055201054a018f0202000559018e040200001a2802fd6f1c3449460e00071201b101a302ec0601cf1d2b2202010a000000029602cc02f90601cf2d781f150206010c22000c5c010600810306080600070101086d0101810401000001b65401d5380284180402a10800000002b502ed1b01e40d02ed2a130800000001df02b002c7018b02c702973648243303010c39000d11010103008104000c0101060f017302000003067204020900060b0103065f04010500050101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightOnceFiveonlycomponent_04Block128 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,1,true⟩,⟨23,2,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨79,2,true⟩],89,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 172 0x4235403b001c13a02807e291f061806010e00001600050198010515010301000a0190017102010300061e0101c61b01e21e4903b06c120906036c1a0a6c12090801011418000701010a520100007d6501a20301960102e40f1501cf09010c00000079018d0802a801b901ba01ba0803020a2600051d01082b01500901ba0d7a0f6a02484941070c0e000515010306000300050401030608000107008108001101010065020100000600
      (by decide) ⟨44, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block129 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨79,2,true⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 66 0xf16010f1b010840010107008104000701010b340155020103000517018f1001bb51082701846b01010a0d0009140102050081030608000306080b000a0101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block130 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨79,2,true⟩],103,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 169 0x30602d504e20284400b01ba1336240c723601900c050210000000018e028c6307e301de36096335020a2a00060101051601071c01930201000003060306080001020d000561010a510185021103cd483b064268214f01840c010c05020000720f02ac3e02c44e1c031f00063701196c7b03b70611028f010800000001b24e01922602c024120c6a2c2448220101011022000910010105008103060807000e01010077020100000600
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block131 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,2,false⟩,⟨23,2,false⟩,⟨31,1,true⟩,⟨37,2,false⟩,⟨79,1,false⟩],147,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 211 0x2bc394803e249029f018b5201d00d0a00000001c902f002ea019403ca3902a61b03070a2400070c010306020300075b010800010200810000080007018701ab024e03f13d02a6483418370d0301010c0501a70226039301cb01a72901dc7c291f190a050400000d049a692f0e0402e8320402a10a00000004b201c8611603ec1472030845000750010306040300063201d5176d6d03df2901af0a26190a0000001303ac01d62d019c04b210018806019001906c24010e2600051c01060a010106008104000f010100030601a3040100000900
      (by decide) ⟨73, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block132 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,2,false⟩,⟨23,2,false⟩,⟨31,2,false⟩,⟨37,1,false⟩,⟨79,1,false⟩],147,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 235 0x306030601bf049d6106da690601a26c3659133401020e17000512010700030604000f01d501c304010000039d5101ea02d175039d48018f01010a0000170005018001019602d35845039502a24801b66a010f00055001db01e304d61a03f80b6c60010c0a0e000512010306040300050401030602030007120100000106008106000d6d01b30401000004ba46028701923461018f0f35050a00000002f402986c01a701f4021b4b0602a024010c2900053e010400030608050005230101030081030608006501af04c804cd029301d201c81708000000010700811e0013010100030601ab040100000900
      (by decide) ⟨73, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block133 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,2,false⟩,⟨23,2,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨79,1,false⟩],123,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_04Block132 (.cons rankEightOnceFiveonlycomponent_04Block131 (.nil)))
      14 96 0x30602000845017625028f02892011060000002603f30403890f68425001be190a1a0007180104010005040103060300000001070800081801030603060705000504010306080001030081080017010100019302000003060192040200000e00
      (by decide) ⟨61, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block134 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨79,1,false⟩],101,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_04Block130 (.nil))
      15 131 0x77020103000510018001000e54010e790101010006018401010200810400062a01730242018513526601e5482466070a057102030000000001b60199296f4f6018220e190a24000e010105040103060800029b0f02cb019d02ef0901da346c0f27010c160018010100670248070e0801ae603019080502001000050401030607000400
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block135 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_04Block129 (.cons rankEightOnceFiveonlycomponent_04Block128 (.nil)))
      15 122 0x306030600000007000d1301083701106f0101070200065e01086b01018f3c2901aa01d405010301d8010a0f00071e0101d47701cd451b06041b2f6c24010c0f000a0101050401030608003b019c0e0904a77a3a731c0112010c1300070b010205008104000d0101005902010000000700050401030607000400
      (by decide) ⟨40, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightOnceFiveonlycomponent_04Block136 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_04Block135 (.cons rankEightOnceFiveonlycomponent_04Block134 (.cons rankEightOnceFiveonlycomponent_04Block133 (.nil))))
      19 111 0x306010300810000018f020b00056701242401850d04b91901b30606010a000000403e02c503c52401a71b6c01ab0a0a2000090101083a0103060800010500810306080b000b0101061c017d02010004000504010306070300070b017b0100080b0103066504010500050101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block137 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨73,2,true⟩],83,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 122 0x2e7056117371b01ad0328060311000d44017e04d70b02f94801905a070b010d000871010f48010644018578391a01ee3601863c325e12010c0f0013460167024b01a1303501a773411d07010a050211000b01010504010306080053038801fe028436361a1c33040a1200140101005d020100000600
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block138 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,1,true⟩,⟨23,2,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨73,2,true⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 162 0x3060000018b0202952b029a02f802d7110a090805018902030000000001cb01d603f82641029e010608000000157008b94f1d696c04083700092f0102b904c401b9386c01a00d140291030a00000001865401bf591b02be081c440d0a21000540010e44017f0201000000002e5e426e016003a20c02010a0000004c0503b312018103a8036301ba040a25000b110103060107008106000d01010071020100000600
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block139 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨31,2,false⟩,⟨37,1,false⟩,⟨73,2,true⟩],135,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 184 0x3063607827102a30182320198018036370a000000010500810000010200811f00077401af025e02d50497750201ed018337270f36010c0501ad020300006602a2018e02b76270044a3a410f28000759012b51070318019901cf01bb0201904824241100094301642905d4018a0b7402a60a02010a0000001c038004e30801f8028e02cd0e081f000c2901b7019d068a3c060202652d25650501010e110016010100019b022801c304835f482f154a02010a050200001500
      (by decide) ⟨67, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block140 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,2,false⟩,⟨23,2,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨73,2,true⟩],145,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 247 0x30600800306000001e50a00062a01e4040200000901f9360608b001874b0d081100097801096c01d90100060d01d80100050d01d7020200051001d6040200000102008109000601880101cb04010000018302ba02bf02de029c01bd65030800000001070081000005f803f3018f02ff1f0429772201a818010c0000006706b003aa213603c87207083f000a100103008103000d5201bb0201ec5201cf1503dd020c157b3018010c0501b50201f76f02b302864204022801a60b0a05042700061901030608002401882401a36d05ac01823012070a13001001010001b1021c021801ba029f0402018b050c3a030c0501ad020300001b00
      (by decide) ⟨72, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block141 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨73,2,true⟩],115,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_04Block139 (.nil))
      12 201 0x657012305b85c01d9120c044a131f3a2301010e0000000b1801be03f2039279015e241e062200090187014302b003a22465019f0403018f7e110210000531010c3901950201000003060700081f01028001fa01854101d402ad0304241212010c1200084a011046018702385901fa2e44111306043248190c0502000000000c01fa028f2c018c167925483c0c010c00002800070a01080801030602000c2c0101810201062c1466491d01d80c010a057f0203000002f16301cf107b018511020821000e0101000100
      (by decide) ⟨57, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block142 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨73,2,true⟩],83,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_04Block137 (.cons rankEightOnceFiveonlycomponent_04Block138 (.nil)))
      12 168 0x4b02ff02e2492d136201a236010a0e000628010b35016d0204230b01e801960601d224430566070c050214000c6401065601010500810400120180016302076736018c02300e4609040a05610203120006120114011d01eb400966061b0a0a0c000b4a017f01e02301955d0401bb01080c0006010105040103060800360a01e90203ff018a01bb019011010a0000006b02f5018326100c0402487c3c1e02010e2800180101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block143 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨73,4,false⟩],75,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 75 0x630010102020006120101870200081c011363017102010300055e0180030603000e110163020103001421010701000c210111170108000105008106000e01010003060000030607000900
      (by decide) ⟨37, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightOnceFiveonlycomponent_04Block144 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨73,1,false⟩],75,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_04Block143 (.cons rankEightOnceFiveonlycomponent_04Block142 (.cons rankEightOnceFiveonlycomponent_04Block141 (.cons rankEightOnceFiveonlycomponent_04Block140 (.nil)))))
      19 185 0x306008002dc02bc01fe02c902aa730b020812000c5201a9022b7301ae02b201e3018a0c01080501a70203000005bf0193125001a0029602bf0501010a000000010300810000028702fc7101f87c03fa02b40606028e12010c42000501010b2b01a10202fa722d142702876e603b3e0a05019d02030000030603060800010700812000090101000191020100000000730201f30b1c2b3e1806018f01010a057102030000000053020100000306002800050401030607000400
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block145 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨31,1,true⟩,⟨37,1,false⟩,⟨71,1,false⟩],95,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 154 0x3208217c07593031080000006d4a091e230e6407080000004e3501a5172f2b65020800000001b709020c29012c00050b01071001060a0103060200055a01050401030608000e01d62101b408021a0a0e06121602011400052e0106000000007f5602b61e3701d101df554d3006010c00000002a44504f87a25018d2d061d43301608130e00000003e014029b0b7a3524250838001e0101000100
      (by decide) ⟨47, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block146 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,1,true⟩,⟨23,2,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨71,1,false⟩],101,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 243 0x3060200055b018505d5018101028d02be06019d01950c02050c13000801cb0107008103000748010601000801c1010541018f0401000003be0d01817302110e132820100404010e1600073c01030603060800030608000106008103060811000b0188010183020000030601820402000002a3080601ee1479018d280819000759012604cb03913d06110c01ac020c0005290122029901b71d03dd05ac096f01a20c06100005290102ca038202fb01dc01a30184046c10010a0000001702a402b501c402bf0c01ca57481404010c26000b1c0100000105008106000c01010a0d017d0401030007010100030673040100000800
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block147 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨71,1,false⟩],85,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_04Block145 (.nil))
      14 150 0x580e01df7d291a6c08000548014c7b2939697e131e0809000525010001000801820102d701872070018a032709451d020c00001100114b01018b1401e401840d352a250b00082e010c1a016904010300080f015f04010004000c0c0111390177784f300518080226600c0b00091b010106008102ab4202a0024f5151011e0e01c6010c140008010105040103060803000e0101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block148 : (⟨[⟨3,1,true⟩,⟨5,3,true⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨31,2,false⟩,⟨37,1,false⟩,⟨71,1,false⟩],117,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 170 0xa01a9010f0a03d06e02c504a201961e183006010c00000001d02801c80387019d3602c4560f080a00000001b704fc6015520e184802b8610a000000039401d5038b02a3691403b02e02010a00004a000c3001bd4305f14736120603046b33694a761a0210000000018c243d01db05c31202e84203040a24000b0f010107008100000007000e2a019304010000030607000d0e0105040103060803000a01010003060185040100000900
      (by decide) ⟨58, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block149 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨31,2,false⟩,⟨37,1,false⟩,⟨71,1,false⟩],139,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 403 0x3d13103f402b401bf01c50c6c019025100008029b0101010081000001c5020f3308b6086a033e7501d8490a0501c10208ad4a0d6a3e076201920190010a0501bf0205000001bb04a41b4702d203a2106e3f6335020c0000005c02cf038e058e0222623903302c0301010e00000001e106ba2a1d2c5c02de01f22c050a00000002e604974b185c1468019046030a78000601010901960104c503832103c533025a01b127130e000557010400810000068603a102f6600c6e441b650c06010c15000601010f01b601070e01bd040103000647010501c801b504010000131a01a102bf01e6300190605e030a00000001a201920187020901af2402e6200401d4070c0000005401eb01fb1830019b3b02783900092b01052901d702ca03db01c901b81e025937010e00051001a5260c78552048019018190a0c00091a01028d039849411201ce440201902424010c00000003061600050101050801030608000106008108000a0101051b01a70220577d5a0288018d0301080501a30203000003060000000001a1020000030601a0040200002700
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block150 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨71,1,false⟩],117,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_04Block149 (.nil))
      14 150 0x1ef381a018130570d240c0b0009018c0101da02863f01ae2601860a0a04010e00052b01c70602ae01d35318019024240c00056401083701058705856d0c10024108018f490a000000010700811500120101054e01990401000400062901050401060601030608000306080001e001c2028801e8019148180216010a00000003061d0013010100018b0200000306018a040200000e00
      (by decide) ⟨58, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block151 : (⟨[⟨3,1,true⟩,⟨5,3,true⟩,⟨17,2,false⟩,⟨23,2,false⟩,⟨31,1,true⟩,⟨37,1,false⟩,⟨71,1,false⟩],149,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 244 0x1b43d1402bb2d01a402019201840d0f00052601dd7c03c9287001b203018a01b71e060f000525017f2601b201c303c608080301010d00053001cd251a466203fa623c03019302a0010c10000d610103d602f67a02c614029756021e070a00000002df02c55d6f02eb2f181702010a00002200092d01029203cc2b01a126100203018d03018d6c1e070e14000a1a0106008103000532010700810300070101084001a7020000030601a6040200006102bd76064e4201380c040a0000000306080001ab266101bc026062010800000001f5024301ea1a6b5519370008150101ba545c01d601a8019401840d080e00100101000100
      (by decide) ⟨74, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightOnceFiveonlycomponent_04Block152 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,2,false⟩,⟨23,2,false⟩,⟨31,1,true⟩,⟨37,1,true⟩,⟨71,1,false⟩],185,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 219 0x1e03a502c5672703f47804026759605f020e12000b01b20101c902029e4a018a028901635b01c3080501c7024d049301ca4306492809080501c5020201c4786f02c601bc02621c3c07020c05060000019602fe5501e829494a180701d20a0000002c0a02dd112d533008040202013f40380403021200000003cf060a0180114f2008040231015c030101107300053e01062f0102c801b304a6020a07018b490800000004a401dc0201be0180131d0804022220115f0804020101011429000c010105040103060803000c010100030601c104010000030600000d00
      (by decide) ⟨92, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block153 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,2,false⟩,⟨23,2,false⟩,⟨31,2,false⟩,⟨37,1,false⟩,⟨71,1,false⟩],185,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 225 0x30609b403cc0389021e0298224b0b030a11000b01c50102a10200061101a004020300063701028d0200053f01028c04020000019705e42c02a1314602a102f86402a004010c00000001ac03d8029105d21020180108290009740101030081000001fb020900052101fa040200001602ac03ca236430018576496c6c6d0c15000c5201fb040100000284028e04ec039a75600c01081200052a01080004b62401d201e35608021b4560164b0c0000002103833301c101e3038b01924701010a2500051001080101091001ef040100000306070005010100030601e1040100000900
      (by decide) ⟨92, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block154 : (⟨[⟨3,1,true⟩,⟨5,3,true⟩,⟨17,2,false⟩,⟨23,2,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨71,1,false⟩],149,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_04Block151 (.nil))
      12 190 0x103008104000601b70101c90203000501c001c804020300090101050401030608005804ff3d0302b4435d060401da01d7020c0000003b08a105111b01cf51482200053b01c239019c03ad01b701e04061080000006001d303e508029d5603981f05010a1f000b450102964f018505993c2b6502a70800000001913001fb42019203ba220c02019002940606010e0000005602ce3402c5038216090601a501a26c370c3a000d11010106008104000f010100030601af0401000000000b00
      (by decide) ⟨74, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block155 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨71,1,false⟩],85,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_04Block150 (.cons rankEightOnceFiveonlycomponent_04Block148 (.cons rankEightOnceFiveonlycomponent_04Block154 (.cons rankEightOnceFiveonlycomponent_04Block153 (.cons rankEightOnceFiveonlycomponent_04Block152 (.nil))))))
      18 291 0x68406820501c5100702018e0202a05f020c000000048401e302fe6902d418019a186e0124000664010501af0103008103000c2301028a07d4028a0289242f1f0601f00c06010c12000c6a01e90100056a01f501c301a17d01a30d0183018e5f0301932904010e000000048502d4019801b91c21476c03020a002800083f0124078a01bc3c2c0195029b02920c0101010c0013000624010107008100000306080900090101092b01df0401000003060700071d01d30401030006110101b9020300050c01b804020300086801019504010000106b01f5111819060e0005260112036b01d679038702822202010a00000001a71701530294018801a10193246d2000081701670192243802c501b101d901bd120a0a10001a010100030675040100000800
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block156 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨71,1,false⟩],73,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_04Block155 (.cons rankEightOnceFiveonlycomponent_04Block147 (.cons rankEightOnceFiveonlycomponent_04Block146 (.nil))))
      18 195 0x1101b50280555404018e26240c0005100103b101ce030248023a53010b0005019b013e09286702f048019c01960601c00190310c12000a01010b23016f01000801a301000002a90d01bb060d41184c080d0e001259013e0204453b01801402023060010c00000002f302950a3001bb1812021c000c3b01075c0301a560781603080a00082e015e01c60180018a019623224b010a0e00080101050401030608030007010108110165020000030664040209000701010003065504010000030600000c00
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block157 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨67,4,true⟩],93,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 48 0xb240100800000010700810800081001710201000077020108001c2f016b020103001a10010306080300140101000100
      (by decide) ⟨46, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block158 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩],69,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_04Block156 (.cons rankEightOnceFiveonlycomponent_04Block144 (.cons rankEightOnceFiveonlycomponent_04Block136 (.cons rankEightOnceFiveonlycomponent_04Block127 (.cons rankEightOnceFiveonlycomponent_04Block118 (.cons rankEightOnceFiveonlycomponent_04Block114 (.cons rankEightOnceFiveonlycomponent_04Block109 (.cons rankEightOnceFiveonlycomponent_04Block107 (.cons rankEightOnceFiveonlycomponent_04Block106 (.nil))))))))))
      25 81 0x10700816d02186d02e101c001a50c019030361218010c056b02031b000c0f0169020100040005040103060703000c260147e5f2b107c3b50700070f010cf3a7c6fb248cb3060300890c001d0101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block159 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨61,2,true⟩],109,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 165 0x2a01ae4501be02cd2101cb09723624130c11000518013b01f60290404a02d406366c6d0a0e0005018b010d3101a10201e701866802f701a80c24070805019d020314000c66010107008104000c4901018f0201c33d1001876030024824250a05018b020300000000681c7b26306b250121000a41012e028903a76301ab090627150f241211020e12000801010910010d0e010504010306080300100101007d020100000600
      (by decide) ⟨54, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightOnceFiveonlycomponent_04Block160 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,1,true⟩,⟨23,2,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨61,2,true⟩],135,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 274 0x306000001ef0600067001ee040200003d02cc6205d64705f04210180501010c15000901a2010b01a801e10401000001da1f01d52103c846028001080000001003e401a3068066661601ab0822000f76010801000501ae010901b801c3020200056101c20402000002f227252201d8155748120c044a7e110101101800052e010901ad03ee02c73b01c71e01906c250f0005450198038e02a502c119173c48110d05020c1000051a01076401030100104e01030601b704010000582a03940b0315307860010a00000002cf01d41501930d064a185a070a2500071b011e6401b2710919018907080b0006160107008103001101010001a30221019c0237470191300c0604321946020e05019d020300001c00
      (by decide) ⟨67, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block161 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨31,1,true⟩,⟨37,1,false⟩,⟨61,2,true⟩],213,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 205 0x57059901a742247003a502cc080d0005210100000e142001f304d402f503c20196413710030c14000e1a0199040103000601900103060803000d4901028b0401000001652004b17101f04f028e0c0402140005590101070081000048720302d801cd236c6c36130a1300066a010500810300100101055901f90401000024029a1b02e26001eb5f010800000001b83202b06502a1232d184b018f01010c25000d1d0103060800020296019202ed08744d0208100009010106110101e1020000030601e004020b00050101000100
      (by decide) ⟨106, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block162 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨61,2,true⟩],167,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_04Block161 (.nil))
      14 209 0x30602000501af01ed0100063e01ec0402000601d7010500810300094c01cd0401000057018d5b06b502837c01bf0192440447020c1700066001020081000002b3020800052201b20402000002a902f704c306010901da01081200107001a104010000581b0187038233391b028e33040a000015000504010306080004e32356520307022c01ee070a001200054701cc02b81502a501970a024201d20606010c110005120102d7019a796e01fe09029802080d00180101000306028d04010000000001d5020000030601d4040200001800
      (by decide) ⟨83, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block163 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,2,false⟩,⟨23,2,false⟩,⟨31,1,true⟩,⟨37,1,false⟩,⟨61,2,true⟩],345,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 205 0x5fa03ad5501916d019f6e48364812010c1100062201e6461402b902a501b801906901d901b60190010c14000f2f0104830200082f0102d33303aa2f5f3502a87a02ab03981603110010019d01050801c70401030006170107350197010006080196040200053f010306080001964b048b5a02876a4a018f01010a1300110101051701f9040100000306010300810000000002f1020000030602f0040200006303b8028402018108773406010a2a0005180103060800431418049902e67a4331760501010c1300160101000100
      (by decide) ⟨172, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block164 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,2,false⟩,⟨23,2,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨61,2,true⟩],167,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_04Block163 (.nil))
      11 268 0x306008003060080000004e10c00061901e0010006280103060200083901048f0200050f01048e04020400052b01d90100062b01d804020005230100801d028a02945603854f0504b60a0101010c13000a3101cf0100063101ce040200005802c101e601db02a8018302a623610b01160013019f0102bb0200060d01ba0402000002b1020800052501b0040200003d02a305c828019a0202c403018d010a15000f7201029f040100004102d73301bb6a021e0281130909010c16000557010800776a3c01029101be6b0501010a00000001992f028c02801e60136a370606010c2200082c01a30299095f01ee01c822604a1006010c00000001070081170013010100030601ef040100000900
      (by decide) ⟨83, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block165 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨61,2,true⟩],109,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_04Block159 (.cons rankEightOnceFiveonlycomponent_04Block160 (.nil)))
      13 224 0x1af0279018f04b41601c76c2e09080501ad020e01e702ee01e60901e14a223007210005550102c9101502db03e63f0401d401d5040a00000002a00c2f01d6060502c301f206010a2200105c019b024e019d4401e6213d026c66070a050197025e6f01db4e183d487824010a05040022000a1601087001076c01086601010700810000000700116b01018702019273061549320192010805018302031300061d010f01a501d86c36240c040236012114071e11300401021417000d2a0179020103000501010504010306080037664f03019a6f410106010a1000100101000100
      (by decide) ⟨54, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block166 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨61,1,false⟩],63,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_04Block165 (.cons rankEightOnceFiveonlycomponent_04Block164 (.cons rankEightOnceFiveonlycomponent_04Block162 (.nil))))
      19 232 0x306008004000501f0010501e70180040604060200040604000306030e000701de010800028701a703cb02ba1001da024060370a0013000b018b01eb0100060f01ea04020300053501c9020200054201c8040200000e028f3c6002c0481201d0082424010c150005130102da03d31202018821093a2c070a0e000d39010a3501030601bd040100001769039e281c7606070800000001ad038118780a1a4801082000080e0107008103000901010001a70233191b0184357e1801080501a30203000000006d02216c050b2518480108056b0203000003060000410201003000050401030607000400
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block167 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨59,2,true⟩],115,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 243 0x801f50102b803e32401b91f660866060c000a35010701d60101af040100005b330302c15f04260c3c2202010c0000004601f3019701cd280901eb171e010a26000a2101fe3002a9018a04022301241432030c0f000547010d70019d02018a019d48120f20018a18720606010c050197023b0184060403051e035f0801020c05040000427a01ab02c91422091b6c6d0a3500074b011803ee063f3e0a6c3612010a0c00063601bf2e04de353101a501d8511b010a0e000801010c26019502010000030607000b0c0105040103060803000a0101000187022550074b0e30180c06041a0e220c0604010212050183020300001e00
      (by decide) ⟨57, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightOnceFiveonlycomponent_04Block168 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,1,true⟩,⟨23,2,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨59,2,true⟩],145,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 313 0x4b4802b704c5018402d31e02ca3602be06010c1300050101095301930401000001ed01b161028604a659093401a4019a6e070c0000000386414a020202ba01c503ef01d8490a0000003201c54906ee061a0503a90203b10a3d000a50010301000a65010281040100006a01cc02c84d02f7049836070800000005943b1f02de018501ef012e5b0701c0010c00000021028242018103ea02a201fc010839000c01af01040100073901e70100063901e6040203000a2401052701d9040100000c0603bd2e01d04a241248130a12000676010700810300056e01cd0100066e01cc040203000901010504010306080001aa67513b01d81513080c060432480c06040102120000003e761502b801c048030190256c29000a160103a403019c3d071e066048190a0d001401010001b3020000030601b2040200000e00
      (by decide) ⟨72, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block169 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨31,1,true⟩,⟨37,1,false⟩,⟨59,2,true⟩],241,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 232 0x2308a502941d0c0479193a2a082201020e11000a2701cf0100062701ce04020000480b018d028c2101b0028e1101010a1400050101071e01bb0100060d01ba0402000002b50700061101b404020300065f0102a3020300056301a2040200000c0730018d039c3e01ea0604026030181601021000000003fb4c03038601b001062600051b01055b01d402b71a02be22044c16401f01010c0f00071c01030608000102008103060a0010460103060281040100002f02a12c1d661901e20260302e030c0000003e04bf500c01e701062300071401019801f101835466010501c1080d000e0101000100
      (by decide) ⟨120, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block170 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨59,2,true⟩],185,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_04Block169 (.nil))
      14 188 0x2ee01e5541802e603e102b81f0d00060185017b01a57b04e102d602dd5302b40d00081601300181029b089f01b4019801ba780c070a11000b0101091001cb0100061001087501039b0401000003060800053601f30100063601f20402000001b202d67b028c2201d20601ba18070a15000547010001000504010306080000000600092001db0100060d01da0402000002d30700061301d204020000050006110102bf020000030602be04020b0005010100030601f1040100000900
      (by decide) ⟨92, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block171 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,2,false⟩,⟨23,2,false⟩,⟨31,1,true⟩,⟨37,1,false⟩,⟨59,2,true⟩],427,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 204 0x3060080000005d7080005080105d604020400065d0102d208ac020401933b061e301c442a06010e1200062701c9066f5f04d601da180e04040201906001be020110150011500104e5020300050e01e4040200055a01064301048f04010400053b01066d0e05e402c701cd3d38010c0006510102a801fb0701eb04e40a275348190a0f00150101051101df040100000306000003d1020000030603d004020000028401c22203b53c406202a1082300051701030608004002fb05596206422e241a0c010c1200140101000100
      (by decide) ⟨213, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block172 : (⟨[⟨3,1,true⟩,⟨5,3,true⟩,⟨17,2,false⟩,⟨23,2,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨59,2,true⟩],277,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      8 200 0x3060080039d0600054701039c0200054701bd7103b54c01bc061002b46006060e00050186011705b33502a9019b5702db2a06010a000011000845010401000c450102ff020300050e01fe0402000003060700073201ef0100055501ac019077364802a043212a01920197018801010e14000710010105008104000d2301d70401000004c86d2c181a02e6027301ad4818010c15000b3401030602a30401000001b901f402120610403b4e5a140006140101f441018a02d9026001a41006070a0f00100101000100
      (by decide) ⟨138, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block173 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨59,2,true⟩],185,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_04Block170 (.nil))
      10 195 0x29d0203000526019c0402000002ac049d02ef02c751153c010812000863010400810300085501028d0401000001ad0201eb161d019d3b1d071806040192365801010112000000320d171501f7661202f3019003a709010c0000001601fa05a6261002413701e40605020c44000f61010306080001ea3f019101d3040f01831f29241e0401020e1700060e0107008103000a320101e30200060d01e20402000001d5020000030601d4040200004501da2e02b9180195731b09010a2000100101000100
      (by decide) ⟨92, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block174 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨59,2,true⟩],115,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_04Block167 (.cons rankEightOnceFiveonlycomponent_04Block168 (.nil)))
      13 248 0x1b602ac01d802f5018f496c0183018b370a000000252251039702e219018401c901860c06010c000000090282233302ea029a3c01b40398520a0000005a02e602d40277029d634008010a00004d000a01a40103008100000500051901c104010000010700810900094001ab020000030601aa0402000002c401bc2b0f01de4201926030010a1b00081d01a30212018601c767480b486c21040a05019d020314000948019102413f0b0d01a56c351408050200000000186b01cc181e02f409029709010a000000002400070e010b0c01050401030608000400081c0101830201850a019c2a420624240f3a0a057f02031400070101000100
      (by decide) ⟨57, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block175 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨59,4,true⟩],115,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 76 0x30603060400051d01b30100061d010080030600800600070101093c019d02010300060b010b1f010801000715010801000a0101080c01030603060400080c01018302010400070101000100
      (by decide) ⟨57, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightOnceFiveonlycomponent_04Block176 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨59,2,true⟩],61,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_04Block174 (.cons rankEightOnceFiveonlycomponent_04Block173 (.cons rankEightOnceFiveonlycomponent_04Block172 (.cons rankEightOnceFiveonlycomponent_04Block171 (.nil)))))
      23 173 0x3060080030600800800067101079d040104000569010601fe02c204fd1303eb51515e620e00071601048a01c0037e02e2018a019702930c010a001200054501c5039502d202c001883e03ae0206010a100013010106110105ed0200051b0105ec0402040005010100030603ab04010000000002950d00050f0102940200060f0101b9020000030601b80402000000007302263a01018c18284401080571020300000306000043020100002a00
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block177 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩],61,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_04Block166 (.cons rankEightOnceFiveonlycomponent_04Block158 (.cons rankEightOnceFiveonlycomponent_04Block157 (.nil))))
      19 71 0x1b10201000006000d27010201000617010a23018003060306010500810900050101070b010187020104000718010306000300050a010306040607000406070900060101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block178 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨31,1,true⟩,⟨37,2,false⟩,⟨53,1,false⟩],173,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 116 0x3060200086a011d01f33d01a201b4040224660401020c1000054f010510010700810300050101084701d30100064701d2040200001b3d7b681d111a1830010a00000016019902b64d03033030300b220201010e24000c010105040103060803000601010001c5020000030601c4040200000e00
      (by decide) ⟨86, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block179 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨31,2,false⟩,⟨37,1,true⟩,⟨53,1,false⟩],209,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 172 0x18f01b90180018520180c60180606010c11000501010c270101ed3367493f74110706042624420501011000000015000606010000000004000861010604950282029d2601a22e0308000000018502b0058b241d34018b3b0f040a00000004f20287132372160e012c00075101174b0101e1020005080101e004020000030603060800030608006102019d02a40804051b0180010a0000002c02c9028d01a3450c2449082d00160101000100
      (by decide) ⟨104, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block180 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨53,1,false⟩],141,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_04Block178 (.cons rankEightOnceFiveonlycomponent_04Block179 (.nil)))
      14 215 0x5fa01b702dc01a31c4801d6010d000a0194010541019f01000641019e040203000501ab010528010601010529018b0401000004b101d80a140448320410030a12000563010000010700810000000002850c0005110102840402040007019001f50100060f01f40402030005018101d1010006018101d004020000160a01a4051e6c0c00083301147045750186596105010a000f4401054f01b704010000018401871d03192106010810000c01010504010306080001ab019f02021004240404010a11001401010001ad020000030601ac040200000e00
      (by decide) ⟨70, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block181 : (⟨[⟨3,1,true⟩,⟨5,3,true⟩,⟨17,1,true⟩,⟨23,2,false⟩,⟨31,2,false⟩,⟨37,1,false⟩,⟨53,1,false⟩],189,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 320 0x4c01d01a84301ac01bf01a93101963c06110005029301060184614001ce02ed1b01b70641019701d90c0000000280099c251801a915020121000a6f011601e6323902f22a72444f01c00a0000000996182c030202018e01d807420a1f00090c0108010105018a01b70401000001de01cd501a1901dd4302a1080000006e03233a02b86f5f02920e2000054f011b02f7131b01ec4801dd0208000d0009019701b30e314e12028e484818790a00000001f9018202ed019102710f40022601940201020e00000001e205da01ad0192029d1e380a48010a360008010109370102990200055f01029804020000018701a70504cb720184090408000000019203b11e03d70190527b0b2a1b03010c27000a2801070081000000000700052301ff0401030007010105040103060803000801010001eb020000030601ea040200000e00
      (by decide) ⟨94, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block182 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,1,true⟩,⟨23,2,false⟩,⟨31,1,true⟩,⟨37,2,false⟩,⟨53,1,false⟩],251,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 237 0x30603060306010508000b3501f50100063501f40402000001a774019b2b1c02d80402195301a11201010e1800070181010801000501bb010901c301d501000601c301d404020000028e01b1701f01896901bb10000526014a01e47602a701ba2313290c010a0e000543010000000005019101a601fa48462e050800000001ec048e01ab293f01bc427210010a000024000a5201050100105201055701c904010000512d028c443626045f61010a110005210106b3212f175c0401d51902110a0000003f2a018604980296030107081c00090d010107008104000f01010002b1020000030602b0040200000e00
      (by decide) ⟨125, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block183 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,1,true⟩,⟨23,2,false⟩,⟨31,2,false⟩,⟨37,1,true⟩,⟨53,1,true⟩],335,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 160 0x306080001ef029301db01b64a018060180402022b132220421e1804020102160000000902ad06d33b7236067101010a30000a78010401000a780102f9020300053801f804020300061e01061a01445601813403c00c0365074824010c0f00091001080002000c3f01030602ed0401000001d81201ff1401a1621d2b18010a0000007a018501f101d101aa690205082600090d010107008104000b0101000100
      (by decide) ⟨167, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightOnceFiveonlycomponent_04Block184 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,1,true⟩,⟨23,2,false⟩,⟨31,2,false⟩,⟨37,2,false⟩,⟨53,1,false⟩],335,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 112 0x306008000000600051301d301000a290104850200050801048404020400050e010601000d3b01f90100063b01092b01ed0100052b018f041203aa740502cc06240804010c001000080601010500810400092001c50401000400050401030608030010010100030603b5040100000900
      (by decide) ⟨167, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block185 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,1,true⟩,⟨23,2,false⟩,⟨31,1,true⟩,⟨37,1,false⟩,⟨53,1,false⟩],251,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_04Block182 (.nil))
      16 136 0x10600810400092601a70100062601a6040200000c02903e02a56001018b23160312000c53010293020300055e01920402000003060700081f010000041802f1018b01bb541504080e0008010107040108000306019b01c60285018a115004019e02010a14000e01010d21010306028b040100001402a42723251e041608010a14000c0101000100
      (by decide) ⟨125, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block186 : (⟨[⟨3,1,true⟩,⟨5,3,true⟩,⟨17,1,true⟩,⟨23,2,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨53,1,false⟩],189,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_04Block181 (.nil))
      13 209 0x801ed0104039c01b002ff5f025002d01e0c02051000055101c406934d0a0e01c001984601b712090f00053c0102c52701b854366f019801ee02010a0f00165601ed040100006202b55f2d260c191830018868010c00000001810e04d31e0303019028247a0c0501010e290007170101c701f17109282d242001930b01020c10000a01010b480101db04010000501a270188018602380f00051e01431201fc1930103b0800092f013c2901c4695b0730190900060e010b585a18111f170208000910010504010306080300100101000100
      (by decide) ⟨94, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block187 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨53,1,false⟩],141,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_04Block180 (.nil))
      15 204 0x1603e0110c04022d093f252c10010e000701ac0102ad6a0180026c3637360a000623011a4801bd2f3b023616087e06010c0e000510010c03b1751b061d02d4150a00050c0105040103060803000e3501bb0100063501ba040200000b6f4529547612020a030f00065b016c6d14335d761308080900080101083201a5020200054601a4040200005f19722e6506390f34150a00000017340b01fc120c030311131d2b23020e230007130101f735480e240c180123250a0c00050101080e010306019d04010600070101000100
      (by decide) ⟨70, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block188 : (⟨[⟨3,1,true⟩,⟨5,3,true⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨31,2,false⟩,⟨37,1,false⟩,⟨53,1,false⟩],261,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 265 0x30603060380048d5401a102ca460201080000006502954f0205fd24326a18010a2100084f010401000a7801057b01b701000501910187019903d0453a493a4848310c00055101df02ae03bc1a4501cf6405080000002a16018601d8110183785802ea030a1e00094e0101c43e1c04f12f3024080201c21020302a360110000000373901a2029a03e66062018e7a170a000000010700812d0008180104890200050801048802000631010a5201051b01d904010300051b010c1701b70100061701b6040200050f010821010395020005230103940402000075018601b001ca4e640e018108001400091301fd0100061301fc040203000701010002e3020000030602e2040200000e00
      (by decide) ⟨130, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block189 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨31,1,true⟩,⟨37,1,true⟩,⟨53,1,true⟩],393,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 116 0x8640102ba03a447082075030404010a00000031039332124f0e621010210a1c00052b0106120118049f02c61101b8020601080c00150101050801db04010000030607000b0c010504010306080300050101061e0103b50200060d01b40402000003a9020000030603a804021000050101000100
      (by decide) ⟨196, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block190 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨31,1,true⟩,⟨37,2,false⟩,⟨53,1,true⟩],543,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 251 0x30661012f05ec03f303a00250040e000c01c8010200810300060101051101e90401030006650105cf0200065401ce040200000189453703bf0419031e0f000666012704ad090702e318601404010a000e00083801080001f101a501af0401c80482404e2e050a12000f7d01058d0200050801058c04020400084901056f01f70401000002f0018e038a2828024101bd110006110102fd02af5a6f01b91f140202010a0e000731013f06ae01d23901a3018b163e02010a00000003060000000001e201f00191160802ca0201c0202020210c000000002e000d250104df020000030604de04020000048c38470220060901d10818000c0101000100
      (by decide) ⟨271, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block191 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨31,1,true⟩,⟨37,1,true⟩,⟨53,1,false⟩],393,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_04Block189 (.nil))
      14 176 0x2a1082202c401c704026018182e030c00000002db0185018401cf3d2b019315420402010c2500052401056301a805ba393858300a0e18240c010c0e000d0101051101cb040100000306000004bb0b00063901ba04020000187657019803d2780f01020711000612014803d801ca100775183c0a030a0d00060101071701048302000508010482040300051b01080100050101051101f1040103000501010003c7020000030603c60402000000001000
      (by decide) ⟨196, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightOnceFiveonlycomponent_04Block192 : (⟨[⟨3,1,true⟩,⟨5,4,true⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨31,2,false⟩,⟨37,1,true⟩,⟨53,1,true⟩],649,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 150 0x2cf4f5f01da5302932018040201c21010580405101500051f0100001706b86d018d2d04146c02c2010a000012000e2a01f504010000611e01a9761b2d01c05a06010a1200063001052c010001000b1e0105e3040100000501ef4b791b019c510f04010a1300092e01030608005c7f01ce4701a00603633028263c06010e0000000189736801d801b401807451082500140101000100
      (by decide) ⟨324, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block193 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨31,2,false⟩,⟨37,1,true⟩,⟨53,1,false⟩],649,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_04Block192 (.nil))
      15 243 0x30602000b1001e7040103000801f2010501c001a90100062301433404b43c03e07302e81c24090a00000011000b7701e50100061a01030602000c01a201057b01c50100065d0104ef404d01a801b00b18100402157d1830160310001500064401048001d2018601ed01842002b8040190181d2704010e160005090101020081040006110107c70200061f01c60100086901051101bd0401030006480107910200050d0107900402000006bf0800062a01be0100062a01080002bb019b01dc01bb4d30019601081000070101051301a90100061301a8040200050b010000000006890200000306068804020f00050101000100
      (by decide) ⟨324, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block194 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨53,1,false⟩],261,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_04Block191 (.cons rankEightOnceFiveonlycomponent_04Block190 (.cons rankEightOnceFiveonlycomponent_04Block193 (.nil))))
      15 247 0x30600001093060005080110920402000006000627010677010eed040104000867010dc502000508010dc40200061b010519018001000617010c9702000508010c96040204000649010a590109b10200050f0109b00402040005018a0189010006018a0188040200060701cd020200051001cc040200057301092b01a904010300050180010601fa03cf018c01df019301c902f20310000a3901084c010681040100002202db03963001ac5c21010e010a00000001070081000003a02a0d04fb793c30310828000b0101061101059f0200051d01059e04020400070c0106049f0401050005010100038902000003060388040200000e00
      (by decide) ⟨130, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block195 : (⟨[⟨3,1,true⟩,⟨5,3,true⟩,⟨17,2,false⟩,⟨23,2,false⟩,⟨31,1,true⟩,⟨37,2,false⟩,⟨53,1,false⟩],495,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 151 0x60201030602000801010577018f0100066f0103010005410106fd020300055a01fc040200006b1d4508018c029501df7f612060210c00000001ae2c4301f23e3a02e00d2300084b015902b103a6421703d1060a00061d01c13202f05a32046011018f010a0d000f2701030606ab04010000030608005903e201976c782801c8010818001401010005fb020000030605fa040200000e00
      (by decide) ⟨247, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block196 : (⟨[⟨3,1,true⟩,⟨5,3,true⟩,⟨17,2,false⟩,⟨23,2,false⟩,⟨31,2,false⟩,⟨37,1,false⟩,⟨53,1,false⟩],495,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 142 0x30604000624010e390119d3040cf902010003060ce904030e00062f01030601d502e874018204d85a0601b008090a0000001500106b010bdd04010400061801028b30490283029c380802d016030a00000012000821010e370109bf020005080109be04020000030603060a000a1e0108ab04010400071401f9040103000d010100030607d9040100000900
      (by decide) ⟨247, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block197 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,2,false⟩,⟨23,2,false⟩,⟨31,1,true⟩,⟨37,1,true⟩,⟨53,1,true⟩],1349,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 197 0x30602000a2a012093020005080120920402040006270100001ac704000508011ac60200096501800100083e0115f9040100000306000013990c0005210113980200054001d602a44c2f05032c3420110a0c00071e0112b50200051f0112b404020400083e0111fd02000a3001108b02000613018a040200050b010306000010c90600053b0110c804020400070e01bf04010300081d0103060e990401000023018301fa0601ac406d0188080016000813010be502000003060be404020b00070101000100
      (by decide) ⟨674, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block198 : (⟨[⟨3,1,true⟩,⟨5,3,true⟩,⟨17,2,false⟩,⟨23,2,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨53,1,false⟩],495,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_04Block196 (.cons rankEightOnceFiveonlycomponent_04Block195 (.nil)))
      11 141 0x30601ed0a344d03a6019b01b510020710000646010c200105a304010400071601f3040100000306080800090101052501d5040100005301bc4b01b12d02b202a63040010a00000003061900052501bb0100062501ba0402000002d2206e01ad68292714240404010c140009210104a30200060d01a204020000048302000003060482040210000b0101000100
      (by decide) ⟨247, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block199 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨53,1,false⟩],261,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_04Block194 (.cons rankEightOnceFiveonlycomponent_04Block188 (.nil)))
      13 104 0x570010860018304010300093c01e904010300073201d50401030006210102c1020300052101c0040200005a3d6b0e6e4e0c01a80a0c02010c1300060101071801029f04010000262964400c72142e221f0a1100070e010b0c010504010306080300120101000100
      (by decide) ⟨130, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightOnceFiveonlycomponent_04Block200 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨53,1,false⟩],141,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_04Block187 (.cons rankEightOnceFiveonlycomponent_04Block186 (.cons rankEightOnceFiveonlycomponent_04Block185 (.cons rankEightOnceFiveonlycomponent_04Block184 (.cons rankEightOnceFiveonlycomponent_04Block183 (.nil))))))
      19 168 0x306030660018a02fd018201c401c35d018a05020a150005019801000004af6204b101ab02830201b43c06021c0606010e000000001a0009320100000200076b01a3010005080103a204020400061d01566001cb019201e507246c243c53020c0000000104008100000306081c00070101071101fb010006110109200102cf0200050f0102ce0200060f0101fb020300050c01fa0402030005010100030601bd0401000000000b00
      (by decide) ⟨70, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block201 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨53,1,false⟩],55,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_04Block200 (.cons rankEightOnceFiveonlycomponent_04Block199 (.cons rankEightOnceFiveonlycomponent_04Block198 (.cons rankEightOnceFiveonlycomponent_04Block197 (.nil)))))
      20 182 0x80a010a5d0101fcdb02040005019d01fcda047eb70500052b017ead0404000006000601900103065bcb04000a4001399f0200051701399e041cd705000540011ccf0404000026f1080005080126f0040300063a010600000000050008380113f3040100000600062a010ac502000519010ac40405a5020100030605a204040e00051101ef010005280103ee04020400080c01028504010400050101000306018d04010000030600004b02000003064a040200001800
      (by decide) ⟨27, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block202 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨31,1,true⟩,⟨37,2,false⟩,⟨47,1,false⟩],291,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 156 0x7401f27a0202e201f00e20326030010c0000000583371101d2040224241410170e0c000000038401e744018f02d0276109080000003500093f01082901f70100064101f6040200053901071601e904010000030607000a4601051d01b304010004000c2a01061e0193020000030603920402000024018e5456574c33305d040a000000001c0005040103060803000a010100030602ed040100000900
      (by decide) ⟨145, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block203 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨31,2,false⟩,⟨37,2,false⟩,⟨47,1,false⟩],409,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 234 0x3060306000007c7080005080107c60200071701060100061701068702000508010686040300056f01010500810400095201cd0100055201b2018e670f3b10029e320927500e02010e0000000182039f018a136b473d0d0800000002c801ea03c002885e290f0f03010a32000b0e010a7901051101bd040100000306000005a50b0005770105a4040204000a3f0103060800590801df4101d6263310566a40010c00000003db062c4a492c6401bb02ea1c0a00000003a2028c2e01a91064143c38050a35000b1801029501b002bc151002d34c01080d001401010004c1020000030604c0040200000e00
      (by decide) ⟨204, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block204 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨31,2,false⟩,⟨37,1,false⟩,⟨47,1,false⟩],291,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_04Block203 (.nil))
      15 185 0x395b02c2744d01c927019060010a00000001f45f03fd018b4501b91503d30800002100061001070081000400073f0103060200064d010a500104cf020300050e01ce01000c5d0104bd04010000394c3302cb0601a169041000085d010902e5370c6001c0612538030a0d00050c010106008104000743010e3f01f30401000003d5020800050e01d40402000003060700072401c9040100002401df1b2a3c24019001081000050e010801000a01010003060399040100000900
      (by decide) ⟨145, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block205 : (⟨[⟨3,1,true⟩,⟨5,3,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨47,1,false⟩],211,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 219 0x18001fd01e71b5104019a56080d00077901010602000a1601054901850401000001050081000a000a6101cd0100066101cc0402000001d20216363024060402092701840605010110000000001c000a6201b1010006019701081c0129601d1324060303304c1b1f09020e0f000b2e010a5f01028d0203000527018c0402000003cb2a01985701ae4c3e0d1000050c010504010306080300093501029704010400092901f90401000020111b012c1a2e490800000001be36400e2e3a0a01081b00050101061201030601e904010000030600800c00050101000100
      (by decide) ⟨105, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block206 : (⟨[⟨3,1,true⟩,⟨5,3,true⟩,⟨17,1,true⟩,⟨23,2,false⟩,⟨31,2,false⟩,⟨37,2,false⟩,⟨47,1,false⟩],523,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 166 0x602010306281a04a103a9019344018c0294181000063d0111019c010a9f04010000030603060a0009018a01f70401000001ee5d33019102816f4001b5019b13000715013e30029801f001c53a01854101c0010a10000758013103b101c202eb545a26400180410a000011000f360106d5020300053101d4040200002d6b3b5601fc01e4066c40019203040c0000170005040103060803000e010100030606bd040100000900
      (by decide) ⟨261, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block207 : (⟨[⟨3,1,true⟩,⟨5,3,true⟩,⟨17,1,true⟩,⟨23,2,false⟩,⟨31,1,true⟩,⟨37,1,false⟩,⟨47,1,false⟩],343,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 158 0x1820a55671e01a801c001c501b503870a00000001d90494018001f82b1402b7132100087101010600810400092f01cf0401030006510167028c7a4901933902d220018201c040010c12000801010b580104b50401000003d50800061101d40100091101c5020200051a01c4040203000d2e010920010393040100000513634a3804020d251d2f0301010e150008010105040103060803000a0101000100
      (by decide) ⟨171, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightOnceFiveonlycomponent_04Block208 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,1,true⟩,⟨23,2,false⟩,⟨31,1,true⟩,⟨37,1,true⟩,⟨47,1,false⟩],609,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 217 0x30603060400060a01098304010400073e01ed040100006301d302fb010123680198018601c30a15000721010a370108e10200062501e00100061d01097501a30401000006fd020800051601fc040203000560010e3701c10401000004c36112019d1906020230103c050c00000001d401a20757018531030902010a000027000f5801069b04010400051901fd0100061901fc04020300081b0108010005100105ed020300050e01ec040203000a220105d104010000018b7e7d076c20371e01db190a1300050101080e01030604ff04010600070101000100
      (by decide) ⟨304, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block209 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,1,true⟩,⟨23,2,false⟩,⟨31,1,true⟩,⟨37,1,false⟩,⟨47,1,false⟩],609,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_04Block208 (.nil))
      13 184 0x3060000030621c30410e9020100030610e104031400065101030602000827010ffd02000508010ffc020006280104ba01ae01ca01e0018b7302780b6e0f000a66010ea702000508010ea60402000006000810010d890200063101030600000400051101db0100084f010cc102000508010cc004020000030608000824010b0100052e01030601d46501bd6901d27a0201e40a030a11000d1c01099304010400071201c7040103000b010100030608b10401000000000b00
      (by decide) ⟨304, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block210 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,1,true⟩,⟨23,2,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨47,1,false⟩],343,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_04Block209 (.nil))
      18 184 0x200062201030602000c01a40128c90414b105000501a40114a40403040008650119010006730119fa0200063f0102e603e449071f01900201080c00070101050f01db04010000000018c7090005110118c6020008450117e5020005080117e404020000060006150114cb020005080114ca040300051901030602000a21010e83040100000cfb020900051401fa040203000801010816010ca50406930201000306069204030e0005010100030604e1040100000900
      (by decide) ⟨171, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block211 : (⟨[⟨3,1,true⟩,⟨5,3,true⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨31,1,true⟩,⟨37,1,false⟩,⟨47,1,false⟩],679,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 239 0x3063dfd04000521013dfc041eff05000521011efe020006210108018e011801000601c20118cc040cab02010003060ca604040e00066f010e9b0200060d019a040200000e810700051b010e80040204000a5b010ddd040100000ac50800061301c404020300083a010aa30200056c010aa20402000002b802aa220304240803811100064801028d3503e3682046245640210a0d000710010a0101070e01bb040100000306070006420109ab040100000602cb1e1f01ea2365010811000b240107cd020000030607cc040200002a01d72e22020a70061e030a0000001c00080e010306068d04010600070101000100
      (by decide) ⟨339, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block212 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨47,1,false⟩],211,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_04Block205 (.cons rankEightOnceFiveonlycomponent_04Block204 (.cons rankEightOnceFiveonlycomponent_04Block202 (.cons rankEightOnceFiveonlycomponent_04Block210 (.cons rankEightOnceFiveonlycomponent_04Block207 (.cons rankEightOnceFiveonlycomponent_04Block206 (.nil)))))))
      15 227 0x306030600000600091f01cd0401000005b7020800051201b604020000010700810900086a0105a704010000101c0721018901ad01b301eb04010a15000a2801a10100062801a004020000173e01d0500e141e20400e12010c13000d7c01048b0200051101048a04020400077b01d70100063501d60100077b0105040103060800010600810306080b000e4001eb04010300054601cd0100064601cc040200006627027750290602080e00051d0100006522018f10100d030708020a0e000b0101051501b9040100000000070006110102a3020000030602a204020b00050101000100
      (by decide) ⟨105, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block213 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨47,1,false⟩],49,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_04Block212 (.cons rankEightOnceFiveonlycomponent_04Block211 (.nil)))
      20 212 0xe01010c01b20128ff0414c9050005240114bf040304000a0a010a01900102f2bb0401b9a7070005740101b99d03000601a1010306000020c5060005230120c40402000025330194621a0265018b18190a13000932011df302000511011df20200081e011cd50200050d011cd404020000128d0800051501128c040204000a1f0110eb020005480110ea0408bf0500051a0108b5040400000000080008160105a70402db050005150102d30403040005010100030601d3046b02010003066904030000030600005b02000003065a040200002000
      (by decide) ⟨24, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block214 : (⟨[⟨3,1,true⟩,⟨5,3,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨31,2,false⟩,⟨37,2,false⟩,⟨43,1,false⟩],559,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 144 0x30603060400085c010f870200080e01051501d704010000030607000635010e970200057d010e96040200002301ed40724701c302142e407e030c150005130101870449345132019501e704010a0e000d0101054401bb04010300062401030608007a01d7301564410181010e00060f0128130f02b060202e03080a0014010100079f0200000306079e040200000e00
      (by decide) ⟨279, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block215 : (⟨[⟨3,1,true⟩,⟨5,3,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨31,1,true⟩,⟨37,1,false⟩,⟨43,1,false⟩],357,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 176 0x20185b054201bb06160201c10a000000232002862e0a0c1a01c108000000402c4471206e1654030128000d49010901850101b301f44e1002423816072a0a0000005d24039106065b01b40123011c000a170102ae0e1261029f01bd032519030a0e000e0101091e010581040100004b14220722031d7408000011000e2801df040100003c01c3602101b9533b0c0c010a000000001600050401030608000400060c01030603b904010600050101000100
      (by decide) ⟨178, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightOnceFiveonlycomponent_04Block216 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨31,1,true⟩,⟨37,2,false⟩,⟨43,1,false⟩],659,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 280 0x61f0102e8ad0300051e0102e8ac0401b497070005510101b496040405000626011e9d0200050190011e9c0402000001dc01bb02a624130b3c3c3c111a120c16000708010810011db702000601c6010867011c91040e8902010003060e88040300000501c5019f1075462520201e02010c000000049401a718181601b2600b35292f00084a016a019604010d32011f010419030c0e0005090101050081040006110110d3020300050c01d2040200000500064f0110a50401000003c9019f28420b0b100202010a0000001600071101ff0100061101fe04020300062c010fd502000508010fd404030005090100000e9b0400051d010e9a040200000600051301f7040103000701010009d9020000030609d8040200000e00
      (by decide) ⟨329, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block217 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨31,1,true⟩,⟨37,1,false⟩,⟨43,1,false⟩],659,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_04Block216 (.nil))
      14 184 0x10600810bef0600062201ee040200001c7d0201a41a0d0e48080f000b68010bd30200060d01d2040200000bd7020800050e01d6040203000a2c010bbb020006018901061e010ad504010000106a13723660084020120e010c00000000170009430101fa1f2a01961305024020210a0d000c0101092d0107f304010000018727252c1503181a240b0a00001400080c01050401030608000400090c01bb040103000612010306069904010000030600800c00050101000100
      (by decide) ⟨329, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block218 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨43,1,false⟩],357,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_04Block217 (.nil))
      18 179 0x63f0106130130fb020005080130fa040204000853012e810200052e012e800402000035028a1d151c08026008010a1200050101082101298f04010000000028d70a0005080128d60402040005120180010008580126cf0401000003060800064a011ee9040fb505000534010fb404030000030608090005100110b1020005150110b00402000000000800061b010fab02000003060faa0407d7020100030607d5040415000501010003060593040100000900
      (by decide) ⟨178, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block219 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨17,1,true⟩,⟨23,2,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨43,1,false⟩],357,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 233 0x400060c0103062bc10401000003060a00070e01ff040103000a1e0127a7040100007e01d16001bd6c740203080012000c10011ea1020005019f0109018f011c95040e9305000501a6010e8a04030000030603060a00066b0115950401000014d70800061101d60100081e0114bf0200050d0114be0402000011bb080005110111ba04020400063d0110ff020005500110fe04771708145d4b1f5204190a050100030608bf04040000043b019201811f019c0c01e101150a2800080a01070d01030608cb040106000b01010007f5020000030607f40403fd020100030603fa040400001800
      (by decide) ⟨178, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block220 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨43,1,false⟩],45,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_04Block219 (.cons rankEightOnceFiveonlycomponent_04Block218 (.cons rankEightOnceFiveonlycomponent_04Block215 (.cons rankEightOnceFiveonlycomponent_04Block214 (.nil)))))
      18 162 0x2d03af16018e1006126b6f510e000c2201052501ad040100003235018a02394b70018c04310a12000b3f01069902000541010698040200005502407e17050105293810000610013c4a06720352033660310a000000000f000504010306080004000c170104af0200052c0104ae040204000b010100030602e50401b3080005180101b204030000030600006d02000003066c043b020100030636040400001d00
      (by decide) ⟨22, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block221 : (⟨[⟨3,1,true⟩,⟨5,3,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨41,1,false⟩],593,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 209 0x306030606000846017087040104000a500158dd02000801c5014cb902000517014cb80426a70500052701269c040400000c8308000535010c82040204000c018d010bb90405dd050005360105dc04030400054301000100050d01cb0401000014a9070005110114a804020400062e0113cd020005170113cc0409eb020100030609e60404000008931200050801089204020000030600800a00092e01fd04010000151a584c6c06222020210a1000050c01617434420603060700070101080e010306078504010600070101000100
      (by decide) ⟨296, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block222 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩],43,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_04Block220 (.cons rankEightOnceFiveonlycomponent_04Block213 (.cons rankEightOnceFiveonlycomponent_04Block201 (.cons rankEightOnceFiveonlycomponent_04Block177 (.cons rankEightOnceFiveonlycomponent_04Block176 (.cons rankEightOnceFiveonlycomponent_04Block175 (.nil)))))))
      24 65 0x30600800400073f01029502000639010c01010a1b018003060080050008270101b902010400071b010306000043020100080009040103060703000e0101000100
      (by decide) ⟨21, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_04Block223 (hcut02 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩],43,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩],39,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons hcut02 (.cons rankEightOnceFiveonlycomponent_04Block105 (.cons rankEightOnceFiveonlycomponent_04Block87 (.cons rankEightOnceFiveonlycomponent_04Block86 (.cons rankEightOnceFiveonlycomponent_04Block85 (.cons rankEightOnceFiveonlycomponent_04Block84 (.cons rankEightOnceFiveonlycomponent_04Block82 (.cons rankEightOnceFiveonlycomponent_04Block81 (.nil)))))))))
      25 163 0x6020103060106008106000c6c0106bb0401000004fb03a7240c7d01a97336050d13000a450105d5020300051001d40402030006100106380105ad040100000105008104fd020d00052701fc040200006e4d7b019501fe011f01c260010a13000b0101081f0104dd040100000600071101c1020000030603c004020a00090c01f7040100000500060e01018904010000030600000000030649040111000b0101000100
      (by decide) ⟨19, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem rankEightOnceFiveonlycomponent_04Block224 (hcut01 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩],33,4⟩ : Box).ClosedBelow (10 ^ 21)) (hcut02 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩],43,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩],31,4⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons hcut01 (.cons (rankEightOnceFiveonlycomponent_04Block223 hcut02) (.cons rankEightOnceFiveonlycomponent_04Block222 (.cons rankEightOnceFiveonlycomponent_04Block221 (.nil)))))
    26 161 0xa0101050f01d304010000000057a10900050f0157a00200060f0155a70200050f0155a60200060f014cdd0200052b014cdc040200000600065401338704190400061f0119c302000c5b01138d0200051d01138c0409c70500051d0109c604040400083c0104d1020000030604d00402b3020100030602a80404000003060000000003067b04340d200e0e02200e02010a05010003063d040334000b0101000100
    (by decide) ⟨15, rfl⟩ (by decide +kernel)

theorem rankEightOnceFiveonlycomponent_04_closed (hcut01 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩],33,4⟩ : Box).ClosedBelow (10 ^ 21)) (hcut02 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩],43,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩],31,4⟩ : Box).ClosedBelow (10 ^ 21) :=
  (rankEightOnceFiveonlycomponent_04Block224 hcut01 hcut02)

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H2_R1_H4_R1_H1_R1.H1 := by
  change (rawFangClosedBelow [(3, 1, true), (5, 2, false), (17, 1, false), (23, 1, false)] 33 4 (10 ^ 21) ∧
    rawFangClosedBelow [(3, 1, true), (5, 2, false), (17, 1, false), (23, 1, false), (31, 1, false)] 43 3 (10 ^ 21)) → rawFangClosedBelow [(3, 1, true), (5, 2, false), (17, 1, false), (23, 1, false)] 31 4 (10 ^ 21)
  intro hcuts
  rcases hcuts with ⟨hraw01, hraw02⟩
  have hcut01 := box_closedBelow_iff_raw.mpr hraw01
  have hcut02 := box_closedBelow_iff_raw.mpr hraw02
  exact box_closedBelow_iff_raw.mp (rankEightOnceFiveonlycomponent_04_closed hcut01 hcut02)
