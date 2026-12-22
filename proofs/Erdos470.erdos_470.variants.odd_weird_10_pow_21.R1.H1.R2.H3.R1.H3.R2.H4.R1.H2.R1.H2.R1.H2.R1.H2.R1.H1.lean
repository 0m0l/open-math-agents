import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
  private theorem rankEightThird13component_61Block0 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨43,1,false⟩],151,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 1437 0x3bdded50792868702b0d7ad033ec308e0030300890289ca97f2c37ab5f388f70296a886e89f018793e1fed3029cd6fea38d018dc2d9b9c102a9b4ed98e9019aa0c8af9d02c2f0cb84a101b3dca69ad502cfceb9f9fd01c0ba9590b102d5fdb1b4eb01c6e98ccb9f02e2dba0aac701d3c6fbc0fb02e98a97e5b501d9f5f2fbe902efb98fa0a3132a950798030200890fb4908b0de5a4f90204dcb31b9d030300890182b9c7c0ad0187b983fea10191b7fcfa890196b7b9b7fd01afb4e7edc101b4b4a4abb501beb39da79d01c3b2d9e5915783cfff9b5c838cbd8f668285b8f76b81c1f6eb0183fef0acaf0188feaceaa30192fda5e68b0197fce2a3ff17e0fcf705979dbaeb0f9696b6d31495d2f4c72d9381aa8b3292bde7ff3c91b6e3e74190f3a1db01b2bfb9c5c501b7bef683b901c1bdeeffa101c6bdabbd9501dd89e8f906dcc6a6ed10dbbfa2d515dafbe0c9018789c284b3018c88fec2a7019687f7be8f019b87b3fc832ed8aa968d33d7e6d48101a586acf7eb270e959a2f9402fe0010039a016fcf069bfcd50289a9c70339f508cb0303008956a4ba92c902f3e5d0dbf517bdf1ccad02b4ff8895d901ddf590b1e72fe1a0ea83019f8ec7ebcb03bccfdeb4f721c1b6df9302bf82cda8bf03aeaff4aa8702809c84e2a301a9928cfeb103c6d3a3c7dd6aabc4b8950387ecdb81c102b0e2e39dcf0182cef3d5eb2bc4fbf1f913278807860302008918aec2cacb088fc0ee990201bad10fb5030300897ccf8de2a10287aba8ca8b0204aff41ad901ad000605ea0106eaaea7c705fea684a304a695bddb03ba8d9ab701dcfbb3f3e301dc8fabd0bf01dab79b89f701d9cb92e6d36aa6a6d09169ba9eaced67e28de6a566f685c38162d9dc92cd61edd3efa96095c3a8e15fa9bb85bd53c0c797c552d4bef4a150fcaeadd95090a68ab54bf3fcda814b87f4b6dd49afe3f09548c3dbccf101b6fcbfc08f01b690b79ceb01b4b8a6d6a301b3cc9eb2ff01afaff582cb01aec3ecdfa701acebdc98df01abffd3f5bb3cdae7def93beedfbbd53a96cef58d39aac6d1e901a7e3aac58701a6f7a2a1e337d2b68ba1270d8fdc2e9f01d7000604fc010b048b01af86f1019c8b8fcd27d5f5c501c2b1fea174a3d2ed028effdbc9019acac1c102b5a6ca9d02da8ceae54afbc8810380b3d9b971a2b6d523948ba101bdf093fd49baf9f501e49782d15cceb19f01f7aab9fb0182f59ff3029dd1a8cf01cfc2fd9b02ea9f85f701f5e9ebef0390c5f4cb0bbee9d301a69af2af31e5d8a701ccc1e1837eb3b5cf02998fbeab01a4daa4a302bfb6acff02938d85fb03fbe39702b9b3f4cf2aa2d1eb038681d1f776f0af9302bb958b019d979de701c1fdbeaf02dcd9c78b01e8a4ad83038380b5df02b4f28aab25e0e7c702db98f8ff4c87d69b02eeacb0a95f9b8dc50394d39efd0185c1fc9937b3d0e501d28fd9c15ddabfb901f8b6c895029d9ce8dd0e8bc5f902c3c3d7b134b2b4cd039091b4d901818091f50ccaf7ed01a7a780c91fdeaf9701babab7f346859deb01e0e1a6c70192d2fb9302adaf83ef01b8f9e9e702d3d5f2c301cc8da19102e6e9a9ed01f2b48fe5038d9098c10285c7c78f03a0a3cfeb0298dafeb94f36b908b60302008923fecfc3f702e792afb8db339b91c2e302f6aef1b7c73ae9b2c29902fdfd92b6fd4a85f4c185038d99d4b5e968bef8bedd03abd2d8b3c177dbbabdc903baef9ab2ad7fa9dbbcff03c2bdbbb1e3018ec69dbbeb03d1d9fdb0cf019694bebba103d9a89eb085019de2dfbad71324dc06f60302008912cdb09d17c1cf9f020cab912db1030300890480000671010000000300050801056701000081030306002fdde0f122c2d4ed088cbce52ee8eea10e9fc9bf0184bdbb1ac5e2f30daad6ef339295db25f789d70bc0f1cf329da38b11d3fea904b8f2a51dfa97dd10df8bd9248da4b716f298b32aa0b191132de00885030200895c00060e0103030600010400810800170101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block1 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨43,1,false⟩],129,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_61Block0 (.nil))
      13 1111 0x1f09e8102add4cb0252cb09b3030300890d8ee5f702919bfb0691e6e3158ffbc702d3a79911d1bbfd15d286e50ad4bce907d888bd16d69da15b89a90fd99e8d1798a8bf0c9adec3109ba9ab059ddfaf0cdce9e101df9fe5099eaa971337d907dc030200890b9bf7df1586bcb502069eb11d9d0303008917b5e48af901b0b7dffafd2780b7c7c501c082b3b7c94695dec0dd01ba8aa78155e0b1fda91184dde3cd5dc5dbdbcf18ea87c1f36d90af989b28b4dafebf018ca5d691b347ca81f7d7019bf0a9cdff5794d5b4a30c87faf39b01a589f6e39f1bd2ceafe701b4d4ca9feb3ae7f5a8ff01d3e9f199834ab2c8e5cb05d6f4cbef5297f2c3f10dbc9eaa9561e2c680bd1d86f1e6e10180f7ecf9d53c9c98dff90190c2c0b6a14be6ec9cc50198a7ea94c753cc95faeb01a7f2bdd1936396e9b7b701afd7e7afb96afc9395dd01b7bd918ddf2712db9332d002cd001103c0019090b7f90281c0fdf302a7a6bff10305e7a91c9a1400063a013fd494c7159c86ed0203f5a71794030300890fafbacb9715bebbf49d0201a4c60da203030089028ee0eecba50101a8b4ac0197f20303008938000805b6015fb2db0193d091024deb09980c0005039f01b6c5dd0a809ae91793c58102cab19d05ef9be30cb8f0ef19cc9b87058387a30ae0c7ef11aa9cfb03aadea309f4b3af0d999df513e2f38105e3b4a90cad89b50fd1f3fb169bc98719c0b3cd1334bf07c60302008907908bd50b83f8e70205f0b71c61000502870136e1e5e4d34e89b7a4ff7cd8daa5d7019480abe6832ae8f39dff4290c4deab70dfe7df83018887b99faf0193dba1ffc501ab82f3bff101d9d296c0c9139c97f7950187e2afb8f1019f8a80f99d01cdd9a3f9f507a3a5b0c16ff0caabc90187989bebf501b5e7beeccd01cd8f90acf963f7d7e4f57b9fa9a5a101a9eecca5f901c1969de6a501ccea86c6bb06b487fd873583aafddf4caafcbe8b01c0f193ffe701d898e5c093298ab8b78b40b289f7b74c85f2d7cd63adc497f90191fce798d101a9a4b8d8fd01b4f8a1b99301cc9ff2f9bf01d7f3dbd9d52711d1a631c101de000e02c701030301c5b8f9b301aac688e1028aa898eb0305bcc51bca170006140127bff2a524fc87cf0203d8ba16d3030310000a028e01030306000192f6e701aef0850241f008e80303008903031492ca890fafb8a30204fced1bb40303008927f7f182df04e8faeefb019ca8ded1937999e8bdaf01a7ace9e49b01849df3d0b73e8087a8ef1af191958b09a9d68b9901c3f8b081957ddac3d9cd5acbcdc5e90188deceecd565cfd8d8f11fb1ecb1a901da80c6a7a501a9eaf0a5ed0186dbfa928940be8deac11daf97d6dd4bc298fdc928b3a2e9e501bff386cbfd019ce490b899018b9cd5aea7688ddf9ac321eff2f2fb01dcbecce8f72cf3fe868309e587f29f01a1a4ebd4b77e95f5c0d36ccebab6e149bfc4a2fd03a1d7fbb501bdf0b1f1b101aca8f6e7bf01899a80d3db77d2c5c9e9270ef6c82fbc03020089028600060e0103030000010400810800110101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block2 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨43,1,false⟩],111,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_61Block1 (.nil))
      10 692 0x30348dab8973dd7e99327d2cb8b1ccffc8748998c933d96bd8f27919f871c8ed08316cda8c10bcad9bd589bd6d54d9987d1168bfcbd0b89adb957daaad14cd7dbcd1589a4b50a86d5b156d7d2c94bd583c514c7f8b109c5a9ad5696a6c54b93d7c145d2afff3acfe0fb24cac2f319c7f3ef459183fb3a8eb4f7248996ef1986c7eb13c5a0a908c2d1a55593cebd4a90ffb944cfd7f739cd88f3348be1b12764910a8f01a3000802990110d0de850145d408a80303008903a1d08f12b384c50202cce81295030300890195cba1b78d028fd4d9e6af0207e6b81fbc31000802bd0124fb90befb1095ab9be701c4a7b0df9f01afc1cbbc8b47c4d18ca732deebe9930993a1a2eb01d28b8c89b758e9b1b2fd4483cc8fe91ab881c9c105d29ca6ad7bb2f280a966cd8cdd953d81c296ed289bdcf3d901c0c5f39b8101abe08df7ed018294c3b1c56daede8eb105b1e3decd01cea9cec59901a4de83fef1018ff89edbdd16d6c485a301f0dee28f01b682e4a5c701a19cff82b339a084d2cf24ba9fafbb01d8cca4f2f301c3e6bfcfdf4ac4e4f9a535deffd6910c93b58fe901d58b9ff6b55be9c59ffb4783dffce701abbfd5b08d2717b3a836c1030201da000e01b10164adb49b01f2f5a7a950fcb7e30307a1ca1eaf1300063a014680e2f517aaf6a70204f2f618f8030300890885c2a4ef02d7968ca50201eec80fb103030089049cd5f682df0101d2cdea01a3c534000c01a80101c5eb9d03849fdf03c3dbf503598c09c6030300893ff7bddb2ebeecc9023c8b07eb03030089098f8de30bd8f9c10206dd9f1dd80303008960afca98e9208fee88a3021497df33b648000a5401030300000303030301aea997e5853a8ddda1d713af9f8b9d0306a1ed1cd21e00082c012186befb22e8f6c102049ce417c30303008912adbeeed1068f94fa9b0201b5d5d9019aa20303008928000d0101000100
      (by decide) ⟨55, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block3 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨43,1,false⟩],91,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_61Block2 (.nil))
      19 986 0x1ca9e79b09b8cd890203978c11f60e000c03bd0101c7b3d701988a950261980ada0d0006330105e7dbe1014bc708e50900051501ffd2acabb707e3a0bed49d0203b501f40303008906ddcaa7930102d996139c1f00081a01029df992cff902bd8ed4eed302088bc321a51200080293015388ae988f01d5bce08d8b1eeaa3e3c301a19ed5d8bf01948bdf848b38e2c0efa75fedd4cfbf04c4b6badb01b4cdb7ba8959a499a5a50180afad85bd25868ef0d917f3989ca5019aa7ca91a101c1b2ddf1b96689bfdcd50199f9f9f49d3ed0dbdfb965dbefbfd10ab2d1aaed01dafdaae0997fd48ccbb501a6dfa0abcd4bb68296e91de1b38cb701a095e581b301c7a0f8e1cb6bf7dacce75ee4e3f8b303bbc5e3cf2ac6d9c3e701acfb8bb8e37fa6bcaeb123fd9e99cd4b88b1f9e501cdbce3eee1019fe894e4af44bef6cfcb16eaa7c5992719b0ee39d401d8001004cf010000049ddbdac6e5011de904f30d00065a013fecc3ccdf318d8a8e95020a82ae208f1000082c012de6c2913eefd98b0206e0ec1ab00303008914b48ee4e30efe83e4c10202a2c4be01acfe24000a04c0010ef7b59b4b9ceebd0202d4e710f00303008903030600160006060105040103060003c9fad703add0e5018f9af7036b890aa7030300890b88f4b512cfc6d921dceba129a3bdc50e8fac8915d5fead24e3a2f52ca9f5990fd2c7f317999a9726a6bedf2ded918312d8ffc71a9fd1eb29acf6b330f3c8d718e5eeef20acc1932fb9e5db3780b7ff1beca6c323b2f8e732c09daf3a86efd31dafc2ad24f694d13483b9993bca8bbd20b5fa8127fccca53789f0ed3ed0c39121f995eb29bfe88f38cd8cd74093defb23bcb1d52b8383f90eabd6d327489b08bb0302008903030fbbf9cf9b0ccc8cacc90202d98312c00303008901d3000501fa01b9fefaa8910193aaa8e2db02088b89208511000802ac01229ffe81d72184aabaf31ecd83adab1db1afe6c717a78e84d3168bbabdef13d493b0a712b8bfe9c30180d9be8b817fbdeac49d7d86c3b6d57beaefeff175e0ce8dfd74c4fac799728dd3b9d170f1fff2ed5feeee93f55ed39acd915c9bf3bfc95b809ff8e554f5fe96f153daaad08d51a383c2c55087affbe101bea8ae9d9f01bd8cdad6bb01bad5b3c8f301b9b9e0828f01b3afbea09b01b293ead9b701afdcc3cbef01aec0f0858b3f849e9ce93de8cad6853bb1a3c8bd3a95d081d901a8b6cea39701a79afadcb337dea8f4912718a19d37c0030201d6000a50010303000003030280e7fda702a788eaad62adce8f0308bb8b1ef61a00062a0131d2d3e14093defb0205daba19b20303008912f4b3a3eb16d5b9bcb90201f5b1ca01a6c2030300892800150101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block4 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨43,1,false⟩],83,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 234 0x7884ff9fc57ddfadecd729f58fa49d030ee4fb24a315000e019101008003030605000504010601890114deac8b0167c509840900062c0124f893ea9d811d9ef5e7b7ab1ad6c19195b903328306a40303008902f4ae80d90122e49f3ba226000801870109aadd80c79d038e9f8097df020baadd21ea12000824010c730133e6d4acad24dfe7f2ef0209c5a61f8503030089140006040106000200050101030700030305000844012cc78689aed93ab2d58292f313bbc780dbd103268b05c40303008906d8dad99d0bb6dd8fdf021e878a37d1030300892f00060d01010400810303060700100101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block5 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨43,1,false⟩,⟨79,1,false⟩],85,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 257 0x50c01090183010303040300062d010600810300052501d301000625010080512a233f0403391a0c0a01f6026c010e12000b480101ad020104000a5b01000001ab0201000001b5027201a72001ce02180b0b020f231501010e0502000002a2091f2730150201d2121101010c2f00060c010b150108000105008106000c010105040103030700029e9b9d5fb3df0184c2d50374d209cc0303008903031a97b7a7bf1eaef6dd950a8fd29f87032797e83ef42f0008480103030a85a3fae908a1f696a3021ab6e133d51200062e0107d4bbd4ed07fba2a5cf020eb1a0268e0303008904b4c7bda9a304ecfbbfcde10208f0b2e202d2e4030300892c000f0101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block6 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨43,1,false⟩,⟨73,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 132 0x3030303040003032b5930020182634c3401010a1400050801080100051901030304000000497f40020d3e3d01963b070612000745015b473e0195660197018d01b00a030a0f000c01010b2501028d0200062501008000000f08306e17166f01d84f2e13010c12000a01010001d3020100060005040103030700000001cf020100000c00
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block7 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨43,1,false⟩,⟨73,1,false⟩],83,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_61Block6 (.nil))
      15 235 0x2e9020181661a30342118792117021846030e0502e702030000030300801e00092e010c2801ff01000c280101dd0200061a010303080003030807000b01b50101b10201000500070401070003030197aac4fb32b8eca94b85c2a3037e9e09fd16000630014cd4aaa13c96b78b36d790d9034aad07d4030300890ba1b5d4e917e2c2f6a31bf89cd6e1032ab48a41b92a0008540109c3ccd0f701329206a50303008905d09fe3af01f08acbe5021ccce635df1e00062e010680fc8fbd04dac5f4bf0210ecae299f0303008903bed5bab7e50194f1e8e7f70209cde6a302e0b7030300892c00110101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_61Block8 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨43,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 139 0x100070401040003030400083b0104b3020005080104b204020400064c0101d35b18187b5d177a080a00076f016b01c00806018512231d1310172008020e11000b0101074901b10240092024010a1a7e08610a0503af02030000030303031800052201d5020103001126010e1e01b30201030005010105040103030803000c01010002a1020100000700
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block9 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨43,1,false⟩],75,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_61Block4 (.cons rankEightThird13component_61Block3 (.cons rankEightThird13component_61Block5 (.nil))))
      16 845 0x3e9b2ad04b6818f04cfc685035f9f0c8d0303008967b68be7eb2bfcaf84bf019de7ea80e762ae8d9dbb01b980d98da57dc6fca9f906d3c2e3a101b3f8dac2f573b6ff959937fda2b1ed01a9e8ddae956eaf80cae901c581ccbad30189c7efd7a712d4b690cf01bff9cdf0a32deda59d8d01db92bcfce1498694a9cb13409d09f80302008911a4e8d31789b7b1020798d725d20303008901d285f79ec50181e3ee879901befdabe2a16edba2caf50198ec94e9d948ca8bd2ad0185e3c9adb535c1c096897c9fa3cfa32bfd9ab7f76996d892ff18f4cefbd34385c19ab701d0c1888ceb2ffcf5de9301bdb8bcd0c701aeafccbabf5e8dc3a393019ba780fe9b4b84f7e6ef7595ea85d324f3e0eea7628d9ec9af11eb95b28358c8f8eb9d08a6efd3f145c0adaef901d2fbf4a1ad1faf96b6b101aceadda8e50ca6cafa8d0199e291ecc102e2a59bfb01909dec8eaf01cdb7a9e9b77d95a0d28b01c3f3848ba573d0faf3f901baaedead932715ca864199030202f2000529010d03a301029adfcad502afdbaee702b6d9faed030a898624a91500082c0137ec82932ab5b7c9020780df1dea0303008913f08da5c10ee7adfa8b0202ad9ff701c3cc03030089280008038d01028902765c150a7401ba24090f0d0a050287020314000502b801800000000001cb0201000a0005040103030703000702da012eaab6db0fb8e7c90297bee0db0304f6fe14f903030089170006040106000303030304000ab893ca959b7acaf3bc8707b1e0ac8e9f0acdab88b7ab01a4f9f080a704c0c4cca9b30af7da84fbcb01ba91aea2b70387f6dcb6fd06a3c1b8e08901c3beb081039d8e9ad98d06cdf0b5a4a909e9bb91cdb503c7bd979dad06e387f3c6b90180d0b3fce1049c9b90a5ed0ad3b0c8f8850195e7f29ef104c6ca8cea8d07e294e9939901c096eee39104dbe1cb8c9d06a9c6f9a0e309c591d5c9ef03a393db99e706bedeb7c2f309efc0d28e8f31f7fbb4fb06e98db487930a84d890b09f0bd2bdbec4e50294f4e7ebd108cc8aa0bde90be7d4fce6f55ca6f7f99b03f7f1d4a2a705c5d782b6ed2722c806c1030201f500063c010606010000000003032e9c8ed30fb484f16def8ccb030aaebd229c030300890000000026aa82a73cb0eebd0203e3c913c4030300890303063500160101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block10 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨43,1,false⟩,⟨71,1,false⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 484 0xed3de85014d840ce20303008907dbde81839b02a7de83e6c707da9de0fedf02a69de3e28b07d79da0f5e702a39da3d99307d5dd80f1ab02a1dd83d4d703ceacfafadd06a7cce9c6e903ccecdaf6a106a68cc9c2ad03c9ec9aeda906a38c89b9b503c8abfae8ed06a1cbe9b4f903c0eadad2c1069a8ac99ecd03bfaabace850698caa99a9103bca9fac58d0695c9e9919903bae9dac0d1069489c98cdd07c0d9c0b2e3028cd9c3968f07bf99a0aea7028b99a391d307bc98e0a5af028898e388db07bad8c0a0f30286d8c3849f03b3a8baaaa5068cc8a8f6b103b1e89aa5e9068b8888f1f507b7d88097fb0283d882fba703b0a7faa1ad271fbb0894030201fe00053d01073f0106390123e7e2fd74d5d6cf01f8adb2e5030980db26a813000601a10100000acda6af1bab98fd0204b09718be0303008914000901be01063701054501064901029b020d261a39041e732f182424010c05029902030016000b420108060103030400030307070005770102ad0200061a010080030307050007610101df0201000001c5020100000303060f000704010700030305b0db95010181e50a8f0e000618012ac1fc8730e5d2ad55c1988f032bccfd42ae03030089000001dea6dfdf9d4a8cf59fdf0211e7c72ab403030089030306000303063400120101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block11 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨43,1,false⟩],71,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_61Block9 (.cons rankEightThird13component_61Block8 (.cons rankEightThird13component_61Block7 (.cons rankEightThird13component_61Block10 (.nil)))))
      15 890 0x184d0108d502000a4d01008002000937019b0402000a4b01062301e9020200050a01e804020300061401030302000818010401000905f8010487040104000505f001800303030300800700051201db0201000400050401030306030005090102c5020104000805c40158ad90fb06f39f8f249392970192ecf78b7bf2ebaf2ab8f9c347d8eccb01b6b2d1bf02eac9b771c4aeab018ee4a1b33daaafc726b0a3eb01958a88df01b2a9fbe760f089fb01989cfcb546e38ac96482fdd112c98be501bbe2d6e96aa8e4fd0187c8d885368ee69942dab4f101b1b499e50ec0b68d7d9a9b8166a08fa514e69db9328690c101a0dff5b557e8fcc906af8add23cefde50192a8e2d97baed6fd29f4e5914794d89901b5eebd8d02a6b585718099f9018ea08d813ce69b9525ec8fb90194c5f4ad01b1e5e7b560abf5c90197d8e883469ef69763bee99f1284f7b301bb9ec2b769e4d0cb018784c3d335cad1e74296a0bf01b0f085b30dfca1db7cd686cf65dbfaf314a2898731c1fc8f01a09be18317b4fcdd01868ee1d101a3aed4d951f4e2ed3afad79101a9d4bc8506e0d8ad75babda101ace7afdb5badbdef78cdb0f72793bf8b5ec0b1c50d86bfd944b3b2934f50f20ccc0302008942ddb4ebcd01bca293999962b8abd17aa796d99d01b789c5f08359a9d8b99f758ec9b08717aedbf9a301c8bd9c94bf6addaedddb0186c29fd4c328e2b29ddf65c4e1b4c507e4f3fde123c9e4f4c9019d8ec3a29502cca6d4cb7c9185829701b8f3b498fd1336c70aab030200891490e8b50faeed8702068e802794030300895dd5808ef301dbb5df82bf1bbbfcd69701999cdbc9e374e7c5eebf14ead4d8ab32cec2b5e301b0afa1a9af0180b0e8dea520b3f7c8913e97e5a5c901bbf8c499950197c3aebdf137c6bda7dd55aaab859501d38b89f8e101c5e8b9fd8965ebc8e6f50183cfb6c4ad23d2c5ae9901dcfaffdcd57cfe8ec6c1019ae1fca3f93ae58b8de50ae6d2c2db0188c7b1b6a701a6ab9f93df46aeadfdcb21f998a2a7019fd9f795f301bdbde4f3ab5dc0f3dd972dc2bb928d01aba39a85d901c98787e391698a96ccfd398bde81f301b6ecbcf5bf0186ee84aab52712aa8043e9030205ba0006270106060100000000030338ace68312e4a28101d7dcf6cb03098bfd25e41900082c0110b58d8d1da390c70207ace81f83030300890ce2938ed704a0dbda9d0202bc878801cbbd030300892800130101000100
      (by decide) ⟨35, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block12 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨43,1,false⟩,⟨67,1,false⟩],85,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 307 0x30303030400060005010103008003030406000834018f0240692210100f722f171108010c05038d12000601950100800000664e22133f20019436071d313a01010e00001600114d01029b025d03292f010c18010b019030010c050213000a57010000029302070b0b3a3613454008010a0502000002af0201000003031c0008080103030803000f01b10101e102462f150f0c11700f183b070501010e0501df0203001800050401030307000284e7b102a0affb01c4ec89030189c40ab50303008928b3c8bb52db94e960e8aea3032e9a9644a82c0006270110d5a4ef05c78ca5023bc406ed0d00052a01acb3828d08e7ce87af021f94d0388c0f00062e0105ccd3b1a501eef190b70213ffee2cf80303008901dcf8f89caf03b9c1a6aee5020abbf78a02eff0030300892c000f0101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block13 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨43,1,false⟩,⟨67,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_61Block12 (.nil))
      15 619 0x2000501010604f101af0402000b3f01078f0203000504dc018e040203000518010301000803c50104c5040104000a03bd0103ed040100000107008103df020100000000120009039b01bd0225632f4c0d1b060101010a0503bb021a3f0d070818082b3432070602010e0503b70205000003030bbdc3c29729ccdf9cdb65eb96d1e30183fab2aca7308ceed6d94e9c8ab19d018abac1e6a501a8c9ddc0e979abc4ffdd0197bae0daa10deef589c92bfe90e48d019dfaf0949f01bc8a8beee332bea09e8b50cdbbf8cf01c2ca9ba8e11aef93fdc5018cebf3add7132ae00ae503020089030304ccf895ff0690f295d502049ad828f001ab0008028c010197d8debcb921f1a588fd148082abe57bf699828901c889ea9dfd52a2b0eac144b18e8da901aca7a4e3cd71b3c889ef01d9a9dee09301cbb8bc82fb55d182cfbf01a1e4d3ebb32bfd9ab7f71e8bf7dadf0186828eb18324e99ba4db018cdfb1faff7eee8f9de70986d5eaab559aa7869f01bd90bddcc301af9f9affab39b7e1cbef01dca1d4fbf166ba9bc8b558c8f8eb9d01c0bf8fc1c12ef590d3d50196eba7a9f90188fa84cce11392cb99a501b5fcbec9a740958595eb32a3e2b8d3019a99f98ef75fa69cb59901c79cb38bbd018ca8d6b1df270eaeaa46e6030201dd000a5501066601030301e1c3ddf901b3f4aaa301a4d9eeb1030892bb27b81700082c01368fced712859a9d0206d7a720b1030300890ea3b1b7a5158fe3c2f702029faab101d4b2030300892800083f01058302000508010582040200000303008003030c0006240102f10213074b276f6618181f050c010c0502ef020300160005040103030703000a0101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block14 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨43,1,false⟩,⟨61,1,false⟩],83,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 293 0x8270106280106990200050801069804020400094a01076101061b0104010007028c0107b1020300052901b0040200000303008003030000000003e1023c13580612534912182a06010c0503df020324000a3501000003c5022308015e070f70062a010a0503c102030000170007010103008003000601ae0102cb02010005000504010303070001caa0af01a891c5019ce1f7030197880af5030300894ded98a95f9984e364fcfea1036abe0995030300891080bfcdc526efffcb972ebfea9fdd0332dff247cc4400085601049980ef01b380a50247e807c30303008905d88586f309c2b389d102229cfa3ae52100062d0101b4b3a5a53c918cb70218909b31ae0303008902b99795ead102908c9b9a9b020bbfdd830381c5030300892b00110101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block15 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨43,1,false⟩,⟨61,1,false⟩],63,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_61Block14 (.nil))
      17 437 0x4000501010300800300062d011cbd02000508011cbc020008590176443c1c751827110b11032040010e0f000712010801010a02b4010ec104010000030308000802a4010c8f040104000c02f30109df020005080109de04020000030303030ec10ba7008205f1a4f2c10aacb1c7eb0202cba62aeb03030089018d95d697a70199c4d0d08301b2a2c5c1bb01bed1bffa971eded48c832b8dcec4df43ebc3b697509abdeef301c5a0e3909101d1cfddc8ed0cd082b0c518fefce9a156e9e184ed6398dbbdc97bf6d0af810188a5cae7dd57d9acf8856488a7b0e17ce69ca29901899596daf501c6fffaf6c101d3aef5af9d0eaf9a96f51ade94cfd1018fe4b9f0ef019c93b4a9cb01b4f1a99b8301c1a0a3d3df21adb7e5cb2ddcb29ea746baa78fdf52e9a1c8bb01c7efc6e9d901d49ec1a2b50f9ee68a8d1bcde0c2e90190d485e487019d83809ce334abd5b4a12707e1f44a990302028100062901060601061f010296cefda701c5cdb4dd01aaccf1ef0306d2fa29aa1500081a01030308b085a2910ea98fd4ab020595b321f81200081a0110be92c19b05bfb0eb890201fbc1db01decc030300891600110101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_61Block16 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨43,1,false⟩,⟨59,1,false⟩],83,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 254 0xe3c010af702000508010af6040204000c3701050101030702000518010f9f02000508010f9e02000a2b010601d9010303058b040106000a3b01000004db040005080104da040200000303030300800303060000000395021a02620c1e01a960010c160c010c05039102030029000704010700030324f0ffc92be2b8c302019c980b8c1200062b016482c19921abc0b30b8ec0910371ea09bd03030089108a8abfc31096f5d2c10234bc8c48e6250008490107dcf8ff12a884d5024ce2070c00050f010398d0cdc50123b1bb3be40b000625016094e9d52086f8c70219e5903384030300895d81ceae97010bf1cee9038883030300892300110101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block17 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨43,1,false⟩],61,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_61Block15 (.cons rankEightThird13component_61Block11 (.cons rankEightThird13component_61Block13 (.nil))))
      15 117 0x835010303000000000c8f08000508010c8e0402000500050401030307030009100109a502000c54010c1d016bcd02000508016bcc04020000060005010103008003000a2f010ba3040100000303000007e7020d00050a01e60402030006140107c50200101401030306b3040106000f0101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block18 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨43,1,false⟩],265,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      28 405 0x303060040d5cd934b888fb11982dabb0302bbc41a900303008901b8ae93ad8329cbac93fd02989fdec3f15cdaeebb9102cbafa0eb8501bcccb9d1ff02fcafcfffdb01edcce8e6d503dca19b96c902cdbeb3fdc30a4c940ceb59000801d6010303018eab98f10695d3cbc502a4ffe7ff04d2a9869b61d5a2d505e8fdd5a901f8a9f1e30702b0a619ec2a000c260103032e87838d61badaa301c8a288cf01fbd5dfe50402a9ec19d41a00065e0101040081000039899ae74af292ed50eabaef03029dd319c903031a000901960105019201060012af8fd557db83b14c878feb068fdac7578fc1e947caa7e13fe7dadd3bf6b49b3493e79730a2c0d50a01eedc18a8300006200103030295899ac94cbea58702acf0b0a364a5bae10401e1de18941a0006360100001f9ff6ff25c0d0fb59cee2910ab5a7d53ec3b8eb2285b28344e492e75693c39916f6dbcd28a68bff0a01d4ab17d203020089000002030600030303031ab6ae8d1087f7891ca590f32082d6bf09b785d121f1b9a50ba5e8b70701baf316f203020089010300816800350101000100
      (by decide) ⟨132, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block19 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨43,1,false⟩],211,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_61Block18 (.nil))
      20 701 0x5029c01f603dd008248cb85cf6ee093850203f7b11dce13000801ca01098b95858f04c2e785d104d6d3dac505f5b981e50689a5d6d901c0f7d79b01fcbdd5f706d8d8aaa906ecc4ff9d02a496ffdf0a79c10ec6030200890fadf399d706cac3d493058fa6b39d0298ebf1b15dced0bb0551f90bf90302008911b6ffeffd12bde1ec9112d49cebbf138192ea9b1397cde9c9051bc3dd4ead7b000a028d0150c0d5a99ec75b86d3da98e372e6c9a99cad1eacf19e88a1368ce6ed8beb050ed8058d23000601bb01060100054c014af3f39f6fc38cf50203c7d31cc603031000076601daa8c9e102d185dac501d6e6dafb038cb4a2f7029295a3ad056dfd0e8303020089020302ba028900820303062c000701960103030aa903b600826c8dc9810f93b8b562c189ef4fa88bcb20eb83a545dbccb9179ec4930703bbf51cb62a00086001018bf8a1c95ffac4a707ff89e304d1e1ab8b03f9e5f0c703cde893a501c5f5e3d90199f886b741fccbf315feeed10a6b930dfb0302008903030c8dabe89b07f8b4b2c70abadd85e90fbfaeacad1281d6ffcf0518a3b44b9a580006029c010601c501020306000b85bcf30bc6ad9102039b9c1be903030089029699b49d779d96b15cdde6df27df87bb0d9fd7e90563a10dd5030200892fe5ad950116bec749cf3e00087d01328bb88522de81813ee1b7e310d992d72cdcc9b922bea4e11daf92b53ec1dbc339b2c9971390eddd0a0387c81bda0302008975bd9be506b7c6f4cb06eef8efbf0aaa88c6df14d98afb05d6e2e3e106fcf8d4bd01f2a0f6cb02a9d2f1bf07ebdccaa50a5ec10dce0302008935f4abeb0115b4f849a80303770006550103030600020306001280f8d30eb0af8f19c5f9dd0ed49d9119e9e7df16999e9b07b38a890702cee61ac3030200897ae8a79dd51cb48dc6c9019a809ca6c742808c90c316808485c10550e80d84030200895100250101000100
      (by decide) ⟨105, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block20 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨43,1,false⟩],165,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_61Block19 (.nil))
      18 612 0x1b0b9d484fc890199f5c8b68a976cedb198a6b301c181e28fcfd30193f9caf1ebef7db5bfa2f9fd01d4c7eefcb2b101be83e3adc0bf0190fbcc8fdcdb7ab7c0c0eae90a22ae06e8030200890303060001ec88dec3e7b101ade0d180a5ef3190b5f9a2eb06a7d1a6cbcb789dd398f8e739f5c5d5b7a501a191aeb38ed962e9a0efcd9701d4dfa2e1fab30196b7959eb8f10a1ef906ca0196000b3f010a7a010770015080ae9be7ff47caa4b7b9bb1ad5ba89a2d517ee8c92bde941fbc8c9efe3051abf06a4230006410106010005470165f89ba321fdb3e1020486ef1f900e0005038d010601f901a49cd3ed7d9ec8c101d981c8cf29dfc2eb0185c2c2f905019b8c0fa503020089020322000501ce010801dc01ce04950082559be7a5228fe3a908c9e1ab72fb88f759b586f926a982fd0ce380ff070481bf1efb27000a01860106d889938507d4aa89d3018d98c4d70891d3fc9f01cac2b7a302c6e3adf108b0a8f5c56cf6b9fb02e5b8a79703e1d99de50a0196af0f9b0302008921cfc2c3b526d7f8bec90b9ac0ebe7299c93bc930ddedbe9b10565b50c58000579010cc8a2d7a702d0ed9fc30aceafaaed07a6c898a10fa48aa3cb052288e751f61f0007560107200102cf029604000510010543010203049e02a30082030306000000030303030ae2048000821bebfff31cc3c0ef5de4ce9d5feb91911fa1c4df1ff985db619a938907048cab1ebf03023c0008500107b9a1e7ab07beb7c99507c8e38ce9089bbfaa8908a5eaeddd08ab80cfc708ca839ac308cf98fcad08d9c4c08108dedaa1eb0a0188940efd0302008937b6c595011eecda50d6030300894a001f0101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block21 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨43,1,false⟩],139,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_61Block20 (.nil))
      14 596 0x64a0103034ca8f3d15c92d6df7be69cfb018bd080890403b193239e030200891d000501fc01888fd3a701999ef28b01b5bdd2d501edfb93e9028a99f4b30501c8f211a803020089030303030627000c019701b605aa008258c3fe8b7488bb990203bcae2380030315000902f601d0bbcbfb30ebd6a50199fa87b9018ed682b901f7e4b3cd02acabcc9704e7d6dfd3059c9df89d0685aca9b106b9f3c1fb0a01c69e11990302008915cfec8bd309a29c84ff33cbe8e2f1038bb481d52db580dfc7050185d80e8f0302008902e886bf8d012cf4eb5ccf03036a000e01cb0108eb059d00825bc3aae95cb2a09d1bf4ae871ec18ea35fedf5ed60dceba1209ef98b0703c7e522aa28000a01930102037cc9a8bad1459adfa58f0286fdd385eb02a2d4d2d0eb01b3f7c0a5e77cc8f790a560f1c69af929c2fd85b701eba5f0e69301b3f7a7d0d10a01a0b610ee3f00084a0107b3ff89b920ead3a88d30cdbae5f30af8f18daf1adbd8cb950501899a0ded0302008906cde0fad30b8bd7c69f08d099b6d103d99d97b5019ddf87e7052e8be75aea42000c01bf010303030309b40590008216ebe29739f6d6c34bbc90d932f293fd44b7ce9367c2c2bf7987fcd50703d9aa21d82c000a01870106de9cb6af0fa0acf101a09db8d50390cbc7c504a1c8d3a904ea87999b0185c3ed9701ce82b38902deffbeed03a7be84df0a01cadf10c6030200891ce88f97a735b2d5bda309cdafdd8d41d7f8d0a115f2d2f08b050188de0dcc0302008907a7d99ded0bb29db0e10fa4bad08f03e689e5cb07d8a784f9052df7dc599203020089018100170101000100
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block22 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨43,1,false⟩],103,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_61Block21 (.nil))
      17 489 0x18ad4ee8d02d991f58f05f68c83930784c9a68f0283e7c58703d2a4cc89058bb7878906d9f48e8b01d992ad8303a7cfb4850a0192870b86030200893c00080a01020302000604010600030342d629980082020356b409b30082030310b4eab68309e4e1c1cf0bf2c79fe1108e92dc85129bf8ba9705218d8d6d8133000c01d9011fb58383950fef8bc5bb17a8f39cc707e2fbdeed040183a028bb1a000601b301020363b307ef00820209000b02c70117eda307f9e10cce94cb0302a7c82695030300890000039f91f1d31aff89ad05adf9d0e101d8cdac81019df7e7b503e7b58b8f02b7b4bdab0580f1e18504c69c9cb901c289b4930a01b3ad124c000501c50118c385aecb32c799e9d70896acba9923c593cb9d319cc793df0578fa0fb31e000601c8010aeef4aca3990fd5dcf3d89d03cfd1b9b6b312899197b2df068385dd90f50528d1a764ff240007260109530129a793d776d7aed90de2b19d5b92cc9f0402cac625ca16000853010185ecafc101a38ae8b501d18992cb36aea2e764acccfd0501bba712bb03020089020328b603d2008229000a4d0103032e90ddbd6fa4ec8369eefcdf23a4fef50402f5b524e003020089000000001ec0e58301a0b8e4cf609198b901e1b4e4b501a18d989f0501bb91128703020089030303030646001e0101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block23 : (⟨[⟨3,4,true⟩,⟨7,2,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨43,1,false⟩],459,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 529 0x30302000502ec01b1d982b1018381ca952bd5ee870301ecf51e83030200890efebda9d534cde7aded308cfec1cf278bace99322cac3fcf50501e7901de30302008901ada9cafd0cffd0e09912e8e4aae70301e1c91dd30302008920b4f6f0a517adc0e5c336fc92f3fb33f9d69b8511a8c7b3d70501dc981db57200061b0115c6fc86ea0fd694f1ec0cdde1a7ad0301d0b41d901500067301448fb2c4fd13a3abeefb2decdd83dd1dc8dae78738928bfbe90501c3aa1cdd030200893bfab58bd303dd8bd6ddf308b19efca8d511d9c5c7be9916add8ed88fb0501bae11ca00302008908caa290a49503d6d7e2b48902ee8bb08c87019cf2cbbc8334a69994810501b5b21c8c6d0007018301dcb183a2a5019da791e6f103a1e2dfd4c30301acc31bd80302008904d5f8b4beb70280a1a8e3f355b5e2f6d10301aa8d1bc63200072a019ac48cddff0591a8f9f7a712cfa2f9908d13a1c4c898c506b5ec9888970501a3961bad2300062001030302d3eea183f908f98782b89d02fdd7d692df030199c21aec03020089030305959ebdd2f11284eba7bed501dcb4e9f0fb18bcd1dcb4c708949b9ee6ed050194c41ad50302008914ff94dba0d310feae8baac719d288b2f8990efdfae3afc117d1d58afd930501928f1ac503020089098cc1a7c3a309a1aaa683df09abdee5a3fd030190da1aba0302008929c3c6b7a501018dbf1ab40eff03030089019d005b0101000100
      (by decide) ⟨229, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_61Block24 : (⟨[⟨3,4,true⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨43,1,false⟩],313,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_61Block23 (.nil))
      46 300 0x303509322b50082030356811fcf008201c0e398f501d1cfddff40a188a701a6e4ade545eff4d515b5d88d01dcedb6db01acb39a930803efbb248f3b000601c7010491b2a29d9908cfc6a6b2dd07e2d7eeadb30688fafea2df059c8cc69db5050a9b08b107eb25000601c101050101037fb2139505000726018ac510f704000509018ecd1095040005090193930fbe0400051401959c0f890400071d019cf90dec04000509019d930dc50082030301a1870cff0d00060b0101a6e70ca400820303030326c19db7e131e8d18cf533d9ef85e337bcaaf7bf39adc8f0ad05029c971fae0302008909f3dba8ad09ecb9dbf509e8e8f5d9030295ed1f9c0302008903031282eed1cb2ab39a83cb0680fa9b9936cbafdccb12998ff499050286aa1ede030200896c00590101000100
      (by decide) ⟨156, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block25 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨43,1,false⟩],53,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_61Block17 (.cons rankEightThird13component_61Block16 (.nil)))
      16 373 0x30301c20188008203030303060003030611000914014fdd02000003034fdc04020b000601010a01fe011ebf040104000601f40102acee85e70101d2ff2bc70303008901dd8f8c8eb11efba7b0f55e8efe89bd7dd8e9b5e13decb289b55db69db5d9019cc9f48ea101bc93dfbac501cbf8d590d70de4f0b39b4cf8c78be36cc2b2b8872cd5fb8bdb4c9fe6b7ff018bb3bd90c701aafda8bceb01a9cbe795a301c995d2c1c72acbd990af4a95c4bcd30aa98d90a729f2f8bccb6986cf95930188d0bac1b70198b5b097c901b7ff9bc3ed19b5a292d538ff8dbef901d6f0a69cad18dcc1bef157f09897b977ba83c3dd01879ef999ef01a6e8e4c693089eeb94fb27e8d6c19f37cdcc97b15797b7c3d566fcad99e72704f8fe4bb8030201e800062701060601061d0101f5badab151e8f3bb1ba2fbe90305e0c12a831300081a01030309cd049800824d98f4f70104dfc422c21200081a0117d9de91dd108ac8f3bf0201e5dca101e2aa030300891600150101000100
      (by decide) ⟨26, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block26 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,true⟩,⟨43,1,true⟩,⟨47,2,false⟩],159,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      28 194 0x503404001cc1a01903a3b2524010c0f00050901010602000601c10105019b01ed0402000730010b0e01060183010a1a01d702010300093b01d101000c3b0102bf0203073c3701931a07023c1814050c0502bd0203000002ce0c5830551e2b4502020a00000003030800000002a502010000030300800303073a00053c01028b0201000002890201ae0b6716100a0d103e030a0502870203000003030303070001fd0233018637366e1c0619050d0a0501fb02030000010700813c00330101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block27 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩],117,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_61Block26 (.nil))
      22 253 0x3031899d29d219fc8df020184f30cb81000081a014dbe89df3cb9d6f559b2c4a70330c7b851c8120008240104f1c48701d0c1ad02609a09e2030300890187a1d4c90123a9ef42fd1c000601da0108140108660119eb0200061401008003030605000752010eb9040104000615010600000008fb020700053301fa0402000003030303070003030d00072901af040100000303019f06220549120c371b694724360f1600092701093101058704010000300823290e0e01864209030141062103011000001a0005040103030800010600810800080e01030304ad0401060016010106170130b280dcc3010bef88c303b79d030300891100050101000100
      (by decide) ⟨58, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block28 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨41,2,true⟩],83,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      35 464 0x12adace749f48bf55cb6abcf030abbd61e11000502e9010aa1c2c5479ae8bf39d0e1a90308faa91dbc030300891fb6fc892cafbd9730d7d2f10307f28f1c9d03030089229b8de50bb3d9f725d987910307b7a41b3d000602e9018486a89df2dd0108db02d903030089030306000303030306002ed09ddd53aab1c75fc8b8950306a3ba1a2a000501b50150fc9b895ee3dbab63b0f0e10305b1ca1a94030300891399e0ff28a5dee9519c9ccb0304d2ea18d60303008936a983c3128dd6c127f785ff0304a7b418a50303008909f291d303a685f144f1d4a30301ad9c0ddb0303008959fff1f4f53e8598b09b14d7889089030487d617e003030089000062df9caf42e7c7f916a2c2d30303dde917ca030300894bdec0915d84bd831f81bf810303b7ec16019a0005420143a9f9d716b8d39d29b084f30303a1b716d00303008921d5ad850b9cb9d747c3e5c5030382da16980303008935d1cde355d5c1c960ac92eb0302ebc615e33e00051601a8c9d319e2edf14cb0cca30302d6c415c2030300894dc9c1b55dd2e88f6380caad0302bfc915910303008949eba0c318ceb5c1089a91eb0302b1b914e40303008942ebe9d15a88f5c31e82fcc103029ea014d503030089010300815b00430101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block29 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨41,2,true⟩],55,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_61Block28 (.nil))
      23 474 0x60b5d59963f6eedb21a7cfc90340b98e3ed91200050295010322d714c5008224d68997f54ca792c58f39bcf8caf9030490b823cc1c00081d0119828ceccb1dc2f680d91f839987b3032adcc13dd41500081a0161868fa16491d7b343a386a50330e1833aeb1200076a010b1e01060a0115cd040100000000030303030400030300800303061500055e0105d1020000030305d00402000007d0ca9d24b881f34ff7d2f9030283c7131e000501ba0133e8a6f89331a7ffb1a550c2b9f89f03068ad620ff1500081d0112e7b0f3e910ee9ebfc305cfb4eac10327adf7399315000e01fc0153bff99b1bead3894d88c3ab03289c8038af0303008924828bbf0c80d99525f2dc9b030be5a01fa403030089039d8cd4f10189d9c6fb15c5ba9ee90323afe1369741000801ad0109fba1d08503a98b9ad70bd9bcccbd031fb38334ee030300890580f1acb701d5d0b9bd479ae8bf031aeefb33862d00055f018180cbff10f6e3dcf5109e84e2c70317d6af30130005170107d5e6e0ef02c7a2a0a56d8bb5b70362b408f3030300895faaf9ce930189d9b6bdf10216a5ec2ff5280006330102bcebf1c969ced0c315bae1a281031585e82fba0303008913f3ddebbd1be8e6aaff1ebabec0950313f1c42ec70303008931002b0101000100
      (by decide) ⟨27, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block30 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨41,2,true⟩],111,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      46 1413 0x19c7c0a702c28085e10396bbe7a941afa1910195eb82d903bea3c89301bfa1c3bf03e7da88f901cd8983e13fe0c19503f5c1c99b02e89986cf02a1c4e5a90d02a7c4118f440005019101faf6e5fd0292bfa4b302c1d0a19f01bea2ded301edb3dbbf0284fc99f50392af90b903a9f7ceef76b4dbef03d988cbdb018dfd9aa503f0d18a9101a5c5d8db0d01fef610930302008944cfa1ed029dc2a8e301d2f38da37aaedacf2fdfbf8f0288d2c68528e4f3c50281d7fabb01cff8bdbb01b788defb03a8ebc4b1038ffbe5f10185a9a1fb0d01eca80f018b000505be0101caf69ccb01a5b2a1855aaaa9f903fad5c3f103afcdcce5038a89d19f01a8f1ebfb0183adf0b501fae5849138a5f9a901d5a188cb12e1fde301afdd8d850d01dedb0fc644000501910198bef0ad4b9da3c703a9c4dcd301b1c0adab13b2bd8b01c2c699d101e4d1f29d0393e5cee302aab1d9a301f5d7dec303d9c5b5e903a4ebbb89018ca3e9830d01cce30fb8440005019c01d490c8a30292f4d3a90190bce9b575e8eced03efe6aca503aecab7ab27a2f9cf03e2bcae8138c8f6c102e084c48d03f3e2aaf3029ee8cf9303b2c6b5f90d01bcc00ef443000504b901cdd58bfcb55ec095878b04b7d4f9b4f77edffccdf704d7f4e0fbe301e8dfea86b903bcdfc4f7bd4dcace829301bfe3adf1fb04a6dfb2afff03acade088f101b7cabbbad53d98e993c70d01b2f30ee84f00055601d2f6e2ac8703e2fdb49ff9018fc0ef83b504b5cdd2b4dd01e2918d989902f297df8c8b04def5e1bf8f7bb2caaed96aa2e9f2b9039bbfee96bd01faa9bbe6ab04abc6c08aaf038ab08dda9d0d01a5dd0ec35100062901030302033ab5a9b58f3b8ab69ddb48b7aa8ea513d8e7b4c92185dba593050182f30dcd23000603fe010184b3a0edbd01f1df86cdc301ce9bfdb7cf01b09e88deaf018cdaffc8bb01fa86e5a8c1018fbdc9e6e501fce9afc6eb01d9a6a6b0f748b7b7bafd0a73860d9540000503b8019982a59ae3029c9cf8b0f502a2d29edd9902d5fcd1bfb902dcb1f7ebdd02dfcccb81ef02f2ecbe86db02f687919ced79bd87f3bd02fcbcb7c9917cd7db89cf02ffd78adfa37ff2ae9fe10d6fc60d8d0302008934f5bc93f9558ca8edd54bf2cce58339bf94d3df30a5b8cb8d056c970cfc0302008904d2e3aff38532f9b8fddb04a88c9cacc704cda1eca3c702a881a785d304a2cad8dd8903cd9cb1d08d05c7e5e3a7c30484a5b593cb03a2c59e89cf05feeee6eb81059d8ecfe18501df84eff5d70d65810cf303020089059bdcd1bfd105e1eeaff3bf2489c49eab02bc9d829f9b03c8c0bf86f7048ed29dbae569b4abb58901afc689e8f706beb8cdabff02bbe9c6d0d33ac283a2fd0381fba584c10180d3e1d6eb0d5a910cc4029b000602af010294c1cbc2d17c84b4c8bf78f9db9aab60a490a98b5d99b6faf701f2cbf4c6f501e9abe8bcb950eed1c2a74de3f8949301e396b5e0910a51cb0c8a3b000501ee0197b4cfe9bf01f0a2f4e9e906b3c7a78fc506f683b083fd04a7dffa84d10380ce9f84fb02a7abe5abff01809a8aaca90482b2abf09105c3bebcd28502dba0d0f0bb049cace1d2af01b48ef5f0e50d4fbe0c830302008902037cfa9dfaad218edca3d301a79982e1df029ec7b98fff66f0b5e2cb0b84f48bf15fc2bddad503d6fc83fb0189e1a2c2872df5e0ebad0a49d10be30302008906e1f8bca1db06e4efdf8bd506eadea4dfc90799d2d1fee9079fc197d2dd07a2b8babcd707b4848bb8b307b6fbaea2ad07baefdcdaa507bce9f3f6a107bde6ffc49f07bfe196e09b07c0dea2ae990d468e0bdc03020089030361e7ef94fb01c7f4909da53ec0e8cab102c9d5d2c1b101c0a2aaeebd02a6aecbf6e701dfe0bee1d302c5ecdfe9fd01bcb9b8978902a2c5d99fb30a3edf0bad0302008924b68ef4e90c9284fca3023bf90b9c06af0303008902c700590101000100
      (by decide) ⟨55, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block31 (hcut04 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨13,4,true⟩,⟨29,1,false⟩],45,4⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨13,4,true⟩,⟨29,1,false⟩],43,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons hcut04 (.cons rankEightThird13component_61Block25 (.cons rankEightThird13component_61Block22 (.cons rankEightThird13component_61Block24 (.cons rankEightThird13component_61Block27 (.nil))))))
      21 93 0xa1301030312d2ca35f200820900123801000002000c0601050c018201000501010301001701010710010dbd0ce30400072601050e011bbe09f00082020700051601020335a010cb0082020320a807ea00820303061300200101000100
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_61Block32 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨37,1,false⟩],91,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 279 0x37bbacffc325fc85b9a1020b8bad21bb10000e0199011a8ba5f723b9c7bd0278eb09ee0d000618011ebba8b345fab991538fbedb0322f6f73bfd12000701a601b682e7fddf0b84dfb7e2f50222d905a40303008972bcc7fb011bb09f358d1e0006270106b0fbb2bb0290a990e9020a83dd2091030300894cfde1a9c70107f4f99402c38021000a018f0125b19ff8d30cbb8ad2f10209a49c1fc2030300890303060018000606010303060003030600018dccc09f01dca7e2b5019fff87a703668709be0303008945b08dbb52f6dae91bd29ea3031dc09639de3200061801030301d3a9c2c307a7ffecc102178fda338e1200061d0101070081040006170126e8e1e32aebcbe10257cc09a9030300891100170101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block33 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨37,1,false⟩],199,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 312 0x303030311f4b4b514f5e78702038cca19c8030300894fd2c4f8a30197a2aac18f6782c1f8f701aed2a7c1e30195e2bbfa9f1df2ede99b01ad92b8faf335a2eae9ef598addcea501a0dac3979170badacef901b88ac097e5019f9ad4d0a127ab86bf9d01b6cad1d0f53edb83bff16bfb8efaa901b3caf4c3950183ab8bfafd0bbbbde9f901b28b85fca53a9bb7eba109fbcfa38951cbb4ebf575b3a7d0ab01bd838d9997018ce3a4d0ff14f3d6bffb01bbc39ed2a743d3d0c1a313b3e7f98b5b83cdc1f77eebc0a6ad06fbf295a901969bbda7811eabef95fd4293e1fab30189e3c7c39f01adcbbaa7d52709a5e02ca4030201f2000d24010528010992bef1810fb6f5eaeb0202e1f318ea030300891400082401081e0103030200080601060c010a1e010303060300110801010400810400190101000100
      (by decide) ⟨99, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block34 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨37,1,false⟩],165,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_61Block33 (.nil))
      17 1402 0x68bc685dd0283ecd79f56cef2b5035d970b9c1300081c0105b688edf501e7adcfa709edbd81d50353f60aea14000838012296bcbf01359508d50900062701080abb010a0ab70104b1ceb7a501bb9a92b70247ed0aad03031100060a9601038aeed71af180934abda38b62a3b4c749deeff361c581af01ce88a719b499e36d88f0c10184ef81fd24f888f53cde9ab12499d5dd3bffe7996bcc8a910183b29bcd21febc9539e4cdd169b0f0c9018197828568d2bdb10180b8ceed20c1d5e538a7e7a1018bfcbdff149fb3bb43ebd6b35bd1e7ef438da39b5af3b4d7018abfd7cf12e2cd8b66b7a3e97e9db5a51ea6bc9d368ccdd90189e1a4b7128499f365d8f0d1272edd08b201a8000604f6010febde8d0ce0dfbf0203c3dd1a8c0303008912e8a58a8b01afd3a5e2b76aaabfdfaf47d68cddeb59efc1b087379b8eaec301b1b1dc85ab018edda983e71dd3b5d68d01babeb6aeb97595d0abb152c19da9ed64dad1fc8942869efac501bc9cecd1ad0199c8b9cfe933a9d6ee9110d5a3eccd018aebf1c3b56897bec1f17ab0f3948d57dcc092c912b3da8fc101af9edae7ed3e94e7ba931bc0b4b8cf0195d7828fb77382cf8df301859c83e08f62c7d0decb1d9eeadbc301ba89ebb3ef48fff8869526abc584d101a0c292dbb97deddfd9f50ce3ecac9b01a9ceed84c738c4f9d6ed270acb982d9a01e8001004f8015eaad0cd029182ef9901c3abcbc102f683ea8d038dadc1a9018cfdff853fa6dbad01f1fef9f90185a3e18102b7fbffcd01eaa4dbf5039cfcfac1019ef0ed01b3f78fb9669febe10298f88aad02f2a499d371f4d7af249db3d701d6f5d2a301ee9fa9bf03a0f7c88b02d3a0a4b352f0e28f03999daa870198ede7e34b96c48b01fdeee2d7029598b9f314e8f7cf02fa99b4e779e9f2c33487e9ff01e6e088cb019988e4f302cbe183bf02e38adadb62db98b71583f4df01c7dc93ab5b80fab3028dd998ff01c081f5a702f2da93f3038a83eb8f0189d4a8eb3bfd859301eed5a3df02c881b38547d1f0e103ad82adf901acd2ebd501c3fcc2f102f6d4e1bd02a8fdbde528cdfbc102eefac3b96ecb819520f3ddbd01d3cbfc8901eaf5d3a5039dcdf1f102cff6ce994fc78bf501a8f39b9b02dbcbb9e7028df4968f0dc4d3eb24eeab8701d7c6c9d30189efa5fb02bcc7c4c70395f3d3ed0195c491c947ecedf101fac58cbd02d3f19be353c1d9bf01acede8e54f2da708ac02f8000603f0010dada1b30bf6cba10203b5fc19fb0303008963fdc0d0d50190889faaa928dea983e154e987ddb571dfadc3e9019dea8c9dbd36c095f6f562caf4d0c978d0a3fdb301a4db82d7873db18cb0bf69bbeb8a930186b290f0c701b2bcefca9b4b92f9a3d3779dd7fda701a1f5ead6ef0ec195d6d366d6d389fb0192e1b1e3cf01afd7d7ca831ca382c9e774b8bffd8f01a0c39ed6e301b6c8ce83cd2393f983b17ba9b6b6d901a7b49590ad04eb879cf130f5e5f6c501898ba3a9ed01b5968283c10bdbfdd6bb37e6dcb08f018ffc99e3b701bc86f8bd8b12ccf490853ed7d2e9d954dd8296c3270aa1f52cfc0302008900000001f100060280010501fa0118d2fdf2f09d13e585d2a3810a89959188c9059b9cf0bbad22a7cef99cf11db9d6d8cfd513dde697b59d0eefedf6e8812791f7bcb39b22a3ff9be5ff18c88edacbc713da96b9feab30e6c8c2dfef2bf8d0a292d3229cdfe0f89b1daee7c0aaff0edddfa3d5c709efe78388ab13f6c1edf330d889cd84a718b2b0aa829b13c4b889b4ff09e8c7c89ac704facfa7cdab1d9cd8ed98c518aee0cccba90ed2f08bb0f109e4f7eae3d526f1a9f3c5992283b1d2f7fd18a7c191ddc513b9c8f190a92bdbd2b6dbc326edda968ea71d91e9d4f3ef18a3f1b4a6d330c5faf9f1ed2bd882d9a4d10ec880f38c9b2706bb039503020089030306000000030301fa001b0101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block35 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨37,1,false⟩],151,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_61Block34 (.nil))
      12 1399 0x3c7fabb0496dc8907afdac30348d409b80303008952a882c339abac810238f90821000512010dc0b9850bfcfde70205beb51dad03030089019bd8a38593019ee2e3a8bf01a4f7e3ef9701a882a492c301b7b6e5c39f01bac1a5e6cb0196f2d3b304a1b2f6df05e6d388b508f193abe10f8693f2b91290d495e521c595c6c124cfd5e9ed2ae4d6b0c52def96d3f159829ac2d95c8cdae68562a1dbacdd65ac9bd08974e0dd80e577eb9da4917e809deae901818ade8e950182cffe9feb0185dabec397018befbf89ef018ef9ffad9b019eaec0ddf701a1b98181a301a7ce81c7fb01aad8c1eba701ac9de1fcfd01afa8a2a0a901b5bda2e78101b8c7e38aad01ba8d839c8301bd97c3bfaf01bedce3d1852710bb9f32eb01f1001004900177c2c99b27ebc38901c2979dd303058dfc1ca91300062a01389ea69b42acfab9020480c919890303008914dc83aaa706f4818e8d02019495980198c224000a048f0161e4c906bca3d302948bf10343a8090f000507e00137f89af512c1f8a924f4d3815cddd0a55c8ce38936d6c0bd49899b9523d2f8c910f7e7a348e0e4c75b93bf9f35dd9cd3358cafb70fd68ceb2288e7c359f1e4e720969fef57ff9d930d92d7fb44fbd59f44aae8831ef4c5b731a7a08f0bf0fdc356b58c8d30fee9c143b1c4991dfba1cd1daab4b15593b1d50aa6ecbd428fe9e12fb4d8bb09feb5ef1cb190c7549a8deb41befcc51c88d9f909adc8d32734e108990302008908b094d502e5b1c70201d8f310cf0303008906d6f18bef0381aadc8da502058ad91ce401c8000602a9010199b386fc8949b689dacd68fbc2f1c518fec5d089088cbadcbd77cef194f1019794aaabe94797ad8aad1f98eeb9cf018edba4f28301aea0de88fb5ea3e0e7bf4db1d5f3f301bcf48caca71cfa91e9af018cbcc8a1e301a9e3a4e8bb59e6a7c6ff79abe0ddf729aee3bcbb18bcd8c8ef0187ff8f81a301a7c4c8989b57c7caf6df2fc98ca681019f8bc2deb501bed0fbf5ad6ed3fed3f15de1f3e0a50de4f6bee92daaafd5e1019cece68e9574eea7bdb724f1aa9bfb44b6e3b2f301b3f999eba7018bfadb9ac93bfdddf98d13ff9fa8af270fa08d31ed030201d9000e049201030301f801c4008203030000000039a2dde92af2abbb0203daeb18cb03030089030301c101b0008210cbd4effff50ea0b1e6ab87020189a0fd0195c93c000603af010803c40102b2cbf4ff02d88d83e333ab81cb58ec90af0294b1daa302b9f2e9871590e6ef3ad1f5d301d7fda4eb01fdbeb3cf02c8c0d19702ee81dffb01b9e38a8f01dfa498f302aaa6b6bb02cfe7c59f02e2c88cd118a4fbd563a7999d0188e8a88102c4adf1f502e9ef80d9458cfec16ace8da50287f9bcbd02adbacba108d8c9892e99d7ed01e9dfa1e1028fa0b0c502daa2ce8d0fffbd9152dc9c95789daaf901c39fc8c101e8e0d7a534c281b95a83909d01a585ade501cac6bcc902e7f1ebe11dcedae568d0f8ad018e92879102c9d7d18502ef98dfe94ab6ddd16ff7ecb50182d8b3e701a899c2cb01f39be0930298dceef764be998b0189ffa7ef01d581c5b701fac2d49b2889e3d34dcaf2b70198cd8fff01be8e9ee309efc8f72fb0d7db7ab2f5a3019ff4848701b2d4cbb901d895da9d02a397f7e502c8d986c90194bab0dd01b9fbbfc10284fddd8902aabeebed02bd9fb39f02e2e0c2833dfebfeb63bfcecf76a09681019be1a4e501aec1ec974f3fa4098b030200890000030316a69c82db1acba5d4c90201cbf410a7030300892694e9cad1038bea84a29b0204e3de1ca003a1000617013af9bfa9830193a88cf4a1020eab9b30f711000a4f0103030000030301e9f4d8bf01a8b5f6bd0192cbd5e70304b9c61ba11b00062a0123f1c9b70bfb98bd0203beb3189103030089049eab8adb08bda4d2d902018184f90192e60303008928000f0101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block36 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨37,1,false⟩],133,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_61Block35 (.nil))
      13 863 0x65bcdd0289bdaf0254b109f40303008903c79f9d15a991a902c7a3e114a995ed0287a68313e9988f0187aac712e99cd31a9a9cbf10e9a5db199aa1830fe9aa9f18daa3a50fa9acc117daa7e90ea9b185179aaa8b0de9b3a716daacad13429208e303020089030303ac94b5c90101f8c811e57200081901258286dabb038bb98dfce9020686981ee811000802af01019dcfcb82ed0180efacd8b147aef083b92aced1d8fd5aaceddec13dcccfb485048c92df8d01a6eba88ec138dbbf8cab1bfba0e1ef01a1fa97e6e7018599f9bcab01b4f895c1ef019897f797b35ed7bac2bb41f79c97ff2eb2daf99711d2bccedb0197d1b3d3d37af195a99701aacfb1aedb018def93849f54aed6afa737ceb884eb0188fe82dcc56c9de4b28932dda7dd9115fd89b2d545dba5b89928fb878ddd01aef9fe92d5019299dfe8992489f6e68307a9d8bbc7018da8cfc0bf70c8b1968302b8c893ed01a597ddc3a13787f4c18b27138fa435af01d8000603ad010c03ab014aa5d5ed739bcaf70180edc7a50306ae921ddd1300062a011dd5b4d539bfa9f70204fe8e1aa903030089048eb5f8890fc0bec6a30201b8ba9101a08f030326000a02de010303060002c3f08101e9ede3024cc809c00303008910ffe1c11b9fe6fd129ef4e51cbefaa1048dffef0eae85ab05ad93930fcd98cf07ebb9db128bbf97098accff13aad2bb18bad5990599ddc519d9e8bd06b8f0e90bc8f3c715e8f9831af8fbe1133c8108b40302008910b2b5c714b5928d0205e4901dc60303008914a1cf919101a685cbb4854acedcc68d1cf3a58f9101b7a8f7b0850189cdbff9892e96d18b913b99d49501a98cf1d2c77bb1ba9bcb1ffacbadd301b1dec7d0c7018cd4e697cb5ef9aee0cf03c2bff2d70195a6bc95cb53e4cfa1d3268997ead7018a91dcd6cf5cb6a59fd337acc3e6d709d18cafdb6dd9d19bd33ffe99e4d72990be899901baf4baac8d5fbdcbbe9531e29487990cd8b2ce9d019ebcaef1914385c0839915aa88cc9d01bdfbe0cacf0190a0a993d334e9baa5db078e82eedf01afdfdaed91018284a3b6956b96c7dad72711acb13396030202d400084f01030300000303018d948e8101e3fa8bfb0280f1b5f90305b18a1cc11b00062a010fa5fce11cf3b5e302049c8b199e030300890f82debedd0580f4ea9f02019c8fba0199c40303008928000f0101000100
      (by decide) ⟨66, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block37 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨37,1,false⟩],115,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_61Block36 (.nil))
      16 891 0x485b0b306b188910794fadb03539b0aa50303008919ae9abf22dfd99b35c2d6d33ef495af22a6c6fb2bd885d73ebb838f47ecc1eb018099990ab1d7f51d94d5ad26c6948909f8c5d513aa84b1268d81e92fbec0c51be99ecd259adda937fddae141af99bd24e1cb892e9389e540f6879d4aa7c5f903bb9da70cecdc831fcfd9bb298198970cb3c9e315e588bf28c885f731f9c4d336d2a4814083e2dd07a1d89510d396f115abf69f1eddb4fb23b694a927419c098e030200890f8fd8cf05859dc50201fcd112bd0303008901c1e3baa7ed40cbe8e2cf0205f5f5208001dd000802b101609387c89b32878181970195aea7ccff67a2a185fb40a5b3fcd71299adb5d375c0d481bb47b4cdbab701908ea483ed62829dbce905ea90aee101979dbdc1cd70a0d0b8a94294c9f1a501a5bbf0bd8d77afe9f68930c5a9a1a102b9a2da9d65e0c9a68537d4c2df8110d7d5d5dd01a28b82e8c945f2f5dac117e6ef93bd60c0c5dcf332b4bf95ef0195dbe5e1d767cfdf9ad340d2f291af12c6ebcaab75ee92969347e28bcf8f0190bbe298c562afdbd1c10697cec3b90197cafbd6a520e59ec5eb01b298cbd8d73bb2eec89d2712ed9e37b701d20015038301a7dfc0f337f595d16d8bb5c30307a3f01ef01200061801030303f797f4d301a7dda6f10205dab21bab12000618010ab987cbef0ac698e8b50201d390c901a6a71200063501053301fc9eff02b1d4f50253e00a910303008915e9e8970141d208fc03030089030302a9bbccfb0101fddc12982a00091901879c8af9b12d89aea8bb0205f9951fc110000802b101018bfee587f71efe86fee304bbfec6ab56fad4978774b598f6f307b4baeddf01acb1e68f973fb188868368d0b2eeb101bb8f88bf8d01a0cd8086d533cca1fdc15186e6ddad01a3c5bcae89018983b3f5d11c82d5ecbd21f3cebba574b2a48c8159f09bd3c901acaef1a4a50aaa82aaa15ce8d7fafd42a6cfc2c50194e5a593a101be84cffbcf5183f1f2bb36c1e9ba83018980bf8adf01a6bb83eacb39baa5e1b71ef89da8ff71b6f2f9db019ad69de2892dd5bfd8f51393b7a0bd65d28cf199018ef1b7d9c721f0d9d0b34b9084b8e12712fcfa36ca030201d80006530106060100000000030301a0c6e08701eab5d1fd028385a2cf0306dfee1eb41b00062a010ed692af34bfc9950205a58a1af5030300890af7e6deab0adb8deec90201c3dbfc01a3df0303008928000d0101000100
      (by decide) ⟨57, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block38 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨37,1,false⟩],103,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_61Block37 (.nil))
      18 888 0x77f0b7ad6e9ac4c302038c891299030300891200070a010506b50106000303060006a1dbb904a09bdb03cab191034af30b8e17000603ff0115e5bcef0eded4b50205d48422c60303008940cbe4c2c974a5f6ff9d1c9ae89ed54ff4fadba90192f8a3b0dd07938293c16ec7a78ce901a2a1b9c9bd5caee8faef019088fbb7c337fdecd6fb6bd7ff93cf01aedba7e98322f686cbe7018aaaabc58f01be84be81e30193f4f1ebbb088fd0ce9f6fc3f5c7c701a39e88849b26e1fcffdf5abc8fbcb302b180dbeb368b9398bf01afd7f6a3e123f2d586c5018ba6f9ffed01bf818cbcc142c581b885769f93f4d91e9485949151ee97d0e50bfbc782973fd5d9beeb01a789feb8931ba4dd9af70194f1c0a699098c9f88fd0182d982949f2710fc8e3beb01e900140499014eb8cdf901cf86a1a3019fbbe48903088e9b21aa1400082c01428ec6b145d2afeb0206ede81d0d000516010dc48fbec504c1afea970201fddf8901b3c112000c0499013fa4a089379a829d2785c6c51efba8d94be4888d43d9eaa133c5aec92bbb90dd5283fc8f49f9dea339e5a2cb31db84df09a7efc3019dd1d746a58acf3e9aece322a7bfcb1a9da1df0a88e68701fec89b2ee7a7cf26dd89e316c8ce8b0ebeb09f35879bd12cfcfde51ce8c28d14dea4a141c783d539bce5e929a8aa91219e8ca547e6f7d73fdcd9eb2fc89e9327be80a74e86ebd945fccded17a9c4cf273cde0af401a100060298010afb95c5013df409d403030089030305fd97cfa10101e8e613cb1a0008190155c7f4fec301dc89c299c10205bab421f71100080285017ba8888ba52cb2b284e94e86b9d1e101bed097a59501b382d0b8c9648cfab28d0185e181ff8536ebabf8c96f909ae2a3209ac4dbe741eecca8df01b2b8a9fc9301a6eae38fc757f58d898b79c994d6832ad3becfc756e0c0909f07eaea89e329bef1d6db019a88cfaa8f018ebb88bdc33fc5b2b7876199ba83ff12a3e3fdc34ac8d2e79d01bb92b0bad11da784add9018df0e2818d0182a39b94c133adc58e855581ccdafd068bf6d4c13eb0e5be9b01aefac391cf118f9784d70181d8f4d88b01b9fde3c1e56b888dbba901a3acfca5832711f2d13ae2030201d90006260106060100000000030303032ceeec92950efaa48687020897ab20de18000a2e011495e0c51ec3acaf0206cede1cfe0303008910b786aad105bd828e9b0201f4e1af01b0a7030300892800110101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block39 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨37,1,false⟩],83,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_61Block38 (.nil))
      18 865 0x1fe8596bd54d787bf02aec8ebad0305dda716ca14000802b8010702d101d686c6c5f506cf9da198d906c1cad6bea106bae1b191850698d2f6aef90691e9d181dd06849786a7a505fdade0fa893c96c6e5b335ada1b89727dad6dddf20f1b1b0c30afaa885cac70af3bee09dab0ae5ec95c2f30adf82f095d709ffc0e59ccf09f8d7bfefb309eb84f594fb09e49bcfe7df09c28d9585d309bba3efd8b709add1a4fdff09a6e7ffd0e303e5d0e5bc8d03dee7c08ef103d194f5b4b903caabd0879d03a89d95a59103a1b3eff7f50393e1a59dbd038cf7fff0a108c7a5f4d7db08c0bccfaabf08b2ea84d08708ac80dfa2eb02eae9c58e9502e4809fe0f9089eae94c8b32711c80782030201ec00053f010d048d0101b2b1f6f50195f580cf018cb683ed0307908424f215000802870113ba91c106be85eb0202e9c415870e00071d010703cb0101b8c7adcd3dc2b9ef0203d98f13a90f000501be01030600030306003deabaa536e590d928dabdc121d593f54ada9ee943d4f59d35caa2852ec4f8b92b82a3d323fcfa8715f2a6ef0eecfda337f2889730ecdecb22e28bb31bdce1e705b1f6af4acca7d33cc1d4bb35bcaaef12a1daf30b9cb1a749b1b8ff42ac8fb33ee9bacd37e4918129d9bde922d4949d4bd99f9144d3f5c536c9a2ad2fc3f8e12c81a3fb24fbfaaf16f1a7970febfdcb0ca9a8e505a3ff9901e1aab32746e20bc5030200890303038ea0e09d0101d0fb14dc01b9000502b101d1c7c7f197019b97eda5dd0204f2f223f11100080285015eadcbece11ce7fbedd5599c8fc9ad17d6bfcaa14ef99782c50db3c783b949e7dadf9108a28ae085479efccdb705d9acceab428dc0aa8347f0aaf737eac7e39b01b5e4abbdff32d98bbfe701b0d2ef9acb1981de8ee30196fbc1e9c713f0a1ebaf0191ea85c69309cda9a4c70187c78cffab04bbed81930182b5d0dbf701f38eefb97fecf2ca9d01bca186a5f57adbb6a6e901b1fe8ddf8d70b8bde08101acecd1bbd96ba781bccd01aaa3f3a9ff68dea3aaf301a592b786cb63cce787bf01a2c9d8f4f1618488f5e501a080fae397271084ad3e94030201d70006280106060100000000030316eeb1f901bcc2eda30199a5a8890307f8c922d01a00082c0127c4b99124fdc9f3020796b51ed4030300890387d49dbd0f93c8d2df020289bdb201babe030300892800150101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_61Block40 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨37,1,false⟩,⟨79,1,false⟩],85,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 271 0x3030200081c010303040300070101051a01ad040200051201053201800100054701df01000c6101000003c50201f11036190512390c20040e030c0503c1020300000303030300004c01cb012412451f28203e230106422302103200060101050401030308000107008108000e01ac0102cb02010005000704010700030302d1ac9d7ee3c6df01a894a4f503019dc50b9317000630010485c3bf01acc1951eacebc70349e407d00303008915b5b2fcb10791e6a9bb27e0e2dde9032dc59943e92a0008470103034cb782c9058efcc3c30223d8ea3c851100062e0105e996afe306ceb4efa10210dbea298b0303008901e4d2dfcf8d02878cb8aaaf020aa8d6d602ed9c030300892c000f0101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block41 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨37,1,false⟩],75,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_61Block39 (.cons rankEightThird13component_61Block32 (.cons rankEightThird13component_61Block40 (.nil))))
      14 485 0x502ce01c1f4f8fd0ac281e6ff0202a9a628ca030300890189ccefa39b61b7e2c7b7118dc98fef01a8b7f08dfb019f8de49cf776f8d7c19326cebe89cb01bdf8e587d74a8ec4eced21f9b8918901918ed2b3b168f9c5d7cd5fcfb9e6c937baad8ae501a6cfc7ad8d7ebabad1a9018ad1a3da8162bc96fe9d1291fdc6d501a9bca4c4e101a09298d3dd77fd8bf7f927d2f2c0b101befd99bebd4b92f9a3d322fdecc7ef01929386ea9769fdfa8eb360d3ee9daf38bee1c1cb01a7d3fbe3f37fbeef888f0bd4ceeda501a2fef5ebb152d4dcb3e92abfcfd8857694e3978b4dffd6bba70199d4e9faad2706fbf346a4030201ec000c5301064d014da8c8a301ced69fb144f28abb0305fbce27931300082c0137fbf18b42a1be8902068ce622d5030300890b94918f8f0ae4c6d4950201e1d9c401d2ee030300892800080e010501010301000801ac010303069704010007000837010701950149bbf3eaab18bed1a3b95df2c998d3031197f7278e1500086e0106080100800303060500070401070003030b8be6eb01018bec0ac00e00062c0118f2f6e3dfcf25c58ac995c51b918aacacd7033a9106e2030300890490b8d1b70128b69d3ff2030300890000000001e6bfb8e0f308a5e2ec82d1020d95fe24bc03030089030306000303064b00160101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block42 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨37,1,false⟩],69,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_61Block41 (.nil))
      14 272 0x540018203030300063d0101ccc0e98301f988ffd10287f6b1eb0304a68329a60303008919000501c501a9b3c11bf4c8830202c1fe1ab203030089110008019d010601d1010701000501cb01008003030705000701830109dd0200050d0109dc0402000005c1080005080105c0040204000501a301050401030307000299ddb501c2d0c7028aa8ad0301afa60be1030300894de0888f37e8d8c512cdc897035bad08be0303008930b1e4e90132d68047c53900085a0104e792c7cfb30487aeeeecd10214d99b2ddc0303008916000744010c01010738010c87f38127b9c3870207f8c019d6030300890a9fcfe2f303b59acbd10217e9c22cbb0303008900000029000504010303060300060101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block43 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨37,1,false⟩],63,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_61Block42 (.nil))
      13 263 0x30301dc970184970082030301ac9595cf39b1dcc56dcaa2bf0303869b2ac21f00082c0136a2a9af29f299fd020481e4250d00050180010fd7f5facb13aea99cb9020194c28c01e4fb1200066a010a0c01030302000801b201030309f704010007000504010303070001b0e4b10284aefb01bbc1890301b9e10c8d0303008904bb94a71fb1dccd0abb9eef0366ca08ff0303008919bb9681f528a0f7efa71da6f5c78d0335d99d49d2440008560105a4a9cf01e1b8c50250b307fb0303008903d885d8ed09cbbef9cf022a8b9041992100062d0101db8dceab02f485f4b902179efd30b90303008917cadabdc101a6dafbbdeb020c959bd8038cca030300892b00130101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block44 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨37,1,false⟩],385,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      45 596 0x3030d9dd4ff52da91a542dbc09f0301acf417a314000601a10102e6a2d8eb01bee4efe501fb9cddc953def4c30401a7eb1794190006049a0129e8b0f311d9a2ef05d1dbed36a1ffc92a9ab8c76ae48ddf128baac35edcc6dd0683e3c152d4ffdb0a01a0d016f72e0006340152f794e72afccaa316ffa5811bd2b1cd07d58cab4085a2e35c9dadff2c87fdc148a088dd188ad89f0a0197da16cc2e000871016bcce9854f92c0f71ab0eafd03018dc516910303008903030ed9dde306c289b504f39fa10bbc89bb0401869315f10302008974cf86d30b96e2badf24afccdfdd1b86c5e6910c8feef59f12fbfbeda716b282a9ab0485a4fcb507bbabb8b91d9e8fa1b30a0182d415d8030200896d000501010306f7b4b7d506b6b1db990d96f4bbfb0bd3eca6c704b2a6e9a903f1a48ced0ad1e6edcf07768015980302008917b5f2d3fd13f9e1d5e1129bd996d307e7a69bff06899ddcf112818dfcc902cd8cded510a385bdbb6f849fc70ec4fcfead0a738f15816300051e0185f3a2ffa108af8dceef2cd18bd58b3ee28ad8990470ac14f60302008901c3ceba8cc902a8b4e1a59d02dae7f4f1c701d39aa992830285cdbcdead02eab3e3f781039ce6f7c3ab076dd514e14c00072301949faaf2870194b2ca91a90194d988cfed0194eca7ef8f0467e614c7030200890303019ecf8696c1438ed3e9f515aebad3cf01cdf0f1a4ab01a090d88e8544d0a5e1b916f08ccb930761a414a3030200897683fbbae702fdf3f6e1d32785fdbce902e3eff8b98d0d81ff94a30294f1fabb8f0398e9f88ec5075d8213f803020089018100570101000100
      (by decide) ⟨192, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block45 : (⟨[⟨3,3,true⟩,⟨7,2,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨37,1,false⟩],347,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      23 249 0x203020306000307000548010203288d98c5010bf0c041a60c000816010600030336a7b5e3010affce40850e000812012aa7f2a9010ad3853fc303030089000003030303001500050801030306000000020306000bb2e1a7e303a2abe59504b8efe5a10ded8fe6810f83d3e68d06f39ea3bf0ab6eaa3e302a6b4e19503bcf8e1a10ce3f2a3fb0a09bab03dca4200055d01d2d7f9c9039ca1f4f5469da8c30189b5fca704a2d39cbd050996ef3da20302008910dac2d6ff03e1acf2a90de4a6b5ed0496d5f1f50e99cfb5b901a0b9d0e30daed3d4f735bdf0a10ab8b7b3e50fb9f495c70a08e4b23cd5030200890104008160002b0101000100
      (by decide) ⟨173, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block46 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨37,1,false⟩],285,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_61Block45 (.cons rankEightThird13component_61Block44 (.nil)))
      30 471 0x20304f3039c0082020306000c00060196010203049b038c00820303060017ecf5c32cabafe708a0dfc545dc8eb121d1be8f4e97839f368ff8b32a8cb2fd1285a8910681e2db0a0295b71a9b3a0006018e0103030edecafee10fe9f881c50abb81cbbb10afcec2f70b80d88ced050f968245ac21000625010675014cece4b701c6e4cbf90181f09fed01fbe887af0401e2dc1a8503021b000652010201000557010601000502ad010798cba155f9d0b51baecacf43dac9ab098fc3c51cfcaeed57f0c8d944acf1b71da5c2f309e1ebd10a01f6e319be0302008903033082bbe7010dbfb643b83e000801e60103030203060006000501010301ced7f6eb01c7b8efb501b8fae0c901b1dbd9930401d99b18d703020089000005c39db50101d0f618bc030300892aa0e1e53c9098e94587f4ab0e8af5f71782d1b96ba9e39128f288bd07d69b9331e9e3ff10cdf6d50a01c98b189a030200895ccbe3df5b91c0c3239db5c91eeecbf555a8b3d32fc7cba353ee90b76681b3811bfa85bd2e8da8870a01c2dc1881030200891a80bf81339cb3e507e28d9f53b5ebcb27fbc58513b3a7cd4197b9e95889c2f715dd93a32ccf9cb10a01bdd117e9030200892499c98d18d484af0201b8e117d90303008901d700390101000100
      (by decide) ⟨142, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block47 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨37,1,false⟩],241,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_61Block46 (.nil))
      18 772 0xde9aab32e948b871acfa98d349ba6c120d6c4c71eb6f8e74181a59b0af296ed2dbcc3a13ee1d9bb0a03c7871def03020089089da198a309e2bac0a502a08bd9d105d9ddecc108e490bcc50aa9a9e4c708fbe09dfb0ac0f9c5fd02fecadfa904c3e487ab0a6deb0ed669000601c10149e004c900820b90e2a1e902b2a1edfd03daf68ba306ac9ec5ef07d4f2e3950518f1b54f842500052e0107019a010bf303d300820303060003032abad7eb75cea8950e93c7f959a798a30401c5fd1cf622000801ed0109f4e6fd0297e1f9f101a482efd7039ed8c3ab02aaf9b9910562a60e9b030200892ee5c8d50116a2e74cc42b0008038d010be1ae95159dcec70203858b1ccc030300891ca39afb0c8f8bc701adf0e189048583ed01a5e6d9af055df50e86030200893100050a0105018001020303030600178c8d9d3d9aa4df14b3b6f50302eed91c950303008909bc92b5ad06e5edcc9301b9a3f9df06a8bfccbf7bf5fa8b0a9acbaab10689e8ccd503b3c3e3bb09fbf4aac707a5cfc1ad0a58c10deb5200067b01059dc9c5d709b081b6a307a5abe38d039080bce10185aae9cb051486f24ac41f000a7a0119c385bf23ed81dd27a5d5e70302e1d31bee0303008905ed98caf701aed1d0d104c88fd68d05e6e88ddd0980a6939904c1df98f301f7cdaf9f09cfd2af8152c4bab508aac9ba970a55ae0dd84c000501b301030a85dfc39504a784af8903accac18701b7d6e5833d9cf7810513abc549dc030221000801e00103030287b6c783018f9fedcd01b4a286913c8bacdb0401d6ad1bd503021d000634014b81a9c5b54cecd1c6c91980b8c1e74de2a5c79319f68cc2b10553c60dcb0302008933e39cf50112f78749982c000801870139f2a7b153bacb9536abb5cf2f9dd28b128ebcc5079cba8d2bd6e0a93df3f3b70ec7cae320e4ddf10a02cbfc1bc803020089038aa4fead9953ffc292870398e69bc3a301ab86f196c31794e1d3ff01b9c88eaccd01d6cac8d8e102f8fdf5b1af01e58be5eeeb0387bf92c7b90a50900dc50302008930b882ff011293e948f703030089018300210101000100
      (by decide) ⟨120, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_61Block48 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨37,1,false⟩],193,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_61Block47 (.nil))
      20 519 0x303549f1aad00820203428a08820082030304a9ea86e906ce878d8d01b8ce82a307e095d09f02cadcc5b50517c8a358a83100067c010a038301040002030fd404f508000a02800124c0e1dd18c596a13088add30c95cb9f23d8e2d12fb1d98917dd97950bf2f69b2fa0aec723b68dcd0a03bce320ef2e000601b60145da07b60082030301f889bbff0aabdbf79b52d8bed50ec5c594e904ecc1dca30518a9bb56fc26000c500128aaede137938aab12b183b90303ccfe1ff60303008902034b9306c50082020344e005c300825ccdf2a30c99b8aeff0bab95e8c109ced0dbc508e0ae958705199af554bb44000c01b90102030eb304920600063a01158bb3e913d08fdd12f2bdd70ec0d1b30de2ffad0ca7dba10bca899b0703cd8a1ee32200064c014ebc05de008202030e9b04870c000c01d40127c0e7cf08c29d8b3cf1fe8123e5a4cd14a5ffab43c0d3eb3996baff3481aec929d795dd24c289a70a03d3dc1ed22e00060190014f8705d40082020348d404f100820e97ded585068a96a4b90fe9c689b70283b28c930be2e1f1910519ca89518a030200893100086801030302030600058585d0a502ffaed9a905bd85a5ab06ad84cfb701e9d78cb906e584a4bd02a1d6e1bf0701b6c31dff03020089000002fff682f302e4e196df0295bdae9176f5dcf527d1f4a7056ee10ede0302008902030db803ea00820303066000240101000100
      (by decide) ⟨96, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block49 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨37,1,false⟩],139,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_61Block48 (.nil))
      22 207 0x50a010501a1010570010d310102aadbb2cf03b0afb69b0befefd3a50c9cb6a9e90489bce3a30510cba263ec1f0012310110ac89d4fd04d0a0bae10affc192ef078bc8dfbb0dbae9b7c90512aad861f50302008923000a018201054d019fc49c930ec8b49caf07d0d4d5a10ab3cfaad503bbefe3c70513e3ad608c0302008900000025000728010fcc06f500820303060002030fde06aa0082021300083201820302000926010203108305dd00820203060003034db81cff0082020340a6089f008202030303062100280101000100
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block50 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨37,1,false⟩],53,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_61Block43 (.nil))
      12 385 0x4000501d8010306000303060600071f010ef89fccd3138eb78d910232ebd401f3ff0303008915000a019a0123c4e1a92ba983e302019bc20cf30e00082d0155df84b758b182bd3baeabff03699a0a10000502ad0106cae0beed0298f5bfcf0230bfa34ebd10000a4d010deef4df0cbeeab50252ba09850303008956aae2a50126819545bd1b0008280140c5d7fb02c0c3a2a9021be2f037820303008978edc588d9010ce6c9de03a6ce20000636010c340140f12cc6008203030189d516c50082030303d582cafdf50888cab9d2e702508b9a01effb24000e01ae0103037bffdcef5a8f96e57fcea1f703019da70cd8140008320146fa9ea753ba8b8d57cfafaf0362b609f0030300890ad886878b1285f0f6d90681fafcf3032ef3e14d972a000a5a010cadd58f13edce850256d908df0303008902f888a0937dadb5b10229a8d344aa200008300101adf6cfab02e4fe9fb9021bbfa8359b0303008901df869693bf01db97b1e795020d8d969f039fd0030300892c00110101000100
      (by decide) ⟨26, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block51 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨37,1,false⟩],43,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_61Block50 (.cons rankEightThird13component_61Block49 (.nil)))
      18 264 0x62301030316f5db91dd07d1f3db9f178da1cab5030f95f65b16000d01830107b2a8ee9507eff1ae87020ef9dd51b1030300891400056901d083a89b019ad6b8890210f4d34bbf0303008901e8fcbbe689029b9d8cda830205d7988903ef84030300892b001001be010bd4e4fd1d88ceff0263b60eba0303008903030389ded49101839fc6db021cdee757f623000a4001030301e0f3a4a90119ada94deb0d0008290105b5afb3a306bd92c5e10216cded45880303008964b5d99fed0108a6cb9d03d9c00303008925000e470104c09da9db08fcf4c8c90abbe6fdc30304fea66cef1500081301018de4f3870107c5e66b99030300890f00080d0102030303060500200101000100
      (by decide) ⟨21, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block52 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,6,true⟩,⟨29,1,false⟩,⟨73,1,false⟩],75,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 235 0x1a7020100000303070900050601040003030303070700084401030300800303070003af9ade8de9018fde9fafa301c9d68098e10338aa06d51f0005019801dab894af0898829bad0981f09dd70301a8ff0bc6030300891800120198010796e5e30985aca906aba9a70301b6c50ba21200052c019fbd9105b4849f05909bf903019c980af00303008909d1d4d1039b9c9b04b2cecd030189d10ab50303008906fe8b9905d3c8f7059addc1030181cf0a9b0303008902a698af048bcda90881ceeb037aac0a8e0303008905ecc0b708cccac502eeee970373ce09f603030089010300816f001b0101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block53 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,6,true⟩,⟨29,1,false⟩,⟨71,1,false⟩],73,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 229 0x303030304000303030300800303050f0005130101f102010000030308000a000a01c00108fa80ef02fe80a504a8effb0301e4e80c970303008916000801a40109c5c9a706c0ddd108e8d4a30304faa814a30303008904938fe108848fd309a9e4f90301bbd70bb60303008905b891930591caf508aea3af0301a0cc0b840303008903b9a78707e697b505f6a2ab03018dc10ac80303008908b98ccb09bbb9a106bdadcf030185a20aad0303008907d9ded905f28fb705a4f581037de50aa00303008906c9c1a908ebcaeb02f998f90376ef0a870303008901030081019c001d0101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block54 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,6,true⟩,⟨29,1,false⟩,⟨67,1,false⟩],69,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      20 318 0x60c010489020100050005190104000200081901630201030006190104000303030300800303060b00090101050601060000000303080001030a000d02860104c5df810894ffb30685efd50301f9a70c11000539010290f9b2bb01dffbb68901cfd1b7a30305ebf616820303008919000a01cc010888efa509abafbf06b7ffd90305fca215db1200052c01cacad705ed88e108cce2d30305a09714f003030089049fe3c90888abcb0681d3dd0301c6f10be10303008907ffc0d309a89ff909e0bfdb0301aa970b3c00054b0103036b6700820303060003a5cb97018cc3dd0781f6a703018d9c0ad40303008908bad9ad02e8f38f04a1ebc9030185a70ac70303008906afc4a508e2f6bf069fecd9037dfc0aad0303008932e0b2fba910f5bbd3e3038a98f0dce10327e105f6030300890000010400816a00230101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block55 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,6,true⟩,⟨29,1,false⟩,⟨61,1,false⟩],75,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      18 301 0x303070600050601040003030400071201064901e902010000030300800303070001e1b5a94b91e306ec90a90343b407a51d000501b201f4cf86f705e3e7b7a10588efc7af0301ca9e0cd00303008918000e01da010191c0eacd02babbc3af02f2e4b6a50305e2a615f0030300890000000008e0bc93069f83f508ddb6af0301dab90ca90303008902f2e1bd07ced5c702c4f1ed0301baf50bf34500052c01d7e5cd019da1ef0787c0ad0301a4db0bb30303008905b5a1fd0590d0c308adfac903019b8f0b960303008903c8da9f07eba8bd09a1c2c7030192b50b880303008907e8b28702cdbbad07c29e9703018aae0aed0303008904f6d5f901d29cd3079993f9030183810ae00303008915fbaef907a98fd30270b80ac70303008901040081018200210101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_61Block56 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,6,true⟩,⟨29,1,false⟩,⟨61,1,false⟩],69,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_61Block55 (.nil))
      12 182 0x30310ad0400090f0105200173020103000709010852010400030300800303060900053901670201000006a6b1df028ce5f5048391eb030291ea0da903030089038df2e5e50289cec79701ddc2bcfd0306b5bf178a3000106401030303030400061901049302010400050f01010600810000010500810a00083b01630201000001e0d791079dfce302b4d4a103028aaa0d920303008901b8e59e8b3dccb4d9029ebfb1b303069efe16e10303008933000d0101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block57 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,6,true⟩,⟨29,1,false⟩,⟨61,1,false⟩],63,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_61Block56 (.nil))
      15 118 0x303030304000303070b0006170185020103000d0101072d0106008103001027017f01000810010bc902010000018102010a00060a010107008104000f3c010492ceaf0883f9ed09a9ddd70302a2960ddb0303008952a098a102a5b0d2cb61e5c6990306e6c417e1030300892d00110101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block58 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,6,true⟩,⟨29,1,false⟩,⟨59,1,false⟩],73,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      19 353 0x30304000714017701000632010800010404000a02d401690201000005000506010700020006140100800303070500053d0102ed02010000030303030700469c9103c0f99f07e8ddbd034bb607db0303008907fafa8afb02d3d3aea9719be4e30301e2a40d330005019d010e01f8010389f49dad0183a6df8f02b5ddbfc50306ba8917920303008919000801d10106cac4cf08ebf6cd09ccb1f70305fbaa161100056e0102a4f985048b989b0881bd910301e1ed0cc40303008909b5c7e30391eda107d984930301c1a00c8d2800051601b8ee8303e794c504cbf6db0301aaa50bcb1100055801f0deb303f9e4d507fbd6cf0301a0b00bae1100051601dbeba9059dbea708b29f95030197b00b9f030300890584e9c901d6f8c303f1988503018f860b840303008903c9a7eb0198b7f903dcad97030187ba0af73d000515019ed7d30787fcf902ada9d30374a00ade03030089010300811800230101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block59 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,6,true⟩,⟨29,1,false⟩,⟨59,1,false⟩,⟨61,1,false⟩],69,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 253 0xa1301070100080101064c0100800303080500082501080b01a9020100000006000501ac010501000a06010106008104000d01d70103030000030357c90401000003030303070006ddbcf281db6ce3b2f7ef0497e1f2899705eda191d1eb02f4f4b28cf504cab3d1d5c92f99b294b10284d8d1dd8502e9fc90f5e904bfbbb0bebd24a190fda501f9e0b0c5f906c7ccafd3c356f2f0c9d70481f1afdaff05d7b0cfa3d302df83efdedd04b4c38fa7b101bc96afe2bb1317f604ef0302008903030000000001d2b7cbbb4692c3e906bbf5d5eb03028ee60ecf01a30010230134ead9f90196cbedf33299a4d10307dcc919a80303008917000d0101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block60 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,6,true⟩,⟨29,1,false⟩,⟨59,1,false⟩],61,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_61Block58 (.cons rankEightThird13component_61Block59 (.nil)))
      19 147 0xa50010501011401af01058abbc308abf3c9068dc18703089c9518941200065f0103030200081b017b010006080108950201000500062801800303060400053d016d020103000c0f0106000000040005060107000303030300000897d487d502dd9c82c774b480ed0301e8d40dc61c00122601018cf581a301b3f9fb813bfdfeab0306d1ab17bb030300891800130101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block61 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨13,6,true⟩,⟨29,1,false⟩],75,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      27 454 0x30302000501840104e4c9e9af03dcb9b5c101cc98cde5448899f70514cf03f9029b1a0006018a0101f2b79b22e9d2b979ecfd1d9695852d95bdc51c9dcae71aacb6ab09b4c3cd03b9d9f919b3ec8d24b0f59708bbf9af13b982b90d48a5078b0302008911fdc3bf951eafeed2ab17ff8c9b97048eb1bfb71cf387e5e30a8ffa9bb916938bd3bd03affe89931ea4f5979b1c94d4afbf0bc1e7ccf109b1c6e59517f492e0870d3ded06ec03980302008901880008019901051e01f0cfcc9d02d9abbff909000501ca01030cd1039f0285070008450101e6decdc109faacd899049684d9f103a8e49db3089febdf9d0508fe02fe01fe2000061d01018098d7b4e3158cf2ebcf55fef1ddc503069502c801f2030200891b000701010301000e01011e01b701030301a8ab8ea10130b00696038803030089020303a1dcd99f0aa5ebc0c90b8ec7b4a504b4e4f78d059dc0eae90ca1cfd29301bca1d2af08c0b0b9d909a98cadb5038dd9b9e70a25f305d002f8030200890303030302c2eccdf8a70291adc7bcf901aeafbac69d01efccab9bdd018cce9ea5815b8f97e9d301dedbdd8b8f01ad9cd6cfe14a9ec9d98518dfc39dd70a1afc059602ef030200890199001d0101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block62 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨13,6,true⟩,⟨29,1,false⟩],63,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_61Block61 (.nil))
      18 969 0x2a6f4da018baffa02b789c002839da067d8c00579bd08a9030300892dedfe94a512e7f39ce30ddd90be9b1688adda9710fdcafbcf26f8f394c917d8caf8f12dd3f391eb19f6f5cda728c990b3a32ff29de6a10dc385bbe114ec92eedf0d36f8089a6200064c011ef6a5f2a71bc3be81b914ddee9fdd13aef6fddd0cc9a79c810996bfab9329e3d6f1df26b0ef80f121ed8f95891fcb9f9f951ebaa7a49b1c98b7aea71b87bfb3ad0d3a9607f246000602af010dc0b69342abd5f13d82aab519d4e4a332afd3bd14abb8e72d86a8810f828dab081cb404b802ab0302008927b9aeef08a891ad2de3f2a12ea7a5d921f3f8d102e2db8f0fb7e1f32295d2ad09a3daa915e2a5a51c81cae328c095df2edfbb9d0d559e07d9030200892de0be85029398d70ed6e9f30f95d7db1bd9a8f721fb91c515d6f79d1bf8dfeb0386b7ab28bcb18709a89ff92ede99d50fca88c70d48f707b701a1000702c801d0d7c7b513d5d5830ab993cb9708b6ffef0aadf4f68308f0f383d102e7d5a50be5a7bdeb08eba3d98707aea1e6d50a3cc306fd33000501ec010305daf6e9c902a38ab0b715f2b4f48313f2f4cdc30d839bdb9f09cbafa28d0fbba881910c83bbc7ff198dd7f5870593e2d5db15d5ebbbf501dbf69cc9129dff82e30d35fe06e303af49000659011c0487017eb2e3019ec2fb01fef3c3019f9cfa01bfad9205678307fc0303008958bcb9bd0289f1a1d11dbee8bf02e2cbd5db76999cc9053b9c07d5370006018c010303030304002dd3ddbb25ac8de914dceec525b09e9914e0fef50cb9afa30cbadfb304938fe11aa8aef125b2feb91280df9f1d8baee709d98fcd0d50b707bd3f000501fb0197ffcbdb01f68ca28f0187ffeec9039ebe939502b0b1dfcf0544e9079c1d000601fb0101cfa0d0f30283e6adff02cf86909156cce4d501a1ecc6e705398e06e303a71f001802a40102c19686cd34ffb2bee326d2f388af2797effbef18ebb0c5bb11d590eaa120a48edab5198deeff9b22e1d8e1b30ae1afc8e71bcbb9869903cb8fedcd14b599aaff0d39cc07c746000601c6010e9d93ac429fc6ce168ac29a031a8904a102a30303008917f4b7ad18dad5cb1aa79287278af5e728d7b2a329bdd0c12ea385f52f89a4933091ccbb30d5e0cf30f7ead931bbfeed31de88f70d4e9d07b00302008903d190e5c502d5e99cc903e7bfd4a7029895b88b03a9ebefe90542f8078f030200890203199f99cfb306a48be2b51a82ac9be90af6fbacf901eafddcd50bda8df9af0da0b3929b178fc3aef507b9baf6950e83c5ded111a8cb92ef17f2d5fbab1b97dbafc90d37c606d703a30302008901c4001b0101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block63 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨13,6,true⟩,⟨29,1,false⟩,⟨59,1,false⟩],61,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      21 381 0x63e99002a7fa9a01f685d202b7b68001bcb3970501aef909c8030300897ceefef89501819ac096c90181f78b86a70183b0a0e5e301848cebd5c10522e109903f0006280103030000149283df976fcca3effb66e89095ad559fe8e0914cbbd585c3052bf608df220006390101a5faae01f4d7a201a1da8b01bbf987028ad5fb056d8608b40303008901a084cfbb018be9ecef0181dcbbc90315d004a002b803020089000023bffa9b1ec990f914dbbeb529ccc68d1fdef3c91ae88aa72f8ea0d72a97b7b512fed18920a9e4f10e87e7e71bb2fbcf0990fec50d60e5089a0302008925cbb18904fd899b27bed5b710b0e3af0183a1cf12a487dd168ad0b927abb6c72ddce4db17fdf4e70d8ebced299edaf51eafa2fb0d52e907f603020089020309dae5c3e5038bf6a293038dd9b9e7039bf2f787039dd68edb09eea8c88109f3d28efd03a4e2edab03a6c684ff09f798bea50a44dd07b7030200890303030306f7ecbeb304f4b3c7a1023a86079403c203030089028900270101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_61Block64 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,6,true⟩,⟨29,1,false⟩],53,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_61Block60 (.cons rankEightThird13component_61Block57 (.cons rankEightThird13component_61Block54 (.cons rankEightThird13component_61Block53 (.cons rankEightThird13component_61Block52 (.nil))))))
      22 174 0x30303030505000501930109b4c3cd06bb86b305bd9cd50301a8d60aea03030089030307002886d182d9012e9a06840303008907aa8ed4ab08dd9f86810998f9ebf303018ace0aba0303008941000a4601060007aba6bb02b98ce907bbb9ab0377e309e80303008904e399ed04f5a39308a4ebb903718709dc030300892c001839010303050006b9b48508e69bdf02f7b3f50370f209b80303008902001b000608010103008104001f0101000100
      (by decide) ⟨26, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block65 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,6,true⟩,⟨29,1,false⟩,⟨47,1,false⟩],75,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      27 401 0x30303030700049982df01b380f503e59aeb0357bf08a7170005018201ecfcffb907f3c3e9db05e3b982ed030286bd0eb20303008918000b02be01c5ab929702cbdefb9d01f3c7f8ff0307be9c1813000501e0010000000006d8d4b105c78bff0596c99903029bc20e85160005018a01babfe701e8eacd03f793b30301f2cc0dc7110005028c01839c9307a9beb905e284d70301d5e30cfe1100054801f492ff04faf69908a6dcbb0301c9a90cdd0303008907e896d905f6f7b708d087c50301be840ccd2700066e010303060004a2f4b30889b19909abc5bb0301aa840ca00303008904ded0fb089da5b102df8cbb030191f80c840303008905818ecf8d01d5da9aaf479e88e5037df10bac43000512019599d1e131ddf0cb0274d90b960d000528018fb2b78301c8dd81b9026dfd0af603030089030301bdf997df01e5c5b6bd025d8b0abd2300055f0100008103001e01010e4101018be1b8a32ecb92e10fc3dbcb0306d2c718a80303008902d9c082817395abab01abafb3d90305d7e617be030300890107008133000d0101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block66 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,6,true⟩,⟨29,1,false⟩,⟨47,1,false⟩],69,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_61Block65 (.nil))
      13 170 0xa5e010601000e4b01060100053a0101c90201000007fbb6d909a6f1fb038cfba90302e3b20f970303008901fda4cadf01d9b4be9502d2b7b4c70308aa981aa50303008935000d1b01030303008003030800010600810d000d570103b9a0e907e695ab02ccdcb9035cec08d20303008905b0c686eb04f7e4b79d07f790fca7030296c50efc2a00081c0102de979ab101f9dad8db539e9dc903088cfd19f70303008918000d0101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block67 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,6,true⟩,⟨29,1,false⟩,⟨47,1,false⟩,⟨61,1,false⟩],63,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 140 0x400103c010fd10209172f7c1075080601020a0502000000001400051a0180030307040005150105f1020104000c17010f6a01070101030100090101052e01f3c2aed3a5012ff109ba0a00061b0102a1ebb18b03f2f0effd01a6a5cfff0301e6b610b01500081c0102c0fbf9cd01effca38f4ffee1850309d8fd1cae030300891800130101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block68 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,6,true⟩,⟨29,1,false⟩,⟨47,1,false⟩],61,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_61Block67 (.cons rankEightThird13component_61Block66 (.nil)))
      17 96 0xa1601070100051b0102e9020104000c1d010615010f1c01030303030080030300000303080d0014420106d3d1f505c5b5eb08bfc7810302f8ce0fd00303008959e3a2f302a7f1d69102eccbe79b0308e9ec1b88030300892e00130101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block69 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,6,true⟩,⟨29,1,false⟩,⟨47,1,false⟩],53,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_61Block68 (.nil))
      15 123 0x5debcbd01f4e9bf07a4d89d0325f4049703030089030306001900081201070100051a0109ff02001a1c0106dd02010000000003030a00060401008003030605000a390105c3bbbd08bef3c709bdb0f50303abd710d30303008902edd4949b01feef81a901d9f7fb83030a83851cec030300892f00150101000100
      (by decide) ⟨26, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block70 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨13,6,true⟩,⟨29,1,false⟩],49,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_61Block64 (.cons rankEightThird13component_61Block63 (.cons rankEightThird13component_61Block62 (.nil))))
      26 464 0x303030305002ad3eea1dd02acadd694eb039590b0f7ff0bb3a88887749682eb9b02f5efeadea90295c78684dd7ccff8f4e301e5b2d3d7f74cbbc6c7fd0a279f08fd42000648010303000002b7d1ae80fb01f78694d8e575efe288b903a988c3c89502a7f290f7e901e7a6f7cfd302a2d2b1f4e301e28798cccd60f0e5fca120a5ccd48b0a2fcd08cd42000602ba0101f49d9202b5f4a001bbe5d767a6e001a8fdee0569bc08a20303008944c3e6d04aafe88e18e5a2da031f9a04d402b5030300891195c19112f8bfe316bebd877f99ab04c596cf06a895a110fa8d8d12dd8bdf04bc85a316a38983069f83f5188687d5088282c70d5dcf0888030200890cd385931a88eda50385afcd12a5f9fd2d91caa108d8a4b727ac87a702f2e1bd0495bd811ddeb1e111cba5932b9499f31f818da50d508d07e50302008902030d8ac8b9ab01bcb08c8d04df82e7c104b5958cf107d7e7e8a509a99195ff05f1c7cda307c2f0fafd0ae5c3d6b10cb6ed848b0a42bd07a8030200890303030307d091a0a702f7a6ddf911d9babba50f87ccbbdd05d5f7b7817d8cf4d3158fdfaacf10b6f4e8a1028f9999e107859fe3c515ca97b9bb02acb5a19710f1acf78d0d3892078503bd0302008902b800310101000100
      (by decide) ⟨24, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block71 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,6,true⟩,⟨29,1,false⟩,⟨43,1,false⟩],75,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      32 485 0x38b9f8104ada4ef04e3a6e90302dd8f0f8512000501d101b4bcb0eb66e9baf922a393d3030897ae1a87030300890000000008dabdd509c6c9cf09eacdcd0302b5f20ed62c00055801b4f2ef07e4dbad05f5e3d3030289950e100005420109b3d89303919db107d8e9c30301e9d40d1100055e0107b9e3f7099181850385d5d70301dc860da71200054801e0f9d508c8ddcf06978f890301cfdb0d961100066d010303060007ba86c705e7c7b108caf7c30301b9ed0ce70303008906c9999705c1f8a101eba88b03019fc10cca2c00055001ecbbd908ccc8fb0698b2ed030189cc0bee03030089028991a2cd02fcf7ffcf027fc60bd70303008947b0a7e701b0dca78502789b0bb636000501e1010302a0e5fe8b0286bf83a10265df0afa030300890584c6b28105d096fc8b09e2dc80990360c70af1030300890c9df9be930897a19fa906eaaebfdb0359b90ad60303008904b3c8d1ed09fea6eeef03aa8cfaa503548c0abc5800056b010000810300200101167d0101f5c5908702dbe7cfed01f8f5bfef0307a1d719b6030300895a83d5ad01a2feecaf01bba7f48503069bbf18c62d00053201c5e1d1c501c6f3c0b702cca1dffd0305bcfe17c2030300890387b0ace1038cb6848b038e8da19903059493178603030089010400813500150101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_61Block72 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,6,true⟩,⟨29,1,false⟩,⟨43,1,false⟩],63,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_61Block71 (.nil))
      16 215 0x4000613010701000601010a1e010618010a1c0106b50201000006000a018901030302000d59011198bdaf0400051d0104dce198f70348c509b70303008903f4b1b5e901a6e5e7a303c9ef82850301d9cf10ab2300081c010292b3e3b75bbbf6bd02a8b9f1ff0309d2f91ca60303008918000f350197be8b06b1af9d08e3c4e7030aad811bbe1100064e010303020006040100800303080500103f01099bdafb03899ea904accfa70302f9e80fd30303008901c599d9fd01c6dbc39f02cc99e0f50308edb91b8e030300892f00110101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block73 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,6,true⟩,⟨29,1,false⟩,⟨43,1,false⟩],53,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_61Block72 (.nil))
      14 212 0x7d4f6f102c6fcfb07c089b10329b804af0303008903030618000d01ce011ee902413027380e0f24043c010a051ee70203000008ae958102e4dcab07c9fec10303d3bb11b4030300894af9ccff019dfbbef534d3eaa7030afab31e933e00107f01030300800303030308000a6b0109e30228051b39022a0941110c04110c0502000017998debe10195b8afc18b78d5bacef9033fbf09f10303008904b9b1d6f307e2aadc9908effdddfb0301bebf118f4200081b0148bf87a902a290a2a360dae0e1030accb51dd4030300891700110101000100
      (by decide) ⟨26, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block74 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨13,6,true⟩,⟨29,1,false⟩,⟨43,1,false⟩],45,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_61Block73 (.nil))
      25 516 0x856010899a2d8e6c708b993eabced0227d606a30303008909adc6a68b17f2e7f5d90208fec421e4030327000a03d7013dc7f1c9efdb3bafc98680f313e598acd5d1030499038402db19000b03b20182020310f108f00082020314a307bd0082020315d906ed0082030309c096c7a522a1d3db8b28f790828f08c7f6b99f0f9db2e0a327feeff4891191e6e8cd29f3a3fcb303bee3c0c305dba2a2ef1ca0a0d4a91ebcdfb6d50a949fe7c70d4fd308b10302008909868fc1d90acbdbcde70dd6f3e68308e2b982930bedd19aaf0db39da6bd07ede7dca909b3b3e8b70cbecc80d30e84988ce10a44ae089e0302008914d7b7dc8f1e82ccbef130d8f684b530be98bcd511a5b486991ad0c8e8fb20e4b7bdc72a8fcca0a925f9b8d0810af6e7e9ed2fa4cdb2e314a1fccccf06e0d499c50d3afc07e20302008906fed7e5db08add9ad850b8bdcbbd90fe9dccaa901b5c6f2ad02e4c8b9d70afed1e5d30cadd3acfd0f8bd6bbd110bad882fb0a36d507d302a100053a01b0f0f10fe2e0ce970badd283d30bf0cbb4c307bbbce9ff05a0f5c4dd09f7c0e7d907dcf9c2b703a7eaf7f3018da3d2d10a33c207bd03020089078fcacd810ee89ecadf0d87addfcb1092bfecfb0eb1cf81e704f88a98f510e7d0be8907ae8bd5970bf3c8dacf05cd9aea8302ba83f1dd0da5eee7e10a92d7efbb0d2faf07b603f4030200890185002f0101000100
      (by decide) ⟨22, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block75 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,6,true⟩,⟨29,1,false⟩,⟨37,1,false⟩],85,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      40 434 0x42de868b013fbb08e90303008909a3cbda85038beec8d70183fa989d0301beb20fa42200083b010303028801bd00820303060001c18da79701b1b3bde502438308a4030300895acdb9b903b0bc9db704a2b6bee10301c9890eac03030089000000000693b9c305b0838501e5abd70301f1b20e9a4d000801ce01060004acdae9088cd3ab02d9c6b90301d7ff0d1300066b01d1cdd905efb4b708cdc6c50301b9b00dc70303008906e5ebb708f583c509cfb69f03019ff40ce50303008904cdf3db0897dbd10686e3df0301949e0ccc3d00051401ae928ee9018fb0daa302018bda0ca80f00065c0101a0b5aa8d0381f6c0bf02769f0be70303008907b9f7d4af0ab0d1c8a50badc4eef703709c0bdd0303008974a4d9dd08c1a8b38f06f8b0f0fd0367fa0bc00303008905bb9581d3068aa3d58106a4d39bbb0361dd0ba5560006110103031b8df7d301528e0ae30b0005390103029baea8a702b39cda8d0248950ab70303008902c5e68c816cccd9ab2499c8b90345fc0ab02600052901888ec4cd0143ee0aa20303008903cec7bccfdf02dfcaa695b502bacb9ed7a7033fae0a9c03030089010300812c004d0101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block76 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,6,true⟩,⟨29,1,false⟩,⟨37,1,false⟩],53,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_61Block75 (.nil))
      25 462 0x4eeb9bb01cfbde903eed9e703309404db03030089030306000782d5f705d58cc108c4e3f303039dd712e22b000502a5018eb3c7d102e48cb7db0380d4dd890309d98620c1140008320106fdc2c7a28d0bf1d7d3f3ef023cd412ba110006190113c6fda70290bdc9cd5ae9edef0309f6a41ffc130008350102bcc789e302cbcb8fb16ec3dabb0370be11ce1300061a0102df9ff5d9758ad1f301ac8195f10309cc881ec01400082d0115dacbbf010187a2118e0a00061b0101e0d9dbfd02d4eebebf01f6cd8fb50309ef861dd1150006460100000892a0a309aebfe909e2caab030ae7f81d9c0303008909b5bee109e4f4d309f4dbf90309c19a1c8c030300890793d68705dae1f1059d90bf0302e8920fe90303008900005ba3afa902a8b1daa302ece193a10308b8b81bb45a00053101c9d5c78301c89a92a142de868b03079cbf1abc1300054b019bdf9aeb02e8c5d3b9038292bbd30306aed419ad140006490194a1cf01b4af85e501c18da7970305ff9918ec1300053001f7ecd39d01d7ccc0ff01ccecbaf50305d49718cd0303008902aa9ec6c163b4eceb2191cef90305aca818912b000519018eda9b9702b9c3fe9d01edbef9ff030587fd17f503030089010400811c002f0101000100
      (by decide) ⟨26, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block77 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨13,6,true⟩,⟨29,1,false⟩],39,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_61Block74 (.cons rankEightThird13component_61Block70 (.cons rankEightThird13component_61Block69 (.nil))))
      29 497 0x2191cdd7b410b6d0b9eb21b5fabb9210d4f5e2a421c289b1dc0556f605d3029a20000601b101050003030505000603ba018202030ed909b4008203030000020313fe089c008207f6e9892791eed301e9ddef02c3abb70f8aa8cf2ea5ae99228b97e50fb78fb328b692971bfe8ccb15e289e509aa8499038e81b30d67fc084d000501db012896d4c11c99ccf7049fbde30c8afcb325fffb9b1a82f3d10483d49129f5dac309a9f6b711fbcbaf2f9bfce905fec3e5239ef59f0d5bcf08c0030200892bb688df2fdc8c9d3193b8870356a308aa030300890303030309cdb198b10ba4ddeea70ed3b79a9329c981f8f3028a9da49703e1c9fa8d0dedd5fdd10fc582d3c711e493c68f12f3dbffb313bbc09c8514cb88d5a91592ecf1fb0d48ef0882019c00050185019ebab2fd0987d9ab9305f39988d70a9d939ac70788d2f88b0cf1f1f0a103b4b188ed099dd0818306898fdec70bf2aed6dd0a3ec507f0030200892ec19a838b0597c597f516a2b7b9c909ac9fd2e91ab791f4bd22fccb85a724ae93eea32cf3ccff8d17868fedc50c8fb1a4e11fcbc8feaf14d4eab5cb2891828f990d35f907b70302008903c8a3c1b503ebabb1cb04b1bb91f702c4c7b597038ad795c303addf85d905808ea6dd05a39696f305e9a5f79f068cade7b50a328107a803e60302008901c100370101000100
      (by decide) ⟨19, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block78 (hcut04 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨13,4,true⟩,⟨29,1,false⟩],45,4⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨13,4,true⟩,⟨29,1,false⟩],33,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons (rankEightThird13component_61Block31 hcut04) (.cons rankEightThird13component_61Block29 (.cons rankEightThird13component_61Block30 (.cons rankEightThird13component_61Block51 (.nil)))))
      20 229 0x601aa0100005585dc9b6091c6b163eae9e30307fbc74f9614000727010504010801c80107bfa3899aec0b98ccbc8f920208de01e501831300081d010aaebdf9dd03ba94d39f0193b1c6b50319c89849b80303008919000a660115d3a5cad1079be1ee9b02b3f5fa8903218fb3469f0303170008230110aceaedc99709c787c994a20f89d092d2fc03059804cd04b5030200891d0007200182020318a911f60082020325db10b5008202032af30df600820000001c000d260118c5a0a308978ae102dd83cb0301b391098b0303008903030619000c01010504010303050300080101000100
      (by decide) ⟨16, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block79 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨29,1,true⟩,⟨31,1,true⟩,⟨73,1,true⟩],175,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      26 95 0x120e010e6d010b410187020200053201860401c5020306000665010c4b0102f1020300050a01f00402000400061e01cd0100101e010d2001a90100062001070c010f16010303029704010000030300800303070003030713002e0101000100
      (by decide) ⟨87, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_61Block80 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨29,1,true⟩,⟨31,1,true⟩,⟨73,2,false⟩],195,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      23 125 0x3970201000006000c28010801000501010512018b040100000500052101e3040103000b21010c1701bb0100062501ba040200051d01090e01ab01000d3101a7020000030302a604020000391a48282d1019375c2135020c000000030308000000029924000c0e01029302010005000504010303070300260101000100
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block81 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨29,1,true⟩,⟨31,1,true⟩,⟨73,2,false⟩],153,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_61Block80 (.nil))
      19 173 0x6e30200060f01e204020000000006c5090005490106c4040200003567184160261e0417260b2e02010e1500091a011024100a3e12034514101204321e0601101100070187010801000b790105bd0200060d01052201058b0200050801058a02000c150104bd020005080104bc040200000600180a0106060103030700030307002f190b06482e62073b070a0000000a39116f152712571e2b0a21000b1101030303a5040106001d0101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block82 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨29,1,true⟩,⟨31,1,true⟩,⟨73,1,true⟩],129,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_61Block79 (.nil))
      19 157 0x801b8011c0e010e019c010a019e010303079904010000000006f70c0005220106f6040c080a24191c05011e1806030c050100030303bb0404000005eb1d00060f01ea04020000000005d50900052a0105d40402ef0500062a01ea04040000020701ae101a0f0e01080f00093f0104ed020000030304ec0402b7020100030302b604040016001110010604010080030307000303070900200101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block83 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨29,1,true⟩,⟨31,3,false⟩,⟨73,1,true⟩],199,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      29 160 0x303080003030807000701b20104d50200050d0104d40200050d01ff0100060801fe040203001041010801000501820103ad0201040009270191020100000500051d0189021e05553513186801023b02010c050385020300150012060107220102cd02176108241309030701b2050a0502cb0203000002c5020100000303030307000106008102bd0221367008111e3904011704010c05023800370101000100
      (by decide) ⟨99, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block84 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨29,1,true⟩,⟨31,2,false⟩,⟨73,1,true⟩],153,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_61Block83 (.nil))
      21 207 0x303020006490117bd040104000801e80116010006110116f80402040006360114f90200051b0114f8040ad105000536010abc02000836010ddf020300050a01de04020300067f010dcf04010400066c010cf30200051b010cf20406bb020100030306b904040e00060184010af502000508010af4020007150105110108e1020005080108e0040200000600120601030307000303080001af4413019c240c01310b170a030c17000f2801059104010400061e0104f1040100000303070000000c00101201030302000f0101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block85 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨29,1,true⟩,⟨31,3,false⟩,⟨73,2,false⟩],175,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      38 194 0x50601052e010700030305ed0600060801ec0402000607019f0200000303059e040200000000030304b304011400073101d3021f080901d607041371310c341e0e010e0503cf0201ae0b341505070194190c2f2d050c0503cd2800093501a702028f0f51211105110b0d30270702010e0503a50202b829243d3e0c040910170190240f2d3001100503a30205000030000701010302e30215042f1d241d2f0e460a02010c0502e10203000002d91a0006080102d10201000003030800490101000100
      (by decide) ⟨87, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block86 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨29,3,false⟩,⟨31,1,true⟩,⟨73,1,true⟩],213,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      28 282 0x6029e010400030307050007130103d30200061501d2040203000b4501cb0100060801ca040200097b0103a7021741060206026e080804360204010e0503a5023c2e2e6c070404092f0808010c0503a3020500000303082d000501be0103a102000506018902010000030307000107008102f9020b350937170f143c0b35060301010e0502f52200055601ed02171b29341316420f060a3e0602010e0502000003030303070002df02381044150311018311080502dd02112c3f341114062102030a0502db0205000002d5025b04382107091056290701010c0502d15100051701cf0221223907077442250b08040d0009180102cd0201d33834174c15390e02300c050c0502cb02030000030300800303071f00340101000100
      (by decide) ⟨106, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block87 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨29,3,false⟩,⟨31,1,true⟩,⟨73,1,true⟩],167,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_61Block86 (.nil))
      19 228 0x3030ecb0600070e010531010abf04010000060006060103030700030300800303040b0005018501125522100e483b030182540c0c000548010501ae010601aa010c018d01f70100064001f6040200002401823e01b0260c0d2e190c1100086601420f34233147050192173b2b0d0d00065301010700810400094d01d90100060d01d80402000005b10700064001b00100064001070001226915020b3b03096606480c5412071013000513011404223055180802a605010c010c0e000b2801058f0200050801058e040200000303080900070d01030304a7040106001d0101000100
      (by decide) ⟨83, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_61Block88 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨29,3,false⟩,⟨31,1,true⟩,⟨73,2,false⟩],195,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      36 186 0x3030303070005e90800050d0105e80402000004e702090005018a01e6040203000b2701f50100060801f4040203000a1201050801c30401000003030700050601073901030302f7022e02115823222b5b32600c0a02010e0502f50203000002eb02152601a9061a1a460d3b6017020c0502e702033100063601040001b8019d0c1a025864180852120803020e00000003030400000002e1021835424808134d193f2d0d2614050e050200003200050101030100450101000100
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block89 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨29,1,true⟩,⟨31,1,false⟩,⟨73,1,false⟩],129,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_61Block82 (.cons rankEightThird13component_61Block81 (.cons rankEightThird13component_61Block84 (.cons rankEightThird13component_61Block85 (.nil)))))
      15 152 0xa170129c9020005080129c8040200000600050101030100082c0112c7040100000303080009720105160113010109500100800200063c0157d30200087301409f0200054e01409e0403130802030c210c01022d30180c04083001120501000303208f04041f00090101110a01060601030307000303070008d70a00060801d604020300050c01090f01030308a304010600130101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block90 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨73,1,false⟩],129,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_61Block89 (.cons rankEightThird13component_61Block87 (.cons rankEightThird13component_61Block88 (.nil))))
      22 135 0x30304000801820119c7eb97010695e721b5030300890e000c01a201010003030382d70401000020c50d0005080120c40402000500120601053c01070003030400050a01f10401030006220106c904010400120101103a0105160180010008180128d10401000006000501010301000c100112af040104000a0c01030302000d0101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block91 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨29,1,true⟩,⟨31,1,true⟩,⟨67,1,true⟩],233,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      23 120 0x3030200143b01390b2d2d010a100c0c180c0604030e00001100063d01a5010005080103a402000f6a010545010e0a010606010b4a0105040103030800000002e10800062301e0040200000500051901d7040103000e190102cf020005080102ce0402000003030080030307000303071100280101000100
      (by decide) ⟨116, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block92 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨29,1,true⟩,⟨31,1,true⟩,⟨67,1,true⟩],191,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_61Block91 (.nil))
      17 209 0x303008004000a01d00107312105180c0425311d0d190c0000004e0304011c30541107010a1b000b2001087d010b020b3f0d0a0a0f02290a000940010e3a01e30402f50400066801f104030004000572010c6e013c1d280224120c03210a02010c0d000b7b010303059704091f101927100d0f03020a051100052501cb04030004000a3b01054c0104af020005390104ae0402990201000303029704040000030312000a0c0100800200060401070003030303080003030800000003cf020000030303ce0401e902031c001b0101000100
      (by decide) ⟨95, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block93 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨29,1,true⟩,⟨31,1,true⟩,⟨67,2,false⟩],243,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      23 150 0x303000003b1022165261808162e21412406010c0503af020319000b0e01a1020100000500140a010a47010800000002ff020700050e01fe04020000010700810900051801f30100051801ef01000c18010000030302e90401000002db0c0007140105100103030200050a01c5020100000303070002c102111605100b010e0a292b18012b020102100502bd020322002b0101000100
      (by decide) ⟨121, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block94 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨29,1,true⟩,⟨31,1,true⟩,⟨67,2,false⟩],193,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_61Block93 (.nil))
      20 202 0x789020300053a01055d0122480215121212203a241234080c0c0303011200001500074b01070a01f3040100000500052b01b90402000b56011726460d1f1a0f71120642010c0d000901920106890200050801068804020400066a01030308030007750104fd0200062501fc0100062501090e019301000c25010483020005080104820402040005360103070200060a01db020100040005040103030700013a07010d330c27033a0e361b0a0e1300050c0108000107008100000000030303cf04011000210101000100
      (by decide) ⟨96, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block95 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨29,1,true⟩,⟨31,1,true⟩,⟨67,2,false⟩],153,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_61Block94 (.nil))
      16 111 0x301000522012b87040100000303080006420103032aa504159302010003031592040300000303008000001abd1a000508011abc02000e31012572020b10067c671e5530010c0d000d3f010fc102000508010fc0040200000600180a01060601030307000303070700180101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_61Block96 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨29,1,true⟩,⟨31,3,false⟩,⟨67,1,true⟩],257,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      33 161 0x4f90201833d07591a0b01992b101a0d010c0504f702030000190012019d010800000004ad0600061d01ac0402000005000513019504010300081301048102000508010480040300155b010107008103b5025136096103120c1f011b04010c0503b1023c020a2001911001091e0602410c0503af02052b00091c01970201071c022b500d193a20201c04010e0502001400190601030303030705003e0101000100
      (by decide) ⟨128, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block97 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨29,1,true⟩,⟨31,3,false⟩,⟨67,1,true⟩],191,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_61Block96 (.nil))
      22 178 0x6660105010103000003000c380119810401040006220113fb0200084c010303382a060802064d1a0b281f0928010e1100070c01060101060e0110d90200060e010001000510010ab104010400082501050801ab010007250105390106fb020300051001fa0402000535010641010303068904050007330165340e5f0f6101042d2f30220e010e0f00052301010700810000000005eb020000030305ea0402000005a1020100000303071e00280101000100
      (by decide) ⟨95, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block98 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨29,1,true⟩,⟨31,3,false⟩,⟨67,2,false⟩],201,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      40 134 0x3030ed506000c0e0108d3040100000600083b0106fd0200061f0106290104fb020300050a01fa040200000500050c01db04010000050006100104c1040100000600050101030100050801e304010300052801bf021a14214e1c2e32717f2e02010c0503bb02303921014802160e018224600d0c050400000303030329004d0101000100
      (by decide) ⟨100, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block99 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨29,3,false⟩,⟨31,1,true⟩,⟨67,1,true⟩],283,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      28 211 0x83a0104ab020005080104aa0402000500050e010c61010080030307000735019531104830485d040a001300082101051101d30401000400064001cb020200052501ca0402000003030800000003b1021014261a25070d10685008010c0503af02030021000c060107260101070081038f0202019105030403222730010f30080601021005038d020300000303030307000f043867062001c73912070a0000004e06600c4d01053e1e74040a430d0e440009200102ff02130e173b0d0309343404314710010e0502fb020317002f0101000100
      (by decide) ⟨141, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block100 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨29,3,false⟩,⟨31,1,true⟩,⟨67,1,true⟩],229,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_61Block99 (.nil))
      23 252 0x3030000088302070005420182040203000801aa0107672201813301bf0b03080b00070101072a01e104010000283b21250c080b4d1e1e180c36120c060601121800050c01080100053301065c0106c70401000005eb0800062b01ea04020005230107000f6201a30c0301802813044b0f050c11000b4e0105b3020300052401057b01031b093714142434192f0c2541040201101100070101063401058b040100000303030307002e01b02b015c5c4c0117010a000000010700811f00052d01df0100062d01de040200000500052301c304010000246c220e15061c01287947193b0d0e140007120104b3020000030304b204020b00270101000100
      (by decide) ⟨114, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block101 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨29,3,false⟩,⟨31,1,true⟩,⟨67,2,false⟩],241,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      39 108 0x3030885040100000a00085e0108580105bd020300050a01bc0402000400051001059704010400082301051301f70401000005000727018901000508010488040200000600061601050801dd040100000500090101030400030303a30201000003030d00490101000100
      (by decide) ⟨120, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block102 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨29,2,false⟩,⟨31,1,true⟩,⟨67,1,true⟩],187,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_61Block100 (.nil))
      17 166 0x61901064a0146010006720146010007720103030080000000002fcf0a000537012fce0402040006019601209104010005000759015f2d03054701444c084810010c0d0005780104010007220118bb020005080118ba02000624010b155f019f28061b1004010a0c000937010cf902000508010cf80402000500050c0103030400030307000303008001070081000008ad020000030308ac04021d001b010100030300000500
      (by decide) ⟨93, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block103 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨29,1,true⟩,⟨31,1,false⟩,⟨67,1,false⟩],153,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_61Block95 (.cons rankEightThird13component_61Block92 (.cons rankEightThird13component_61Block97 (.cons rankEightThird13component_61Block98 (.nil)))))
      16 166 0x5100105270154870401000006000601b5011fbb02000537011fba02000837010c0a01080801081d0103030200080197013bd902000523013bd8040204000601840103032dd10416ef020100030316e80403000015a71400050f0115a604020000000013ab020000030313aa04020e022b203d01010a1205010c050100030309d5040400290017100100800200120e01060a0100800303030307000303070b001c0101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_61Block104 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨67,1,false⟩],69,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_61Block103 (.cons rankEightThird13component_61Block102 (.cons rankEightThird13component_61Block101 (.nil))))
      24 88 0x60801081a01178603ce008203030409000b5e01061d0107004e8b0400051f014e8a0402040006410114a9040104000a15010aad02000508010aac040200000600050101030402000d0101101201030302000f0101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block105 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨29,1,true⟩,⟨31,1,true⟩,⟨59,2,true⟩],361,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      35 133 0x107008105910600050d0105900402000004ff0800062501fe040200000500051b01ed01000b7701081301c30100061301c201000b1301ab0100061301aa01000a1301049702000508010496040204000a1a010d1c01fb0401000400062401091601010700810000030303e504010000030300800303070003030303071b00420101000100
      (by decide) ⟨180, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block106 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨29,1,true⟩,⟨31,1,true⟩,⟨59,2,true⟩],273,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_61Block105 (.nil))
      27 118 0x30302000665010c9504010400061d010b2701000af103000508010af004020005000916010a52010e5401070004204b113d18271311010a00000f00050401030308030006010105100107b30401000500092a01030306ad04010007000f060106080100800303070003030303070b00320101000100
      (by decide) ⟨136, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block107 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨29,2,false⟩,⟨31,1,true⟩,⟨59,2,false⟩],323,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      41 152 0x1be020006250101be020005240109010103179d0300050d01179c0402000014c7080005330114c6040204000601b80112bf02000b14010501a80103030eb5040106000a35010cd902000508010cd8040300060701b501000508010bb40200061101030309ff040005080109fe04020400056701800303040001d1a0b9b945e093930201cefd1af90303008918004b010100030300000500
      (by decide) ⟨161, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block108 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩],61,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_61Block106 (.cons rankEightThird13component_61Block107 (.nil)))
      22 166 0xcf186eb0fa3f8b90201b5c01a87030300890000030318000518010901bc015a9504d600820303040900056e0104010007018d011f9aff85a3a90164d70d9f030300897ce09181010285c1199a03030089030300002100112701004aa702000003034aa60425970201000303259304040017000f0c0100800200140a01060401070003030303008008000624010df1040104001d01010504010303060300060101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block109 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨29,1,true⟩,⟨31,1,true⟩],2413,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 76 0x70e01fa15cf03000a2c01189515bc00820303188515b80c00060a01179815a600820600070e01ca159103000a1a01168715870400080c0115ba14f4008206000701010301005b0101000100
      (by decide) ⟨1206, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block110 : (⟨[⟨3,3,true⟩,⟨7,4,true⟩,⟨13,2,true⟩,⟨29,1,true⟩,⟨31,1,true⟩],3645,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 75 0x70c01dd1f830300080c01219c1ef504000a1e0120cd1ee40400050801be1ee100820303209b1ede00820d000a0101090e01ea1eb100820500070101031eac1ea1008207005b0101000100
      (by decide) ⟨1822, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block111 : (⟨[⟨3,3,true⟩,⟨7,4,true⟩,⟨13,2,true⟩,⟨29,1,true⟩,⟨31,1,true⟩],3463,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_61Block110 (.nil))
      47 119 0x30327aa208a0600060a0126ec2086008203030800051201e61fe90082030325c81fe50b00060a0125a71fdd0400060e01050a01dc1fd1030006120124af1fc900820303248a1fc10c000a0e01239c1fab008206000701010322d31f9c0500050801c11f990082030322a11f9500820d005b0101000100
      (by decide) ⟨1731, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_61Block112 : (⟨[⟨3,3,true⟩,⟨7,4,true⟩,⟨13,2,true⟩,⟨29,1,true⟩,⟨31,1,true⟩],3253,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_61Block111 (.nil))
      46 107 0x30330b421ad06000612012fec21a8008203032ee4219e0c00081c012dc3218004000508019e20fb008203032d8020f6008203030f00070c01f420e30300080c012b8120d5008203030800060c0129d720be0400080c012892209f00820600050101030100590101000100
      (by decide) ⟨1626, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block113 : (⟨[⟨3,3,true⟩,⟨7,4,true⟩,⟨13,2,true⟩,⟨29,1,true⟩,⟨31,1,true⟩],3023,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_61Block112 (.nil))
      48 86 0x8160140bc22f1008203033fbb22e40c000c10013abe22b30400062201081e0135c521f90400050801f221ee0082030334c521e800820d000701010332c721cd00820303030331a321c20082030313005d0101000100
      (by decide) ⟨1511, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block114 : (⟨[⟨3,3,true⟩,⟨7,4,true⟩,⟨13,2,true⟩,⟨29,1,true⟩,⟨31,1,true⟩],2805,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_61Block113 (.nil))
      48 66 0xc2c01618524d80400080c015cd824b104000a0e0155bf248a008206000d01010349ea23c90500060a0146d923a600820303030344d22392008210005d0101000100
      (by decide) ⟨1402, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block115 : (⟨[⟨3,3,true⟩,⟨7,4,true⟩,⟨13,2,true⟩,⟨29,1,true⟩,⟨31,1,true⟩],2649,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_61Block114 (.nil))
      47 123 0x30303030400050a01f726f60300060a016e8326e10400060a016dc426d70400083c016c8b26b804000612016bc326af008203036af326a50c00060a0169fb26910400060a0168e725f50400060a01679d25d9008206000501010365ce25b500820303659f25ad00820303030364b125a4008219005b0101000100
      (by decide) ⟨1324, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block116 : (⟨[⟨3,3,true⟩,⟨7,4,false⟩,⟨13,2,true⟩,⟨29,1,true⟩,⟨31,1,true⟩],2417,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_61Block115 (.nil))
      48 85 0x73a01df2adf008203030700071e01902a9600820303778d2a8700820d00050c019729c20300080c01779828f304000a1a0176f328ce0400080c01759f2885008206000901010370e427a0008207005d0101000100
      (by decide) ⟨1208, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block117 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨29,1,true⟩,⟨31,1,true⟩],2271,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_61Block109 (.cons rankEightThird13component_61Block116 (.nil)))
      42 159 0x801010601940175d52dc4008203031ce016a70c00097e0198bad1dd02ee90f0f30299bdaf9f01ef93ceb50407f2ca01888f1a00074901902cd6008203031bdf168d0b0008490101bde8c5a30107d9990187a1030300890303030302d6dcdbbf02bbeff5b1028696a99501eba9c3870407cfa80186f503020089030376c42bde008203031aac15ef00820000030303034900060601030302004f0101000100
      (by decide) ⟨1135, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block118 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨29,1,true⟩,⟨31,1,true⟩],2089,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_61Block117 (.nil))
      40 174 0x30370d134ca008203032bf417f00e00062e0108520101dff59fd10109bdc8018ebc03030e0006770171ed32c30082030326d817b90c0008260172cc31f30082030324fb17a70c00061201738b31a60082030323bd17960c0006180106160173ff2ffe00820303219116f10082000010000501010302ecceb3b301ed80effd039182e1910291b59ddb0408c089018ae8030200890303030374c82ecf008203031efa16c8008232004d0101000100
      (by decide) ⟨1044, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block119 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨29,1,true⟩,⟨31,1,true⟩],1909,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_61Block118 (.nil))
      42 167 0x62a0169eb38ce008203034c8c19b00c000814016af438ac0082030344dd19970c000c5d016ce237e0008203033beb18e00c00064501028ee3be87010aeadd0193a703030089030301f1b8f4a302e2a0e58d01cdaaaee102be929fcb040ad8f10192ef2d00063f016e9037b50082030336a318c20082000010000d01010302938093db0382a884d501dcfdfec902cca5efc30409fd9f0190a70302008903032200510101000100
      (by decide) ⟨954, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_61Block120 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨29,1,true⟩,⟨31,1,true⟩],1743,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_61Block119 (.nil))
      40 212 0x3035ca63bc60600051501f2c71bef040006150103035cf23bb9008203030df0b91be200820000000001e69fb4f7010df0ae019d842100071201f9e2fcdf010dced3019bfd0b0006120101d3b7ae9d010dbba6019bdb0c00065e0160ee3ad30082030302b0971b850d00085f0101e4d8d4a702c9b981c901bdf4cc8d02a2d4f9af040ce9eb0199f5030200891f00063c0165db39cd008203037c801a930c0006260101c5ca95d9010cabaf019897030300890303030366d739b5008203036da01a800082000024000501010301004d0101000100
      (by decide) ⟨871, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block121 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨29,1,true⟩,⟨31,1,true⟩],1599,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_61Block120 (.nil))
      36 132 0x601010645014dd73de90400051501ddbd1e03000945014ecc3dda0400051701e7a91e9104000a170152c23d920400051901edf41dc00400061901062d0153fd3cf60400052d01f0991d03000b2d010296c89ac3010ef8a3019fe40303008910000501010359f73bfb008203030df3b71ca2008200000000030303031800450101000100
      (by decide) ⟨799, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block122 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨29,1,true⟩,⟨31,1,true⟩],1471,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_61Block121 (.nil))
      38 109 0x91901aea522bc04000619010f1b01afaa21ed04000e3001000000000400051501c9e020c7040008150141db3fae0400051f01d0a6209b0400061f010b01010347d03ed10500051701dbcb1fa10400061701030303034aae3ea4008203030de2981ee900821300490101000100
      (by decide) ⟨735, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block123 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨29,1,true⟩,⟨31,1,true⟩],1305,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_61Block122 (.nil))
      37 118 0x303030304000a1301e029c50300061301091901acde299504000619010e32010ceb89269a05000617010d1b0188bf24a70400061b010701010301000534018203030d9cd223ac00820000000003030287a69eed0114bb9601ace403030089019cceb3010da59e01acb6030300892f00490101000100
      (by decide) ⟨652, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block124 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨29,1,true⟩,⟨31,1,true⟩],1195,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_61Block123 (.nil))
      33 108 0x3030aece133fe09000b2601808232cd04000a2601092201aff7308e0400060f01051301c4b62efe04000c130103030bf2db2cbd0700082a010b2801868c2bca04000613010915018b952b92040006150103030200050f018203030c92d32add00820a003f0101000100
      (by decide) ⟨597, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block125 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨29,1,true⟩,⟨31,1,true⟩],1063,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_61Block124 (.nil))
      34 101 0x7200182d94eff0400060f01051101c0f449a104000c370108d4b947c80500082601064601050f01ae8540af008200000800060d0109bed03f9105000d110180b63ae10400081101000003030aabaf37fa0082000000000f00050101030100410101000100
      (by decide) ⟨531, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block126 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨29,1,true⟩,⟨31,1,false⟩],939,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_61Block125 (.nil))
      37 76 0xc180104b9d8019dbe060012260105d58777f40500060f010517018de36dee04000a170108130106f8805ec8050008130103030000030307c0b055f900820000000003031300470101000100
      (by decide) ⟨469, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block127 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨29,1,false⟩,⟨31,1,false⟩],293,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_61Block126 (.nil))
      30 187 0x20361fc3bbb00820203060b00063d010504010303060049e795989b47f9e0d1e718cd878889478386aecd17d6ace4ef0501a6d638830302008900002900073a01100c010c019f010901930115f8e4b30107daa233da030300890203060002030600000018001206010514018203030291a301d9a00082030303030010001d4f010fdf88b6aa8f04beb6d1b3ab059fd8928e8506e29b93c3b907c3bcd49e93050d9405fe04cc0302008902030303040003030432001c0101000100
      (by decide) ⟨146, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_61Block128 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨31,1,false⟩],115,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 391 0x1cbfd84c501a8db8c97389eaedd036bd10abf13000601e70119e5d9ccdb21e3cb99c90ba19988c3031a88de3ab80303008919000702a001dcbdc3d110fd9bc19b0218b1bb38c20f00062d010494d5a0b103adada5bb0205f9f71bf6030300894497deb0cf048ea9d4e5c50205f3fdb302bad927000a6e0157fca6e93ff98ba30263e30aaa0303008949e3cab74af9f3bd3294febf0318959739c4030300892700057001c901a3008207e194b0e50116cdcf37d3100006280101cacb89e902bfa9f3a30205acdf1b89100005019c01f8d2cdb6bb0105bce69e02b5ed0d000a69015f8186a343eee3a1025e840a8d03030089030304aca8b5bd0abfdb8cbf0216e39338a1030300892700063e0101958fe1f70115a78a36b50b0006270103a68fefe10388c0eacb0204e98919f1030300892cccd9bee9010594bbc202aeff21000a4301030303030600030306001ae6fccf57cfccc5024fcb09d803030089010700811f00061e0101b6b7fdfd01b4b5abff01b3df90d5034bc409d0030300891800170101000100
      (by decide) ⟨57, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block129 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨31,1,false⟩],91,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_61Block128 (.nil))
      14 418 0x1e9ea7eaa50a8a8da3b7023ab506e503030089048e9aaf80f1010d9e8824c71f000820010a019c0128aba09f42fa80b502019cf30be20e0008660129ebe7c140a7a7eb47e5e7f90329d8a341c3120006240101f2b199838750e5ddd6ad0231b606a7030300892e938083012780803fb01e0007029101e38c969905c3a5e7b3020bfc99238e0f0005019f01c1829cf1dd0109b9808b02e0f10d000a01a5011bd0819ea1358ebfdacb020b8a9922b71000062801060002000606010303060003030600018fe8870194d48d01fafeef030191b10baa0303008903030e8da4ed991aabc5f4b33487b59c9103239b863f8a3500061a01057701cd94ba8b01ef86e8d90220f8a23d810f00062e0102a598a38902ddc3d1830209af8f20c40303008901d6a1a68ed503f899b7efc70207fd90b202d3d728000a6b0103030ab3a7eb3fa2b8f9027ce40b900f0006180143bdc7f548ed9da731bbb78d031e9ca03df9120006130103030594b8899f011ca2d83bf50d0006270104caefded105bb9caa9b0207e0de1fb1030300896ef2adb5c10106ecb3ae02cdcf030300892500190101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block130 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨31,1,false⟩],315,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      24 242 0x3030f83938f0104b8a026aa0c000c1b012f8bdfe90192a8d5e3020496c425c10f0009018e010b040106000303359be6c334bad89732f8bbbf3297ad9331e6e5fd3185d7d12fc3baf92ee2accd2afce4f12a9bd6c528d9b9ed27f8abc127c7e4ab26e6d5ff25a4b9a724c3aafb2492e3e523b1d5b923818ea31303d6c024a9030258000a24010303040300071a0133dd9d8d59d1a1af0203b3c823d00e000d4c01beacde97018982ebed0203a5e323ab0f000a300109f7a7a912a1b8831584e8a103039ae1238703030089160006160116a3a1dd0103909a22ef030300890000030300000303010300811a002d0101000100
      (by decide) ⟨157, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block131 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨31,1,false⟩],263,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_61Block130 (.nil))
      19 1366 0x501f501d2baf9d7010298f718a6030300891ac7b4b5c13affc2eee57befdfe1ad019ca7ee9ad1019d9f9f8f851cb6969ea95da6b390f17ddec1ca95018dfac8e6e70d91bff68b4e81dce8d36eb9eba1f76fb19c96ab018fe9aacfcf2fb8b098974ff0bed1bb329ec2f5b352d6d1aed70193c6eea19f12dde5b0c313d596a4f7348da4de9b74fdc1d0e30195b5d08a8704b0bffcd924e8ceb5fd65d8eba8c5018690f9e1e9018788aad69d069fa1e5c1478fbed88967c7cd91ad77e3d4adff01989be2e7a337eae8afeb58a2f6e98f68befe85e10188f78cbf8501999393dbd72706cae62a8a01e2001002ef010708e5019f9ad496d34ff2b2da8702d0aec0cbef0281869f8fa309ebe5fbbd02d9d095a9f101baffd2b0d96bd7b0f48d7e9adab0912ef2b8f3c502afaec6e5ad01e086a5a8e10387f8bcfffb02b8d09bc3af0199ffd8ca974ad7b78dcb01f2c9cee4e501a3a1ada89902cb93c4ffb31319cf07b90302008916f9d6ae8f1583ba9a85020288e117f70303008936ab87e2c95cfacd928d08f8c0c7952fc885f6d94fb4c9baad76848ee9f12282829ef948d1c7cebd5bf9aaa69f0182c8efd5e32ec6e38aeb5596a8baaf7582ebfe83019bd2b1adc747d0a4e2cf6e9fea929305f4d883cb2cc49db38f79e3a8929701a0b2edc1db1efe99dbaf45cddf8af30192ece9e9fb189b97efbf2bc2fac7a15292bff6e5019fb1cad5ed24dff8dbb144ccbc9f856b9c81cec91799f583d13de9bab39551919d8af777e0e2babb23ded5efc34aae9b9f875dd5fdf6e90184a5c3a6ad0197cda5fe8f27069aa529ba02d8001104e2018783bfdab902ffb2b495b501c7efc6da9d02c09ebb959902fcb5f5b2d74cc493bcc302bda1fcb2bb0db09abca701befa8ab28302b7a8feecff7fe691b1e701f89585ece302b4acc08aa104bade948d01f598c78a8502edc7bbc58101be9fb1af79ed93ecab01b684ce89e91318da07ae0302008914e7d39b9d22a3f0fbdf0201ffab17d6030300896687ea95eb5999a982f73fbca6dd8f32cde5ca9b0193c6b795d70186d7f682e36cfaf3dcfb608cb2ca870984c6abcd019db79cc2d90183da9a9cf176ebd989fd36c393abb929d4d298c50ff7cff2dd03898edfe90191c0adab910184d1ec989d6af4e9f2b55e86a8dfc11ddde380fd10efa1ee890198b3b6f2a1018bc4f5dfad34bd89c0f327cec8adff0df1c68897018384f5a361fbd6c0df558d95adeb3bb09388832ec1d1f58f78dafd80d56becbbede1528fb9c7f945a0f8b585018fbaa3c0cb0182cbe2add72bc3f68f9d2705fe83298102db000601f6010c038201049e9b9e890101f9f617c003030089019dffbdf8df38aedac4bb0eaeab85f349fedefbcf31ceb3f49b6d9ee7e9f7439eb8abaf7eeeeca18b4c86bac6f90187d6eebcd55dd6befe8d0199a6f2f3e90180f6c7ecb51ba5e4b8910192c6cca3c92cf5e8efa549b5cb8dad018585ff83895b85cfc4c10196d683ba9d7ea5d8b2e918d4f4fec5018ff5dce9fd2aa4f9b5d90198dddf85c7338cfbd1a3098ccc92db44dd8088b72cacd5818367fd88f6df3dfcd9b89779cd8dadf346e4dbd3e10182b58fc9bd58b4e08af50194859480d1619ce2a6bf019ced969c9b6a84e4c2892705ede428db03020089000001ea000a018c0102d7b090efc73d9096d3ab02ebb9da89b35199dfed9702f5bebed6a95b9ec4ba8d0389c887f0956fa88dd3f926beaccd0197bba087d114b087c6b901abc4e9a1bd1eb4ec93af01b5c9cdeeb332beb5ad9b01c9d397889f3cc399fa9101d3d7fbd59546c7fec78713179907a40302008912bc809912dfc1b30205cf8a287d00072b01062901030302000a04010600030301b480b2db79e2cdb90204d8f726c903030089000003031b00210101000100
      (by decide) ⟨131, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block132 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨31,1,false⟩],241,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_61Block131 (.nil))
      17 785 0x303018d97cfd8ed789182faf94e83e9bf9138fd9ce19d2eb9f6b2a319b3a9d4af02e0cec5a4f702cbc7f8c78301e2a6f8f1bf01cda0ac93cb01a39392d7e3018e8cc5f9ef0183c99fcaf56ec2d2ed8144b5b9b1992faeecd3a524ebc6a4ab0fe4f9c6b705a1d397bd131fe507f2030200890faaba9df11181c495fb0202c8c819b1030300891aeeb3b7518e89c3f351d3a8baeb01a5aca1a753a3859fd302f589868f03baa7fd8754adc38dc37ce790d5e12cb994bc9d2cfeb3b3957df1cec3d12ece9097fd7fc1aba8b9018086ca9fb12fd8ce85ed33bda6c6b50184b0c1d6f10184f5e0cde934c7e4b4a50186c5bdb2d13697c1998d36dce090850187cffba0c10ee8b1bedf5fdbcccf9b60a0ebc6930ff2efaccf61f0c8aafb11c2cc91b71287eb88af62fb8698eb018bb4d3e1893b86d7c7c53bcbf6bebd018cbf91cef913d7c7ed9764cae2fdd3018d84b0c5f12707d9d82bfb02d6000e02ba0108d58bac9702f1d98edd7b9dda9f0302b1f318be0303008962d8b6f7857af3b0b2b702029e9517d828000a0393012fd6b8cbbad10ff292eebe9b020b8604da03030089030306000303030309a18eb7e10102a68618ca030300896e80bc92c7568ce385c326a5b0ebbb0eb1d7deb73890b1c7a3209cd8ba9f0191d6bdca9779e2e4bd931d98aca1d105a4d394cd76deb8a4c55eeadf97c10188c9b980ad70d5dff3a940eeadd9a128fad4cc9d1ce9a3e9e504f5cadce176afafecd95ebbd6dfd501889ab0c8c170a6d7bbbd40bfa5a1b528cbcc94b16da2aba2ef55aed295eb25c79ffbe30dd3c6eedf37b2a0d7cb1fbec7cac70190f8acdabf7984d3cdbb1cba9bb1f904c6c2a4f57680a7b4ed5e8ccea7e901c2968ca7018aefd4a9a32ea59c8de12706f2932ac90302008901fe00080c01080101062f0158d5c3a701eaa1a9f5020291e217db0f0006160101d4a6dcd102989ddfbb020285c717b81000073a0103060004ffb8a8d901d592e2f305cebe97910301f6c0178c1800061b010693ec80f30286ced5d10b82fceceb0301eddd16ec150006160103eb85ef8f01a3d7a5850201e8d816d70303008914001f0101000100
      (by decide) ⟨120, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block133 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨31,1,false⟩],213,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_61Block132 (.nil))
      16 964 0xbfe9f83c5fb012fc40997030300890f000805a10110faa4cd10fdd1a11184aac91187d79d1198b6c1119be39511a2bcbd11a5e99111a7bfbb11aaec8f11b1c5b711b4f28b11c5d1af11c8fe8311cfd7ab11d383ff1281f5971285a1eb128bfb93128fa7e712a0878b12a3b3df12aa8d8712adb9db12af908512b2bcd912b9968112bcc2d512cda1f912d0cecd12d7a7f512dad4c912dcaaf312dfd7c712e6b0ef12e9ddc312ebb3ed12eee0c112f0b6eb2708fb822da60302008901a6000903a101c1d8aded0195f2e4cf0202e3fc199e0303008919eda28ad70102cd8018b41e000503ab01c0ec8ec903eaf9afc30250d3940187f310000c03ab0167a5c1dfb901c4de8fac8520cf80c58d7e87ce91d902dca489f8875adcadc4c30295cdc8dddb1485ecaa970188a0c6a98301e5d993f5cf41ca858ed7019f82d2dba31e9ee4c1c17bd7b28e8d02b6c8cda7a53580f0f3e102939dacda8f11d5d0a6cb01eff28c8cf9132486088c0302008905f9fea0cd0da5eb8eef0202f4bf1a85030300890ea6ff95bb45ef8f878713de97c09f4ba6a7b1eb1eccc895e75694d887b32483e0c0cb5bcbf0b29777aff8aafd0dd6f0f2c97ce790d5e1138e899dad0187d5c1aba91dfcb9f2f5018d8cd9d68d23b3d29dd906ffbc82813ec7cbf3cd0cb6d4ace543fee49eb117a58582ad4eed94f3f91cdc9dad9154a4ad9edd7088b597c306afaddf8f75bfcdc2a70be6c689f30180adfe97ef16d4f6dfbb0185e596c2d31c8c8f8a9f37f09783856fb8a6f4d13da7afade974efbf9fb50190d3c7989b26fabfdfe742dec7d8cd2708ddbd2d8d02d3000e02cb0103b8e3839b09d9edb1d9039df9e5f30302dae619900303008974d0fedaa126f0aa9e8b0202c4b718a6030300890bdbf2cc9f0fe7aca5b5024ec9a90187a73e000902ab0105060106000303030307f0e2ece50173820edb0303008903031aaa03c20082000025a9939ca901939eab96ed2cc6acb7f5019abbc4b2b93b80deef8d07d4dfbfd1429df88ad90ef1f8db9d45ecc4d8bf12c0c5a9834d89ddf48b19dddec4cf5bc490aba3289890fbe762e1a9c6ef2fb5aa97b30186f3a7d0eb53c7a8a1af018e90c0ecb75ae4c1bcfb019ccaf3a3cf699ef3f49302c6f5959b70bc8d8fdf0695c1e381748ad9ddc50db2dafecd7ba7f2f9911bed8db5e50189e2a5b0a9238aa6d1b10190ffbecbf526d8f39f970194ce8b99db2df68cbae3019beba4b5a731c4d988c9019fb9f1838d3593a5d6af27088b972c92030201f300082c010303000061edc6b901df85a3d30202c1a118cc0303008925c98dffeb0102acc417e4030300892600170101000100
      (by decide) ⟨106, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block134 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨31,1,false⟩],195,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_61Block133 (.nil))
      12 932 0x303030305eb03ba00820303060d000d03a30132a492cb01a98cd49938aef1b30303d8821b8b13000603a50101a7b1e481f4db70bbd3c6d7b10245be0ab212000503a101030602000702e40123a39380fb2eb481d48f44d5defab74fe6cdcdcb55af84f79560bff3caa976e1d0f0d10181f2bfc3e501b9c6e8e3c901c4d7d7b6dd01daf9b4dd8501e68aa3b09901ebd2dad9e301f6e3c9acf7028d85a6d39f02989695a6b3029ddecccffd02a8efbba39102aeb7f2ccdb1325cd08d80302008902cc91e2976edba0dd020384cf1bf70303008960d7e099810183b9fcb4a527dd9dc0ed4abfb9dc915789afbac579ebcbd5e91e8eece2b140f188fdd552a2978ba77584b3a6cb19a7d4b3933c89f0ceb748d3e6aceb6bb682c88f0fd9a3d4d732bbbfeffb35b784eff35899a18b97019dddd9c1df1f9edeb3832be8d491b74ecaf0acdb01948fa8e3a315d0add4c72781bbe29949e3d7fdbd018fa890b48510e995a5a91db38b83dd4095a79f810185d9dfd5c9079ae4c6ed18cbf2d4bf3bae8eefe30180f2c7a6ab02b3cc97cf13e4daa5a136c6f6c0c547f884ce9727098ded30b002d6000e03b801064a01019bb5c99101cc92bbdb01909be5c90303b8d91af915000629013ae3ead313cbf8f102039ca11a8803030089038a818eed06fd83b5cf0263ec9c0191920303008927000802e8010281ccbfee8f02bd82aafbb370a9e7e89b01abdfd2f5bf27d8bbe5a1638ea6f2c501d9f9fd8d8d0295afe89ab101faf8e6af8502b6aed1bca969d68ea99101a58bf9b6b52184e2a6975cbacdb3bb01d3a6a3ce83028edc8edba7018ad4f7cb8901c68ae2d8ad4283cbc88f13269208b80302008910d3c8e5fb05c6c2f7a902038a8f1b90030300890185fe92d4bd318a92c4d128c3a9cef974f0c0e98d0eeeeeedf15b9c86888552d59d92ad019f82b4acc174c8b4a4cb1fd4b494df178dcb9f8763bae2b99b019edaa7e7ff49e6a7d893419fbee2bb018dccd5fccf51dcf7c4e7019e8a8edefb0195c3a5e9a340cfa5d9b77beeeb889b26faeaf8af1eb48282d76ae1999ceb40a79994f5018cd4b0af8901848dc7b9b12f99c7a9c56ab98cd8a915c58cc8bd0cfea3d2e559abbaecf92ef1bae5837b9ed1ff9772d7e989bf1de3e8f9d30194cb809bdd3fd7808bf1159d8083fb27099eae2efe030202dc000a500103030000030321f9d48d57be98af01b5c080e5030389a21a961900062b0132e5ea928738adbcf38d0202eff219a8030300890eeacbdaf90af2c6f9d302598ce2018cfa0303008929000f0101000100
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block135 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨31,1,false⟩],165,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_61Block134 (.nil))
      18 850 0x3f790958f09f7c8f7bd03a7edd2bf036f9c0ca11400081c0107af82cf9f078ac2b8d902ae9692f30364950bea14000a4e01052c010d02b0014abeb0ed01b195b3cf01d3b2b4c50304bb921cb514000502b001052001060100050281017ee4fdef03daa5d2fd0255e10ba703030089030306000303030307b084fcdf0102fffd1c24000501fb010192a9eae8f959d6ee85fd0189d28bea8550ff8f878978a2cdec9d3fcfd189a16fcaeeeda936f7f28aad1aceb3d8ef01839cce9ff311f6d4d9fb7ac4efa0ff4796dc936995b1a397019990cf879f60bdd2a4a36dd9f48cdb3586f7a9df6582958de72caf98aaeb53d2d78fff1affdaad834afaf8918b12a7fbae8f01979fd4a6d15eccd7c3d5018ec7f5a7dd55f4f8c4e17d98b7a9f544c5bac6f974c0d8ab813beddbc8851fc49d96c7018892b7ddcb16ecbe97d37fbad8ded763919aad992abe9dca9d0e94df98df2708fff731b101cf001403b40101b0a4b8890186f78f832cfd85810303f5fd1bc1140006130103035cd1bcddbb0103d5cb1acd0d00061701049e8eb68507aeb2c2d70271ddb00194930303008915000802e40106feb9dcfd028a91bb82f901c0a7ac9891019bb2a4e2dd0188f7e188836482d9d2cf1a98cae7e7029dabcc8de364e2a782df3fed9fcdab029e8b99bdf301f9969288bf01e6dbceade501c1e6c6f8b177fcb88dc95387b0d89540ccecfdbb1bd7e5c887099da1edad13258608e903020089158fe1a8a10785a0b88b0202fee91cae030300896ec6ea88873fd7b7c583018399e9e8fb54aab7a5f70b9ed280e37dd0b6e7df1ff1d1e1d70192a3b6c8d32a9b91d291019cccf6b98d3eee91b3850ffedef081689490f4ed39a4deb1e97ce790d5e14df7de92dd42e4f890a513f5c5cda157b7f7f19928c8c5ae950180ddf7b38151eec4effd0195b0f793f566c1c4d0f1019fdab784af70eb84c1ab138c9fbba30185be84a29f3cb29efd8b0dc2ecba8751859eddff2295ec9afb5baedeceb92cbfac8bb57081deafad4192abeca97aab9e9fe74bbbebdce30184d4de90a12708fcbc3190030202d800065101060601000000000303399fa3f701abb5d9fd0185a7c4ff0303e6d81baf1a0006290146ccb6dd17c4929f0203c7a51abc0303008907cec8b2fb08bec5eca9026ea2800193b1030300892700190101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_61Block136 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨31,1,false⟩],151,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_61Block135 (.nil))
      13 973 0x303030310c809fb008206d2f7e2c709d8bdb0ed0202affd20880303008936e6b2ffd10196e7ffd3b514a8eaa6fd74aab6fae170cef09fd52fafa5c9b94e91a7c7810cf1dcf0e5018dc38eefd74ca3c499bb6b85c6978329e5fbc0e7268ab4e5db01868c81b9bf03ccec8d8763ceb8e0eb0199dbafa5e358bbe4cfc7779de6cd8f35fe9bf6f332a2d59be70192a4a1efcb0fe58cc3936fe6d996f74f96f3ebe90df7a995cd2cd9ab9395018cdaf7e6f90188ffb18bed47dfe6b5d166c1e8b39925a29ddcfd04d2b8b1ef64d48585d30183b687839b4296bcacff21c6d781f10181c8a3d5d560f8beaac727078ff837c501f0001403bf01788a89e17498ffcb26ddd5990304c4e41ef803030089160006380143c0e7b4e316c0a2bca102049fa81df61000081a010cf69cf2fd0aa18cd6ff0201a6a0b701a6d012000e03ad0168b4f8ef910184b699bfdd01bcb8dae0f501d8b9fbb1c16df2d7febf0189f3f8cf8b01c1f6b9f0a301ddf7dac0ef78ee969d9b0194efb6ede701ccf1f88eff01e8f398dfcb7eabf5acc9019aad95fd9501d2afd79ead01eeb0f7eef90183e9d4bbf7019feaf58cc335a3d1d9c1131fbf09e40302008912e1b0b89506a0bae8870202c5b71fb90303008975b58ce0b359cadfffdf21f686beb7068bd9dde31c9991a4bf2ee4c3eb69fba2acc34e90f5cbef409bdf9bc524b1b2baf1018dfdf0a3c97293c3c2f50188a0fb89d16cb6cea8fd34e1f4e7d518f7c88781778a9bbbe95b9feedb9523cb9599ed07e0e8b9991dee9ffff50283f39fa16bd0b187f94fe684a7a541f0edf6fb2686c196a7018fd2fefeff73e8d29eab0189f689e5876e8bdd84b336b783c38b1accd6e2b70cd7c0b28d01928eaafbb95ab9d1ba913ecfa4d9bd30da8ea99314efe1c8bf06facb98952707d0a636bc030202d9001201ef01030314b6038b008203030a00062e014491c2d946a8d9a30205a4b71dac030300890fb1b6cab71183edcfbd0201a3e9b601a3b424000801a7010701ad01acd78ff0df018be0fedba349f4dcb0ab28fecb9aef18c3c2d09101f1f19eb7b501b084fc8cbd018f8eeaf78101e4e48288b501c3edf0f2f9018281cec881618bbdb2c550d0b4e7e72fdaa3d2ab01e891eea49301c79bdd8ed701b6e0d4c3f90195eac3aebd0185afbae3df1320ef09cc030200890f8df2d9ab0d8d80e0b90202d3d21eee030300890a9b8af08139948bb3ab0207faf835ba01980008290106060100000000030301a1dab5dd0182898e9f01c3d8fdb50304d2af1de31b00082c0142c0d1971695c5dd0204fbf61ce6030300890bd2b1b08909eabe968302019a81e301a0b00303008928000f0101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block137 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨31,1,false⟩],133,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_61Block136 (.nil))
      14 629 0x502d301fce69b990101ecd421d5030300891de5f2b0cf11f4e7adeb019bb3e8d2a3018fc2ddcfbf548da6c1cb489c9bbee730ba85b99f24c8fab6bb6fa180ca8963aff5c7a54bcddfc1dd3fdcd4bef904a79db1850199d7a9d8a10181f593d2d9768488cff570f685d2fd6584fad0994da2e4cad141b1d9c7ed05fca2b9f9019bacaee1950183ca98dbcd77d98dd8e9218ffcc2b7159ef1bfd3019eddf2e48b0192ece7e1a757b7b0d3b34bc6a5d0cf33e48fcb8727f384c8a372cb8adbf166d9ffd98d4ef7e9d3c54386ded0e1018ddee4e4af0181edd9e1cb2ba4c8cb992705c5fe3aa701e1001402d10101c5b389bf01da91d19548db9b870304b0b920bd0303008918000633010a89b680cd01049ea51fb50b00081a010eaff9cea304e5a8c4e10201a09beb01aef7030314000c01fa0106040106000303030301cae3f89d0102a98a20a403030089019fb7c8dceb2799a7f3f7799f94f68f0180f48d9b2ceeada8d755f1a3e9e306d5f9c1fb2fd8f083870194eaf6f8cd1cccd68fd96ed2c391f10197d5b9d2fd22a1dbc4b94ba4d285c5019daabf87dd258c9e9ee97fd1d3b09107b3b2c79d59b99fc9b50182bc968ac10d88b7fbfd368baebd890188919bbfa10ff2fad6ad758581cbf3019e87f88cff4eeccde59777efc4a6a302bbe697df2bbedcd8eb7dc4c9db8305a6a8f28f6ab8afe7d50193bba6a8e1449ffc80f96da2f2c2853193e28dcb5a96d8ced71e87c89a9d2706fb9f37f4030201e8000627010606010000000003032d81a89b0f80b889019dabb6830304ccca1f931900082c0142c380c945e3edf302059fc61e900303008906d0a4a48f0e8e9298850201a2d28f01a7de030300892800110101000100
      (by decide) ⟨66, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block138 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨31,1,false⟩],111,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_61Block137 (.nil))
      14 449 0x65a010802ab01238ad9a70bd8f38d5088cdaf0303abc723e21200082c012ed288850fc682d70204b9bd22cc0303008907f9b69deb02d39289f9020189f68001c0ce24001303a1018209cb98c2b90793c88dbd02a4a7a3c512ddf8eec906c7e6e5dd049096b0e1129297c6e90fdac791ed0ebedef7af0c878ec2b30797edd8bb04e09da3bf0bbbad9ad30983dce5d70494bbfbdf01dcebc6e305b4c9e19b02fcf9ac9f10fefac2a70ec7aa8dab02b19884bf12eae9cfc30dfbc8e5cb0bc3f8b0cf0aa890969107f0bfe19503819ef79d49cec2a107a4deb9b504ed8e84b912ef8f9ac110b7bee5c50f9bd6cb870ce486968b07f4e5ac9305bd94f79704a1acdcd901e9dca7dd4df48d9f2703f5873cc8030201ca00106b0148ccdac964af9ac321bab3c1030486c221de1200082c0127e884a30da2d6e1020585fe200d000531010ed4efcdc504f1cfef9702019cb9d901b5d81200081b01073e01030399b0bee10104cff03bd00c00062701060601061f0101af85b4bd01d2d7dfbf01dec8c3950304998b219c1500081a01030303f602e600820ae5ffd70104829520901200081a0109a7cdace9038d99e4a3020197d69d01b2f2030300891600130101000100
      (by decide) ⟨55, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block139 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨31,1,false⟩],83,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_61Block138 (.nil))
      17 243 0x303249718d4008208000801a80136b428a500820303568a0c92008203030611000764010990a69b7fdcb6810204b4d8158d0303008912000a72016992d2fb01c4f4999902029de925ea0f00062e0124d0b6a13be8aabb0203d38124cb0e000637010189ac05f6008202c3c1ee9f9f01718da101cbde14000e7e0136da93cb019eddc0810203d8dd13f0030300890303060017000606010303060003030607000506010000000003030197d68fb301caf2d391018fe6c2db030382da24b51b00082c011fa8f2d93a85e9a302049e82239c0303008907caf3e3c708bda9d1ed020183a2dc01c48f0303008928001d0101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block140 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,true⟩,⟨31,1,true⟩,⟨79,1,true⟩],165,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      26 145 0xb0c010541010e0a01060601092d01c50201000002bf021a3609011e10081b0b421010100e0102100502bd02031e000e280102b1020100050006220199020a10173402100b6b0a310c00072801008003030700060005220107008102810201000001fd02480816213b4414090401160005180103030303070001f302051a01280320125b0c050a05021600310101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block141 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,true⟩,⟨31,1,true⟩,⟨79,1,true⟩],129,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_61Block140 (.nil))
      19 182 0x601a20100800200064e010b950401000007ff0800060f01fe04020000000007cb090005080107ca04020000030308000874011c3f2609140118265d550c0d0c0d000a25010c4001eb0401000001861f073a6c3c3c0d080f000b5a011612107d0418018a0561010a0000000010000c4501092f0104cb04010000030300800303070003030700000001802c1d070b010b1c10710b010c240c011026000601010504010303080300090d0103c902010400190101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block142 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,true⟩,⟨31,1,true⟩,⟨73,2,false⟩],201,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      29 261 0x3a7024c2d1010060c5f60012c04010c0503a502351601a401344c492304010a0503a3020525000851013201b2018601a30161230212010a00001000082e01f3020d26200e0d2d1201de181602010c0502ef02030000126c018e1b092b1901c8380c18010c260007019e0102ef02000a480102d70200056001d30273031c5a06410a1c02090a0502d10203000003030080180005250107008102b90239584c2f66010c0b01010a0502b70203000002af0201000003030303070001c43d040190254304200624120d0c00000003030800000002a502010000029f020100000f51540c0b2b5f1501ca18121101010e00000019240b019101cc01d812070867003a0101000100
      (by decide) ⟨100, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block143 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,true⟩,⟨31,1,false⟩,⟨73,1,false⟩],137,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_61Block142 (.nil))
      25 233 0x1c5aeeda5bf013be408dc0303008902a3c0abb709edde94bd02228cb14ac61f0006028b01000013b1040005320113b0040200000a4b5121173c5301ad4c02020113000e5c010ff3040104000611010ac302000508010ac20200067501063d01088104010400096701055f010a06010303030307006f2a410f010189582960360c070c1400090101052a0197040100000303018a018f0b160309014801a406123624010e19000926010489020005080104880402000003030080030307000000030303e1040116002b010100018aeaebefa92ea3cecfe30209e9ccc0039f8a03030089000000001c00
      (by decide) ⟨68, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_61Block144 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨31,1,false⟩],73,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_61Block139 (.cons rankEightThird13component_61Block129 (.cons rankEightThird13component_61Block141 (.cons rankEightThird13component_61Block143 (.nil)))))
      15 270 0x3034ca7f3a319b7fbe17cf7e5cb037cc20deb1500081a012fc5c7fd429ac7ff48b6f2d50324b9b04d8a0303008916000f0183018201b790950286bdc702a0f7ad030198900da71300064f0127c781a0cb0d97d5e0991490f8f5b30324ec8d4a8b1500061c0106360107cbc8ffa102c3edd58b0225bea447d4100008670105849a81d103d2c49b9b020fef902cf21000063701008000000000030310f904010c0010740125f498e2e90cd1b2f6a3049b90fce10314c1dc2add03030089190006040106000303128b80b3010192ef0cc40e00081a013c9bc7ad46b79d8f49eb8f850326afb045e703030089000000000ee5c78114d5c9ab020fb59d27ec030300890303062f00140101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block145 : (⟨[⟨3,3,true⟩,⟨7,2,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨31,1,false⟩],797,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      46 342 0x601a5010297d0dee704aedfcbb304dda2889505baa781d905e8e9bebb0502d4af2ee4030200891df9fad6fb0ecc8dabc513fc8ea1f91af0ba87f920a0bafead10f2cdd2f72182d0b69311d4e38add1784e4819107d6f6d5db0a02d1f32edc5b00063e011d9a92f4b119c196dbc7128f9ea9f31fdab5f8a318a8bdc6cf14cfc1ade522e785c6d11f8e89ade717dc90fc93148394e3a90a02cad42ec7030200893c000601aa0102036bfcd98ce90199f380ebed23fef384a301b0ee94dbaf3afa86f3e50502b69e2dde230006540102dfe3c2859f0196e1c0effb02f5d1ccd19532a0c0a5a9029190cc86c30502a9d42da123000653010203030356a3c1e09901cfb684f1bd1ce195f5b3459281d0bf02a097dca7d5050296ab2cc10302008903030190d6dbd2e501b191c6ac99309cf3f0f701c1aefbd8f340baa99dd105028db02c9b030200890252000a0101030100590101000100
      (by decide) ⟨398, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block146 : (⟨[⟨3,3,true⟩,⟨7,2,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨31,1,false⟩],621,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_61Block145 (.nil))
      48 796 0x14a3f49afb0cebebec8519d2fec9b911af86c7d902bef5e9ed16de90f69705e58297f31a849da49d0b948cc6b103dc8497bb0a04b8cd35ae38000502c101dab9e69b0194bdabe70483b4c8e131bf8ecd03a0b6abc70504adfe34f81d000804f501088794fa975cdceec302d7dca8dd06cddb9d9108c8dad7ab050496b834ba1e00050199018df7dfa104b696b4f502afa7f58b07f380ca8705ec928a9d05048ffc349b030200890c97bbafc101ffa5948f0aceb4fbb315c8baf9c301988ec2df13ffb4c5b510eda7dd9906d591c1e70fa4a1a98b058c8b8dd90a0484fe34910302008910b9dfe38d7ac1f0db1d81c5caa711a3e59dc70fe88997fb28eba5c919b8b6f3fd09f99981cb08bdbcfbff16c0fee8e50a03f8e233d50302008907beb1b3a7039adea8a302bfbb918d0188f4e2e12dd1cbcb0503f1b033c201b600067b0108c7cde6ef099da2d9f10ac8ccbff515a39af09516cec4d69917a499c99b1ba696fba71bfbebeea91da795d4ad1dfceac7af0a03dae532ff38000601b9011091bcb7990ed7b8a4d70be3afffd313cfb7f9fb10dbafd4f70fa1abc2b506c592d3a9058b8ec0e70297869be35d8289a10a03c39332ab370006029901020305bb99a0d108e0ed86870fac94d0f303e0aede830aabd6a8ef0dd1aa8ea501a08fca8104c5e3afb70b918afaa30eb6dedfd90a03a8c831c1030200891ec5aeb4af0fd1f4c491129fe3e98506d9fb8af509a7eaafe91ae993c4fb029dfeaea713dfa7c3b916ad96e8ad07b9dcf88f0a03a2ed31a703020089020316a58ec2a3138981e09d0cd0e89c911affa988b114c78fc4a511ab82e29f1efabcdcbb1bdeaffab515a696b6a9128a89d4a30a0394c530f403020089018d8fc3b91cd3a59af711ac9ffbe31ac0fef7db0f99f9d8c709c6b788fd08eaffd2c90397bd82ff198a908af313b6cdbba90a038f9c30db030200890b8facf9fb0b8fdf9da703dab9d3a90b8ff8aefd03dad2e4ff050388ff30cb030200890303030313c2d7ee9f20dcfac1c118cfcede951ce8d2d79514dba6f3e921f5c9c78b09cdc69d8716e7e8f0a90edabd8cfd1bf4dfe09f0a02eed42fe30302008902d7005d0101000100
      (by decide) ⟨310, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block147 : (⟨[⟨3,3,true⟩,⟨7,2,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨31,1,false⟩],461,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_61Block146 (.nil))
      47 749 0x30302030203059eeeb7cd059ffa9ea1048ad0ecef01dffe8a8b4ad4d8d90507d9f33d9f0302008912e1fe97cb14e8e7e1b503c6c1c7a90f83e1b6e91391b4cabd15989e94a70c919ea1c30e9887ebad12a5daff8114acc4c8eb0a07c1e63cde030200895dc0a2d906bc96f7bd058491eb93029487d2bf5c82c6950507aad63c0180000502bb010afcf3a28f0aa6c5f68108f9eb9de51487b2caf512dad7f2d91284aac6cb0dfe9abdf70da7ed91e90bfb92b9cd0ba4e58dbf0a0794a33c8038000602a10106c0f1ffdf04f5a28dcb079183cac5048fba94c106ab9bd1bb0506e39f3bb41f000601b60115eda089c713b599afe90ec58bfcad15b7e8c2ed10c7db8fb10e8fd4b5d316b9908caf148189b2d10f90fbff950cd8f5a5b70a06ace93ace030200890199a0e8d901c3a58f8f0297addbfb07b7f2c2db088bfb8fc708b5ffb5fd0ab2999cc10adc9dc2f70bb0a68fe30bdaaab6990a06899439d07400053c01f58399ff14f5cee2b108f6908cb508fbc6aa9514fcb2c7c90efcd39ccb02fec28e8714ff8dd6b908ffcf80bd02ffefd5bf0a05f2eb39a837000601840108978196e10784b8889505bcabcdbb02ac92d88764869dad0505cdf538bf030200894996cbd3058087f3df02fbbbe9e9079bc0c7e50596f4bdef0505c3ee389840000664010399f4a69d0e819bd4830aa7a6d9b70680c2daef02a6cde0a30d8df58e890280969ea50ce7bdcc8b098dc8d1bf13f4efffa50a05a78237e638000601c1010303019edae68504a4c98f9934f3ccd701b6eddab306a8bdaad10504feec36e203020089030315a9dda1b3029ded8ccd11a7c5d58104e1bbfba113eb94c3d55fa4aeef13abd1cf8b1fe1baa50fa9ba82d916eea6a6f30a04ea8a36b40302008906bbb5d2f11594bfe6af17d4a5f3e310e0a8c5bb13a08ed2ef0786eacce50ec69cf58102acf8eef704ecdefcab13c5e98fe90a04e08836910302008905beaaa1fb01888190af01ea8e8ba903aea8819d0490b4fc970504da9635fb03020089020301c1005b0101000100
      (by decide) ⟨230, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block148 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨31,1,false⟩],315,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_61Block147 (.nil))
      46 519 0x504820182020373d549d50700054501968b46f2008258d3b18e8940cbb4b0dd01c88ca7d2877ff4b1ba830287b5a4dbad01efada7fe814fe4b7ffab070f8a0d9a0cce330007018f010301c8f3338e0600050901d3fa30c00400050901e5fc2c890082020301fff826f20d000509019fcb21e50400050901b7c71ef00400050901cbb41cbf0400050901d8f31b900082020302ebb019ae00820d858fc3f907a3989ae70d96d8cdeb088cced6930e808f8997089e97e08508c1a9f3e902dfb2cad708d2f2fddb02f0fbd4c90a0382ba43a3470006240102abf7c5c30180c5c2af02deb390d92aecc0e50288da8f8f05038cad42f81e000602870103928acf9d098fdbb3b30390aab5a709859a97ef0385e999e30983b9fdf908fff9ca8d0efdcaaea308fe99b0970efbea94ad0a0abe8242a33800063e011090e7a5d90c9cbec8c704b3ed8ea30fe6b9daa307fde89fff0489bfc2ed11cbb7a3910dd78ec5ff05eebd8bdb01fa94aec90a09f3bc41aa030200890303020312f28b909b12a7d7cae51192f0bff907ecb7e99906d7d0dead068d9d98f702cee7f8b30284b4b2fd6fcda8912599e2db0a099ec93ffc0302008904aecdcba50109849e3fd7030300890303138be180e51084c4acdb09f68b84c7019281d9970f8ba8fbfb0c848ca7f10de0c0faad0ad9a4a6a304caeafe8f01c3ceaa850a08c3d23ed90302008901c700590101000100
      (by decide) ⟨157, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block149 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨31,1,false⟩],53,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_61Block144 (.cons rankEightThird13component_61Block148 (.nil)))
      16 329 0x157f010524013aa008910082030304c6bdc09f05b9e0f5b5021597c455de18000c01930129c705cd00823ccc969d0114e39b52f610000829010291c08ad902d6fbc8f3020eb2c53c8d0303008954e0e2c7830106d1a5fc03cdda0303008925000f02820182030303000a01e9011ba287a93ecca2e37ff0cca10367ff0eb91100061d0103031894c6b0f715b78a9afd0792ae88ff031ed6e750ba17000a4c01030308d7e196a502f2cb87b7021eb6fd4de8120008300105d2fcece903ece594a30210e3bd34f70303008901db8bd68afb02d4c8beaea90208e4899103b1a2030300892c000c680112828ced0177c40e840900062c0108d6f5e2dfb50ae08feab7e703cadace92cd033dc209a31700052b0197b6feb3012290844e94030300890e00062301019ca288928105a8dcdbaaab0210dfac31f903030089030306000303061d00180101000100
      (by decide) ⟨26, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block150 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,6,true⟩,⟨29,1,false⟩,⟨31,1,false⟩],101,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      44 463 0x7e1c4c305f4dc8501fc9ed70302b19d0fd612000501ad019085e908838cab05fff3fd0302a08e0fc21100055601fdabc909a7c3cb06b6dbdd030290a00f9c1100051601cf819304999af5088693af030281e60f8b110005018401f5a88df37cb884d10268bb0ee80d0006410105edf6c101f9fceb07a6b4810301beed0dfc0303008907b795b1099091c30385b0c10301b0f60de128000501d401e89a83ab01e6aa9af10279ac0dba0e0006029d01030302e0aa998f029bd5e1cd02018d900cf30303008904d8d1b4b505c1c5a7c709ddebb9ad030185f80ce80303008902d6909ccf04ffa8e9bd09efd4b8af037c8a0cc8030300895fe5eec11ff7a4eb0ad2b6f90374d30cab5800061101030346fba6810162800be20b00066a010184a6a7fd03d5d1fbff0256910bb20303008905fbacc7ab01feb9c2b905d9e3b19b0353c10bab030300893faee4af0150ff0b9c030300890995bacce50db8fbe3b704bdd3f6bd034bcf0b950303008901ecb5b3e1068fcddf9b028599f5890343bd0aeb6400062d0105e7bd92f105f193f1db023d8a0aba0f00051801bfb8fa970d8eb7d58d04afbd9caf033bc10ab403030089030316f0a4e1c307d08ca0c10237900a9805e4030300892e00550101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block151 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,6,true⟩,⟨29,1,false⟩,⟨31,1,false⟩],61,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_61Block150 (.nil))
      31 460 0x3fc85e101a9accb03e1fedd03269a04bc030300891500060191010194fdc0e331d4c0a1029ac28acb0306d3af21aa14000a1e01029987e0ef01e2d5c5c54bc79797030784ba20b014000a1d0136e1af8112a0baab018b88b8d90307b8c01ff61300062201082e016a93a7c701a8aedd8d01bd8d99cf0307b5bb1ed803030089000000000303178b11a3008203032600070b018203030604000d02b4010186d796b32cf2b2910298f6db9b030a89c71df803030089098793f1018880819b02b7a5f5c90308cfb71cf5030300896b8294e902add1a6e364c5e2a10307ccaa1bd9430005190190d093b502e4eba6a70380f4accd030793d81b921400051901c1c7b4ef02f59386e50281aed2970306e0ac1af01400054901d78bf5db01f7aca1e902dcb4d5e30306b0e21aaf14000518019dbaadad34be8f8f029bbacfc5030685b31a901300056101a2bcd0d936949af3029c81fe91030597e419d41300051901c6e186f702f6f0f7bd0386f69cff0304bcc9189a0303008902adc6f4e302eebdc6e103848fe28b030492e417ea030300893aa6a4810198b586cb32e782990303f49d17a74400051801cedaa8bb01c9f1888943a5d8830303cbf9179103030089010300811b003b0101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_61Block152 (hcut05 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨29,1,false⟩,⟨31,1,false⟩],75,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨13,2,true⟩,⟨29,1,false⟩,⟨31,1,false⟩],33,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_61Block108 (.cons rankEightThird13component_61Block104 (.cons hcut05 (.cons rankEightThird13component_61Block90 (.cons rankEightThird13component_61Block127 (.nil))))))
      22 163 0x701010901c4010a01b001090a0109019e010401000d010109018601c2a794c101968d86eb0204c8b510b40f000724010526010601000768010ad49c859d0baeada49b020192d50992030300890303061700054801030302000540019ae0d4fd0188f5c6ff0257889f78ca0f0008240101a4dcb0f7015ba4d874d0030300892dbc9ee0a901168df1af0589ac03030089200007010105040103030603001c0101000100
      (by decide) ⟨16, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block153 (hcut03 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨13,2,true⟩,⟨29,1,false⟩],33,4⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨13,4,true⟩,⟨29,1,false⟩],45,4⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨13,1,false⟩,⟨29,1,false⟩],33,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons hcut03 (.cons (rankEightThird13component_61Block78 hcut04) (.cons rankEightThird13component_61Block77 (.cons rankEightThird13component_61Block76 (.nil)))))
      26 197 0x3030303040003030309000750010303060300051d010283d7cf8101dbc5bfcb499795990304a6e2268a14000e22014ca7bbe5019eb5b99701b9e4e2fd0306a4e624b6030316000a7a01060601056c01820203089b08870082030302030bf807dc008202030cb807d6008201eac883df07d9abbcb104cff49aed09d2b6b49d06c8ff92d90cb7e2cbab039bbce6df098aa09fb10783fbb3d90680e8fded0cf2deecab0befccb6bf03fac492950d2cc607c4048e0302008967002901010d0401030303000400
      (by decide) ⟨16, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_61Block154 (hcut01 : (⟨[⟨3,2,false⟩,⟨7,1,false⟩,⟨13,1,false⟩,⟨23,1,false⟩],25,4⟩ : Box).ClosedBelow (10 ^ 21)) (hcut02 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨13,1,false⟩],31,5⟩ : Box).ClosedBelow (10 ^ 21)) (hcut03 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨13,2,true⟩,⟨29,1,false⟩],33,4⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨13,4,true⟩,⟨29,1,false⟩],45,4⟩ : Box).ClosedBelow (10 ^ 21)) (hcut05 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨29,1,false⟩,⟨31,1,false⟩],75,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,2,false⟩,⟨7,1,false⟩,⟨13,1,false⟩],21,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons hcut01 (.cons hcut02 (.cons (rankEightThird13component_61Block153 hcut03 hcut04) (.cons (rankEightThird13component_61Block152 hcut05) (.cons rankEightThird13component_61Block149 (.cons rankEightThird13component_61Block151 (.nil)))))))
      19 206 0x4d7aaed01259403b901c103030d000601da0120fac8c3af010cfc05e504ae0c000629010303069905910082030306000000029c90e7cb02e8d697d901fd9aad93030583a023c20303008927000f0101081001090401097d0108ecb38d841385e577e119b2030400890403041300061a0118dbf98be020cd8601b1ac23d10d000d1a0110a6ede9e51bd79e01a1c8228b03030089040302001500052c0119a1c3a28d24cbce01c8ba28c70d0006160104000037aee399813993d80298f135b4030400890303031700160101000100
      (by decide) ⟨10, rfl⟩ (by decide +kernel)
end

theorem rankEightThird13component_61_closed (hcut01 : (⟨[⟨3,2,false⟩,⟨7,1,false⟩,⟨13,1,false⟩,⟨23,1,false⟩],25,4⟩ : Box).ClosedBelow (10 ^ 21)) (hcut02 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨13,1,false⟩],31,5⟩ : Box).ClosedBelow (10 ^ 21)) (hcut03 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨13,2,true⟩,⟨29,1,false⟩],33,4⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨13,4,true⟩,⟨29,1,false⟩],45,4⟩ : Box).ClosedBelow (10 ^ 21)) (hcut05 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨29,1,false⟩,⟨31,1,false⟩],75,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,2,false⟩,⟨7,1,false⟩,⟨13,1,false⟩],21,5⟩ : Box).ClosedBelow (10 ^ 21) :=
  (rankEightThird13component_61Block154 hcut01 hcut02 hcut03 hcut04 hcut05)

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  change (rawFangClosedBelow [(3, 2, false), (7, 1, false), (13, 1, false), (23, 1, false)] 25 4 (10 ^ 21) ∧
    rawFangClosedBelow [(3, 3, false), (7, 1, false), (13, 1, false)] 31 5 (10 ^ 21) ∧
    rawFangClosedBelow [(3, 3, false), (7, 1, false), (13, 2, true), (29, 1, false)] 33 4 (10 ^ 21) ∧
    rawFangClosedBelow [(3, 3, false), (7, 1, false), (13, 4, true), (29, 1, false)] 45 4 (10 ^ 21) ∧
    rawFangClosedBelow [(3, 3, false), (7, 1, true), (13, 2, true), (29, 1, false), (31, 1, false)] 75 3 (10 ^ 21)) → rawFangClosedBelow [(3, 2, false), (7, 1, false), (13, 1, false)] 21 5 (10 ^ 21)
  intro hcuts
  rcases hcuts with ⟨hraw01, hraw02, hraw03, hraw04, hraw05⟩
  have hcut01 := box_closedBelow_iff_raw.mpr hraw01
  have hcut02 := box_closedBelow_iff_raw.mpr hraw02
  have hcut03 := box_closedBelow_iff_raw.mpr hraw03
  have hcut04 := box_closedBelow_iff_raw.mpr hraw04
  have hcut05 := box_closedBelow_iff_raw.mpr hraw05
  exact box_closedBelow_iff_raw.mp (rankEightThird13component_61_closed hcut01 hcut02 hcut03 hcut04 hcut05)
