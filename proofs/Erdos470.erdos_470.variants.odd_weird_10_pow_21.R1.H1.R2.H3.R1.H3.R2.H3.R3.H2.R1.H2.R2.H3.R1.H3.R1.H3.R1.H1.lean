import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H3_R1_H3_R1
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

def checkTwoTailBandBlock (B : ℕ) : ℕ → Box → List Box → ℕ → ℕ → Bool :=
  checkBoundedBlockWithPruning fangOddSplit true B (twoTailPruning B)

theorem checkTwoTailBandBlock_closes {B : ℕ} {b : Box} {cuts : List Box}
    (hcuts : ClosedBelowCuts B cuts) (fuel count value : ℕ)
    (hlo : 1 < b.next) (hodd : Odd b.next)
    (hc : checkTwoTailBandBlock B fuel b cuts count value = true) : b.ClosedBelow B :=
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
namespace OddWeirdSubproblems

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1409component_01Block0 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1409,1,false⟩,⟨1567,1,false⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      10 626 0xcd7020d0406120402013d0403020101360a120005018201084f01cf020f0601010118100825040725081303010101010214050ccd02031c000a36010b6901d7020302030101010d0c09087f140101010115270506010116050200000ccd020100000cc9020127000e04b80102031809261101020101021917010e01020201010301160000000c070202010c0c140729020247020e29000a0481010ca32cbd098603c4a0e2add7028fada1b581018e91ceba9f40cde9bdb126e1f2beb70cf5fbbfbd0acbe786b709c38ce2e903c3f7d7bd0396aef6a3028f94ce8b01ae948e8f5ab1c4d9298af0d718d3aa810cf4e59f07b1dcf503c2e1b70196a0bd01878da36edfe924f5a324e99f1693950a88db06cfcd03adc97a000601ad01af21831f0ca306001a01ad01d5010103000701ad01cd02000cab2cc5098603c6c7c789bf0290de9185d9018eeea1a7c740f7f7ef8926fb94dc9f0cfeb1c9b50ad2dae49f09c9a7b38103c69ea1b50398b7e6ab0290c5add301af85d0b75aecb9f129a5d4bf18e3b2d90cfd9ac707b6c5ad03c5879f019782b50187e5ab6fa881258dab24e99f16a1cd0a8fa306cfcd03afe17d000601a701d721831f0cab06001a01a701cc01020000010700810cc902000caf2cc909860291b6c8ee85018f9ccade9b418cff87f52787e5eb930d82ccceb10ad694d39309ccb4db8d03c7b1c6b10399bc9eaf02919dddb701afbeb1cb5b89f4bd29b386b318ebb7850d81b59b07b8f9c903c69a930197b3b1018891af6fcc8d2599af24e99f16a8e90a92c706cfcd03b0ed01e795798b3deb21831e0caf0c9f0b810983038101e701a5694d372321150f0b07050301130cc8010201aa00110101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1409component_01Block1 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1409,1,false⟩,⟨1559,1,false⟩],1561,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      14 800 0xf4c010d0204020202012d0318070e02011717010c0203010403011819000b4601c501001a4601050601df0100052001d702020402072a18140101010116020b0c01180112050200000cd3021c00060681010101000c01010b039c01e302000c9f2cb1098607dbaebf9bf503c0e6cba3fb028da3f9fbfd018d86d296a3408ed3f2ed26bbff91db0ce9aab0c90ac1b9b9db09bfffbadd03c0bde8c90395aabe9f028d8bbedf01addbacfb59d994f528e2dafb18bb9cfd0ce895a307afa8d903bfa8db01958dc90186e19f6ebbdd24e99f24d197168bf90a85b706cfcd03acbd0183000601ac019b2183200c9f06001a01ac01e201020000000ca32cb5098607ddf18da7a103c1f99da98f028dfbf7ff89018db4ddaa9740a3cdaab926c8c7ffef0cedc2d5a50ac4f187ef09c38ce2e903c1d0ada50396aef6a3028de3b4e301ae948e8f59f6bca128f0848f18c39c890cecad9707b1dcf503c0baef0195bea501878da36edfe924f5a324d1971693950a88db06cfcd03adc90186000601e601af2183200ca306001a01e601dd010100000b0802010102010c0903182901030101012308130104030101011a00000012010201010c010c2b130201020102012903051203020101183c000a02e8010cab2cbd098603c49ec1b3b7028fabf485a1018e90f3d1ff40cdc099d126e1d9dc970cf5f39edd0acbe0a49709c9a7b38103c3f5b6dd0398b7e6ab028f93a0eb01af85d0b75ab18af9298ad6b718d39aa10cf4dcff07b6c5ad03c2df9701969fdd0187e5ab6fa881258dab24d19716a1cd0a8fa306cfcd03afe17a000601a601d721831f0cab06001a01a601d501010000000caf2cc1098603c5b193b8cb029083f288ad018ebefee5f340e2b9d19d26eea2caab0cfa8bc3b90acf97f2ab09ccb4db8d03c587fbb90399bc9eaf028feb96ef01afbeb1cb5aceb2a52997ffcb18db99ad0cf8f4f307b8f9c903c3f1ab0196d0b9018891af6fcc8d2599af24d19716a8e90a92c706cfcd03b0ed01e795798b3deb21831f0caf0c970b810983038101e701a5694d372321150f0b07050301130cd1010100000cc302140708311f08020403010a050cc1020301be00190101000100
      (by decide) ⟨780, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1409component_01Block2 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1409,1,true⟩,⟨1553,1,false⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      18 1099 0xcf302030005028401050601e50100051e01dd021c030203180c05130911010206310d0c10050200000cd9020100000ccb0202061218040219780c1c070109100e050231001101010b04cc01972ca3098607d2c5adf49b03bce5ac91f5028af080f193018be5ab90cd3fc5aaf0a326908090950cdad5b0870ab5b6e89509b9e4eac503bcbcf8870393a1ce97028ad7e1d101ace9ead358f2cb9b28b48af5189fa0930cd9c1cd07aac0a103bba9950193e387018689976df3c524d19724bf9115fdc109feef06cfcd03aaa57f000501af013cf32183200c9707001a01af01f1010100000ce902000c9f2cab098607d7c88c9e8303bf89bfdf8d028c9fa69fbb018cc19484a53fef898dcb26a985bbad0ce381e98f0abca2d3ad09bfffbadd03bee0f18f0395aabe9f028c86f78901addbacfb59acfd8328ced08d18af96bb0ce1eda507afa8d903bdccad0194c48f0186e19f6ebbdd24e99f24bf91168bf90a85b706cfcd03acbd0189000601b3019b2183200c9f06001a01b301e801020000010700810ce502000ca32caf098607da89bbb2f703c09bc9c5d9028cf6f8f6cf018cef88be914083f89c9f26b5c890f90ce79885d30abfd8c8f909c38ce2e903bff2edd30396aef6a3028cdec1e501ae948e8f59ca95f728dbf2d918b791cf0ce6839107b1dcf503beddf90194f4d301878da36edfe924f5a324bf911693950a88db06cfcd03adc9018d000601e401af2183200ca306001a01e401e40102000008010201010101170117011503601714031710080301160000001103020101240c1813010201011305130102020d0503010101011a3a000b02fc01ab2cb7098603c2bfdd92f1028ea69ea4f7018dcaf1b1e940add6b9c726cecdbc910cefc4bedb0ac6c4b49109c9a7b38103c296e6db0398b7e6ab028e8dd79d01af85d0b75a84c7df28f6b7f118c787f70ceeaee907b6c5ad03c181910195d5db0187e5ab6fa881258dab24bf9116a1cd0a8fa306cfcd03afe179000601a601d721831f0cab06001a01a601db01000502f0010caf2cbb098603c3d1e6f9bd028efdf0fc8b018df8e5ebd540c2c5c89b26db9091dd0cf3dadb9f0ac9faa9dd09ccb4db8d03c3a8e39f0399bc9eaf028ee5a1f901afbeb1cb5aa1e0d32983dabd18cf838b0cf2c4d507b8f9c903c292dd0196869f018891af6fcc8d2599af24bf9116a8e90a92c706cfcd03b0ed7a000501ca013deb21831f0caf07001a01ca01d70101000011020101134d010101181303010d06040102120000000d0b021719010c210206230316030203102c000a01a1010cbd2cc90986018f99bdb68f418bcabbc12786f9bda70d82a8bf8d0ad5f785a709d7a3a7b703c7a7d78d039d8be2bd029197e7bb01b18585d15b87f7e929b293c718eaf2910d81918f07c1b0ab03c690a70197b08d0189abbd70cab725c3bd24bf9116c28b0a9e8506cfcd03b4d701e795798b3eb121831d0cbd0c910b810983038101e701a5694d372321150f0b07050301130cc901010197001b0101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1409component_01Block3 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1409,1,true⟩,⟨1549,1,true⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      21 1205 0xcfd02000c912c99098607cca1f7fff903b9f893d1b7028994f297a1018af2c7ffff3f91958bd125f0d9ba970cd09de8dd0aacf0829709b590eeb303b9d080dd0391dafa910288fce6eb01ac94d8f558a9ccf92892f4b7188baca10ccf8aff07a6f1f703b8bd970192e9dd0185c7916dbdb324bf9124b38d15f2d709f9f906cfcd03a8d30184000601af01d52183200c9106001a01af01fc010005048a01f702000c972c9f098607d082dfe8ef03bbd2da8ce1028a9882ee87018bb79ffcd93fb0b1b8d72683b7a2810cd6bd8bab0ab1ff9a8109b9e4eac503bbaab3ab0393a1ce970289ffebcd01ace9ead358d5a3ef28a6e1e11897a1870cd5a9d907aac0a103ba97810193b2ab018689976df3c524d19724b38d15fdc109feef06cfcd03aaa50183000501ac013cf32183200c9707001a01ac01f601020000000c9f2ca7098607d583ea9fb703bdf68db199028bc6eeb78f018c92eacdd13fda81f4df269cb4acb90cdee6e4930ab8e8e4b909bfffbadd03bdcdcc930395aabe9f028baec7a501addbacfb598fc2b728c19e9918a7928f0cddd2d107afa8d903bcb9b9019493930186e19f6ebbdd24e99f24b38d168bf90a85b706cfcd03acbd0186000601af019b2183200c9f06001a01af01ed010100000ce902000ca32cab098607d7c4afbadb03bf87e783b5028c9ea49bd3018cc0cff68d3feeea92e326a8f2f1d50ce2fbd0c70abc9dc9d509c38ce2e903bedf98c70396aef6a3028c85f59101ae948e8f59acd1db28cebcb518af8ad30ce1e78d07b1dcf503bdcad50194c3c701878da36edfe924f5a324b38d1693950a88db06cfcd03adc90189000601a901af2183200ca306001a01a901e801000501a901e102000cab2cb3098603c1ab9aa7ed028dcd8fe4db018d9c9ac7854098baceeb26c1effc8d0ceba5a9af0ac387948d09c9a7b38103c182b1af0398b7e6ab028db4d0e901af85d0b759e6f0a328e8f8ed18befbdb0cea908507b6c5ad03bfed8d0195a4af0187e5ab6fa881258dab24b38d16a1cd0a8fa306cfcd03afe17d000601a901d721831f0cab06001a01a901e0010200000cdd02000caf2cb7098603c2bcf3fa89028ea4c5c99f018dc9ffefc140ada2ecef26ceaec1a90cefba95e30ac6bbf9a909ccb4db8d03c293fde30399bc9eaf028e8bfed501afbeb1cb5a83ffc728f6978918c6f49f0ceea4c107b8f9c903c0fea90195d4e3018891af6fcc8d2599af24b38d16a8e90a92c706cfcd03b0ed0183000501d0013deb21831f0caf07001a01d001dc0102000004020324320104022a0401010e040401010117000618011c031c01130517070a0303023a01030203030102140016000a01c501bd2cc50986018eeaa2bd9340f68fd5fd26fa89b3cb0cfe8391990ad2b4dbcb09d7a3a7b703c691c999039d8be2bd0290bddf8f01b18585d15ae9f58529a4c0eb18e2da8d0cfcec9307c1b0ab03c4facb0196fe990189abbd70cab725c3bd24b38d16c28b0a9e8506cfcd03b4d701e795798b3eb121831d0cbd0c8d0b810983038101e701a5694d372321150f0b07050301130ccd010100001004051701042c110202031818190e000000100301021a0b20180302240403050b0e1001bb000926010cc9020a02010203100d130d120f01010901010202010114050cc702031d00210101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1409component_01Block4 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1409,1,false⟩],1551,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1409component_01Block1 (.cons rankEight1155Head1409component_01Block0 (.cons rankEight1155Head1409component_01Block2 (.nil))))
      17 423 0xcf30200050601eb0100050601e50100052201dd0206500402040501011701080d010101090701070114050200000cd91d00053a01cb0201020202010102141e1002065917061b2e0312050217001201011e14010cc9020104000501b5010101000e02d6010cc902000cab2cc909860291b79fc5f5018f9cf892ab418d93d9e52787f29ca30d82d0dee10ad69884a309c9a7b38103c7b2d6e10398b7e6ab02919eb48701af85d0b75b8a91ad29b393c318ebbef50d81b9ab07b6c5ad03c69ba30197b3e10187e5ab6fa881258dab24f5a316a1cd0a8fa306cfcd03afe178000601a301d721831e0cab06001a01a301c8010200000cc502000caf2ccd098602928ff4a0f1018fcbb0daaf41a2a1e3a12794c7bbc70d86ed93ed0ad9d383c709ccb4db8d03c8c6abed0399bc9eaf0291f780db01afbeb1cb5ba7d5c929c0c9e718f3c5f10d85d5af07b8f9c903c7aec70197e4ed018891af6fcc8d2599af24f5a316a8e90a92c706cfcd03b0ed01e795798b3deb21831e0caf0ca30b810983038101e701a5694d372321150f0b07050301130cc4010201a6000e1201010700810400170101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1409component_01Block5 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1409,1,true⟩,⟨1543,1,true⟩],1545,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      24 1496 0xd8902000c8d2c8f09860aa5a3dacbd307c680cafbdf03b78bf3c3f10287baabdbf7018a808adae93edd90c0c725d1bd8d910cc5e9d9db0aa4ac859109b283c6a703b6e481db0390d6c28d0287a2b49d01abdbf7e157e0e6df27f1e8f117f7bef70cc4d7e907a4bddb03b5d2910191f0db01859b8d6d99a724b38d24a18715ebbb09f6d506cfcd03a7c7018a000601de01c12183210c8d06001a01de01880102000012010201010a0f170129030102310d0404010201140000001c0e0c2c0c0b330e010802020c2a00050101060891010000000c912c93098607c8bff1a0cb03b89d84f7c5028891b694c3018aadd9a99d3ef1eeb5d325ddf5b9e50cc9fcbdf70aa7df91e509b590eeb303b7f585f70391dafa910287f9b6e101ac94d8f557fde7cb27ff80c517ffb3c30cc8ea9d07a6f1f703b6e2e50192a0f70185c7916dbdb324bf9124a18715f2d709f9f906cfcd03a8d30183000601ac01d52183200c9106001901ac010d8301010000000c972c99098607cc9eead7ed03b9f6df858302899485e9b5018af28f9eeb3f90fba5a525f0c9fce30cd098d4a10aacebe4e309b9e4eac503b9cecca10393a1ce970288fbfac701ace9ead358a9a8ed2892e483188ba2b50ccf85eb07aac0a103b8bbe30192e9a1018689976df3c524d19724a18715fdc109feef06cfcd03aaa50187000501af013cf32183200c9707001a01af01fd01000502db01f502000c9f2ca1098607d19db7a1c503bc9981ecab028ac29adacd018bcdacbbd33fbab78fbd2689bad68b0cd8be9cd90ab3d1fe8b09bfffbadd03bbf0d4d90395aabe9f028aa9ffcf01addbacfb58e3aac528ad93ab189b8bcd0cd7aad307afa8d903badd8b0193c9d90186e19f6ebbdd24e99f24a187168bf90a85b706cfcd03acbd0183000601ac019b2183200c9f06001a01ac01f401000605ab01a32ca5098607d3dcddc6b103bdaa939fff028b99a59399018bfafb8a873fcf9584c92695f382df0cdcd180f50ab7858adf09c38ce2e903bd81d8f50396aef6a3028b81829301ae948e8f5980abb128baaaff18a380990cdbbd8707b1dcf503bbeddf0193f9f501878da36edfe924f5a324a1871693950a88db06cfcd03adc97f000601af01af2183200ca306001a01af01ef010100000ce702000cab2cad098607d8dbaa908903bfccb687a7028cc7ba84b1018cd698a6ef3ff8d0eee126aee3dc870ce4f6c9ad0abdeba48709c9a7b38103bfa3e1ad0398b7e6ab028caf879b01af85d0b759baad8928d4daa718b2e9b10ce3e1ef07b6c5ad03be8f870194daad0187e5ab6fa881258dab24a18716a1cd0a8fa306cfcd03afe10189000601a901d72183200cab06001a01a901e6010200000ce302000caf2cb1098603c0ddc7bafb028d9ec4bcfd018d83e6f5a3408daee3ed26bb9c88db0ce989adc90ac19eb0db09ccb4db8d03c0b4e5c90399bc9eaf028d8689df01afbeb1cb59d7adf528e1f1fb18baddfd0ce7f4a307b8f9c903bf9fdb01958ac9018891af6fcc8d2599af24a18716a8e90a92c706cfcd03b0ed0183000501a7013deb21831f0caf07001a01a701e201020000010700810cd502000cbd2cbf0986028fcfa98387018ea3ba87d940d5f7bdd726e6e1a5810cf7cb8cab0acd919d8109d7a3a7b703c4b0b4ab039d8be2bd028fb6d2cd01b18585d15abcf0ef299084e118d6b6870cf6b4d907c1b0ab03c39a810196b3ab0189abbd70cab725c3bd24a18716c28b0a9e8506cfcd03b4d701810006019a01b121831e0cbd06001a019a01d401020000000cc12cc30986018ed188d68d40ead5b2e326f399d1d50cfbddf0c70ad0c4a9d509dab0cfc303c5c1b8c7039e909ac102908dd59101b1bde6e55ad9f1db299d9cb518deaad30cfac78d07c3e4c703c4aad50196e3c70189d7c170eec325cfc124a18716c9a70aa1a906cfcd03b5e301e795798b3ec521831d0cc10c870b810983038101e701a5694d372321150f0b07050301130ccf01010000200102191304190f0101020101020c08050c0c0c01060501180000000206030101011817017712040101010c0705170e09031601d200300101000100
      (by decide) ⟨772, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1409component_01Block6 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1409,1,true⟩,⟨1543,1,false⟩],1545,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1409component_01Block5 (.nil))
      23 108 0xd89020100000d85021d060118110b28020101170117010d050102030114050200000cff2400050601f50100050601f10100050601e90100050601e30100050601d50100050601d1020100000ccb020f09300b1d020102031c1102010c010a01011205021d002b0101000100
      (by decide) ⟨772, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1409component_01Block7 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1409,1,false⟩],1545,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1409component_01Block4 (.cons rankEight1155Head1409component_01Block3 (.nil)))
      22 142 0x276c0135161912071105010a06020202040e0f00077601100c1507292e051908140a0b00240180010cff0200050601f70100050601ef0100050601eb0100050601e10100050601dd020100000ccf020102040101015408010101011503170a050102030101010218050200000ccb02020403090e0c33010202020317012b02010101011405023f00290101000100
      (by decide) ⟨772, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1409component_01Block8 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1409,1,true⟩,⟨1531,1,true⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      28 1896 0xd9f02000c872bfd09860a95fcafd2a507bae3ded5f903b1fee59bb70284b2bcdda10188b2e8f9ff3dffe9f1d12599bfc4970cb39596dd0a95868c9709adafca9503b1d7aedd038f8fee8702849ae8eb01ab86e68356dea2f927b6beb717d3f2a10cb284ff07a0efb103b0c797019097dd0184d9876ce39524a18723fcfb15e0d109f1df06cfcd03a5f5018a000601b501a32183210c8706001a01b5019e01000501b5019702000c8d2c8309860a9b84b3e7d707bebefba9f303b3d6e6cd9d0285b48aaeab0188f6dae1b53e9ed7e6bb25ac81bdbd0cb9ab94bf0a9a8dd5bd09b283c6a703b3af9cbf0390d6c28d02859caad901abdbf7e15789b8f327ca8e9d17dfd5ab0cb89ab507a4bddb03b29ebd0190dfbf01859b8d6d99a724b38d23fcfb15ebbb09f6d506cfcd03a7c70189000601b501c12183210c8d06001a01b50196010200000d9302000c912c8709860a9eb4b6cba307c0fbe3e1ef03b4e6e7c3e102868abe8f870189a3fbfbd93eb3a189d725b8adb9810cbdb9e8ab0a9dbdb18109b590eeb303b4bf90ab0391dafa910285f2d6cd01ac94d8f557a69cef27d798e117e7c2870cbca8d907a6f1f703b3ae8101918fab0185c7916dbdb324bf9123fcfb15f2d709f9f906cfcd03a8d3018f000601b201d52183210c9106001a01b2019201000602e501972c8d09860aa3bcbae0d507c4d780b5e903b6bee8f5c702878c8be0910189e7ede38f3ed28efec125caefb2a70cc3cfe68d0aa2c4faa709b9e4eac503b696fe8d0393a1ce970286f498bb01ace9ead357d1b2e927eae8c717f3a5910cc2be8f07aac0a103b585a70191d78d018689976df3c524d19723fcfb15fdc109feef06cfcd03aaa50185000501b3013cf32183210c9707001a01b3018b01010000010700810d8302000c9f2c95098607c9d0d1a5e103b8deeae2cf0288b8f3a1c9018ac2b097d73efba1c4f925e3c7a9af0ccbed8de50aa9a4b1af09bfffbadd03b8b6e5e50395aabe9f0288a0f0a301addbacfb588afae12884fdcf1882fec90ccadad707afa8d903b7a4af0192b6e50186e19f6ebbdd24e99f23fcfb168bf90a85b706cfcd03acbd018d000601ac019b2183200c9f06001901ac010d82020006048a01a32c99098607cc8db9dddd03b9eeebd99302898fa782a5018aefd1b1fb3f8feae89525eff3a4f30ccffbe1d10aacd48cf309c38ce2e903b9c6d9d10396aef6a30288f79c9701ae948e8f58a7dedd28928893188aeba50ccee8fb07b1dcf503b8b3f30192e6d101878da36edfe924f5a323fcfb1693950a88db06cfcd03adc97f000601af01af2183200ca306001a01af01fd010100000cf502000cab2ca1098607d1878acdd503bc8eedc69b028abc8ec3dd018bca93e6c33fb8fdaecd2688cb9bfb0cd89989a90ab3b3c3fb09c9a7b38103bbe6c1a90398b7e6ab028aa3f3ff01af85d0b758e1a6d528ac9d9b189ac4dd0cd785c307b6c5ad03bad2fb0193c6a90187e5ab6fa881258dab23fcfb16a1cd0a8fa306cfcd03afe101e795798b3dd72183200cab0195001a01af01f4010200000cf102000caf2ca5098607d3c3f385d103bd9eeebcdf028b92c2a4b9018bf7b580e73fcdc6d1e92694f797bf0cdca7dd950ab6e39fbf09ccb4db8d03bcf6b5950399bc9eaf028afa9ff301afbeb1cb58fe8ad128b9a7df18a2b1b90cdb93e707b8f9c903bbe2bf0193f695018891af6fcc8d2599af23fcfb16a8e90180000701a601b0ed02000501a6013deb2183200caf07001a01a601f001020000000cbd2cb3098603c196f1dbcd028dc0f7b6fb018d95e99ce54095c78d8b26c09187ed0ceadb82cf0ac2ca9fed09d7a3a7b703c0ee8acf039d8be2bd028da8b9c901b18585d159e2e8c328e78ccd18bdedfb0ce9c5e507c1b0ab03bfd8ed01959dcf0189abbd70cab725c3bd23fcfb16c28b77000701a001b4d702000601a001b121831f0cbd06001a01a001e101000601a001c12cb70986028e97ab97d7018dc38ab78940aa90b0a726ccbd83b10ceee9d6bb0ac5f9fbb109dab0cfc303c1fdfebb039e909ac1028dfee5bd01b1bde6e559ffccbf28f4979118c5dad70cedd48907c3e4c703c0e8b10195cdbb0189d7c170eec325cfc123fcfb16c9a76a0007019a01b5e3020006019a01c521831e0cc106001a019a01dd01000502e6010cc72cbd0986018e86fc9ebf40c8fea59126defefcd70cf4ffd49d0acb81c4d709df84cbd503c3d5ec9d039fd6eec7028f80a7ab01b292f8c35aaae2b92987e6f718d1bde10cf3e9bf07c7b2f103c2bfd70196959d018a99c771a4d525e1c723fcfb16d49165000801cc01b501000601cc01e321831d0cc706001a01cc01d7010100001e0401011808092d010401013101010c0a01010114000000020201021a0c0c185a1d171510010b02102e000a01a1010cc92cbf0986018e9dccebd140d3a2f6df26e594fab90cf786fe930accd9b2b909e0cb9fdb03c49de69303a0998ac9028fabbda501b2afa98d5ab994b7298eac9918d5b48f0cf5f0d107c8ccff03c387b90196ad93018aafc971b6db25e7c923fcfb16d7df0e98a50798ff03b7fb01fb97798b3eed21831d0cc90bfb0b810983038101e701a5694d372321150f0b07050301130cd501010197002f0101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1409component_01Block9 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1409,1,true⟩,⟨1531,1,false⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1409component_01Block8 (.nil))
      26 94 0xd9f02000506019901000506019301000506018d020100000d830700050601ff0100050601f50100050601f10100050601e30100050601df0100050601d9020100000cd70217061e01301106140c110c0b01010e05021900310101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1409component_01Block10 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1409,1,false⟩,⟨1531,1,false⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1409component_01Block9 (.nil))
      26 94 0xd9f02000506019901000506019301000506018d020100000d830700050601ff0100050601f70100050601f10100050601e30100050601df0100050601d9020100000cd7026d0402273a0201110305150318010e05021900310101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1409component_01Block11 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1409,1,true⟩,⟨1523,1,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 2219 0xdb702000bfb2be909860a858ca1e0a907aeb3d4be8d03acaee0cae3028182b9f9d50186d0c2f6cb3d98fbc1c524dbe3dac30c9ecbf3c10a8497c2c309a487d1f103ac87ebc1038c82c5fb0280eb8da701a9dcc2c755ceaf8d26f589e317acd2d50c9dbdcb0799d2dd03aaf9c3018ea8c10183d4fb6bf6f123fcfb23e4f315cafd09e7f306cfcd03a2d1018a000501b2013be72183210bfb07001a01b201b601000605d601872bf509860a8f95c79cad07b5e5928ca103afdcc2b48f028384a7ec890187d7cbdd973dd6ae87b92580ceeaef0caaefcea50a8e9ff2ef09adafca9503afb5a6a5038f8fee870282ece3e301ab86e68356a4a1a1279c8f8f17c489890ca9e09707a0efb103aea5ef018fb7a50184d9876ce39524a18723e4f315e0d109f1df06cfcd03a5f50185000601b901a32183210c8706001a01b901a701000806fc010da102000c8d2bfb09860a949a99faaf07b9bdf0f3ab03b1b3b3a8e50284859ee5a301889b9090bd3df587aab3259384b3850cb181bbd70a93a48b8509b283c6a703b18c83d70390d6c28d0283edcf8101abdbf7e156cf9aab27afd1e517cfe4a30caff1bd07a4bddb03affc85018ffed701859b8d6d99a724b38d23e4f315ebbb09f6d506cfcd03a7c7018a000601b601c12183210c8d06001a01b601a00100090f8f010c912bff09860a97c7fbe3db07bbf985b88703b2c2d3f6c90284db98e0df0188c89388813e89c2ecaf259fa88de90cb58dafa30a96d1c5e909b590eeb303b29b97a30391dafa910284c3c19501ac94d8f556ebeb8727bcd3c917d7cbdf0cb3fd8107a6f1f703b18ae90190aea30185c7916dbdb324bf9123e4f315f2d709f9f906cfcd03a8d301e795798b3cd52183210c910192001a01b5019b010100000d9502000c972c8509860a9ccccec1dd07bfd1e49f9103b499c4eb9f0285dc8fd9f901898bd7bba73ea89c8fa925b1ddd5ff0cbb9f9cd50a9bd5ddff09b9e4eac503b3f1f4d50393a1ce970285c4acb301ace9ead35796e49127d0969f17e3a6f90cba8ea707aac0a103b2e0ff0190f5d5018689976df3c524d19723e4f315fdc10186000701ac01aaa502000501ac013cf32183210c9707001a01ac019401020000000c9f2c8d098607c4c88da8c903b6b88686e702878883d0f10189e5ddaaaf3ed19393a125caa58bc70cc3b783ed0aa2b0d3c709bfffbadd03b6909bed0395aabe9f0286f090db01addbacfb57d085c927ea99e717f2f5f10cc2a5af07afa8d903b4fec70191d4ed0186e19f6ebbdd24e99f23e4f3168bf97d000701ac01acbd02000601ac019b2183200c9f06001a01ac018b01010000000ca32c91098607c783a1eda503b7c7a6d4cb0287ddfdccad018a92e0a1f33ee5ced59d25d6c8e6ab0cc7c2f7b90aa5de8eab09c38ce2e903b79fafb90396aef6a30287c682ef01ae948e8f57ecd6a527f79bcb17faddad0cc6b0f307b1dcf503b68dab019284b901878da36edfe924f5a323e4f31693957d000701b301adc902000601b301af2183200ca306001901b3010d87010104000708aa01ff02000cab2c99098607cbf9caf6dd03b9e5e7f093028989f1c3a5018aece690fb3f8ec5d99525ef909bf30ccfdaded10aacb983f309c9a7b38103b9bdd6d10398b7e6ab0288f1e79701af85d0b758a5f7dd28919f93188aaca50ccec7fb07b6c5ad03b8aaf30192e3d10187e5ab6fa881258dab23e4f316a1cd7a000701dc01afe102000601dc01d72183200cab06001a01dc01fe010200001d040912181811020203181303010107070101030501160000000e02020e04067a0a030502030c2c000a07f6010caf2c9d098607ceb4dfbbb903baf588bdf70289dfebbee1018b99e988bf3fa3819b9125fbb3f6d70cd3e6d29d0aafe6bed709ccb4db8d03baccea9d0399bc9eaf0289c7d9ab01afbeb1cb58c2c8b9289ea0f7189293e10cd2d3bf07b8f9c903b9b9d70193939d018891af6fcc8d2599af23e4f316a8e977000701a901b0ed02000501a9013deb2183200caf07001a01a901f9010100000ceb02000cbd2cab098603beeabace95028c8cd6aef3018cb7b3aaed3fead1c28326a6b0f4b50ce290a6e70abbc5ccb509d7a3a7b703bec1eee7039d8be2bd028bf4a8f101b18585d159a6e2fb28cbe79518adbdf30ce0fbed07c1b0ab03bdadb50194b9e70189abbd70cab725c3bd23e4f316c28b7a000701a901b4d701f9ef798b3eb121831f0cbd0e001a01aa01ea01000501aa01e702000cc12caf098603bff9db9bf9028ce2d0aaaf018ce4b6a2b13fff8d83ff26b2d4cf990ce69c9ab30abef3879909dab0cfc303bfd182b3039e909ac1028cca9b8501b1bde6e559c3b3d728d8e8f918b5a5af0ce587b107c3e4c703bebc990194e9b30189d7c170eec325cfc123e4f316c9a774000701a401b5e302000701a401c521831f0cc106001a01a401e601000501a401e102000cc72cb50986028de3c7a3c9018da7fad5d7409de6a6f926c58a97af0cecae87e50ac3f79faf09df84cbd503c1a7dfe5039fd6eec7028dcb86a301b292f8c359eeace128ecabcf18c180c90ceb98d707c7b2f103c092af0195b0e5018a99c771a4d525e1c723e4f316d4916e000801a401b501000701a401e321831e0cc706001a01a401e0010200000cdf02000cc92cb70986028e8ec4a1a7018dbebc91b940a88487f726cb9c84e10ceeb481cb0ac5cdfce109e0cb9fdb03c1efa9cb03a0998ac9028df5ffad01b2afa98d59fcd58f28f2ecc118c4f4a70ced9eb907c8ccff03c0d9e10195c8cb018aafc971b6db25e7c923e4f316d7df74000701a201b7fb02000601a2013eed21831e0cc907001a01a201de01000801a2010cdb02000ccd2cbb0986018debbf88fd40bcbfc9f326d7bfdfc50cf2bff5970ac8fbb7c509e3d8c7e703c2febd9703a19dc2cd028ecbf1c101b2e88aa15a99a5eb28ffeea518ccdbe30cf1a9fd07cb819b03c1e8c50195f897018adbcd71dae725f3cd23e4f316defb0e98a507949703b98701f9ef0182f13f8121831d0ccd0bf30b810983038101e701a5694d372321150f0b07050301130cda010200000107008101a200350101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1409component_01Block12 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1409,1,true⟩,⟨1523,1,false⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1409component_01Block11 (.nil))
      30 106 0xdb90200050601a90100050601a101000506019d01000506019701000506018d020100000d890700050601ff0100051c01fb0201012906071211060118180d0b010e050200000ceb1700050601e70100050601e10100050601df020100000cdb02010900390101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1409component_01Block13 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1409,1,false⟩,⟨1523,1,false⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1409component_01Block12 (.nil))
      30 135 0xdb90200050601a90100052101a302020301024405015f110702182009070110050da1020300000d9d1c000506019701000506018d020100000d890700050601ff0100052401fb02410418020118180d05010202010f081909040405010216050200000ced1f00050601e70100050601e10100050601df020100000cdb02010900390101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1409component_01Block14 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1409,1,true⟩,⟨1511,1,true⟩],1523,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 2667 0xdd102000bf32bd5098615e6a3c9b3c309f4a7b8d1cd07a28bede6c103a6e2bdc5ef01fdd4d890a90184efb4a0f73cb2d1f7d9249eb194cf0c8a90b1c509f3b49ccf099ded81d903a6bc89c50389f9d5f301fdbdd2c301a8eb809f54bf9bc126b480ef1785cda90c8983f70794eaa503a5afcf018cbac50182fcf36baed923e4f323c0e715bcc50187000701bb01a0b902000601bb01bf2183220bf306001a01bb01d00100050bbe01c702000bfb2bdd098615f4f7d1c2cb09fafc99b5c507a6fd9b969903a8fedde79701feff9ed7c10185c8dfa7df3cdb9fd7f124b6dfe7f70c929ff7fd09fa88aff709a487d1f103a8d88ffd038c82c5fb01fee889cb01a9dcc2c754f8839926cdea9717958cc10c9192df0799d2dd03a7caf7018d98fd0183d4fb6bf6f123fcfb23c0e715cafd0186000701b201a2d102000501b2013be72183220bfb07001a01b201c601000607a801872be909860a84fbaacbb907aea79f9ddd03aca98e99930280ff88c2a50186cedff1fb3d9894a89524dba5e4f30c9eb7a1d10a8486ccf309adafca9503ac8299d1038f8fee870280e7dc9701ab86e68355cd9edd26f4c89317acaba50c9da8fb07a0efb103aaf3f3018ea6d10184d9876ce39524a18723c0e715e0d17c000701b201a5f502000601b201a32183210c8706001a01b201b701000610d4018d2bef09860a89faf396b307b1fca1a1bf03adfea6b2910281fefdb7d7018791e097893db6ced0a724edc8e3b10ca4c2f6bb0a8985dbb109b283c6a703add79ebb0390d6c28d0281e7c5bd01abdbf7e155f7ecbf2787f79117b7fad70ca3b48907a4bddb03acc8b1018eedbb01859b8d6d99a724b38d23c0e715ebbb7c000701b501a7c702000601b501c12183210c8d06001a01b501af010005038f01ab02000c912bf309860a8da5a3c8af07b4b4f7f9ab03af8cb6c2e50282d4a0dba30187beb5dabd3dcaf5c0b324f9e08d850ca8cad9d70a8cafe58509b590eeb303aee5a1d70391dafa910282bce18101ac94d8f55694a0ab2794ebe517bfdaa30ca7bbbd07a6f1f703add685018f9cd70185c7916dbdb324bf9123c0e715f2d70180000701da01a8d302000601da01d52183210c9106001a01da01aa010200001d01150f070a2604011503180d0c0e0000001c0131141407330a090201010c24000a0ffc010c972bf909860a92a4ec93a907b889f9fd8d03b0e1cedbe30283d495d0d5018881b5ffcb3de9afe8c5258c838bc30caed6aec10a91aef3c309b9e4eac503b0baa6c10393a1ce970283bccaa701ace9ead356beee8d27a89ae317cba9d50cadc6cb07aac0a103afaac3018fe3c1018689976df3c524d19723c0e715fdc17d000701b501aaa502000501b5013cf32183210c9707001a01b501a301000502e1019b02000c9f2c8109860a98f9ccf7a107bcfba7ace503b2fdeefd8b0284fedc97ed0188dae186b33e91fdc8dd25a4b1deeb0cb6e5f4f90a988386eb09bfffbadd03b2d6acf90395aabe9f0284e781af01addbacfb56f7d5e527c2848b17dae8ed0cb5d5b307afa8d903b1c5eb0190c1f90186e19f6ebbdd24e99f23c0e7168bf90180000701ac01acbd02000601ac019b2183210c9f06001a01ac019a01000609bd01a32c85098607bfb3fe84d103b48bff8ddf0285d3ffbbb9018987b6c9e73ea6a4b8e925b0c988bf0cbaedd8950a9bad90bf09c38ce2e903b3e4b0950396aef6a30285bc9cf301ae948e8f579489d127cef8df17e2c8b90cb9dce707b1dcf503b2d3bf0190f19501878da36edfe924f5a323c0e716939576000701af01adc902000601af01af2183200ca306001a01af0195010100000d8d02000cab2c8d098607c4a5abb4a903b6a89faf870286fec682d10189e0e1d0cf3ecef2998125c8f7dbe70cc2fd9ecd0aa281a3e709c9a7b38103b680b6cd0398b7e6ab0286e6d3fb01af85d0b757ccf1a927e8e28717f287d10cc1ebcf07b6c5ad03b4eee70191cfcd0187e5ab6fa881258dab23c0e716a1cd0180000702e301afe101f7f3798b3dd72183200cab0e001a01b0018c010200000d8902000caf2c91098607c6de828c9503b7b6afbfdb0287d3e9a69d018a8db794833ee399898d25d58f85bb0cc78581e90aa5abadbb09ccb4db8d03b78eb9e90399bc9eaf0287bbefbf01afbeb1cb57e9a59527f5d6db17f9e79d0cc5f38307b8f9c903b5fcbb0191fee9018891af6fcc8d2599af23c0e716a8e90e98a507b8a303b0ed0283db0181ed3deb2183200caf0196001901b4010d8801020000010700810cf902000cbd2c9f098607cfa4b1bfcf03bba7e7fa810289fea4e2e7018ba9e2bff93faaa191b725ffe0d7a10cd5a09d8b0ab0fecfa109d7a3a7b703baffc58b039d8be2bd0289e68fed01b18585d158ccdacf28a2ef811894f5e70cd48cf907c1b0ab03b9eca10193a48b0189abbd70cab725c3bd23c0e716c28b0185000701aa01b4d702000701aa01b12183200cbd06001a01aa01f801000501aa01f502000cc12ca3098603bcb5f88ad5028ad3c886b3018bd6b883ad3fbec881c3268bf880f50cd9a880a70ab4a8d8f509dab0cfc303bc8dc8a7039e909ac1028abbabb101b1bde6e558e98ebb28afe3d5189cd5b30cd894ad07c3e4c703baf9f50193d3a70189d7c170eec325cfc123c0e716c9a774000701aa01b5e302000701aa01c521831f0cc106001a01aa01f401000501aa01ef02000cc72ca9098603be8b90a3d3028bd3bcfbe5018c99b8a8bb3fdd82a9d5269e9affb30cdfb3d5910ab9a7e7b309df84cbd503bde2cd91039fd6eec7028bbb94d701b292f8c35993dc9d28c392d318a8a4e50cde9fbb07c7b2f103bcceb301949a91018a99c771a4d525e1c723c0e716d49174000801aa01b501000701aa01e321831f0cc706001a01aa01ee010200000ced02000cc92cab098603bed298abfd028bfe8ecdcb018cafe38a953fe795e1db26a4a6d49d0ce1b7c6df0abafcec9d09e0cb9fdb03bea9cedf03a0998ac9028be5e2b901b2afa98d59a1f69328c9ccfd18ac94cb0ce0a39507c8ccff03bd959d0194b1df018aafc971b6db25e7c923c0e716d7df7a000701a101b7fb02000601a1013eed21831f0cc907001a01a101ec01020000000ccd2caf0986028cd3b1f197018cdcb8cdc93ffbbcd1e726b0bdfdf10ce5bfa9fb0abea6f5f109e3d8c7e703bfb7d1fb03a19dc2cd028cbafdfd01b2e88aa159bea9ff28d6c1d118b3f4970ce4aac907cb819b03bea2f10194e0fb018adbcd71dae725f3cd23c0e716defb710007019b01b987020007019b018121831e0ccd06001a019b01e7010006019b01d32cb50986018d9fb8f2d74099f6f9f926c2e0fcaf0cebcafee50ac3a684af09e8acc3f903c18cd6e503a2e496d3028dbae7a301b3bd9bff59e8f7e128e9f0cf18bfc3c9440005019501cecfc503bff7af0195a7e5018b9dd37290f92685d323c0e716e9e51b0007019501bad90200070195019f21831d0cd306001a019501e10100050195010cd52cb7098640a48ab1ff26c8ecd1990cedcef0b30ac4fb899909e9f397ff03c1d3d8b303a3a6b2d5028de5b58501b3d9ccc959f791d728f0aaf918c3b3af0f9d948907cfe9d303c0be990195bfb3018bb3d572a2ff268bd523c0e716edb30e98a5078cfb03bb9f01f7f30181ed3fa921831c0cd50be70b810983038101e701a5694d372321150f0b07050301130cdf01010192003f0101000100
      (by decide) ⟨761, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1409component_01Block15 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1409,1,true⟩,⟨1511,1,false⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1409component_01Block14 (.nil))
      35 161 0xdd30200050601c70100050601b90100050601b10100050601ad0100052801a50201010111071602210204020101020101121f0b010104020203011a050200000d9b23000506019701000506018d020100000d890700052501fb0201510405060005010101180111060d030206010114050cf9020300000cf51500050601ef0100050601ed0100050601e90100050601e3020100000ce102010900450101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1409component_01Block16 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1409,1,false⟩,⟨1511,1,false⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1409component_01Block15 (.nil))
      35 153 0xdd30200050601c70100050601b90100050601b10100050601ad0100052401a502150717011811070d020204031701111006040202010116050200000d9b1f000506019701000506018f020100000d890700052101fb02150302010117130618151b2d0101010110050cf9020300000cf51c00050601ef0100050601ed0100050601e90100050601e3020100000ce102010900430101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1409component_01Block17 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1409,1,true⟩,⟨1499,1,true⟩],1531,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 2679 0xdd702000bfb2bd1098615ded4a5caef09f0ec918ae1079fc6e1eea503a5cedb83cb01fcfc83b5ad0184c0fbd8f33c9dc3ee9d2491dbf5ab0c85f3fcb909eff99dab09a487d1f103a5a8b4b9038c82c5fb01fce585ef01a9dcc2c754a1d7a526a6cacb16fdc6ad0c84e7f36b000501b501a49cab018c89b90183d4fb6bf6f123fcfb239cdb15cafd09e7f30785df03a2d120000501b5013be72183220bfb07001a01b501d6010200000dc702000c872bdd098609fae18dfac507a6e9acaf9903a8f5d9fe9701fef9e998c10185c5f486df3cd9fac8f124b5fcdef70c91fef4fd09f9eda6f709adafca9503a8cf8cfd038f8fee8701fee2d4cb01ab86e68354f69c9926cd81971794cdc10c90f1df6a000501b201a7c1f7018d95fd0184d9876ce39524a187239cdb15e0d117000701b201a5f502000601b201a32183210c8706001a01b201c601000602eb018d2be3098609ffdbccb2b707aabad1cfd303aac999bbbd01fff8dc8a8b018688b09dd53cf895f69b24c88d93dd0c9884b19f09fee7abdd09b283c6a703aaa2b99f0390d6c28d01ffe1bbf901abdbf7e155a0bed326e09cbd17a0918b0c96f6d560000501b901a994dd018ddc9f01859b8d6d99a724b38d239cdb15ebbb17000701b901a7c702000601b901c12183210c8d06001a01b901bf01010000010700810dbb02000c912be709860a8382cbad8307acf0eabacf03abd6998f810280cda8d5e70186b4d8acf93d8ca894b724d4988ca10c9c88848b0a828e84a109b590eeb303abafac8b0391dafa910280b680ed01ac94d8f555bcd5cf26ed848117a7e8e70c9af9f96e000501b201aaa1a1018e8b8b0185c7916dbdb324bf91239cdb15f2d717000701b201a8d302000601b201d52183210c9106001a01b201ba010006049b01972bed09860a87fd89e4f507b0c28fdb8903ada9d8cca70281cc9bc7b10186f794c3ef3daac3c1e124e6a8c1870ca28dc0ad0a8788898709b9e4eac503ad82d8ad0393a1ce970281b4e89b01ace9ead355e6f88927809fa717b3acb10ca0feef60000501b201abf487018ed1ad018689976df3c524d197239cdb15fdc1170007049501aaa501f5f7798b3cf32183210c970e001a01b301b30100060496019f2bf509860a8ecb87da8d07b5aec1b18103afc3d7f3af0282f5b4dee90187cfe4e2b73dd2e7fe9924febeb28f0caa94e6850a8dd5ba8f09bfffbadd03af9cbe850395aabe9f0282ddf28301addbacfb569fa6812799eeaf17c2dbe90ca985b760000501b601ae8d8f018faf850186e19f6ebbdd24e99f239cdb168bf90e98a507aed303acbd02818b0180e93d9b2183210c9f2d001a01b601a9010100000da502000ca32bf909860a91f286d4d907b7e4da9bfd03b0d0d7c6f30283ca81aac50187fc8cf1db3de6fa9cb5258ac9aad30cae98b8f10a90fc92d309c38ce2e903b0a9b0f10396aef6a30283b2b6f701ae948e8f56bbbcfd27a6d5f317cab3c50cad88db6a000501ad01af99d3018fddf101878da36edfe924f5a3239cdb1693950e98a507b18703adc90281df0180e93daf2183210ca32d001a01ad01a40100060ca801ab2c81098607bcd18bf1f503b2ead6edfb0284f39ac1fd0188d4dd90a33e8f9ed8ed25a2df9bdb0cb69fdec90a97c9c3db09c9a7b38103b2c396c90398b7e6ab0284dbc0df01af85d0b756f3eaf527c0a4fb17d9e2fd0cb58fa35a000501ad01b1b2db0190bbc90187e5ab6fa881258dab239cdb16a1cd17000701ad01afe102000701ad01d72183200cab06001a01ad019b01000601ad01af2c85098607bf87a4dcf103b3f7d6c1bf0285c7e78dd9018981859fc73ea3b0f78925aeea949f0cbaa3b1b50a9af09c9f09ccb4db8d03b3d089b50399bc9eaf0285b085d301afbeb1cb579081f127cd8cbf17e1bad90cb992c75a000501ad01b2bf9f0190eab5018891af6fcc8d2599af239cdb16a8e917000701ad01b0ed02000601ad013deb2183200caf07001a01ad01970100050ae5010cbd2c93098607c7c4fbd3a303b7e595a5ed0287eff396db018a9c91d5853ee9f0e0eb25d990ba8d0cc8b093af0aa6b7d28d09d7a3a7b703b7bd9baf039d8be2bd0287d7f6e901b18585d157f2d2a327f9f6ed17fcaddb0cc79e855b000501e301b6ab8d01928eaf0189abbd70cab725c3bd239cdb16c28b17000701e301b4d702000701e301b12183200cbd06001a01e301870101000005180411020117016f04341005030101100000000103021c00060101010f0801080f185b1b020118240c011810000a0989010cc12c97098607c9fb94be9f03b8f294f9b10288c4bfe2b7018ac8b9e4a93efe82ff8725e59bb2d10cccb3e69b0aa9deaad109dab0cfc303b8ca8e9b039e909ac10288acbbdd01b1bde6e5588ee99f2886deb1188485b70ccba1a95b000501aa01b7b7d10192bd9b0189d7c170eec325cfc1239cdb16c9a717000701aa01b5e302000701aa01c52391200cc106001901aa010d83010100000cfd02000cc72c9d098603bac5d4b6d70289c3b2d481018b8af5fb9f3f9c9eacb125f7abe7b70cd2b9a2bd0aaed8afb709df84cbd503ba9dbabd039fd6eec70289aba38b01b292f8c358b98bd92899f9d7188fc9810cd1a69f5f000601aa018ab7019383bd018a99c771a4d525e1c7239cdb16d49116000801aa01b501000701aa01e323911f0cc706001a01aa01fc01000501aa01fb02000cc92c9f098603bb8c94a0b90289edd8f9ef018ba18a82f13fa6a7bbbf25fdb1a3d90cd4bb8bf30ab0abdbd909e0cb9fdb03bae3f3f303a0998ac90289d5c5c501b2afa98d58c7979728a0adb91893b4ef0cd3a7f158000501aa01b9d0d901939af3018aafc971b6db25e7c9239cdb16d7df17000701aa01b7fb02000601aa013eed23911f0cc907001a01aa01fa01000501aa01f702000ccd2ca3098603bc9993f3fd028ac2a5c5cb018bcdb292953fbab9d9db2689bc9c9d0cd8bededf0ab3d2b49d09e3d8c7e703bbf0e6df03a19dc2cd028aaa8ab901b2e88aa158e3ae9328ad94fd189b8ccb0cd7ab950786b0fd03badd9d0193c9df018adbcd71dae725f3cd239cdb16defb74000701a001b98702000701a0018123911f0ccd06001a01a001f601000501a001f102000cd32ca90986028bc198b795018c8feea98b3fd8d58785269bccd1830cdec49b810ab8ccb98309e8acc3f903bdc4938103a2e496d3028ba8f1e73d000601a001e0eaf728c0b0a316ebeecf0b000501a001e4d08503000601a00190817290f92685d3239cdb16e9e50e000701a001bad902000701a0019f23911d0cd306001a01a001f0010200000cef02000cd52cab0986028bebbedd83018ca682b0dd3fe2de969326a1d28da50ce0c684b70aba9fe5a509e9f397ff03be8accb703a3a6b2d5028bd394a143000501970153ee8a9128c6e48516efbcf90c0005019701e5c593030006019701a7b772a2ff268bd5239cdb16edb30e0007019701bb9f020007019701a923911d0cd506001a019701ee01020000000cdb2cb10986018ce8bec7d34080f9c3bd26b3e2c28b0ce6cbc0d90abf99ea8b09eec7949103bfddf8d903a4ed86db028cd1fbcf01a696b9a75495e7df28d9ffab159392f70b8a83e905e8a4bd0382de910194edd972d991269ddb239cdb16f89d0e98a50785df03bcf101f5f70180e93fc723911c0cdb0bdb0b810983038101e701a5694d372321150f0b07050301130ce70101019a003f0101000100
      (by decide) ⟨765, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1409component_01Block18 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1409,1,true⟩,⟨1499,2,true⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 134 0xde30200050601d70100050601c90100050601c10100050601bb0100050601b50100050601ab0100050601a701000506019d010005060199010005060189020100000d85020202031808101f0206020302010117190c0d12050200000cfd2100050601fb0100050601f70100050601f10100050601ef020100000ce902010900450101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1409component_01Block19 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1409,2,true⟩,⟨1499,1,true⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 157 0xde30200050601d70100050601c90100050601c10100052101bd02011918180f08180c060501010f04020410050dbb020300000db51c00050601ab0100050601a701000506019d010005060199010005060189020100000d85026d0405010140080d01031200050101010e23180114050200000cff0c00050601fb0100050601f70100050601f10100050601ef020100000ce902010900450101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1409component_01Block20 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1409,1,false⟩],1501,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1409component_01Block16 (.cons rankEight1155Head1409component_01Block13 (.cons rankEight1155Head1409component_01Block10 (.cons rankEight1155Head1409component_01Block7 (.cons rankEight1155Head1409component_01Block6 (.nil))))))
      31 110 0xd89020100000d850204040101011808050a19140101011822040301010102030118050200000cff2800050601f50100050601f10100050601e90100050601e50100050601d50100050601d1020100000ccb020f06062e032c020101110619090707021005021b003b0101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1409component_01Block21 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1409,1,true⟩,⟨1493,1,true⟩],1545,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 2414 0xc8d2bdd098609facbf980b907a6d9e9e6dd03a8eed3809301fef5cbb3a50185c3d8a0fb3cd8f9c99524b5afabf30c91e58ed109f9d893f309b283c6a703a8c886d10390d6c28d01fedeb79701abdbf7e154f4e7dd26ccaf9317949ca50c90d7fb62000501b501a7baf3018d93d101859b8d6d99a724b38d238ad515ebbb09f6d507829103a7c701f4f9798b3cc12183210c8d2c001a01b601c701000507f101c302000c912be1098609fdf19f9fad07a98ee3dba103a9fb8ab58f01ffc9ecd3890185efe9d6973ced81beb924c1b48bef0c95e6d9a509fcfd93ef09b590eeb303a9d4b1a50391dafa9101ffb2d0e301ac94d8f55590f0a126d9908f179bf0890c94d99764000501e501a8c6ef018dc2a50185c7916dbdb324bf91238ad515f2d70e98a507a69d03a8d301fee50180a73cd52183210c912d001a01e501c20102000041020201010118182704040115030c0304180518000504ea01030402030201011533740314031a18011011000b04d601972be709860a82e998cddb07acde9aca8703abcdddc4c90280c89ec2df0186b283e6813d8b8daeaf24d3bb9be90c9be989a30a81f4d3e909b9e4eac503aba6f1a30393a1ce970280b0f79501ace9ead355bafd8726eca1c917a7addf0c9adb8160000501b301aa98e9018e88a3018689976df3c524d197238ad515fdc10e98a507a9eb03aaa501ffe30180a73cf32183210c972d001a01b301bb0100060bc2019f2bef09860a89b3e58bc307b1c88eb38f03ade6ccaec10281f0e182a701878aa6d0b93db39d98f724ebc4dbe10ca3ec9ecb0a88bed3e109bfffbadd03adbfc6cb0395aabe9f0281d9aaad01addbacfb55f38e8f2785e3c117b6d5a70ca2ddb960000501ba01acb0e1018ee5cb0186e19f6ebbdd24e99f238ad5168bf90e98a507aed303acbd02818b0180a73d9b2183210c9f2d001a01ba01b1010103000707b001ad02000ca32bf309860a8cd98baab707b3fd88a7d303aef383e3bd0282c582a28b0187b6b885d53dc7a58e9b24f7c9bbdd0ca7ede99f0a8be3d3dd09c38ce2e903aecbf19f0396aef6a30282adc3f901ae948e8f568f96d32792c4bd17bea98b0ca6ded564000501e901adbcdd018f949f01878da36edfe924f5a3238ad516939517000701e901adc902000701e901af2183210ca306001a01e901ac01020000050102020202013015035a17010303271a040202140000000c080302181701180a06030512061613030202011432000a0daa010cab2bfb09860a93a3d7e89f07b8e6fc90db03b18bf2cdb50283edc4e1d301888edaf08d3defb4f8e3258fd2fbd50caff0fec70a92add3d509c9a7b38103b0e4c6c70398b7e6ab0283d5f79101af85d0b756c7a7db27ac86b517cdd0d30caee18d61000501b001afd4d5018ff1c70187e5ab6fa881258dab238ad516a1cd17000701b001afe102000701b001d72183210cab06001a01b001a301000502dd019f02000caf2bff098607bb9bf6859f03b298aa82b10284c1e681b70188baeca5a93e83bcee87259bd7dbd10cb3f2c99b0a95d2d3d109ccb4db8d03b1f0f19b0399bc9eaf0284aa90dd01afbeb1cb56e3b09f27b8e7b117d5a4b70cb2e2a95e000501ad01b0e0d10190a09b018891af6fcc8d2599af238ad516a8e917000701ad01b0ed02000601ad013deb2183200caf07001a01ad019e01020000000cbd2c8d098607c3d5a0dd8d03b683ebfbe30286e8dab0d50189d5a99fcb3ec9d8c8c525c5e8abc30cc1f88ec10aa19493c309d7a3a7b703b5dc86c1039d8be2bd0286d0eaa701b18585d157c5ce8d27e5bae317f089d50cc0e6cb61000501b001b4cac30191c3c10189abbd70cab725c3bd238ad516c28b17000701b001b4d702000701b001b122ff200cbd06001a01b0018f010100000d8b02000cc12c91098607c68a9ad1d103b790a3b0df0287bcfbd0b9018a81bad4e73edde0bde925d1ed8bbf0cc5f9d9950aa4b993bf09dab0cfc303b6e8b195039e909ac10287a583f301b1bde6e557e1d6d127f29bdf17f7ddb90cc4e7e764000501b401b5d6bf0191f2950189d7c170eec325cfc1238ad516c9a717000701b401b5e302000701b401c522ff200cc106001a01b4018a01000801b4010d8502000cc72c97098607c9d9d1c0b703b8e2f6c0990288bbadc08f018ac3d4e4d13efbecaddf25e3f49bb90ccbfc89930aa9b0d3b909df84cbd503b8baf193039fd6eec70288a3aaa501b292f8c3588be3b72885ad9918839b8f0ccae9d15f000601ab01a8b90192b893018a99c771a4d525e1c7238ad516d49116000801ab01b501000701ab01e322ff200cc706001a01ab01840102000001070081000cc92c99098603b9a9929ad70288e5be9081018ad9ddbf9f3f85f0a8b125e9f6cbb70ccdfceebd0aab8393b709e0cb9fdb03b98186bd03a0998ac90288cdb78b01b2afa98d5899e7d9288bddd7188785810cccea9f5f000501a701b7eeb70192cfbd018aafc971b6db25e7c9238ad516d7df17000701a701b7fb02000601a7013eed22ff1f0cc907001901a7010d8102000601a701cd2c9d098603bab5c9cfd30289b9dfafe5018b85eef4bb3f99f89dd525f5fbabb30cd1feb9910aaea893b309e3d8c7e703ba8db19103a19dc2cd0289a1d0d701b2e88aa158b5f09d2898bed3188ed8e50cd0ebbb0782e2d303b8fab30192fe91018adbcd71dae725f3cd238ad516defb70000701a301b98702000701a3018122ff1f0ccd06001a01a301fd01000601a301d32ca3098603bc889cdf8d028ab8919fbb018bc88984a53fb8848dcb268882bbad0cd880e98f0ab39fd3ad09e8acc3f903bbdff18f03a2e496d3028a9ff7893f0006019d01e0eaf728abd08d070009019d01e1d4cb030006019d01c48f7290f92685d3238ad516e9e50e0007019d01bad9020007019d019f22ff1e0cd306001a019d01f7010006019d01d52ca50986028ae2a1efad018bde91def33fc288889d268e84ebab0cda81ceb90ab4f293ab09e9f397ff03bca686b903a3a6b2d5028aca83ef390005019d0153ee8a9128b280cb080009019d01e2c99d030005019d0193dbb972a2ff268bd5238ad516edb30f0007019d01bb9f020007019d01a922ff1d0cd506001a019d01f5010005019d010cdb2cab0986028be0d3df83018ca0abeedd3fe093f89326a08bfba50ce083feb70ab9e9d3a509eec7949103bdf8c6b703a4ed86db028bc8aaa101a5c1a7c95495e7df28c592851588a7f90b84ada705e5a793038197ff0194a1b772d991269ddb238ad516f89d0e98a507829103bcf101f4f90180a73fc722ff1d0cdb0bd50b810983038101e701a5694d372321150f0b07050301130cef0101019a00390101000100
      (by decide) ⟨772, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1409component_01Block22 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1409,1,true⟩,⟨1493,2,true⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 190 0xdeb0200051f01e102181818240b16030e03070c0a01020e050ddf1400054701d10100050601c90100050601c30100051e01bd02090406050149140201010e072f020102101300053901b30100053901af020113040a0c055421010149010c050dad020300000da5020b0802020202010810181818111d01010c09020214050200000da134000506019101000506018b010005060185020100000d830700050601ff0100050601f90100050601f7020100000cf102010900450101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1409component_01Block23 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1409,2,true⟩,⟨1493,1,true⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 192 0xdeb0200051f01e10202240d23020401010203080e2a090e050ddf1400055101d10100050601c90100050601c50100052201bd026d03010601180d0b16020d040202032706020119141700053701b30100053701af020c11020118152a010302010101181811060212050dad020300000da50217090d0a01270928081803160c050200000da132000506019101000506018d010005060185020100000d830700050601ff0100050601f90100050601f7020100000cf102010900450101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1409component_01Block24 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1409,1,true⟩,⟨1489,1,true⟩],1543,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      31 2563 0xdd502000c872bd3098615e1e1a5f9a109f2a0cbb78f07a0cb8cd38b03a68aeebd8501fda08f8b830184d3efc2dd3ca68fe4932496efefa50c87cffab709f1adc7a509adafca9503a5e4c2b7038f8fee8701fd898ea101ab86e68354adda8b26ac86851780ea830c86c3dd6b000501cd01a4d8a5018c9db70184d9876ce39524a18722fed115e0d109f1df06ffdd03a5f501f4a5798b3ca32183220c872c001a01cd01d401020000241538040603010301011024080a01021016000708e3010dcd02000c8d2bd9098609f796ec89e507a499a4cbb903a7dcf9adf701fe9e95cee1018595f2f8bf3cc491ab9124a8f0e6d70c8dd0a29d09f6a3aed709b283c6a703a7b6ba9d0390d6c28d01fe8789ab01abdbf7e154d7d8b926bf90f7178ca3e10c8cc3bf65000501b201a6a9d7018ce39d01859b8d6d99a724b38d22fed115ebbb0e98a507a3e903a7c701fe917ffb3cc12183210c8d2c001a01b201cc010006049c01912bdd098609fabb81ebc907a6cdb4c6ad03a8e980cec301fef299fbf50185c1f59cab3cd892afe524b4f1b6a30c91d0bce109f9c79ea309b590eeb303a8c2b4e10391dafa9101fedb868701ac94d8f554f3d7ad26cbedc31793f4f50c90c3ab60000501b501a7b5a3018d91e10185c7916dbdb324bf9122fed115f2d70e98a507a69d03a8d301fee57ffb3cd52183210c912c001a01b501c7010005049c01c102000c972be3098609ffb1a2be9f07aa9bccbedb03aabb8bbfb501fff0a0bfd3018683f8d28d3cf693f6e324c6f2add50c97d0e4c709febd85d509b9e4eac503aa94acc70393a1ce9701ffd9819101ace9ead3559dd5db26def8b5179faed30c96c38d64000501b501a986d5018dd7c7018689976df3c524d19722fed115fdc10e98a507a9eb03aaa501ffe37ffb3cf32183210c972c001a01b501c0010200000db702000c9f2beb09860a85f9ce81e707af83ecb4c303acd39a80cd028198a999fb0186dbfd99e53d9e96808b24def3cced0c9fd199cf0a8584e4ed09bfffbadd03acaca1cf0395aabe9f028180fac901addbacfb55d5d3c326f8b1cd17aed0fb0c9ec2e56a000501b201ab9ded018eb4cf0186e19f6ebbdd24e99f22fed1168bf917000701b201acbd02000601b2019b2183210c9f06001a01b201b601000605ef01a32bef09860a899de3e3cb07b1b7fcafb703addfa1a1990281ecadc78f018787ffbdd13db29784df24eaf49cb90ca3d1b4930a88a8d4b909c38ce2e903adb89c930396aef6a30281d4f7a501ae948e8f55f1d2b727858e9917b6a28f0ca2c2d160000501b501aca9b9018ee39301878da36edfe924f5a322fed116939517000701b501adc902000601b501af2183210ca306001a01b501b1010005038e01a902000cab2bf709860a8fe68fa79307b6a09ca59f03aff7afe2b1028394b6a1b70187e08485a93dda998e872582f5bbd10cabd1e99b0a8ef0b3d109c9a7b38103afd0919b0398b7e6ab0282fcf0dd01af85d0b756a9d09f279ec7b117c5c4b70caac2a964000501d901aec0d1018fc09b0187e5ab6fa881258dab22fed116a1cd17000701d901afe102000601d901d72183210cab06001a01d901a801020000040201030101130512060901821d24010803011200000003022a11020c10063f0702030c29000a0bfb010caf2bfb098607b8d4aca09303b183b782fd0283e8bacecb01888c86a9953dee9a92db258ef68b9d0cafd283df0a9294a39d09ccb4db8d03b0dc8bdf0399bc9eaf0283d0edb901afbeb1cb56c5cf9327aba3fd17cd95cb0caec2955b000501af01afcc9d018feedf018891af6fcc8d2599af22fed116a8e917000701af01b0ed02000501af013deb22f3200caf07001a01af01a30100050487019502000cbd2c89098607c18ae48ea903b4edd0b58702868ec9ecd10189a68ea6cf3eb49de38125b8f8a1e70cbdd2e0cd0a9dd1e9e709d7a3a7b703b4c5f8cd039d8be2bd0285f6e1fb01b18585d157a7cba927d7e88717e7f1d10cbcc1cf5e000501ac01b3b4e7019191cd0189abbd70cab725c3bd22fed116c28b17000701ac01b4d702000601ac01b122f3200cbd06001a01ac01940100050999010cc12c8d098607c3bef4899d03b5f9d7d5d30286e2ce99e50189d290cabb3ec89ee7d525c4f8f1b30cc1d2fb910aa0f5d9b309dab0cfc303b5d1f391039e909ac10286caded701b1bde6e557c3ca9d27e4c4d317efc2e50cc0c1bb5b000501ac01b4c0b30191c0910189d7c170eec325cfc122fed116c9a717000701ac01b5e302000601ac01c522f3200cc106001a01ac018f01010000000cc72c93098607c78d8c81cb03b7cbe2c6c50287e0d4ddc3018a9494809d3ee6a0aed325d6f9e8e50cc7d3a2f70aa5ebc0e509df84cbd503b7a3eaf7039fd6eec70287c8d9e101b292f8c357edc8cb27f7cfc517fafcc30cc6c19d61000601af0191e5019285f7018a99c771a4d525e1c722fed116d49116000801af01b501000601af01e322f3200cc706001a01af0189010100000d8702000cc92c95098607c8a793ff8503b891e696eb02888ad6f48d018aaa9592933ef0a0f0fd25dcfa90cb0cc9d3b0990aa7bdb8cb09e0cb9fdb03b7e9e89903a0998ac90287f2d88f01b2afa98d57fbc88527fdfdeb17fee58d0cc8c1930780aeb703b6d7cb01929d99018aafc971b6db25e7c922fed116d7df0180000701a901b7fb02000501a9013eed22f3200cc907001a01a9018601020000010700810d8302000ccd2c99098603b99dedb7b70288dedba1a1018ad697b5ff3f84a1f5d125e8fae0970ccdd3cadd0aaae1a89709e3d8c7e703b8f5e2dd03a19dc2cd0288c6d4eb4d000601a501b98da9288adab707000901a501dcfad103000501a50192cbdd71dae725f3cd22fed116defb0f000701a501b98702000601a5018122f31e0ccd06001901a5010d8202000501a501fd02000cd32c9f098603baeff8a8a90289dce1e4ff018b989aebe13fa2a3bccf25fafbd7c90cd3d3f2c30aafd78fc909e8acc3f903bac7dac303a2e496d30289c4cff543000601a501e0eaf7289de5a907000901a501dfd7cf03000601a50191c37290f92685d322fed116e9e50e000701a501bad902000601a5019f22f31e0cd306001a01a501fc01000501a501fb02000cd52ca1098603bbb5fbf8cf028a86e3fbc9018bae9bfdd73faca3fef92680fbffaf0cd5d3ffe50ab1a987af09e9f397ff03bb8dd7e503a3a6b2d50289eecea3430005019f0153ee8a9128a493cf080009019f01e0cbf9030006019f01a8e572a2ff268bd522fed116edb30e0007019f01bb9f020006019f01a922f31e0cd506001a019f01fa010200000cf502000cdb2ca70986028b84eabfa7018bf09fb3b93fcaa5c5f72692fcf6e10cdbd4a7cb0ab69eeee109eec7949103bcdfcfcb03a4ed86db028aecc9ad01a588c6b55495e7df28b79ec115818ba50b80c8fb05e3a8f7038093f30193eecb72d991269ddb22fed116f89d0e98a506ffdd03bcf101f4a57ffb3fc722f31d0cdb0bd10b810983038101e701a5694d372321150f0b07050301130cf4010201a2003b0101000100
      (by decide) ⟨771, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1409component_01Block25 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1409,1,true⟩,⟨1489,2,true⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 157 0xdf10200050601e50100050601d50100051d01cf021103020117390b05311502020c050dcd020300000dc91800050601c10100050601b90100050601b30100050601a90100052601a502150402010b0d0e220903050201010101170216010e08030118050200000d9521000506019101000506018b010005060189020100000d830700050601fd0100050601fb020100000cf502010900450101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1409component_01Block26 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1409,2,true⟩,⟨1489,1,true⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 168 0xdf10200050601e50100050601d70100052101cf020c0d02025a040202161b0b020405020110050dcd020300000dc91c00050601c10100050601b90100050601b30100050601ab0100051c01a50215041e0709092f013902080202020e050200000d9517000506019101000506018b010005060189020100000d85020119360b01010201010118310c050d83020300000cfd1e00050601fb020100000cf502010900450101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1409component_01Block27 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1409,1,false⟩],1491,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1409component_01Block20 (.cons rankEight1155Head1409component_01Block17 (.cons rankEight1155Head1409component_01Block18 (.cons rankEight1155Head1409component_01Block19 (.cons rankEight1155Head1409component_01Block21 (.cons rankEight1155Head1409component_01Block22 (.cons rankEight1155Head1409component_01Block23 (.nil))))))))
      16 1300 0x1514018d020100000dfb0208000b07ae010e8b02000bdb2bab09861599cbe1e2a109d1b9dafe8f0788c3f5f68b039b939eaa8501f6d8abe68301819bfec7dd3ade96cf93239ef3fca50bdfd1a9b709d0c9d4a5098b9d9191039aedf1b70383df85db01f6c1f7a101a5c1a7c95295fd8b25acf38516b4c5830bdec8dd05aafe930399e5a50188ccb70180f4db69d691239cdb238ad515919d09cdd30785df0399f10190000508a3013ac72183220bdb07001901bc010e8a010204000602f401000be72bb7098615afa8aafb8509dba9cddaeb078fe2e3d3d7039eb8c4c8f901f8d58fc5af0182a0b2e7b13b9aaeaeff23c3829c990bebd689b309dab8d4993f000606e7019e92f1b304000606e701f8bec48504000506e70152ea96d725d395f916cbc0af0beaccb110000501b8019d89990189d8b307000b06e7018ad502000706e7018291039d9501f4f908000906e7011a01b801f901000504af010bf32bc3098615c584f493e909e599c0b7c7079781d1b1a303a1ddeae7ed01fad1f3a4db0183a4e787853bd6c68eeb23e790bc8d0bf7dae9af09e4a7d48d3e000606ea01a1b7f1af04000606ea01fabb90e904000606ea01beb0a325f9b8ed16e2bbdb0bf6d0850f000501bf01a0ad8d018ae4af07000b06ea018ad502000706ea01829103a0b901f4f908000906ea011a01bf01e901010000010700810ddf02000bfb2bcb098615d3c2cfcf8109ebe48cf5af079bebc59aab03a3f6d9d1e501fbfab5e4a30183fd89f1bd3bfed5f9b323ff99fc850bffddfed709eaf1d48509a487d1f103a3d0c6d7038c82c5fb01fbe3c48101a9dcc2c753f6c1ab2692fae516f1e3a30bfed2bd74000501b801a2c585018bc1d70183d4fb6bf6f123fcfb238ad515cafd09e7f307829103a2d120000501b8013be72183220bfb07001a01b801de01000505ab010c872bd7098615e99f98e7e509f5d3ffd28b07a38ab2f7f703a79bfff0d901fdf799c3cf018581be91913cbaedd99f24a3a89bf90c8be2ded309f4e0d3f909adafca9503a6f5c6d3038f8fee8701fde090e501ab86e68354cadaf726b99dd91788decf0c8ad6910782e2d303a5e8f9018ccdd30184d9876ce39524a187238ad515e0d109f1df07829103a5f501f4f9798b3ca32183220c870bd5019a001802b801cf01010300140101091c017601210e2b0501120502110702040a09101100081e010df3021b0205010117310906021c02011104030613120517000703a5011b0202021b0e072a043e010203040204100000000b0219141c140202200b020f050302031025000a02fa010be72bbd098615baa7b186ab09e0a996a5e50793b7e5d7b903a08ddce1f701f9d584bae10182e3b38cbf3bb8e8d79123d5a59ad70bf1e1de9d09dfb7e2d70994c589b5039fe7f69d0386ecade701f9beadab01a7c0dce35394e4b925e6c4f716d78fe10bf0d7bf67000501bb019eddd7018a9f9d0181f8e76ac2b523c0e7239cdb15a6f109d7bf0785df039d9520000601bb01832183220be706001a01bb01f1010100000de102000bf32bc9098615d08f90c98709ea9e9395c9079adab098ad03a3b4dbdcc301fbd2ea9df50183e8abbaab3bf59fb1e523f9c684a30bfdecd6e109e9abeca3099ded81d903a38ecee10389f9d5f301fbbbfc8701a8eb809f53e9a9ad268cfbc316ee96f50bfce1ab0786b0fd03a283a3018babe10182fcf36baed923e4f3239cdb15bcc509e1ab0785df03a0b901f5f7798b3bbf2183220bf30bdb0b810983038101e701a5694d372321150f0b07050301130de0010201be00170101000100
      (by decide) ⟨745, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1409component_01Block28 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1409,1,true⟩,⟨1487,1,true⟩],1545,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 2421 0xc8d2bd7098609f5bca5cebb07a2f981fde703a7948cc4e901fdf2badcbf0184ff80a4a13cb9dd9c8f24a2d1c4890c8bc5ec8309f4c8fc8909b283c6a703a6edd4830390d6c28d01fddbb2b501abdbf7e154c990e726b8c1e91788a7bf0c8ab9a162000501b501a5e189018ccb8301859b8d6d99a724b38d22f8cf15ebbb0e98a507a3e903a7c701fe917fe53cc12183210c8d2c001a01b501cf01000504cf01cb02000c912bdb098609f8dff391d707a5acdcfbf303a89ffbdb9d01fec6b0d0ab0185aafaffb53ccddae8bb24aed08bbd0c8fc5aebf09f7eca3bd09b590eeb303a7f9b6bf0391dafa9101feafa0d901ac94d8f554e58af326c59c9d178ff7ab0c8eb8b564000501b201a6ecbd018cf9bf0185c7916dbdb324bf9122f8cf15f2d70e98a507a69d03a8d301fee57fe53cd52183210c912c001a01b201ca01000604cf01972be1098609fdd5a7b6c107a8faa5b98503a9f1e2bceb01ffc4a1be8d0185ecf388933cebd79afd24c0cdf6cb0c95c4d29909fce19ecb09b9e4eac503a9cb8a990393a1ce9701ffad868f01ace9ead3558f828526d8a3eb179baf8d0c94b79360000501e801a8bdcb018dbf99018689976df3c524d19722f8cf15fdc10e98a507a9eb03aaa501ffe37fe53cf32183210c972c001a01e801c3010100000202021b061e10050303031000050bce012f14020414000000040203010201193005130c420d02036013030201141d000b0bb2019f2be909860a849cc2bcf907ade1dbb59d03ac89c0e9d30280ec8da5e50186c4e8bebb3d93d2b3d524d8cb85b30c9dc3d7910a83a7edb309bfffbadd03abe2cf910395aabe9f0280d4e2d701addbacfb55c6f69d26f1d8d317aacee50c9cb5bb60000501b501aad4b3018e9c910186e19f6ebbdd24e99f22f8cf168bf917000701b501acbd02000601b5019b2183210c9f06001a01b501b901000502e701b502000ca32bed09860a87c090809507b095b6b3a903ad95b080870281c08399d10186f0e399cf3da7d0808124e4c9cce70ca1c399cd0a86cb94e709c38ce2e903aceeb1cd0396aef6a30281a8d0fb01ae948e8f55e2f0a926feb38717b29ed10ca0b4cf64000501b201abdfe7018ecacd01878da36edfe924f5a322f8cf16939517000702e701adc902000602e701af2183210ca306001a01b201b401000605c501ab2bf509860a8e87ab86cd07b4fcecafc103afad8eacef0282e7ef81a90187c8d8cff73dcfcb98d924fcc6dbcf0ca9c29ec50a8d91e3cf09c9a7b38103af85f6c50398b7e6ab0282d0adc301af85d0b7569ae4c12797e7ef17c1bea90ca8b2f760000501b501adf6cf018fa7c50187e5ab6fa881258dab22f8cf16a1cd0e98a507b5ef03afe10283877fe53dd722ed210cab2c001a01b501ab010100000da702000caf2bf909860a91aaf8c9e907b7b0c7adcd03b0b8fdc3a30283bbe4f5950187f4d3ab8b3de3c8e5852588c5a3830cadc1e1810a90b58b8309ccb4db8d03b091d9810399bc9eaf0283a49be701afbeb1cb56b6decd27a4c2a317c98e950cacb28b6a000501af01af8283018fd681018891af6fcc8d2599af22f8cf16a8e917000701af01b0ed02000501af013deb22ed210caf07001a01af01a601000501af019702000cbd2c87098607bfe5c5e6f703b4a2c2d1d90285e1c1cacf01898ec0ea913ea9c0b09f25b2c09cf90cbbc089d30a9bf0d4f909d7a3a7b703b3faf1d3039d8be2bd0285c9dde501b18585d15798c9f727d0fed917e3e5cf0cbaaf915e000501af01b2e9f90190f8d30189abbd70cab725c3bd22f8cf16c28b17000701af01b4d702000601af01b122ed200cbd06001a01af0196010200000d9302000cc12c8b098607c299a0e58303b5aeb1e88d0286b5b7bebb0189babbc5a53ebdbdfccb25bebee4ad0cbfbfcc8f0a9f93fcad09dab0cfc303b586d48f039e909ac102869dcc8901b1bde6e557b4c48327ddd98d17ebb5bb0cbeaea564000501ac01b3f5ad0191a78f0189d7c170eec325cfc122f8cf16c9a717000701ac01b5e302000601ac01c522ed200cc106001a01ac01920100050894010cc72c91098607c5e6e9a29503b78098c9db0287b3a8ac9d0189fcb3ce833edbbaaf8d25d0bccfbb0cc5beefe90aa488f7bb09df84cbd503b6d8a7e9039fd6eec702879bb1bf01b292f8c357debb9527f0e0db17f6ed9d0cc4ad835b000501ac01b5c6bb0191ece9018a99c771a4d525e1c722f8cf16d49117000801ac01b501000601ac01e322ed200cc706001a01ac018b01010000000cc92c93098607c780d6e19b03b7c69094f50287dda3a693018a92b0fbcd3ee5b995a325d6bbf3950cc7bed1870aa5dacb9509e0cb9fdb03b79e998703a0998ac90287c5a8d101b2afa98d57ecb89b27f78df517fad5930cc6accd06ff94a903b68c9501928487018aafc971b6db25e7c922f8cf16d7df7d000701d001b7fb02000501d0013eed22ed200cc907001a01d00189010100001f1c011813140104013f090201010e0000000c01011e3f020117190c0401020102010101122a000a0595010ccd2c97098603b8d1ffaba90288b19999ff018abeabd6e13ef9b6e1cf25e2babac90ccbbe93c30aa8fdf2c909e3d8c7e703b8a9fbc303a19dc2cd02889996f540000601a901b98da92883e8a907000901a901dbfccf03000601a901b2c371dae725f3cd22f8cf16defb0e000701a901b98702000601a9018122ed1e0ccd06001901a9010d8501010000010700810cff02000cd32c9d098603baa3e68cf70289af8a87e1018b80a3dfbf3f97b3949125f4b8a5d70cd1bdb79d0aadf2edd709e8acc3f903b9fbcf9d03a2e496d3028996fcab4e000601a501e0eaf72896eff707000901a501ded99103000501a50192f89d7290f92685d322f8cf16e9e50f000701a501bad902000601a5019f22ed1e0cd306001a01a501fe01000501a501fd02000cd52c9f098603bae9ddd8910289d98581d7018b96a18d893fa1b1faa725fab7c9b10cd3bd98bb0aafc4c1b109e9f397ff03bac1c0bb03a3a6b2d50289c0f3bd01a4ec95eb53ee8a91289d9d91500009019e01dfcda7030006019e018fbb72a2ff268bd522f8cf16edb30e0007019e01bb9f020006019e01a922ed1e0cd506001a019e01fc010200000cf702000cdb2ca50986028ad6f5efb9018bd89995e73fbfaeace9268cb5b4bf0cd9bcbc950ab4b9bcbf09eec7949103bc93949503a4ed86db028abed8f37990ee9d4cf6dfc328b0a4df14fdbcfb0afed6e505e2a9e902ffd1ed0193d59572d991269ddb22f8cf16f89d0e98a506fec303bcf101f3fb7fe53fc722ed1d0cdb0bcf0b810983038101e701a5694d372321150f0b07050301130cf6010201a100390101000100
      (by decide) ⟨772, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1409component_01Block29 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1409,1,true⟩,⟨1487,2,true⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 197 0xdf30206020203090f1106197102021802260c101400053c01e90100050601d90100050601d10100050601cb0100050601c50100052401bb022e010f0a15032c020101181a05040107120005010101160200054401b50100050601ad0100050601a701000506019701000506019301000506018d01000506018b020100000d87020807110717010e1c0102021305190c0b010112050200000d810243021a121f110430030a02060102020210050cff020300000cfd020100000cf702014400450101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1409component_01Block30 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1409,2,true⟩,⟨1487,1,true⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 187 0xdf3020501190629010d0406011503170a04040701121600053001e90100050601d90100050601d10100050601cd0100050601c50100051801bb0210073316021808171a100a0d00054601b70100050601ad0100050601a901000506019901000506019301000506018d01000506018b020100000d870204050101480b02040201010101070a190202031914050200000d810213010903041446021813020315040e050cff020300000cff020100000cf702014400450101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1409component_01Block31 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1409,1,false⟩,⟨1487,1,false⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1409component_01Block28 (.cons rankEight1155Head1409component_01Block29 (.cons rankEight1155Head1409component_01Block30 (.nil))))
      17 1362 0xea502000506019f0100083a010101011f12185c150202012f020a0d0102121200053c01850100153c010101000501ef010100000e9502031830110202032702100211000504010201010214050207000504f101110afa010ea302000bd12b9b098614fcd487cf9909c4a69ade9706fef1ad9ab30396e288f4dd01f487d292eb7febcfccf53a8e81a2fb22eee794fd0bcfcd86ff09c3b7acfd0983bbecf30396bd8eff038193f9d101f3f1bc996eede19751a5e9b324f9f5dd1695f9eb0bcec5f505a3d9fb0395b5fd018791ff018086d168fbf322fed122f8cf14ff9709c5b906ffdd03979301f4a5798b3a952183220bd1019a001a01ba01a2010200000e9d02000bd52b9f09861583ef98c9bd09c7c9e8a1b30781a58898bf0397edf88b9101f4dbc886d7018097caa8893aa1feefa722fae5dcb10bd3ccc9bb09c6dad4b10986c994ff0397c8f1bb038298b1d501f4c5aabd6f93f0b351c1e3bf2586d091169dc9d70bd2c58905a5c2a70396c1b10187c0bb0180b2d5699fff238ad522f8cf1586b309c8dd07829103989f01f4f9798b3aa92183220bd501a0001a01ea019c0102000004010118161018092a040e0204040101150006160110010302020c031f030810130431150201011213000b039f01db2ba50986158ed7f280f309ccbf9cc69d0784f2d0d5d10399bfdeecdf01f5d9b8f4b90180d9c2b0e73abffba1e9238ce3c7bf0bd9cbed9509cbcfcfbf098b9d919103999ac5950383df85db01f5c38ff301a4ec95eb51ebdad12599d7df16a981b90bd8c3e705a89ee9039892bf018886950180f4db69d691239cdb22f8cf15919d09cdd30785df0399f101f5f7798b3ac72183220bdb0197001a01bb0193010100000e8302000be72bb1098615a4a9a4efdf09d6aa858ff1078c8de1cff5039ce3acaffb01f7d59acffd0181ddb2c2a33afbf486ed23b0df9ddb0be5cab4c909d5b9c5db0994c589b5039cbdecc90386ecade701f7bedadf01a7c0dce352bfc8f525bfe6fb16bff0fd0be4c1a370000501e4019bb4db018991c90181f8e76ac2b523c0e722f8cf15a6f109d7bf06fec3039d9520000601e401832183220be706001901e4010e8201020000141d210303040201011925010a010e00000001141c0f091602171404030c020304021029000a04af010bf32bbd098615b9fad7decb09e094edd9c50793a8f2ca9903a086f9f39701f9d0fcabc10182e1a2d3df3bb7ecebf123d4daf3f70bf1c8fbfd09dfa3bbf7099ded81d9039fe193fd0389f9d5f301f9baa5cb01a8eb809f5393b79925e5f69716d6e0c10bf0bedf67000501b8019ed6f7018a9cfd0182fcf36baed923e4f322f8cf15bcc509e1ab06fec303a0b920000601b801bf2183220bf306001a01b801f101000501b8010bfb2bc5098615c8b0f9d39309e6dc88dffd079890a8c6b103a29ed89fff01faf8e893990183b9988a873bdfe884c923ecd882df0bf9c880f509e5ea8adf09a487d1f103a1f8d8f5038c82c5fb01fae2829301a9dcc2c753cbabb125ffaaff16e680990bf8bd8767000501b801a0eddf018af9f50183d4fb6bf6f123fcfb22f8cf15cafd09e7f306fec303a2d101f3fb798b3be72183220bfb2c001a01b801e701000501b8010c872bd1098615de82acc1ff09f0c6f1a9d1079fabb9c0d503a5c2a5e39b01fcf4c9eedd0184bd889bc33c9be0e9cd2490d3d8fb0c85c6c8a909efd480fb09adafca9503a59c80a9038f8fee8701fcddccff01ab86e683549f99d526a5ba9b16fcefdd0c84bac306ff94a903a48ffb018c85a90184d9876ce39524a18722f8cf15e0d10e98a507a09b03a5f501fd937fe53ca32183220c870bcf0b810983038101e701a5694d372321150f0b07050301130dd7010101b5001f0101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1409component_01Block32 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1409,1,true⟩,⟨1483,1,true⟩],1545,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 2429 0xc8d2bd3098609f28798d7e707a0b8bce2c303a682b2f2cd01fd9b84f7fb0184d19afbe53ca4f4fe8b249692feed0c87b0ffcf09f19496ed09b283c6a703a5dc87cf0390d6c28d01fd8484c901abdbf7e154ac81c326aba3cd1780aefb0c86a4e562000501b501a4cfed018c9acf01859b8d6d99a724b38d22eccb15ebbb0e98a507a3e903a7c701fe917fb93cc12183210c8d2c001a01b501d5010005068f01d102000c912bd7098609f5a9d5ddf307a2ebade6ff03a78df1f4d101fdeeddf9970184fd86c5c93cb8ebd9e724a28db5f10c8baf91fb09f4b6adf109b590eeb303a6e7b9fb0391dafa9101fdd7d5fd01ac94d8f554c7f1ff26b7f9d11787fc970c8aa2c964000501b501a5daf1018cc8fb0185c7916dbdb324bf9122eccb15f2d70e98a507a69d03a8d301fee57fb93cd52183210c912c001a01b501d001000501b501c902000c972bdd098609fa9db1a78507a6b7d7add903a8df90b7d701feeca3bb810185bee7f49f3cd6dde3b124b48588b70c91acadbd09f9a9d0b709b9e4eac503a8b8c5bd0393a1ce9701fed5908b01ace9ead354f1dad926cafad71793b0810c909f9f64000501b501a7abb7018d8ebd018689976df3c524d19722eccb15fdc10e98a507a9eb03aaa501ffe37fb93cf32183210c972c001a01b501c80100050a9301bf02000c9f2be509860a80e2abb39d07ab9db9b6d103aaf68ebbdf028093d5bdb9018696bf87e73cfecb9ae924cbf9f6bf0c99a8d29509ffedfebf09bfffbadd03aacfaa950395aabe9f01fffcb2f301addbacfb55a9bbd126e4a6df17a2cab90c989ae764000501f001a9c1bf018deb950186e19f6ebbdd24e99f22eccb168bf917000703a501acbd02000603a5019b2183210c9f06001a01f001be0102000003020101020101140546011342030301030105110201550803011a0000001402021d10031813052e020b020601020201123600070baa01010700810000000ca32be909860a8484e8b9a907add0aabb8d03ac81cdbde30280e7aebed50186c2aad1cb3d92c1f6c524d7f4adc30c9da6e4c10a839095c309c38ce2e903abdadcc10396aef6a30280d084a701ae948e8f55c5ac8d26f0fce317aa97d50c9c98cb68000501b501aaccc3018e99c101878da36edfe924f5a322eccb1693950e98a507b18703adc90281df7fb93daf22e1210ca32c001a01b501b901000505bf01b102000cab2bf109860a8ac9e2c5c107b2b68cc48503ae98cbc1eb02828ee0c18d01879a81e5933dbaafadfd24efe99bcb0ca5a389990a89d4c3cb09c9a7b38103adf1c1990398b7e6ab0281f7a78f01af85d0b755fd8d85278aa8eb17b9b28d0ca4949364000501b201ace2cb018ef6990187e5ab6fa881258dab22eccb16a1cd17000701b201afe102000601b201d722e1210cab06001a01b201b001020000000caf2bf509860a8dec9fcbcd07b4e8fdc8c103afa48ac3ef0282e2b9c2a90187c5edaef73dcea689d924fbe3d2cf0ca9a19bc50a8cf6dacf09ccb4db8d03aefcf3c50399bc9eaf0282caf8c301afbeb1cb5698fdc12796feef17c0ffa90ca891f767000501ac01adedcf018fa4c5018891af6fcc8d2599af22eccb16a8e917000701ac01b0ed02000501ac013deb22e1210caf07001a01ac01ab01000601ac01bd2c83098607bd9b89989303b38ca78afd028587b186cb0188dfa5f1953e9485cadb25a5d0939d0cb79adbdf0a98aeab9d09d7a3a7b703b2e4e3df039d8be2bd0284efd5b945000501ac0156fac79327c3abfd17dbcdcb0cb68a9510000501ac01b1d49d0190c6df0189abbd70cab725c3bd22eccb16c28b17000701ac01b4d702000601ac01b122e1200cbd06001a01ac019b010006078201c12c87098607bfcdfa9ccf03b497e68d810285db8a87e701898b91baf93ea7fca6b725b1cacaa10cbb98ee8b0a9bd0c2a109dab0cfc303b3f0968b039e909ac10285c3a6ed45000601af0196b7cf27d0828117e39ae70cba87f90f000501af01b2dfa10190f58b0189d7c170eec325cfc122eccb16c9a717000701af01b5e302000601af01c522e1200cc106001a01af0197010100000d9102000cc72c8d098607c39aa3e3a903b5e984d0870286d8cfc9d10189ccf2e9cf3ec5eeb08125c3c29ce70cc19689cd0aa0c3e4e709df84cbd503b5c1a1cd039fd6eec70286c0e0fb4f000501af0157c0a0a927e3838717eeced10cc084cf06fce08d03b4afe70191bacd018a99c771a4d525e1c722eccb16d4912c000801ab01b501000601ab01e322e1200cc706001a01ab019001000501ab018f02000cc92c8f098607c4b3dca5c703b6aee49189028782bc8a9f0189e2e8cec13ecfe9ddef25c9bfb8a90cc39592e30aa294f0a909e0cb9fdb03b686fae303a0998ac90286eac9d549000601ab019ecef527e9ae8907000901ab01d898ef03000501ab0191d1e371b6db25e7c922eccb16d7df0f000701ab01b7fb02000501ab013eed22e11f0cc907001a01ab018e010200000d8b02000ccd2c93098607c6e6cdaa8303b7baa3938d0287d6958bbb018a8ed498a53ee3e0b9cb25d5b9efad0cc793a58f0aa5b787ad09e3d8c7e703b792ad8f03a19dc2cd0287be9b8901a4b3b4d753b98da927f6848d5c000901d101da80cb03000601d101808f71dae725f3cd22eccb16defb0e000701d101b98702000601d1018122e11f0ccd06001a01d1018a010200001e03010149060d02031701050e050d0a01011200000002010101121f200c0231080507020202102c000a03e4010cd32c99098603b98bc1d6930288d3dacda5018ad0b5c6fb3f81d2c39525e7b1c1f30ccd90c0d10aaaaaa9f309e8acc3f903b8e3b8d103a2e496d30288bbd597789b8fb944000501a10189859303000901a101dcdc9503000601a101c5d17290f92685d322eccb16e9e50e000701a101bad902000601a1019f22e11e0cd306001a01a1018301000601a101d52c9b098603b9d1a197950288fdc78df3018ae6ababed3f8bcdf18325edaeddb50ccf8fc9e70aabfbb5b509e9f397ff03b9a991e703a3a6b2d50288e5bdf178ae90bf430005019b018fb095030009019b01ddd083030005019b0192dce772a2ff268bd522eccb16edb30f0007019b01bb9f020006019b01a922e11e0cd5060019019b010d81020005019b010cdb2ca109860289fb8ccfdd018ba88cdac33fa9bffacd25ffa6affb0cd58ce5a90ab0eed7fb09eec7949103bafa9da903a4ed86db0289e2f7ff78e793d14cdca18f28a2b19b14f6a0a70afaf2b905e0abcd02fecde10193a2a972d991269ddb22eccb16f89d0e98a506fc8f03bcf101f3a77fb93fc722e11d0cdb0bcb0b810983038101e701a5694d372321150f0b07050301130cfb0101019800390101000100
      (by decide) ⟨772, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1409component_01Block33 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1409,1,true⟩,⟨1483,2,true⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 165 0xdf9021802010148041317021501010602111200073c01ef0100050601df0100050601d70100050601d10100050601c90100050601c10100051e01bb02040d0361161a020109030102020601011200064201b10100050601ad01000506019d01000506019901000506019301000506018f01000506018b020100000d8502040f0c2907040f01010101230b030d0c10050200000d83020100000cfd02012700450101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1409component_01Block34 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1409,2,true⟩,⟨1483,1,true⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 169 0xdf902010101520302020202010113040218090f01121600053c01ef0100050601df0100050601d70100050601d10100050601cb0100050601c10100051e01bb02080504262801111f16010109050307011200064201b10100050601ad01000506019d01000506019901000506019301000506019101000506018b020100000d850203020101233002010304011a2104040810050200000d83020100000cfd02012700450101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1409component_01Block35 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1409,1,true⟩,⟨1483,1,false⟩],1485,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1409component_01Block32 (.cons rankEight1155Head1409component_01Block33 (.nil)))
      18 1432 0xead0203000501df01050601a301000506019b020100000e89020109000b01010b07c801cf2b95098614f1ebae97e309bfb0e6b9ad06fba3e4dda1039590a2938f01f389e1a5897fa9d7c49739f084f0b922dce9a9ef0bc9cde3a509bec2b1ef0981f598ed0394ebbba50380d1ddcf01f2f3d6e36eb4caad50fbf2a124e6ee8f168ac2890bc8c79705a0fdb90393e4ef0186cca57ff0cf68e9ed22f8cf22eccb14fbc909c3e706fec30396cd01f3fb798b3a8b2183220bcf0194001a01b901ab010100000ea902000bd12b97098614f5b7d7debd09c18284fcb306fcbd9d9fbf0395d681d49101f3b3cde5d77fbfcda98939fa809ea722e2e6c5b10bcbccecbb09c093bdb10983bbecf30395b194bb038193f9d101f39dbfbd6ec7cbb35189eabf24ed9991168ea8d70bcac68905a1f1a70394aab10186e3bb018086d168fbf322fed122eccb14ff9709c5b906ffdd03979301f4a5798b3a952183220bd1019f001a01b901a8010200000ea302000bd52b9b098614fcd0aaebf109c4a4c282bf06fef08ea3fb0396e1c0d69501f487a6e6f37febb8f2ed3a8df6fa8322eee0fcb50bcfcafee709c3b5d4b50986c994ff0396bcc6e7038298b1d501f3f190f16eedcdbf51a5dafb24f9ef951695f5f30bcec3ed05a3d9830395b5b5018791e70180b2d5699fff238ad522eccb1586b309c8dd07829103989f01f4f9798b3aa92183220bd5019f001a01b801a201000507cf010bdb2ba109861587b5a7bfff09c9989dcbd10782bcb7ead50398b2df999b01f584eca8dd0180ad9aa1c33aabe983cd2380d8cefb0bd5c89aa909c8a8f6fb098b9d919103988dd2a90383df85db01f4eecaff01a4b3b4d751cfc3d5258cf09b16a1a9dd0bd4c0c305a6b4cd039785fb0187d7a90180f4db69d691239cdb22eccb15919d09cdd30785df0399f101f5f7798b3ac72183220bdb0198001a01bf019901010000010700810e8902000be72bad0986159cffa0e89b09d2ffd4ddf50789d58af889039bd59c9fa701f6fff7acb10181b0dcfeef3ae7cd96e123a4c7f4870be1c2d1ad09d28fbc870994c589b5039bafe9ad0386ecade701f6e9bf9b01a7c0dce352a3958925b2f2a716b891b10be0b9ef74000501e2019aa7870188e2ad0181f8e76ac2b523c0e722eccb15a6f109d7bf06fc8f039d9520000601e201832183220be706001901e2010e88010200000a0401192d780317190211060c0000001c030f0e0b0d15031402022d02070d061027000a04b5010bf32bb9098615b2c99a90b709dce78bf0990790edde85bd039ef7d9a5b301f8fb82b0850182b49fdc9b3ba3b1a9f523c8b799930bedbd88b109dbf68193099ded81d9039ed280b10389f9d5f301f8e4b3b701a8eb809f52f6e6bd25d8f4b316cef9850becb39b67000501bb019dc8930189edb10182fcf36baed923e4f322eccb15bcc509e1ab06fc8f03a0b920000601bb01bf2183220bf306001a01bb01f7010100000ded02000bfb2bc1098615c0fac0ab9f09e3ac85fcb10795d3c08eb503a18ed7a9bb01faa2b4b2bd01838bf6efe33bcb9ee1ad23e0ac879b0bf5b9ad8909e2baaf9b09a487d1f103a0e8e589038c82c5fb01fa8bd69f01a9dcc2c753aec7b525f2a0bb16de93bd0bf4aee370000501bb019fde9b018aca890183d4fb6bf6f123fcfb22eccb15cafd09e7f306fc8f03a2d101f3a7798b3be72183220bfb2c001a01bb01ec010200000ddd02000c872bcd098615d6c4b9d3bb09ed93bd8ed5079cec939be903a4b194afc701fc9dbfb69101848fb9cd8f3c8782f4c124849baca70c81b3e48d09eca0f4a709adafca9503a48afc8d038f8fee8701fc86cabb01ab86e683548298e92698a2c716f4fb910c80a88f06fce08d03a2ffa7018bd58d0184d9876ce39524a18722eccb15e0d10e98a507a09b03a5f501fd937fb93ca32183220c870bcb0b810983038101e701a5694d372321150f0b07050301130ddc010201be00210101000100
      (by decide) ⟨742, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1409component_01Block36 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1409,1,true⟩,⟨1481,1,true⟩],1543,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      31 2567 0x1b300f090611180e09030a0000000204020201020224080401185a1e1714081005011423000a1690010c872bcb098615d2e5c09c9909ebb9e38197079bccc089b303a3e8cbd5dd01fbf1fa99eb0183f8d2a5f53bfcd3f9fb23fdff95fd0bffaab1ff09eac7adfd09adafca9503a3c2b9ff038f8fee8701fbdb899901ab86e68353f3d8b32691d6dd16f180eb0bfe9ef567000501bc01a2b6fd018bbcff0184d9876ce39524a18722e6c915e0d10e98a507a09b03a5f501fd937fa33ca32183220c872c001a01bc01df010103000813ac018d2bd1098615ddc8cebed309f0acd29cbd079f989a94f103a5b9c689bf01fcefaa85d90184baa8a7c73c9ac0ef89248ff3dc9f0c85a6c9b509efb9e49f09b283c6a703a593a1b50390d6c28d01fcd8add351000601cf019db9f126a4d4bf16fcb2d90c849ac70f000501cf01a4879f018c82b501859b8d6d99a724b38d22e6c915ebbb0e98a507a3e903a7c701fe917fa33cc12183220c8d2c001a01cf01d701000504b3010105040101192a0f060405130513051504121200071380010dd302000c912bd5098609f3cec7848107a1cad69cc503a6c4ed81ab01fdc2f4cdcd0184e68ca8d33caeb492bd249bec8b8b0c89a483d909f2dbb38b09b590eeb303a69ebbd90391dafa9101fdabf0cf50000601b201b9a5c526b1a8ab1783fecd0c8897d30f000501b201a5928b018cb0d90185c7916dbdb324bf9122e6c915f2d70e98a507a69d03a8d301fee57fa33cd52183210c912c001a01b201d2010006049901972bdb098609f8c1b69fa707a596b0a88303a895e7b58d01fec0a4b9bb0185a7e2aaa53ccca187cb24ade0d1ad0c8fa09b8f09f7cde9ad09b9e4eac503a7efa38f0393a1ce9701fea995894b000501b20154e3878326c4a68d178fb0bb0c8e93a510000501b201a6e2ad018cf68f018689976df3c524d19722e6c915fdc10e98a507a9eb03aaa501ffe37fa33cf32183210c972c001a01b201cb01000608a9019f2be3098609ff859feeaf07a9fba8b7ab03aaacb5a4e501ffe7b9c9a30185ffaaacbd3cf487ceb324c5d1af850c979b8fd709fe91878509bfffbadd03aa85d7d70395aabe9f01ffd09b814b000601b5019adeab26ddcde5179ec8a30c968dbd0f000501b501a8f885018dd2d70186e19f6ebbdd24e99f22e6c9168bf90e98a507aed303acbd02818b7fa33d9b22db210c9f2c001a01b501c101000502e701bd02000ca32be709860a82a794d5f307acade4beff03abb7dc9cd10280bb8491970186ab8eadc93d87faf1e724d1c9ddf10c9b98c9fb0a81b2d5f109c38ce2e903ab90f1fb0396aef6a30280a3ddfd4f000601b201b6c9ff26eaa1d117a694970c9a8ac90f000501b201aa82f1018e80fb01878da36edfe924f5a322e6c91693950e98a507b18703adc90281df7fa33daf22db210ca32c001a01b201bc010006049601ab2bef09860a88eafea4fb07b192dccea703adceaa8ca90281e299a0ff018782d6afe13dafe1b8cf24e9babbc90ca393bec30a87f5f3c909c9a7b38103ada7a6c30398b7e6ab0281cae3f54b000501b50155eea1a72783c9a917b5abff0ca284e110000501b501ac98c9018eddc30187e5ab6fa881258dab22e6c916a1cd17000701b501afe102000601b501d722db210cab06001a01b501b301000506e001af02000caf2bf309860a8c8cf38cbf07b3c598d5fb03aed9d184950282b5e3e8f30187aebab0ed3dc3d4dc8324f5b2eab50ca790f8e70a8b97c2b509ccb4db8d03aeb2c0e70399bc9eaf02829ea6f14f000601af018a8cfb27909d9517bcf7f30ca681ed0f000501af01ada3b5018f8be7018891af6fcc8d2599af22e6c916a8e917000701af01b0ed02000501af013deb22db210caf07001a01af01ae01000506d5019f02000cbd2c81098607bbf5eaf0e103b2c199a7cf0284daa8e4c90188c7d8b4d73e89a897f9259f988eaf0cb58884e50a96cd96af09d7a3a7b703b299dce5039d8be2bd0284c2d1a349000501ac0156ebc5e127bcc2cf17d7c1c90cb3f7d710000501ac01b189af0190ade50189abbd70cab725c3bd22e6c916c28b17000701ac01b4d702000601ac01b122db200cbd06001a01ac019e01020000000cc12c85098607bea8a6f8b503b3ccc09fbb0285adf3acbd0188f3bcb5e33e9d9bbbad25ab90bd9b0cb985bf890a99eee59b09dab0cfc303b3a4f789039e909ac1028596949f4c000501ac015787b1b527c996bb17df8dbd0cb7f4e306fbc5ff03b2949b0190dc890189d7c170eec325cfc122e6c916c9a72c000701a801b5e302000601a801c522db200cc106001a01a8019901000601a801c72c8b098607c1f48183f303b59dbad39d0286aba398ab0189b592b7b53ebb88b0bb25bd8583bd0cbf81d6bf0a9ee19bbd09df84cbd503b4f5debf039fd6eec7028693b8d945000601a80191afdb27dc949d07000901a801d6a7bb03000601a801a1bf71a4d525e1c722e6c916d4910e000801a801b501000601a801e322db1f0cc706001a01a8019301000506c3010cc92c8d098607c38d9f87dd03b5e38e8f930286d588bca50189cb84b7fb3ec582829525c3819af30cc180b3d10aa0b282f309e0cb9fdb03b5bbabd103a0998ac90286bd9a9701a497848d539ecef527e2be9353000901aa01d79b9503000601aa01b8d171b6db25e7c922e6c916d7df0e000701aa01b7fb02000501aa013eed22db1f0cc907001a01aa0191010100000d8d02000ccd2c91098607c5bfdb8fb103b6eeb586ff0287a8d384990189f6e8b9873ed8f5a5c925cef9c9df0cc4fdedf50aa3d3d1df09e3d8c7e703b6c6c5f503a19dc2cd028790dd9377cdb5fd4ccf81f527ef91ff5b000901a401d982c903000501a40191e6f571dae725f3cd22e6c916defb0f000701a401b98702000601a4018122db1f0ccd06001a01a4018c010200000d8702000cd32c97098603b8bfafbae10288a682f087018ab8bebad93ef6e29ad725e0ee90810ccafa85ab0aa8c6888109e8acc3f903b897adab03a2e496d302888e81cd7886afa34d000501a801828fe103000901a801dbddd703000601a801acab7290f92685d322e6c916e9e50e000701a801bad902000601a8019f22db1e0cd306001a01a8018601000801a8010d8502000cd52c99098603b98582f6d70288cfe89481018aceb0bb9f3f80dbecb125e6eaa7b70cccf8e2bd0aaa96efb709e9f397ff03b8dcfabd03a3a6b2d50288b7e38b7899ad8548000501a50188b9d703000901a501dcd1b103000501a50192c3bd72a2ff268bd522e6c916edb30f000701a501bb9f02000601a501a922db1e0cd506001901a5010d840102000001070081000cdb2c9f098603bad5fdaab90289cd97ffef018b9086bcf13f9ec8e1bf25f8deedd90cd2f4f9f30aaf89a5d909eec7949103baade1f303a4ed86db0289b587c578d2a6ab4ccf81f5289bb7b914f2d1fd0af980a305dfacbf02fe8bdb019388f372d991269ddb22e6c916f89d0e98a506faf503bcf101f2fd7fa33fc722db1e0cdb0bc90b810983038101e701a5694d372321150f0b07050301130cfd010101a9003b0101000100
      (by decide) ⟨771, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1409component_01Block37 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1409,1,true⟩,⟨1481,2,true⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 149 0xdfb0200050601f10100051e01e1021f29075e0a0d022a060e02020401010210050200000dd91900051d01d502110403272c0802021718011a0c050dd3020300000dcd1800050601c30100050601bf0100050601b50100050601af01000506019f01000506019b01000506019501000506019301000506018f010005060187020100000d85020100000cff02010f00450101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1409component_01Block38 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1409,2,true⟩,⟨1481,1,true⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 180 0xdfd021b071807070a1701181701100601010110050dfb1700054501f10100052001e10206500903010101011306150102090403010812050200000dd91b00052501d502150e101923020201010201010101190c0917030214050dd3020300000dcd2000050601c30100050601bf0100050601b50100050601af01000506019f01000506019b01000506019501000506019301000506018f010005060187020100000d85020100000cff02010f00450101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1409component_01Block39 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1409,1,true⟩,⟨1481,1,false⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1409component_01Block36 (.cons rankEight1155Head1409component_01Block37 (.nil)))
      17 1393 0xeb70200050601b10100050601ad0100050601a701000506019f020100000e8d020800170bda010eb502000bcb2b8f098614e786b1c3d509babd8af09b06f7d7bb96c70393bf83d08901f28c9be39f7ee7f695c139d292e6ef22caf1d7a90bc3d0c7e309b9cf8fa908fee7f0e103939aafe302ffcda5cb01f1f69cd56dfbc79b50d289c724d3ed8915ff8e9f0bc2cac1059ea1ef039294a9018686e37fc4cb68c5e122eccb22e6c914f4ad09c0c306fc8f0395c101f3a7798b39f72183220bcb0199001a01b801b4010200000eaf02000bcf2b93098614ee9de5dad109bddeffd7df06fa89f79e9b0394caaac7f501f2dfe6ab937f93da96cd39e6868aa322d6ea86950bc7ce828709bcf0de950981f598ed0394a5ca870380d1ddcf01f2c9dfd16ea1c2df50edf59b24e0c0f51686da930bc6c7cd05a089a303939f950186b5877ff0cf68e9ed22f8cf22e6c914fbc909c3e706fec30396cd01f3fb798b3a8b2183220bcf019e001a01b601ae01000604a701d12b95098614f1e9bfe68f09bfaffa8bc106fba395a28503958ffe83eb01f389cbcf8d7fa9cc979339efffdbfd22dce69dcb0bc9ccdf9909bec1c5cb0983bbecf30394eb9799038193f9d101f2f3c18f6eb4c0c150fbeb8524e6eaeb168ac08d0bc8c69305a0fcfd0393e4cb0186cc99018086d168fbf322fed122e6c914ff9709c5b906ffdd03979301f4a5798b3a952183220bd10195001a01b601ab01000507a0010bd52b99098614f980f3fd8b09c2d1eef38506fdd5d1a9d903969ba4fbd701f3dd9697817fd5b0989f3a83f2ffb122e8deccb70bcdca99bd09c1e394b70986c994ff0395f6b1bd038298b1d501f3c7848b6edabc855197d6d924f3bed716928c810bccc39f05a2e4b10394efb70186fabd0180b2d5699fff238ad522e6c91586b309c8dd07829103989f01f4f9798b3aa92183220bd50196001a01bb01a5010100000e9d02000bdb2b9f09861583e4829fc509c7c4de8eab0781a1abb5970397ec9fafb901f4dac682ef0180978699f13aa1dff4bf22fad392d90bd3c6b0f309c6d5cad9098b9d91910397c798f30383df85db01f4c4a8c501a497848d51c1b8972586bcb9169dbdef0bd2bef105a5bfbf0396bfd90187bff30180f4db69d691239cdb22e6c915919d09cdd30785df0399f101f5f7798b3ac72183220bdb01a1001a01b8019c01000602f701e72bab09861599aa9ee4b909d1aabcc4f70788b8dfcc93039b8e9496fd01f6d5a5dacb01819ab29d953addb9dedb239ebc9f9d0bdfbedfdf09d0bab79d0994c589b5039ae8e7df0386ecade701f6bef1b901a7c0dce35294fb9325acb7fd16b4a1cb0bdeb69566000501bf0199e09d0188cadf0181f8e76ac2b523c0e722e6c915a6f109d7bf06faf5039d9520000601bf01832183220be706001901bf010e8b01010000010700810dfb02000bf32bb7098615aef0bba9ad09db909afbc3078fd093e38f039eb088fec101f8d085b2a701829ddea0b93b9993c8f723c2a5abe10bebb78ecb09da9fa3e1099ded81d9039e8ab6cb0389f9d5f301f8b9baad01a8eb809f52e8be8f25d2b3c116cb85a70beaadb975000501b8019d80e10189d5cb0182fcf36baed923e4f322e6c915bcc509e1ab06faf503a0b901f2fd798b3bbf2183220bf32c001a01b801fa01020000000bfb2bbf098615bd9fa3d7a509e1d484cacb0794b58bf2b703a0c6d6ee9901f9f79ac28f0182f5a6a2d13bc0fa8fdf23da9689b90bf3b2839309e0e2c1b909a487d1f103a0a0eb93038c82c5fb01f9e0c0a501a9dcc2c753a095b725ebdb9916da9d8f0bf2a7d106fbc5ff039f96b9018ab2930183d4fb6bf6f123fcfb22e6c915cafd0e98a50798ff03a2d101fb977fa33be72183220bfb0bc90b810983038101e701a5694d372321150f0b07050301130def010101bb00210101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1409component_01Block40 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1409,1,false⟩],1483,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1409component_01Block31 (.cons rankEight1155Head1409component_01Block27 (.cons rankEight1155Head1409component_01Block24 (.cons rankEight1155Head1409component_01Block25 (.cons rankEight1155Head1409component_01Block26 (.cons rankEight1155Head1409component_01Block35 (.cons rankEight1155Head1409component_01Block34 (.nil))))))))
      18 912 0xead0200050601ab0100050601a5020103000920018901000a26012c1e010e9b020005060193020100000e81020109000f07ac010bd52ba109861587becfb8a309c99cbbb0ed0782bfc592e10398b493e5cf01f585d8d6c90180add382d73aac82e9f92380e88caf0bd5cdaee509c8ad94af0986c994ff03988f86e5038298b1d501f4efb7a36fa781ed51cfe7e1258d80cf16a1b3c90bd4c5d705a6b6f9039787af0187d7e50180b2d5699fff238ad522fed11586b309c8dd07829103989f01f4f9798b3aa92183220bd50197001a01bb0199010100000e9102000bdb2ba709861592a997a1ad09ce92dc83c307868ddd8b8f039a869ed6c101f683df9aa70180efd6b8b93aca84b0f72392e983e10bdbcdd6cb09cda2fbe1098b9d91910399e0fecb0383df85db01f5edb2ad01a588c6b551f9e68f25a08bc116aceda70bdac5b905a993f70398d8e101889dcb0180f4db69d691239cdb22fed115919d09cdd30785df0399f101f5f7798b3ac72183220bdb01a1001901b8010e9002000504ae010be72bb3098615a7fea6f3c109d7ff9da8ef078daa8cfbeb039daab4b8a501f7ffeca1e30181f3dda3fd3b8687bef323b6eaf2c50be7cea69709d78ecac50994c589b5039d84ee970386ecade701f7e9a8c101a7c0dce352cde2eb25c6a1a516c3e0e30be6c4fd67000501bb019bfbc50189a9970181f8e76ac2b523c0e722fed115a6f109d7bf06ffdd039d9520000601bb01832183220be706001a01bb01ff010100000def02000bf32bbf098615bdd3b6c5d509e1ebdece9b0794c6bcecc703a0ceca9a8901f9fbf9a99f0182f7e48fc13bc28accef23daece1a90bf3cef5e309e0fa99a9099ded81d903a0a8dde30389f9d5f301f9e59ed501a8eb809f53a1dfc725ecb78916dad49f0bf2c4c170000501bb019f9ea9018ab4e30182fcf36baed923e4f322fed115bcc509e1ab06ffdd03a0b920000601bb01bf2183220bf306001a01bb01ee010200000de502000bfb2bc7098615cc8c96a78d09e8b48a91e30799aedce2af03a2e6d8dba101fba48283c70183cfe8d7993bea8cd69723f2ee80c10bfbcfaaeb09e7c1f8c109a487d1f103a2c0d2eb038c82c5fb01fb8d988d01a9dcc2c753d9ddaf2685f0a116e9f6c70bfac4990780aeb703a1b5c1018b91eb0183d4fb6bf6f123fcfb22fed115cafd09e7f306ffdd03a2d101f4a5798b3be72183220bfb0bd10b810983038101e701a5694d372321150f0b07050301130de4010201be00230101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1409component_01Block41 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1409,1,true⟩,⟨1471,1,true⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 2398 0xde102000c912bcb098615d1f5e0f8e909eb86fdc2c7079ba7a0a8a303a3d7d4c0ed01fbe7e5f3db0183f3a998853bfa9eadeb23fcc5b58d0bfeecbcaf09ea94cd8d09b590eeb303a3b1c4af0391dafa9101fbd0f5e956000501ea0153f0a7a3269091ed16f08adb0bfde18510000501ea01a2a68d018bb7af0185c7916dbdb324bf9122c8bf15f2d70e98a507a69d03a8d301fee57eb53cd522bd220c912c001a01ea01e0010200000102010203010202021605485b041602012f1f0c06011600000004041930100304010807091601010c06030201011434000b05f801972bd1098609eff5cef8d1079eefed8bd503a5a79aa89b01fce4a9b1dd0184b4c6b8c33c97f1bccd248eaabdfb0c84e3bfa909ef82e5fb09b9e4eac503a580f7a90393a1ce9701fccdadff4b000601b20199e4d526a2ff9b16fbb2dd0c83d7c30f000501b201a3f4fb018bfca9018689976df3c524d19722c8bf15fdc10e98a507a9eb03aaa501ffe37eb53cf322bd210c972c001a01b201d901000605f8019f2bd9098609f6b3e6968907a3d0d3baed03a7bbf7b28301fe8aae84b501858bc2e3eb3cbfb5d0a524a686c9e30c8cd7c3a109f5c0b1e309bfffbadd03a795bba10395aabe9f01fdf3a3c74b000601b501d18bed26bc9183178abdb50c8bcaeb0f000501b501a688e3018cd8a10186e19f6ebbdd24e99f22c8bf168bf90a85b706f4f303acbd20000601b5019b22bd210c9f06001a01b501cf0100050de601cb02000ca32bdd098609f9d2f1e4e507a68186d2b903a8c6a5f6f701feddb0ade10185b780f9bf3cd397da9124b1f4cfd70c90d1c59d09f8df97d709c38ce2e903a89fdd9d0396aef6a301fec69eab4f000501b50154ecdfb926c8d9f7179282e10c8fc4bf10000501b501a792d7018d869d01878da36edfe924f5a322c8bf1693950a88db06f4f303adc920000601b501af22bd210ca306001a01b501ca010005079201c102000cab2be509860a809189829d07aae1ed81d103aadb8380df028083b580b901868dfda4e73cfadbede924c9d0dbbf0c98c5c99509ff9ce3bf09c9a7b38103aab4a1950398b7e6ab01ffec93f34f000601dc01a486d126e1ebdf17a18db90c97b7e70f000501dc01a9a6bf018de2950187e5ab6fa881258dab22c8bf16a1cd0a8fa306f4f303afe120000601dc01d722bd210cab06001a01dc01c001020000050f21171602160315030d0407010e0000000f27051e0a15010202012f0e06060e26000a0d9b010caf2be909860a83b094d0f907ad92a0999d03abe5b1c5d30280d6b7a9e50186b9bbbabb3d8ebdf7d524d5bee1b30c9cbfcb910a82bbc9b309ccb4db8d03abbec3910399bc9eaf0280bf8ed74c000501ac0155bfda9d26eeb4d317a8d2e50c9bb1bb10000501ac01aab0b3018e9091018891af6fcc8d2599af22c8bf16a8e917000701ac01b0ed02000501ac013deb22bd210caf07001a01ac01bb01000601ac01bd2bf7098607b5bbd3abe703afc9d4b6e90282f8ffbabf0187d1d586a13dd3d59a8f24fefff6890caaaad2830a8de7ae8909d7a3a7b703afa2ba83039d8be2bd0282e1bcb501a389919b56a0bee7279ab3e917c385bf0ca99ba106f5c3b903ae9389018fb1830189abbd70cab725c3bd22c8bf16c28b76000701a701b4d702000601a701b122bd200cbd06001a01a701ab01000605a601c12bfb098607b7ec86c3b303b0d482fbdd0283cc81e3eb0187fd939bf53de7b7a3fb258aedfbfd0caea4d3ff0a918693fd09dab0cfc303b0acdbff039e909ac10283b4b79975f4f69749000501ae01a6fcdd03000901ae01cedafb03000501ae018fdeff70eec325cfc122c8bf16c9a70f000701ae01b5e302000601ae01c522bd1f0cc106001a01ae01a701010000010700810da102000cc72c81098607bbb4d3a6e503b2a3c8e38b0284c8c5a1ed0188beb0bcb33e858ab2dd259cd384eb0cb49bd6f90a95f4aceb09df84cbd503b1fc8ef9039fd6eec70284b0efaf76adbea157000501aa01b9ea8b03000901aa01d1b3dd03000601aa01a3f971a4d525e1c722c8bf16d4910e000801aa01b501000601aa01e322bd1f0cc706001a01aa01a001000506c3019f02000cc92c83098607bcccecf2cb03b2e8e085c50284f286b6c30188d48fc79d3e8efbb7d325a2ca87e50cb698d7f70a97c3dfe509e0cb9fdb03b2c19ff703a0998ac90284daace176c0abcf4d000501a701c08ec503000901a701d2a6d303000601a701baf771b6db25e7c922c8bf16d7df0e000701a701b7fb02000501a7013eed22bd1f0cc907001a01a7019e01000506b7010ccd2c87098607befda08a9703b3f38ecab90285c588dfef0188ffcddcf13ea2ddc1bf25aeb88dd90cba92d9f30a9ae2c5d909e3d8c7e703b3cbc1f303a19dc2cd0285ada7c576e686ab4a000501a701ccd7b903000901a701d48cbf03000501a70190e8f371dae725f3cd22c8bf16defb0f000701a701b98702000601a7018122bd1f0ccd06001a01a7019901000601a701d32c8d098607c2c5ecedc903b5c2d4b1e70286c1cc9df10189c0eafdaf3ec0b0d0a125c09d96c70cc089dced0a9fd0dec709e8acc3f903b59af4ed03a2e496d30286a9dfdb779eceb549000501a701dfc4e703000901a701d6e5a103000601a701aded7290f92685d322c8bf16e9e50e000701a701bad902000601a7019f22bd1f0cd306001a01a7019301010000000cd52c8f098607c3de86b9af03b687ebd4a10286eb8db2c70189d6ca88993ecaa1d59725c69499c10cc286ddeb0aa1a091c109e9f397ff03b5e085eb03a3a6b2d50286d39d8d77b1bbe350000501a401e5e9a103000901a401d7d89703000501a40191c4eb72a2ff268bd522c8bf16edb30f000701a401bb9f02000601a401a922bd1f0cd506001a01a40191010100000d8b02000cdb2c95098603b7d7b1bbcf0287e7d0f0c9018a97e7a8d73ee7f4e3f925d7f9a2af0cc7fde0e50aa68eaaaf09eec7949103b7afb8e503a4ed86db0287cfd5a377ea83ed4c8ce5f327f8d6cf550009019e01dab0f9030006019e0189e572d991269ddb22c8bf16f89d0e0007019e01bcf1020006019e01c722bd1e0cdb06001a019e018a010200000d8102000ce52c9f09860289b796d7f7018b84c2dee93f99a9fcc725f5ccb1910cd1eee5db0aae9ba99109f6a8b8af03ba898ddb03a7b892e502899f889d78c8a6d34c8ce5f328988cf114e0caab0aefc5b505deefc702fbc1bd0192fcdb73b3af26bbe522c8bf178aa30e98a506f4f303bfcf01f1ab7eb53ff922bd1d0ce50bbf0b810983038101e701a5694d372321150f0b07050301130d80010201a100390101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1409component_01Block42 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1409,1,true⟩,⟨1471,2,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 150 0xdff0200050601ef0100050601e70100050601e30100052001db020101181818100302010101171206030f0602121500052801d10100050601cb0100050601c30100051c01bd0203040201181304191705121a0d0c0e050200000dad1700050601a90100050601a101000506019f01000506019b01000506019501000506019301000506018d020100000d8102010900450101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1409component_01Block43 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1409,1,true⟩,⟨1471,1,true⟩],1473,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1409component_01Block41 (.nil))
      22 1922 0xbc92b83098614d1c094fee109b0d7acb9cf06f0c086ffcb03909d8ee8c501f091bc8bc37de4ca929d3996b8fcd322a788cae50bb7d898f709afeaa2e508fda19cdb038ff8e0f702ff8b89c901effbd3e16d89d4cf4ffec6cb24adf1c515e8aac30bb6d39d0598ebd3038ef3e50184fbf77faec968b3db22e6c922c8bf14f0df09bef106faf50394fb01f2fd798b39ed2183220bc90196001a01ce01c701010000160b030828181602141b1503011200090983010ec502000bcb2b85098614d588e1e29309b2a6f2a0fd06f1d8a0cbb10390e2a68aff01f0bafda0997dfaa99d8739a0aa81c922acffcddf0bb9d599f509b1b9d5df08fee7f0e10390bdf1f502ffcda5cb01f0a591936d9cc1fd508cb0b124b495ff15ec8d990bb8d0870599dec9038fb8df018592f57fc4cb68c5e122eccb22c8bf14f4ad09c0c306fc8f0395c101f3a7798b39f72183220bcb0199001a01b801c4010200000ebf02000bcf2b89098614dc99fba8f709b5c5fdefd906f488d3e2fd0391ecd4cff301f18dffc9c57ea5e7b2db39b48c8bb522b8edd3d30bbdcf9bf109b4d8bbd30981f598ed0391c893f10380d1ddcf01f0f88bf76dc29cd950a883fd24c0def315f3d2c50bbcc9db059bc4b50390c2d30185c0f17ff0cf68e9ed22f8cf22c8bf14fbc909c3e706fec30396cd01f3fb798b3a8b2183220bcf019e001a01b601be01000602ef01d12b8b098614dfe2c88ca909b795c3d78706f5a0edaee30392b1ebf2ad01f1b7c0de9b7ebbc6bdc539bdfd90ab22bee4d6cd0bbfcc9cef09b6a7eecd0983bbecf303928da4ef038193f9d101f1a1c9a96dd58a8750b5ede324c783ad15f7b59b0bbec6c5059cb7ab039187cd0185d7ef018086d168fbf322fed122c8bf14ff9709c5b906ffdd03979301f4a5798b3a952183220bd10195001a01b901bb01000502f001b502000bd52b8f098614e6f3e1d38d09bab4cfa5e306f7d1a0c6af0393bc9ab7a101f28ac387c77ee784d39939d1df9a9722cad2dcc10bc3c69eeb09b9c6d4c10986c994ff039397c6eb038298b1d501f1f4c48d6dfae4e350d1c1af24d3cca115fefac70bc2c099059e9d97039291c1018685eb0180b2d5699fff238ad522c8bf1586b309c8dd07829103989f01f4f9798b3aa92183220bd50199001a01b701b4010005098f010bdb2b95098614f1cdc7fda309bfa3a0dbed06fb99eda9e103958be09ecf01f38786c5c97fa8a1f3d739efb2a8f922dcb7e5af0bc9bda1e509beb4edaf098b9d91910394e6f9e50383df85db01f2f0fca351000501bb0150fafee124e6b9cf168aa2c90bc8b6d710000501bb0193e0af0186cae50180f4db69d691239cdb22c8bf15919d09cdd30785df0399f101f5f7798b3ac72183220bdb2c001a01bb01ab010100000e9b02000be72ba1098615878194d1cf09c980c3c8810782ab86f0c50398aaebedab01f5808dc1cd0180aadcb4d33aaad8c6bd238081f78b0bd5aba7d909c8919f8b0994c589b5039885dfd90386ecade701f4e9eccf5b000501ec0151cdf9c5258c94ab16a0f2cd0bd4a3d310000501ec0196fe8b0187d4d90181f8e76ac2b523c0e722c8bf15a6f109d7bf06f4f3039d9501f1ab798b3b832183220be72c001a01ec019a0102000002040101020101020113011c1701541b0402013216010101180000001319012c150302021206031518010e30000a05f0010bf32bad0986159cb4e1a5fb09d2dde6b4950789bca0b7a9039bc9f7bc8701f6f994bdd10181ad96f5cf3ae5fee48123a3cc88e70be199adcd09d1edd0e7099ded81d9039ba4c5cd0389f9d5f301f6e2dcfb52000601bb01a0f4a925b1ef8716b7c2d10be090cf0f000501bb019a9be70188decd0182fcf36baed923e4f322c8bf15bcc50e98a507949703a0b901f9ef7eb53bbf2183220bf32c001901bb010e89010100000dff02000bfb2bb5098615aad794b3c309d99bfdd1cd078e9d86e6c1039dded4c5ef01f89f9990a901828493a0f73b8dc2f7d923bba894cf0be98db1c509d8ab9ccf09a487d1f1039db989c5038c82c5fb01f888d2c35c000501bb0152d89bc125cb80ef16c6cda90be883f710000501bb019cafcf0189bac50183d4fb6bf6f123fcfb22c8bf15cafd0e98a50798ff03a2d101fb977eb53be72183220bfb2c001a01bb01fe01000501bb01ef02000c872bc1098615c08ae187ef09e2f9a0bde10795aea0ada503a0fde094cb01fa98a08cad018386cde1f33bc8e9959d23def2a6ab0bf4fbb7b909e287ceab09adafca9503a0d7efb9038f8fee8701fa81c2ef55000601bb01ab96a525f0dbcb16dd9dad0bf3f0f30f000501bb019fcdab018ac4b90184d9876ce39524a18722c8bf15e0d10e98a507a09b03a5f501fd937eb53ca32183220c872c001a01bb01ee010200000de702000c8d2bc7098615cae4c7b28509e7e7f1f3eb0798f6ed90d703a2cda5fbf901fb94e3caaf0183c7eb82b13be6bca3ff23f0d7af990bfaf2bab309e6f5e79909b283c6a703a2a7a2b30390d6c28d01fafdfb8501a389919b53d4d3d72683c8f916e8c5af0bf9e7b106f5c3b903a19c99018b89b301859b8d6d99a724b38d22c8bf15ebbb0e98a507a3e903a7c701fe917eb53cc122bd220c8d0bbf0b810983038101e701a5694d372321150f0b07050301130de6010201be00290101000100
      (by decide) ⟨736, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1409component_01Block44 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1409,2,true⟩,⟨1471,1,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 148 0xdff0200050601ef0100050601e70100050601e30100051a01db023013610a06231903070706020c0f00052c01d10100050601cb0100050601c30100052001bd0203011511112907181701040508040101010112050200000dad1b00050601a90100050601a101000506019f01000506019b01000506019501000506019301000506018d020100000d8102010900450101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1409component_01Block45 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1409,1,false⟩,⟨1471,1,false⟩],1473,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1409component_01Block43 (.cons rankEight1155Head1409component_01Block42 (.cons rankEight1155Head1409component_01Block44 (.nil))))
      18 147 0x97501160101060f1b2302040402011818110601011213002874010c0702010101113601173102110203011011002078010ec90200052201c702050201010101010c0d019e0901172a050310050ec5020300000ebf1d00050601bd0100050601b70100050601ad01000506019b020100000e8b0202041a01181809060204010101111a02160201031405021f00210101000100
      (by decide) ⟨736, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1409component_01Block46 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1409,1,true⟩,⟨1459,1,true⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 2451 0xdf302000c912bbf098615bba9b8bcd509e0e4a5a79b0793e392e9c703a0a1b78d8901f9e0edee9f0182e9cbeac13bbbd181ef23d6fdb4a90bf2a9e6e309dff2eca909b590eeb3039ffbcee30391dafa9101f9ca95d556000601bb0198dcc725e8aa8916d8999f0bf19fc10f000501bb019ef1a9018aa5e30185c7916dbdb324bf9122a4b315f2d709f9f906edd703a8d320000601bb01d52299220c9106001a01bb01f201000501bb01eb02000c972bc5098615c5f888bcf309e5cdecca9d0797a882e9d103a1efa498df01fadcafa8b90183aaa4fce73bd98595e923e8cff3bf0bf89ad19509e4dbfbbf09b9e4eac503a1c9a9950393a1ce9701fac5cbf355000601b501c1eed125fb83df16e3b5b90bf78fe70f000501b501a0bebf018aea95018689976df3c524d19722a4b315fdc109feef06edd703aaa520000501b5013cf32299220c9707001a01b501ea01000505d201e102000c9f2bcd098609ec85a0f8f5079c83edbf8903a481e0a8a701fc8186cbb1018480c6bfef3c80a085e12480939d870c8086b4ad09eb92e58709bfffbadd03a3dbccad0395aabe9f01fbea949b4f000501b20153f8dc892693fba716f2b0b10bfefaef10000501b201a2d087018bc5ad0186e19f6ebbdd24e99f22a4b3168bf90a85b706edd703acbd20000601b2019b2299210c9f06001a01b201e001000605d201a32bd1098609efa0fb90a1079eb1e2e9e503a58afeb08b01fcd3b29ced0184abd7a1b33c93edbddd248bf4f1eb0c83fca5f909eeae99eb09c38ce2e903a4e4ddf90396aef6a301fcbcb8af4b000601b2019492e526a0b78b16f9eded0c82f0b30f000501b201a3d8eb018bf2f901878da36edfe924f5a322a4b31693950a88db06edd703adc920000601b201af2299210ca306001a01b201db0100050fc4010cab2bd9098609f5d8afbef907a38dcdbf9d03a79dbabfd301fdf889bfe5018581f8e4bb3cbb88add524a3b89bb30c8be8899109f4e583b309c9a7b38103a6f781910398b7e6ab01fde180d74c000601b901cb809d26b9aed31788e8e50c8adbbb0f000501b901a5eab3018cce910187e5ab6fa881258dab22a4b316a1cd0a8fa306edd703afe120000601b901d72299210cab06001a01b901d101010000010700810dcd02000caf2bdd098609f8f489d6a507a5bbc2e9f903a8a6d8c7b701fecab591a10185ad89c5ff3cced5e5d124af99f0970c8fddfadd09f880b89709ccb4db8d03a88092dd0399bc9eaf01feb3a4eb59000501b50154e6b6f926c5eab71790a6a10c8ed0ff10000501b501a6f397018cfbdd018891af6fcc8d2599af22a4b316a8e90a92c706edd703b0ed20000501b5013deb2299210caf07001a01b501cc010005049001bd02000cbd2beb09860a849585a7ff07addc9dbfbb03ac8781e2d50280eacdeeb30186c4849bad3d93a4e9c324d8afd8f50c9dbac8a70a83a0b0f509d7a3a7b703abe090a7039d8be2bd0280d3a3b14f000601ac01c6b6bb26f1bbd517aabdb30c9cacad0f000501ac01aad1f5018e9ba70189abbd70cab725c3bd22a4b316c28b0a9e8506edd703b4d720000601ac01b12299210cbd06001a01ac01bc010006048a01c12bef098607b08a92ea9703ad909feab90281bcf9bfef0186ef94fcf13da6f2a1bf24e491add90ca1b0b9f30a86bbe5d909dab0cfc303ace9a1f3039e909ac10281a5c7c545000501af0155e1ed9726fdf7b917b1faef0ca0a1f110000501af01abdad9018ec8f30189d7c170eec325cfc122a4b316c9a70aa1a906edd703b5e320000601af01c52299200cc106001a01af01b701000507ad01b102000cc72bf5098607b3cf82eaa103aede8cf68f0282b8bafa890187afee8f973dc4a6b5b924f5e3ecef0ca7a1a4a50a8ba4f4ef09df84cbd503aeb6fca5039fd6eec70282a0fde349000601af018affa12790d18f17bd97890ca692970f000601af01a7ef018f8da5018a99c771a4d525e1c722a4b316d4910aa69f19000501af01b501000601af01e32299200cc706001a01af01b0010200000daf02000cc92bf7098607b4e5fdbfcf03afa2dbfa810282e1d0e2e70187c5b6bff93dce8d91b724fbd4d7a10ca99c9d8b0a8cf2cfa109e0cb9fdb03aefbc58b03a0998ac90282ca8fed01a1deeddf5698dacf2796ef8117c0f5e70ca88cf906eea6e503adeca1018fa48b018aafc971b6db25e7c922a4b316d7df0aa7f106edd703b7fb0189000501a7013eed2299200cc907001a01a701ae01000605f901cd2bfb098607b793f2eaab03b0abfa81e50283b3fcb4a30187f0c7a1bd3de1dac9b32587b6ac850cad928ed70a908e848509e3d8c7e703b084d6d703a19dc2cd02839cb48175ea80af49000501d501a3aae503000901d501ce98b303000501d5018fd1d771dae725f3cd22a4b316defb0aab9506edd703b98718000601d5018122991f0ccd06001a01d501a90101000019050b0805201f0404012f010606060415000601d5011f0302121e180b281017030201010e0f000b01d301d32c81098607bad8e2eab503b1f9e78dbb0284afbdeebd0188b1a0b3e33dff8eddad259988eb9b0cb382f9890a94f7939b09e8acc3f903b1d2b18903a2e496d3028497ea9f76a28db149000501d301b684bb03000901d301d0eead03000601d30196897290f92685d322a4b316e9e50e000701d301bad902000601d3019f22991f0cd306001a01d301a3010100001f1912210603010301012e01100303010102120000000302571c47020302110630320c28000a03f9010cd52c83098607bbefddbfe303b2beb691ad0284d8d3d79b0188c6e8e4c53e88f5b9ab259ef9d5cd0cb4fdf1ef0a96c4edcd09e9f397ff03b296f9ef03a3a6b2d50284c0fca976b4e7874a000501aa01bca2ad03000901aa01d1e0ab03000601aa01acef72a2ff268bd522a4b316edb30e000701aa01bb9f02000601aa01a922991f0cd506001a01aa01a1010100000d9b02000cdb2c89098607bfb4cdbfed03b48ca39d830285d49591b5018987c1f6eb3ea6a9cda525b0cc94e30cbaeedca10a9badfce309eec7949103b3e4d4a103a4ed86db0285bcb2c776ecf48953000501a101cefc8303000901a101d4b6a503000501a10190f1a172d991269ddb22a4b316f89d0f000701a101bcf102000601a101c722991f0cdb06001a01a1019a01020000000ce52c93098603b6e3aeb0bd0287a2829d8b0189f3abead53ed7ab999b25ce80a8dd0cc4d5b89f0aa3b2c0dd09f6a8b8af03b6bbc09f03a7b892e502878a8cf977cab4b74bbdaad727ee91bd14caf4af0ae498b105d8f09b02f8b5990191e39f73b3af26bbe522a4b3178aa30e98a506edd703bfcf01efaf7db13ff922991e0ce50bb30b810983038101e701a5694d372321150f0b07050301130d8f010101a400390101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1409component_01Block47 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1409,1,true⟩,⟨1459,2,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 194 0xe01000501b5010e810200051e01f90100057001465715080106160211070d0c0c0006018b01f30100050601ed0100050601e10100050601dd0100050601d30100052101cf0219031c10042001060202021b2805020210050dcd020300000dbd1c00050601b90100050601b30100050601af0100050601ab0100053a01a50202060202020117011821060206190c0507150301141700051801a302020203280818040506021e012009070110050200000d9b020100000d9102012100450101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1409component_01Block48 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1409,1,true⟩,⟨1459,1,true⟩],1461,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1409component_01Block46 (.nil))
      27 2159 0x1070081000bbf2aed098621f18da3b58d14aaa1c8b9bb099eecacc8d506e3b5edbde9038aa48eedc701ecc8efa8917bf5b49b8f38a9ddc6c121e5ebaaa70ba1f98e8d099e80f2a708f5bff8bd038a80a68d02fcbffdbf01ecb3b0bb6bbaa1d54ee6bae923e8e0c715beed910ba0f68f058efbc10388fda70182ff8d7ec0bf67d9bd22c8bf22a4b314ded909b6d706f4f303929d01f1ab798b39bb2183230bbf01a0001a01b501eb01000510ff010bc92af7098614bbf9f8b9ed09a6f1ce838306e9a8d2e8cf038cfb9a818101ee96dcb3e77ce19e8ef938dadf92b722839fbea10babdfea8b09a685b6a108fda19cdb038cd7928b02ff8b89c901ee818aed6c97e2834fab83cf2487f68115d1c6e70baadbf90593b5b7038bd3a10183f18b7faec968b3db22e6c922a4b314f0df09bef106faf50394fb01f2fd798b39ed2183220bc90195001a01e301db01010000050f03010b0e3c0b19180c0106061300050de60101010c0d15032602030401170f0a0216011212000b01df01cb2af9098614bfbee8b9f709a8bfbb8ed906eabfcdbdfd038dbfe984f301eebff29cc57cf6e6bfdb38e4c5eeb5228990a8d30baddae2f109a7d390d308fee7f0e1038d9bdaf102ffcda5cb01eeaa9cf76caabbd94fb8defd248e93f315d5a5c50bacd6db0594a7b5038c97d3018487f17fc4cb68c5e122eccb22a4b314f4ad09c0c306fc8f0395c101f3a7798b39f72183220bcb0194001a01df01d701010000481818180e05020201042902010d080410000000160328250312011a171504010c26000a0c85010bcf2afd098614c6c8c8ba8b09abdb95a68506ecedc2e8d9038ec9878cd701ef929dee817da1f7a19f38f893a6b12294f1fdb70bb1d0d4bd09aaeec5b70981f598ed038ea4ecbd0380d1ddcf01eefcc18b6ccfef854fd495d9249acfd715dce3810bb0cc9f05968bb1038da0b70184b5bd7ff0cf68e9ed22f8cf22a4b314fbc909c3e706fec30396cd01f3fb798b3a8b2183220bcf0195001a01cb01d10101000001540a081313030215040a1000070abc010ecf02000bd12aff098614ca8db8ba9509ada982b1db06ee84bdbe87038f8dd690c901efbbb3d6df7db7bfd2813981fa82af229ae2e7e90bb3cbcda309acbc9fe90983bbecf3038ee9b5a3038193f9d101efa5d3956ce2c8db4fe1f18724a0edc915e0c1df0bb2c7810596fdaf038de4e90184cca3018086d168fbf322fed122a4b314ff9709c5b906ffdd03979301f4a5798b3a952183220bd1019a001a01ba01ce01000501ba01c902000bd52b83098614d19798baa909b0c4dcc98706f0b2b2e8e3039096f498ad01f08ddfa89b7de2d0b3c53995c7baab22a6c4bccd0bb7c1beef09afd7d4cd0986c994ff038ff2c6ef038298b1d501eff7f7a954000501ba014ffda7e324ada9ad15e7ff9b0bb6bcc510000501ba018eedcd0184f9ef0180b2d5699fff238ad522a4b31586b309c8dd07829103989f01f4f9798b3aa92183220bd52c001a01ba01c801000501ba01bf02000bdb2b89098614dbe5e8bac709b5aea3ec8906f3f7a2e8ed0391e4e1a48301f189a0e2b57ea3a9c5eb39b2fbcea522b896fbe30bbdb2a9a109b4c0e3e3098b9d91910391c0a1a10383df85db01f0f3adc754000601ba01a6b9ed24c0838315f39bb50bbcaceb0f000501ba0190bae30185bea10180f4db69d691239cdb22a4b315919d09cdd30785df0399f101f5f77db13ac72183220bdb2c001a01ba01be010200000ead02000be72b95098614f18388bb8309bf81b2b28d06fb8182e981039580bbbbaf01f380a3d6e97fa4dbeab739ede3f69922dbbbfa8f0bc993fe8509be93828f0994c589b50394dbd6850386ecade701f2ea9a835a000501b80150f8de8124e5b6af1689d3e90bc88db710000501b80193d58f0186c7850181f8e76ac2b523c0e722a4b315a6f10e98a5078cfb039d9501f7f37db13b832183220be72c001a01b801ac01000502f3010bf32ba109861586a0a8bbbf09c8d4c0f89107828ae2e99503989c95d2db01f4f7a6cb9d0180a68e8f833aa8cc9e8d22fee0f8bb0bd4f5d2e909c7e5a0bb099ded81d90397f78ae90389f9d5f301f4e186bf52000501bb0151cb8295258ae9db16a08c9d0bd3ee8310000501bb0196efbb0187cfe90182fcf36baed923e4f322a4b315bcc50e98a507949703a0b901f9ef7db13bbf2299220bf32c001a01bb019b010100000e9102000bfb2ba909861594b3e8bbe709cf8bf5a6e90786e6cdbecd039aaed1e2a301f69bfdee950180fcafd28b3acfe78e852396a4a2830bdce1b68109ce9c8a8309a487d1f1039a89ae81038c82c5fb01f685cee75b000601b80181efcd25a3e1a316af87950bdbd98b0f000501b8019981830188ab810183d4fb6bf6f123fcfb22a4b315cafd0e98a50798ff03a2d101fb977db13be72299220bfb2c001901b8010e9001020000000c872bb5098615a9d188bca309d8df83eced078df0adbee1039dcaabf9cf01f89380e2c90181fde1f6d73b8acfb5f923b9c9a0af0be8c38ae509d7eea8af09adafca95039da4e2e5038f8fee8701f7fcbba359000601e401d493e125c994cf16c5bfc90be7b9d70f000501e4019c9baf0189b3e50184d9876ce39524a18722a4b315e0d10e98a507a09b03a5f501fd937db13ca32299220c872c001a01e401ff0101000011050257051d1402020d020405010e000000060301021a18090f11190910020201191028000a01bf010c8d2bbb098615b49fd8bcc109ddc8cb8fef0791b59dbeeb039f989985a501f98ec29ce30182bebb88fd3ba883c9f323cb9bdfc50beeb3f59709dcd7b7c509b283c6a7039ef2bd970390d6c28d01f8f7f1c101a1deeddf52fda5eb25dbeea516d0dbe30beda9fd06eea6e5039de8c50189f89701859b8d6d99a724b38d22a4b315ebbb0e98a507a3e903a7c701fe917db13cc12299220c8d0bb30b810983038101e701a5694d372321150f0b07050301130df7010101b5002d0101000100
      (by decide) ⟨730, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1409component_01Block49 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1409,2,true⟩,⟨1459,1,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 201 0xe01000501bd010e810200052001f9021f080e02041f0409000531010101300907090600067901f50100050601ed0100050601e30100050601dd0100050601d30100052901cf0202020101011818200704020101260405010c02040402010118050dcd020300000dbd2400050601b90100050601b30100050601af0100050601ab0100053801a5021302042d0a18170118040d070c0404020102121500051801a3020204070c0b01150201740b0a370b050910050200000d9b020100000d9102012100450101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1409component_01Block50 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1409,1,false⟩,⟨1459,1,false⟩],1461,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1409component_01Block48 (.cons rankEight1155Head1409component_01Block47 (.cons rankEight1155Head1409component_01Block49 (.nil))))
      20 195 0xf01930111040711061929020201010112061809010304030201010118190007018d010833133514030a0807010a0b00070195011d030d0b240c0b0204051a170110060101011213003f0191010eed0200050601dd0100055301d9021a030303191818041103181203030d0107041400061a01d302010118121d0f01020501161406010d01030812050200000ed1020101261b04631105022f071002010e050ecf020300000ec93400050601c10100050601af020100000e9d02010900250101000100
      (by decide) ⟨730, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1409component_01Block51 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1409,1,true⟩,⟨1453,1,true⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 2385 0xc972bbf098615bacca989ed09e0b9fbb3830793c48dd8cf03a093a9918101f9d8b2a3e70182e5949ef93bb9cf82b723d5e2cea10bf1f69a8b09dfc8c6a109b9e4eac5039fedc28b0393a1ce9701f9c1daed53000601b20195f3cf25e7868116d7b6e70bf0ebf90f000501b2019ee3a1018aa18b018689976df3c524d1972292ad15fdc109feef06ea8903aaa520000501b2013cf32287220c9707001a01b201f30100060dfb019f2bc7098609e6edfeaaab07989dbac19703a2a4d4e3b901fafcb2eeef0183bb88adf13be0d5a0bf23ed99c6d90bf9ddecf309e5fbfed909bfffbadd03a1fed4f30395aabe9f01fae5ccc54b000601b501ccc49725fff0b916e6a9ef0bf8d2f10f000501b501a0f3d9018afbf30186e19f6ebbdd24e99f2292ad168bf90a85b706ea8903acbd20000601b5019b2287210c9f06001a01b501e9010100000de502000ca32bcb098609ea87ffe5ff079aca90f5bb03a3adaaccd501fbceb394b30183e682b5ad3bf498afc323f8f582f50bfdd1d6a709e995daf509c38ce2e903a3879ea70396aef6a301fbb7c5b155000501b50153e7ecbb268ca5d516ede3b30bfcc6ad10000501b501a1fbf5018ba9a701878da36edfe924f5a32292ad1693950a88db06ea8903adc920000601b501af2287210ca306001a01b501e4010005079901db02000cab2bd3098609f0bc82dda7079fa3bdde8303a5bed69f8d01fcf2b3dfbb0184bbf6c4a53c9b9ecdcb2490abfbad0c85b9a98f09efc993ad09c9a7b38103a598b18f0398b7e6ab01fcdbb7894f000601b2019ebd8326a5908d16fcd6bb0c84ada50f000501b201a48cad018c848f0187e5ab6fa881258dab2292ad16a1cd0a8fa306ea8903afe120000601b201d72287210cab06001a01b201da01000602eb01af2bd7098609f3d68498fb07a1d09492a703a6c7ac88a901fdc4b484ff0184e6f0cbe13caee1dccf249c87b7c90c89ad92c309f2e2efc909ccb4db8d03a6a0fac30399bc9eaf01fdadaff54b000501b90154b9e5a726b1c5a917848fff0c88a0e110000501b901a594c9018cb1c3018891af6fcc8d2599af2292ad16a8e90a92c706ea8903b0ed20000501b9013deb2287210caf07001a01b901d501000909d401c502000cbd2be5098609fef189a9e107a9ecc2c9a503aaa5d8b8cb01ffe3b588ad0185fd9be5f33cf38cd19d24c587caab0c9782c3b909fdfcf2ab09d7a3a7b703a9fefbb9039d8be2bd01ffcc96ef4f000601b20199b2a526dcffcb179e99ad0c95f4f30f000501b201a8f1ab018dd0b90189abbd70cab725c3bd2292ad16c28b0a9e8506ea8903b4d720000601b201b12287210cbd06001a01b201c401000605cd01c12be909860a828b8ae5b507ac9998fdc903abaeaea1e70280b5b5adf10186a895edaf3d86cfe0a124d0e386c70c9af6aced0a8196cec709dab0cfc303ab87c4ed039e909ac102809e8fdb4b000601c701b4dac926e9b4e717a5d2f10c99e8af0f000501c701a9f9c7018dfded0189d7c170eec325cfc12292ad16c9a70aa1a906ea8903b5e320000601c701c52287210cc106001a01c701bf0101000003010101133605010904044203010314000909ca010db902000cc72bef098607afdc9acbff03acfbaeffd10281b0b5e6970186e8ccf8c93da3f4b6e724e2aca0f10ca0e48afb0a85fd98f109df84cbd503acd4b2fb039fd6eec702819984fd01a189dc8155ddd6ff26fc84d117b0e9970c9fd5c906ead8bb03abc5f1018ec1fb018a99c771a4d525e1c72292ad16d4910aa69f7e000501aa01b501000601aa01e32287200cc706001a01aa01b801000501aa01b702000cc92bf1098607b0f2c5e69103adbfd9f49f0281d9b5f8f90186fe89fca73dadd5fea924e899feff0ca2ddffd50a87ca86ff09e0cb9fdb03ad98d7d503a0998ac90281c281b37586dddd4d000501aa01829f9f03000901aa01c9bba903000501aa018ed8d571b6db25e7c92292ad16d7df0aa7f106ea8903b7fb18000501aa013eed22871f0cc907001a01aa01b6010200000db302000ccd2bf5098607b39f9c9ab503aec8afddbb0282abb69ebd0187a98483e33dc1998dad24f3f5bb9b0ca6d1e9890a8ae3e39b09e3d8c7e703aea1a18903a19dc2cd028293fa9f75abfdb153000501a7018ed4bb03000901a701cb9ead03000601a701868971dae725f3cd2292ad16defb0aab9506ea8903b98717000601a7018122871f0ccd06001a01a701b201000603fc01d32bfb098607b6e29de8eb03b095b0bba50283a6b6d6e30187e9bb8efd3ddebde3f32585bed5c50cacbfc7970a8fcaadc509e8acc3f903afee8f9703a2e496d302838eefc175e3ecef49000501a701a1a4a503000901a701cdf2f303000601a701ca977290f92685d32292ad16e9e50ab08b06ea8903bad917000601a7019f22871f0cd306001a01a701ab01000505b1010cd52bfd098607b7f8c982fd03b0d9dbaff30283cfb6e9c50187fef892db3de89fabb5258bacb3d30caeb9bbf10a91979bd309e9f397ff03b0b2b3f103a3a6b2d50283b7ebf775f6bcd94a000501ae01a7bef303000901ae01cee4b503000501ae018fe0f172a2ff268bd52292ad16edb30ab1dd06ea8903bb9f18000601ae01a922871f0cd506001a01ae01a901000502cf010700810da302000cdb2c83098607bbbbcad1b303b2a6dc8ddd0284cab7a1eb0188bfaf9df53e85c481fb259cf5cdfd0cb4a799ff0a95fde5fd09eec7949103b1ffa1ff03a4ed86db0284b2e19976aeac9751000501a101ba8edd03000901a101d1b8fb03000501a10190a4ff72d991269ddb2292ad16f89d0ab6d306ea8903bcf118000601a101c722871f0cdb06001a01a101a201020000000ce52c8d098603b4fcb2d4e3028697b7ffd50189aae0b0cb3eb6abe7c525ba9aa4c30cbe88e1c10a9dfe8cc309f6a8b8af03b4d4d9c103a7b892e50285ffcfa7778bbba94b95cd8927d993e352000901bb01d5f0c503000501bb019196c173b3af26bbe52292ad178aa30f000701bb01bfcf02000501bb013ff922871e0ce507001a01bb0197010100000102010132770d08181d0c0506020e00000005170116195b0b13100816070c0502011028000a0196010cf92ca109863f97fbb2d925f4e3d1cf0cd1cbf0c50aadfed9cf0a85eb80eb03b9ffc8c503acceaaf9028999abc378c5d9cd4b95cd8928979def14c089b10adec1ef05dedfd902f6ef870192f9c574e7eb26f7f92292ad17aeaf0e98a506ea8903c58b01eeb17cef40dd22871b0cf90bad0b810983038101e701a5694d372321150f0b07050301130d830101018c00390101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1409component_01Block52 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1409,1,true⟩,⟨1453,2,true⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 234 0xe8b021d0501151c18090201030202010101012c020315030116050e89020300000e832300051c01fd022918630f0a0102350408010303010e050200000df51700050601eb0100050601e50100050601db0100050601d70100051f01c7022318010a170f15022a07150101020e050dc51400052101c10100052101bb020604031830090303020302012803120d10050db91600053101b90100050601b30100050601ad0100050601ab0100051f01a50218172745080605050602020203010e050da3020300000d99020100000d850208070b0d3f05020101090e012e0101011005023400450101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1409component_01Block53 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1409,1,true⟩,⟨1453,1,true⟩],1455,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1409component_01Block51 (.nil))
      31 2470 0x202020f0a1701186a0b19021817010110000813c1010f8b02000bb32adb098621bc8493b3f7148ab5d8b8e10990afd6dfcf06d8e79dbdcb0385bac7cac501e9d6aaf9c37ab3a8e49d37d1c18ad321b0f3ece50b90a6cef7098fc5c4e508ec98809903859796f702f9b2d5b301e9c18de16a91facf4deb84cb23b0d3c5159d98c30b8fa59d0586f9d3038495e50181b1f77dbcb366ed9922a4b32292ad14c98509aceb06edd7038ef901efaf798b38ff2183230bb3019f001901bb010f8a02000604b401bf2ae7098621dfa2a3c493149fc7e28fa50999fddb92cb06dfeda0dab70388d4c9869901ebccabea8f7bb496fad1388c8ab7df21d486a1b90b9c828b93099992d9b908f5bff8bd0388b0f39302fcbffdbf01ebb6f8a56b81d9cb4ebcfdb723d5f39915b3c58f0b9affd1058ca2df0387aeb90182ba937ec0bf67d9bd22c8bf2292ad14ded909b6d706f4f303929d01f1ab798b39bb2183230bbf019a001a01bb01f50100051282010bc92af1098621fcd0dbd1d514b196ea97b309a1fedee7dd06e5dcf8dd91038baa9fcd9f01ed99acc7f97c9fc88da738bcf29da921f1aaf7ff0ba5e3d2d509a192ffff08fda19cdb038b86aad502ff8b89c901ed83e6b36bdee8dd4f81a29123f4f89f15c694f90ba4e0a70590daa9038a82ff0183abd57faec968b3db22e6c92292ad14f0df09bef106faf50394fb01f2fd798b39ed2183230bc9019b001a01be01e501000502f301e302000bcb2af309862282c0b3d4af14b4d9ebe5e909a3cbdfc5c706e6f3a3f7a3038beecac1ed01edc2acdadb7cb585918538c6d3e4eb21f798d68d0ba7ddc7af09a2dfee8d08fee7f0e1038bcacfaf02ffcda5cb01edace2e96bf1b8c74f8ef6a323fb92ed15c9f1db0ba6da850591cbeb038ac78d0183c2af7fc4cb68c5e122eccb2292ad14f4ad09c0c306fc8f0395c101f3a7798b39f72183230bcb019e001a01b501e201000608db01cf2af7098614bbdfef82d509a6e5e1819b06e99ffaabc7038cf7a0ab8901ee94ad809f7cdfff98c138da96f3ef2282f492a90babd1b0e309a5f9caa90981f598ed038cd398e30380d1ddcf01edfedbd56c96d89b4faa9ec72487c88915d1ab9f0baacdc10593aeef038bcfa90183efe37ff0cf68e9ed22f8cf2292ad14fbc909c3e706fec30396cd01f3fb7cef3a8b2183220bcf0194001a01ba01db010100000ed902000bd12af9098614bfa2f0d18b09a8b2e1df8506eab6a5c5d9038dbbcb9fd701eebdad93817cf5bc9c9f38e3f8bbb12288e1f0b70badcba5bd09a7c6b8b70983bbecf3038d97bdbd038193f9d101eea7d88b5a000601ba01b7f2d9248de2d715d588810bacc79f0f000501ba018c93b7018486bd018086d168fbf322fed12292ad14ff9709c5b906ffdd03979301f4a57cef3a952183220bd12c001a01ba01d801000501ba01d302000bd52afd098614c6a8f3edf709abcce39ad906ece2fbf9fd038ec4a188f301ef8fadb8c57da0b6a3db38f7bbcab52294bdacd30bb1bf8ef109aae094d30986c994ff038ea086f1038298b1d501eef9d0f754000601ba01d39afd249a97f315dcc1c50bb0badb0f000501ba018d9bd30184b3f10180b2d5699fff238ad52292ad1586b309c8dd07829103989f01f4f97cef3aa92183220bd52c001a01ba01d201000502f801c902000bdb2b83098614d0f1f8d99909b0b3e5b49706f0a5fdc8b3039091a1e6dd01f08aadf0eb7de0edaef53994e0a0fb22a686c6fd0bb7acecff09afc6defd098b9d9191038fecf4ff0383df85db01eff4c69954000501be014ffc97b324ace7dd15e7d7eb0bb6a7f510000501be018ee7fd0184f7ff0180f4db69d691239cdb2292ad15919d09cdd30785df0399f101f5f77cef3ac72183220bdb2c001a01be01c801020000010700810eb702000be72b8f098614e68482afdd09ba81e9e79306f7ac80e59f0393aba3a2b101f280aee1b77ee1dbc5a939cfa9ce8722c998fbd10bc388a99b09b993f3d10994c589b5039386d19b0386ecade701f1eab0dd5e000501ba0150ce909f24d287b115fe84b70bc282a910000501ba019280d10186809b0181f8e76ac2b523c0e72292ad15a6f10e98a5078cfb039d9501f7f37cef3b832287220be72c001a01ba01b601000504c701a502000bf32b9b098614fb968c86a109c3cfee9a8f06feb284828b0396c5a4de8501f3f6afd2837fe2c9dbdd3a89f2fb9322ecabb0a50bcee3e5b709c2e188a5099ded81d90396a0adb70389f9d5f301f3e09ba154000601b801a0898b24f7a7851694b1830bcddcdd0f000501b8019599a5018788b70182fcf36baed923e4f32292ad15bcc50e98a507949703a0b901f9ef7cef3bbf2287220bf32c001a01b801a401020000000bfb2ba309861589a292bff909ca83f191b707838bb0ead30398d6d0b0bd01f59ab09d8b0180b8bdead53ab0f9999b2383e2a8dd0bd6cbb89f09c994c0dd09a487d1f10398b1c09f038c82c5fb01f5848cf958000501d50151d6d9d3259091bd16a3a48b0bd5c3d510000501d50197a9dd0187e39f0183d4fb6bf6f123fcfb2292ad15cafd0e98a50798ff03a2d101fb977cef3be72287220bfb2c001a01d5019901010000690e0130051d020604010118180c090201011218000703a2010e8902000c872baf0986159eb49c96bd09d3d1f5c4b3078a91b487bf039bf0d1ec9101f790b18dd70181b9ac81893aebc2c6a723a6f4ddb10be2a6f4bb09d2e1d5b109adafca95039bcb9cbb038f8fee8701f6f9f7bd56000601bb01a8d2bf25b5b19116b9d0d70be19e890f000501bb019ac2b10188ebbb0184d9876ce39524a1872292ad15e0d10e98a507a09b03a5f501fd937cef3ca32287220c872c001a01bb0188010200000e8102000c8d2bb5098615a8fda181df09d8b8f7ddf1078dd4b5d5f5039dbdd2c9fb01f88bb1c5fd0181f9e38ca33b88e79ced23b8bdf7db0be894d2c909d7c89fdb09b283c6a7039d988ac90390d6c28d01f7f4ecdf5b000601e601d1cef525c880fb16c4e6fd0be78ba30f000501e6019c8edb0189afc901859b8d6d99a724b38d2292ad15ebbb09f6d506ea8903a7c720000601e601c12287220c8d06001901e6010e800102000016041830182704040102090802010102100000000406020102020128741e052d040c0706102b000a01bf010c912bb9098615b083a49ecb09dbd2f999c50790818c8a99039ec6a8b39701f8ddb1ebc10182a4dd93df3b9caaabf123c499b3f70bec88bbfd09dae1fbf709b590eeb3039ea0d3fd0391dafa9101f8c6e5cb01a189dc8152ecf79925d4b69716cca0c10beafedf06ead8bb039d96f70189dcfd0185c7916dbdb324bf912292ad15f2d709f9f906ea8903a8d301eeb17cef3cd52287220c910bad0b810983038101e701a5694d372321150f0b07050301130dfb010101b500350101000100
      (by decide) ⟨727, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1409component_01Block54 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1409,2,true⟩,⟨1453,1,true⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 236 0xe8b020204071701170108020d49220e18300110050e89020300000e831d00052001fd021b020127091a11010618180906020202030112050200000df51b00050601eb0100050601e50100050601db0100050601d70100052101c7021b16021202110202020202011815140810050dc51600052301c10100052301bb020f06050111031d27040201012a070d04040412050db91800052d01b90100050601b30100050601ad0100050601ab0100051b01a50229040302012404160a020a050da3020300000d99020100000d85020d040601110614052504030101010118170118011405023400450101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1409component_01Block55 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1409,1,true⟩,⟨1453,1,false⟩],1455,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1409component_01Block53 (.cons rankEight1155Head1409component_01Block52 (.nil)))
      23 112 0xf8d0212041319270602061916110204040e050f8b1500054501f70100050601e70100050601e30100050601dd0100050601db0100050601d30100050601cb0100052101b9022312060118181106012a030c0305040410050eb7020300000ea7020100000e9b020124002b0101000100
      (by decide) ⟨727, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1409component_01Block56 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1409,1,false⟩,⟨1453,1,false⟩],1455,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1409component_01Block55 (.cons rankEight1155Head1409component_01Block54 (.nil)))
      23 108 0xf8d02010712360f040215050b1b0407010e050f8b1500054101f70100050601e70100050601e30100050601dd0100050601db0100050601d30100050601cb0100051d01b902020f0c02186030300c0507010c050eb7020300000ea7020100000e9b020120002b0101000100
      (by decide) ⟨727, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1409component_01Block57 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1409,1,true⟩,⟨1451,1,true⟩],1567,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 2303 0xded02000c9f2bc5098615c4f1fcc5d309e590f2e5bd0796fba9c1f103a1dafbccbf01fad096fad90183a3f3d2c73bd691d48923e6f0ff9f0bf7d0aab509e49f879f09bfffbadd03a1b582b50395aabe9f01fab9b4d356000601b201bde6f125f997bf16e2a7d90bf6c5c70f000501b201a0aa9f018ae3b50186e19f6ebbdd24e99f228cab168bf90a85b706e8ef03acbd20000601b2019b2281220c9f06001a01b201ec010006049d01a32bc9098609e8aaac82c90799a7caf9ad03a2e3b9abc301fba288e6f50183cee691ab3be9d1aae523f2cab3a30bfbc3bbe109e7b89ba309c38ce2e903a2bdb3e10396aef6a301fb8b9f874b000501b20153d98aad2685cac316e9dff50bfab8ab10000501b201a1b2a3018b90e101878da36edfe924f5a3228cab1693950a88db06e8ef03adc920000601b201af2281210ca306001a01b201e70100060d8d01ab2bd1098609eedd9ebce1079e808de8a503a4f4b4e9cb01fcc5ecbfad0184a4cb8ef33c90d0d89d2489fd9bab0c83a9deb909edeac3ab09c9a7b38103a4ce96b90398b7e6ab01fcaef3ef4b000601b9018fd1a5269eb0cb16f8d0ad0c829df30f000501b901a3c2ab018bebb90187e5ab6fa881258dab228cab16a1cd0a8fa306e8ef03afe120000601b901d72281210cab06001a01b901dd01010300060ab0010dd902000caf2bd5098609f1f6d7d9ed07a0acaf9fe103a5fcf2c8cf01fd97deabc90184cfbdcdd73ca490aef92495d6cfaf0c879cefe509f183d7af09ccb4db8d03a5d6c7e50399bc9eaf01fd80dea350000501b20154aaf4e126aae3cf178088c90c8690d710000501b201a4caaf018c98e5018891af6fcc8d2599af228cab16a8e90a92c706e8ef03b0ed20000501b2013deb2281210caf07001a01b201d801020000000cbd2be3098609fd8fdfffd707a8c7a4a1f303a9dacad59d01ffb6ace6ab0185e5cea9b53ce8af9ebb24becfc5bd0c94efecbf09fc9bddbd09d7a3a7b703a9b3f4bf039d8be2bd01ff9f92d952000601b5018ab0f326d6969d179a8dab0c93e2b50f000501b501a8a6bd018db7bf0189abbd70cab725c3bd228cab16c28b0a9e8506e8ef03b4d720000601b501b12281210cbd06001a01b501c701000504f101c302000cc12be709860a80a9999ce307aaf3c5d9af03aae388b4a10280889ed2c7018690c0e8993cfbeef59724caa8f9c10c98e2fdeb09ffb4f1c109dab0cfc303aabca5eb039e909ac101fff0fd8d01a0edabb755a5d4af26e2c9a117a1c5c70c97d59906e9bead03a9aec1018de4eb0189d7c170eec325cfc1228cab16c9a70aa1a906e8ef03b5e30189000601d901c52281210cc106001a01d901c2010200000500052001090f0113040112030201740301300d08041600000001193006060601020101012d05170e24000b01e301c72bed098607aeb5f7ecc903acafe582e702818389b4f10186d0ecc6af3d998eb7a124dbef87c70c9ecfd7ed0a849acfc709df84cbd503ac88efed039fd6eec70280ebdcdb74dfc1b549000501e301f595e703000901e301c7cca103000601e301a8ed71a4d525e1c7228cab16d4910aa69f11000501e301b501000601e301e322811f0cc706001a01e301bb01010000040b040101032e021806120b0d13050f0403010214000000020402010101010118011601017513030202010c0c13011705011a38000b089f01c92bef098607afcc88c8a703acf483f2a90281ac82aaff0186e6a5e5e13da2eea2cf24e1dbe1c90ca0c9a0c30a85e799c909e0cb9fdb03accd88c303a0998ac9028194d1f574f28dfb4b88adef26fbafa951000901aa01c8bdcf03000601aa01bfc371b6db25e7c9228cab16d7df0aa7f106e8ef03b7fb17000501aa013eed22811f0cc907001a01aa01b901000505a601b502000ccd2bf3098607b1f8a9ffe303adfcc1d1ad0281fdf4979b01879198a4c53db6adf9ab24edb595cd0ca4bcb1ef0a8980adcd09e3d8c7e703add5b9ef03a19dc2cd0281e6bca97597a7874d000501aa0187e2ad03000901aa01caa0ab03000501aa018eecef71dae725f3cd228cab16defb0aab9506e8ef03b98718000601aa018122811f0ccd06001a01aa01b4010200000daf02000cd32bf9098607b5badc92fd03afc99e9ff30282f8def9c50187d1c482db3dd3cdbbb524fefba3d30caaa98bf10a8de68bd309e8acc3f903afa283f103a2e496d30282e19bf775cf8cd953000501ab019aaef303000901ab01ccf4b503000601ab01b0f17290f92685d3228cab16e9e50ab08b06e8ef03bad917000601ab019f22811f0cd306001a01ab01ae0102000001070081000cd52bfb098607b6d0eceedb03b08dbd8fb50283a1d7efd30187e6fda28d3dddada6e32584e7fdd50caca2d4c70a8fb2d5d509e9f397ff03afe69cc703a3a6b2d502838a919175e1d99f54000501a701a0c8b503000901a701cde5e303000501a7018fc7c772a2ff268bd5228cab16edb30ab1dd06e8ef03bb9f18000601a701a922811f0cd506001a01a701ab010005048e010cdb2c81098607ba939f81f503b1da99ddfb02849cc2d1fd0188a7a980a33dfacce8ed2596ae8bdb0cb28faec90a9498b3db09eec7949103b1b2e6c903a4ed86db028484f0df7699bef14a000501a401b394fb03000901a401d0b9ed03000601a4018bc972d991269ddb228cab16f89d0ab6d306e8ef03bcf117000601a401c722811f0cdb06001a01a401a5010100000d9b02000ce52c8b098603b4afb48bc50285e99fa0c3018992c79d9d3eabac81d325b3cdcde50cbbef99f70a9c97a5e509f6a8b8af03b487e1f703a7b892e50285d1bae176f6bdcf4b88adef27d294c555000901c301d4f0d303000501c30190fcf773b3af26bbe5228cab178aa30abeed06e8ef03bfcf18000501c3013ff922811e0ce507001a01c3019a01020000153312060f020201012a020208080d01100000001e0612350e020201101a050501110102102a000a019c010cf92c9f0986018ae983d7913f8ceab39f25ee8cd1f90ccfaef0d30aac9589f90a85eb80eb03b9b1d8d303acceaaf90288eacee578b0bb8b4b88adef289093d914bcbb870adccfd905ddde9f02f6ad810192dfd37ce4ab26f7f9228cab17aeaf0e98a506e8ef03c58b01ee877cd940dd22811c0cf90bab0b810983038101e701a5694d372321150f0b07050301130d850101019200330101000100
      (by decide) ⟨783, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1409component_01Block58 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1409,1,true⟩,⟨1451,1,true⟩],1471,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1409component_01Block57 (.nil))
      27 2484 0x141b140509060405141e16010c0000000504180118100557170d18310c1d000b07d301bf2ae5098621d9a9a3c995149bff95abf30998ae95ab9d06ded5878ed103888fb1e3df01eba2ead5b97b9eb7efe7388299b2e921ce8f9ebf0b9a858a950997c3a6bf08f5bff8bd0387ebe29502fcbffdbf01eb8dbaf36aeeec9d4eaf93d123cfcedf15afe2b90b9982e7058bafe90386e9bf0182a3957ec0bf67d9bd22c8bf228cab14ded909b6d706f4f303929d01f1ab798b39bb2183230bbf019a001a01be01f901000502f901e902000bc92aef098621f6d2c5bec314adcb908bf509a0ade4b3fb06e4c3dad9a7038ae4cc91a901ecefc7a3ff7c89d68ce138b2f8cbcf21ebaee0c90ba3e4f5c3099fc298c908fda19cdb038ac0ddc302ff8b89c901ecda84f56bcbeafb4ef3aca723eecea915c2aeff0ba2e1e1058fe6cf0389bdc9018394c37faec968b3db22e6c9228cab14f0df09bef106faf50394fb01f2fd7cd939ed2183230bc9019e001a01bb01e801000602f301cb2af1098621fcc199899914b18dc29f8f09a1fac182c106e5d9ebb585038ba8eb80eb01ed98c09a8d7c9f8fac9338bcd8b6fd21f19bbacb0ba5debe9909a18ee2cb08fee7f0e1038b84f69902ffcda5cb01ed82fa8f6bdeb7c14f80fe8523f4e7eb15c68b8d0ba4db930590d7fd038a81cb0183ab997fc4cb68c5e122eccb228cab14f4ad09c0c306fc8f0395c101f3a77cd939f72183230bcb019a001a01b801e501000507f001df02000bcf2af5098614b892a6c5c309a593fa9fcd06e8868cecc1038cb1a8dfef01edeab286a97cca81eaf738d0988dd921fcf4eecf0ba9d1cfc509a4a7f6cf0981f598ed038c8da7c50380d1ddcf01edd4e4c36c83d0cd4f9ca1c124819aef15cdc3a90ba8cdf70592bad9038b89cf0183d8c57ff0cf68e9ed22f8cf228cab14fbc909c3e706fec30396cd01f3fb7cd93a8b2183220bcf0198001a01b701de01000509ad010bd12af7098614bbd4d8d8dd09a6e0d6ee9306e99c9dc89f038cf5c7cfb101ee93aafcb77cdfbb8aa938d9f7f9872282e1c8d10babcb989b09a5f4c0d10983bbecf3038cd1c09b038193f9d101edfdd9dd51000601e701a9f39f2487b4b115d19fb70baac7a90f000501e7018bcdd10183ef9b018086d168fbf322fed1228cab14ff9709c5b906ffdd03979301f4a57cd93a952183220bd12c001a01e701db01010000410403141208081d0402020202191208160112000000030302301701540f12031b13010d030a2b000c01e301d52afb098614c2d9bcff9109a9fa908b9f06ebc8beffdb038dfe85aeb501eee59ce8d37d8aadc98d38edb7cfe3228ebafcd50bafbea9c709a98dd4d50986c994ff038dd9f1c7038298b1d501eecfc49150000601e301c596db2493e7b515d8d7d30baeba8d0f000501e3018cd5d501849cc70180b2d5699fff238ad5228cab1586b309c8dd07829103989f01f4f97cd93aa92183220bd52c001a01e301d50101000007041a2e057601310903010703020e00000009131121121a02100a130202030f05031028000a0bd4010bdb2b81098614cda0d3b8df09aee0a5f6f106ef8af192f5038fcae1fcfb01efe087cafd7dcad9a7a3398ad791ed22a0818adb0bb5ab83c909adf3b2db098b9d9191038fa6bbc90383df85db01efcaa3df51000501b7014fee8bf524a6b3fb15e3ebfd0bb4a6a310000501b7018ea1db0184e0c90180f4db69d691239cdb228cab15919d09cdd30785df0399f101f5f77cd93ac72183220bdb2c001a01b701cb01000505e4010be72b8d098614e2af80abfb09b8acd1ce9506f68fd5b9a90392e49b9a8701f1d5dd8fd17ecbb0e3cf39c596968122c38da6e70bc184b7cd09b7beeee70994c589b50392bfcfcd0386ecade701f1bfe2fb51000501ba0150bff6a924cbcd8715fa94d10bbffecf10000501ba0191b9e70185e8cd0181f8e76ac2b523c0e7228cab15a6f10e98a5078cfb039d9501f7f37cd93b832281220be72c001a01ba01b9010100000ea902000bf32b99098614f7bdad9f9709c1f8fda5b906fd94b9dfdd0395fdd4b79301f3cbb2d4a57fcc889ffb39ffd59a9522e699c2f30bccddebd109c18aaaf3099ded81d90395d8e3d10389f9d5f301f3b5a2975a000601bb0191e0dd24f0e6931690bda50bcbd6fb0f000501bb0194d1f30186f0d10182fcf36baed923e4f3228cab15bcc50e98a507949703a0b901f9ef7cd93bbf2281220bf32c001a01bb01a8010200000e9d02000bfb2ba109861585c6f5ebff09c8abefdfd10781ecfcced503988ecff59b01f4ef96acdd0180a1ed9dc33aa6d4c7cd22fdccaafb0bd4c48ea909c7bcd2fb09a487d1f10397e9c6a9038c82c5fb01f4d8f6ff5b000501b80151c8a7d52589cc9b169faddd0bd3bcc310000501b80196e1fb0187cba90183d4fb6bf6f123fcfb228cab15cafd0e98a50798ff03a2d101fb977cd93be72281220bfb2c001a01b8019c01000505ea010c872bad0986159ad5a2df9b09d1f89bb6f50788f1e0f589039ba88992a701f6e4ebf1b10181a2c4d9ef3ae193cbe123a0d8c7870be09dc2ad09d1888f8709adafca95039b82daad038f8fee8701f6ceb69b52000601b8019a928925aee5a716b5d6b10bdf94ef0f000501b80199fa870188d3ad0184d9876ce39524a187228cab15e0d10e98a507a09b03a5f501fd937cd93ca32281220c872c001a01b8018b01010000000c8d2bb3098615a59cb998e909d6deb1a2c7078cb49388a3039cf4e5e0ed01f7dfd6d3db0181e2f0b8853afeb38deb23b29ed58d0be68a9caf09d5eded8d09b283c6a7039ccfa4af0390d6c28d01f7c995e958000601bb01c387a325c1b1ed16c0eadb0be581850f000501bb019bc68d018997af01859b8d6d99a724b38d228cab15ebbb09f6d506e8ef03a7c720000601bb01c12281220c8d06001901bb010e83010100000dff02000c912bb7098615aca19dbf9d09d9f7eabfd3078ee0b4bfdf039dfda3bff101f8b1c8bff701828de2f6e93b91f2e4c723bdf889910be9fdaddb09d987819109b590eeb3039dd7d5db0391dafa9101f89b809d5c000501bf0152deaadf25cde4f116c8a2f70be8f3e910000501bf019cce910189c4db0185c7916dbdb324bf91228cab15f2d709f9f906e8ef03a8d320000601bf01d52281220c9106001a01bf01fe01020000010700810df702000c972bbd098615b6e8b3f8eb09dede80aba50792a2e6d2f9039fca808eb701f9acb3a2a10182ce8ed4ff3baf92a6d123cfbe97970befea87dd09ddecdf9709b9e4eac5039fa49fdd0393a1ce9701f995dfeb01a0edabb753879ff925e0b1b716d3b7a10beedfff06e9bead039e9a97018a88dd018689976df3c524d197228cab15fdc109feef06e8ef03aaa501ee877cd93cf32281220c970bab0b810983038101e701a5694d372321150f0b07050301130df6010201c200350101000100
      (by decide) ⟨735, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1409component_01Block59 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1409,1,true⟩,⟨1451,2,true⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 191 0xe8d020005060185020100000e810700052101f90218014206090206020101111d020f0b0210050df7020300000ded1c00050601e90100050601df0100050601d90100050601c90100050601c50100053601bd02081708181775032716010b010c0f00051c01bb021811110e0e08020c07010101012f01010510030114050200000db71d00050601af0100050601ad0100050601a701000506019b020100000d87021d0202320117010b060101021609140d0b011205021d00450101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1409component_01Block60 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1409,2,true⟩,⟨1451,1,true⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 198 0xe8d020005060185020100000e810700052101f9020613011602182b021b0724020101010110050df7020300000ded1c00050601e90100050601df0100050601d90100050601c90100050601c50100053a01bd021907180a0d01180d020206310907010402021400061a01bb0275020114040b0d041411040201240903091012050200000db71b00050601af0100050601ad0100050601a701000506019d020100000d8702290402011301040b0d180d04030201010414180907091605022100450101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1409component_01Block61 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1409,1,true⟩,⟨1451,1,false⟩],1453,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1409component_01Block58 (.cons rankEight1155Head1409component_01Block59 (.nil)))
      24 567 0xf9b020100000f8f020303020102020119151b60110510041a11010a01141e00051201fb021a041b1b121e240e11060a0d00052c01eb0100050601e70100050601e10100050601dd0100053801d7021503111e0f1f0b28031401010c0f00051e01cd021508041b26090d060a000502b30118110501010d06020416050200000ebb1000050601a9020100000e9f020109002001010c03b9010f9902000bad2ad3098621a4c5b3a98f13fca9d1ff890989fbd3e8a706d48df0d5830383a99bf88d01e8b2aaaebb79ddb4d5a537aabaeccb2199bcf4ad0b88befc8f0989928cad08e7c48487038386848f02f7ec81ad01e89d9c8969c7bba74db4b4832397e98d158ea5bb0b87bea50583b3cb038285ad0180d78f7cfaad66b7872292ad228cab14be9b09a7f506ea89038da701eeb1798b38e12183230bad019f001a01f10198010200001a050325330304010217011304010d010704120000000e2203151003010101022c06010905010201010101011632000a01c2010bb32ad9098621b691ae89911486f0e8b8d7098ee1e9d3f906d7d0a2e89d0384f5f8c6d301e9ad9590e57a9de0b3bb37c7daaed521ab8382b30b8eabd691098df7eab308ec9880990384d2ce9102f9b2d5b301e997fbd769ffa0f94ddda99d23aab5d31599b9e50b8daabb058687d50383d1b301819b917dbcb366ed9922a4b3228cab14c98509aceb06edd7038ef901efaf798b38ff2183230bb30bab0b810983038101e701a5694d372321150f0b07050301130f8d010101b8000b0101000100
      (by decide) ⟨726, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1409component_01Block62 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1409,1,false⟩,⟨1451,1,false⟩],1453,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1409component_01Block61 (.cons rankEight1155Head1409component_01Block60 (.nil)))
      24 161 0xf9b020100000f8f021504020225081e11020203161107010a0808121c00051601fb02480a05090a25011602170a0e01010e1100053601eb0100050601e70100050601e10100050601dd0100054201d70204010101011813050a6c12010302010129050b0707021800061e01cd0204020201010117010a020c1611020202030a26090f0116050200000ebb1f00050601a9020100000e9f020109002d0101000100
      (by decide) ⟨726, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1409component_01Block63 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1409,1,true⟩,⟨1447,1,true⟩],1561,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 2280 0xdf302000c9f2bc1098615bda596c9ef09e1d6dbdbe10794b787c3a503a0c7c99ecb01f9f7df92ad0182f5ca9bf33bc18abb9d23da9ff0ab0bf3b5a5b909e0e598ab09bfffbadd03a0a1ddb90395aabe9f01f9e184ef56000601b201a0aca525ebe5cb16daa3ad0bf2aaf30f000501b2019f97ab018ab2b90186e19f6ebbdd24e99f2280a7168bf90a85b706e6bb03acbd20000601b2019b21f5220c9f06001a01b201f201000607b201a32bc5098609e4ef84bbdd0796e2bf819103a1cfd6e99f01fac9b48bf90183a0adc9a73bd4c3a1a923e5f593ff0bf7a786d509e3fd9bff09c38ce2e903a1a9ded50396aef6a301fab2d2b34b000601b201bbc69125f8949f16e1d8f90bf69ca70f000501b201a09eff018adfd501878da36edfe924f5a32280a71693950a88db06e6bb03adc920000601b201af21f5210ca306001a01b201ed01000607ad01ab2bcd098609eb9fd5fbd5079bb9adfce903a3dff1fec701fbecddff910183f5f4a48f3bfbb4edc123fd9fdba70bff8ac98d09eaada3a709c9a7b38103a3b9e18d0398b7e6ab01fbd5edbb4b000501b90153f1f9e92690f1c716f0c4910bfdff8f10000501b901a2aea7018bba8d0187e5ab6fa881258dab2280a716a1cd0a8fa306e6bb03afe120000601b901d721f5210cab06001a01b901e301000907a201df02000caf2bd1098609eeb7fedbd1079de4e5bad503a4e7ffc99b01fcbeb2f8dd0184a0d7d1c33c8eedd3cd2488f4fefb0c82fcaaa909edc5a6fb09ccb4db8d03a4c1e2a90399bc9eaf01fca7baff4f000601e0018d93d5269da09b16f7f9dd0c81f0c30f000501e001a3b5fb018be7a9018891af6fcc8d2599af2280a716a8e90a92c706e6bb03b0ed20000501e0013deb21f5210caf07001a01e001de01020000190301190f09270102010301012e020f090112000000080d040131301b11020e090201010e2a000a0df2010cbd2bdf098609f9cd8dabc307a5fce7d38f03a8c4af8ec101fedc9ca2a70185b6b3b0b93cd2f4b8f724b1dfbbe10c90cabecb09f8d9b3e109d7a3a7b703a89de6cb039d8be2bd01fec58aad4c000501b50154ecae8f26c8c3c11791f5a70c8fbdb910000501b501a790e1018d85cb0189abbd70cab725c3bd2280a716c28b0a9e8506e6bb03b4d720000601b501b121f5210cbd06001a01b501cd010005088501c902000cc12be3098609fce5b68bbf07a8a89f90fb03a9ccbcd99501ffadf19bf30185e196dded3ce6ad9f8324bdb4dfb50c94bc9fe709fbf1b7b509dab0cfc303a9a5e7e7039e909ac101ff96d7f101a0b4caa35587c7fb26d4f2951799aaf30c93aeed06e78a9103a898b5018db2e70189d7c170eec325cfc12280a716c9a70aa1a906e6bb03b5e30189000601ad01c521f5210cc106001a01ad01c8010006048201c72be909860a81c9f39bb907abe9b2addd03ab98d189930280a8b0d2a50186a1abe1fb3d83c2b89524cef4d4f30c9aa6f1d10a80d5bcf309df84cbd503aaf1e9d1039fd6eec70280918c9774b6a8b94f000501a701e7b89303000901a701c5d19503000501a7018df6d171a4d525e1c72280a716d4910aa69f12000501a701b501000601a701e321f5200cc706001a01a701c101000603fc01c92beb098607acff8e8cd303abdcd7eebd0280d19b8f8b0186b6ddb8d53d8d9eeb9b24d4dfa6dd0c9c9fe29f0a82a1bedd09e0cb9fdb03abb5ea9f03a0998ac90280b9f2f974c8eeb749000501ae01edcfbd03000901ae01c6c29b03000601ae018d9f71b6db25e7c92280a716d7df0aa7f106e6bb03b7fb17000501ae013eed21f51f0cc907001a01ae01bf010103000705a601bb02000ccd2bef098607afaac5cabf03ace4e5b9910281a2f088d70186e1c0e6893da0d7d1a724e0b4cab10ca091c3bb0a85b9c2b109e3d8c7e703acbdebbb03a19dc2cd02818bc0bd74edfab34aedefbb26f9fe9155000901a701c8a4a703000601a701babb71dae725f3cd2280a716defb0aab9506e6bb03b98717000601a7018121f51f0ccd06001a01a701ba01000605a001d32bf5098607b2ebd8e7a103aeb0f9e98f02829dafbf890187a1d5ea973dbdeceab924f1f4bfef0ca5fc95a50a8a9dc7ef09e8acc3f903ae89eda503a2e496d3028285f4e375a5ccad49000501a7018cc48f03000901a701caf7b903000501a7018efea57290f92685d32280a716e9e50ab08b06e6bb03bad918000601a7019f21f51f0cd306001a01a701b301010000000cd52bf7098607b481b4c69703aef580ceb90282c699fbef0187b787c0f13dc7c99dbf24f7df91d90ca7f585f30a8be9c9d909e9f397ff03aecdedf303a3a6b2d50282aedbc575b892ab50000501aa0192dbb903000901aa01cbe8bf03000601aa0194f372a2ff268bd52280a716edb30ab1dd06e6bb03bb9f17000601aa01a921f51f0cd506001a01aa01b1010100000dab02000cdb2bfd098607b7c2c7e2f903b0c194feb70283c0d9b2a10187f79cc4ff3de4deb6d125899f87970caddfd7dd0a90cdcf9709eec7949103b099efdd03a4ed86db0283a98feb75efe4a553000501a801a5a1b703000901a801cebbd103000501a8018fd8dd72d991269ddb2280a716f89d0ab6d306e6bb03bcf118000601a801c721f51f0cdb06001a01a801aa01020000010700810da102000ce52c87098603b395b6f98902858cede29f0188e294f6c13e95acb5ef25a6b4a0a90cb7bc8ae30a98c9d8a909f6a8b8af03b2edf2e303a7b892e50284f591d576ccc29b4aedefbb27c49689590009019501d2f0ef03000501950190c9e373b3af26bbe52280a7178aa30abeed06e6bb03bfcf1800050195013ff921f51e0ce507001a019501a001020000000cf92c9b0986018ab885d9c53ef6c8b4ab25e0ded2cd0ccaf4f0ef0aa8c1eacd0a85eb80eb03b895f8ef03acceaaf902888d95a97885fe874aedefbb2881ffad14b59eb30ad8ebad05dbdbab02f5a8f50192abef7cb8a726f7f92280a717aeaf0e98a506e6bb03c58b01edb37cad40dd21f51c0cf90ba70b810983038101e701a5694d372321150f0b07050301130d8b0101000003010101130515030f0633430517012d010101ac000618010201013018130102021811020202011203020101141500091e010d85020401100c13010e01111907010c050d8302031500390101000100
      (by decide) ⟨780, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1409component_01Block64 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1409,1,true⟩,⟨1447,1,true⟩],1455,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1409component_01Block63 (.nil))
      30 2612 0xbb32ad5098621aaabe3b3c513ffe788b8c3098bc68fbccd06d5a2adbdc10383ecdabeef01e8dae9bfa979f2cfd1f737b48cf6d9219fa1adcf0b8ab5e4c5098adcb5cf08ec9880990383c9bcc502f9b2d5b301e8c5d7c369d9edcd4dc1f2c1239df9ef1591fca90b89b4f70584a3d90382c8cf0180edc57dbcb366ed9922a4b32280a714c98509aceb06edd7038ef901efaf798b38ff2183230bb3019c001a01be0195010100000f8102000bbf2ae1098621cdb7a3d3991494edfbe58f09958f89dcc106dca4d3f785038785839eeb01eacfe8ac8d7af2f9da9337eeb7a8fd21c2a198cb0b968b88990994a4c0cb08f5bff8bd0386e1c09902fcbffdbf01eabac08f6ac991c14e93c08523c385eb15a89d8d0b9589930589c9fd0385dfcb0181f5997ec0bf67d9bd22c8bf2280a714ded909b6d706f4f303929d01f1ab798b39bb2183230bbf01a4001901bb010f8002000602fd01c92aeb098621ead699989f14a6b3dbf4f9099d8befccb706e2919ed1d30389d9a599bd01ec9bfcdc8b7bddf28bd5389f85a89b21dfb6b1dd0b9fe7bb9f099ca0c9dd08fda19cdb0389b5c39f02ff8b89c901ec86c1f96ba5efb74ed7c0d323e1fabd15bae38b0b9ee4d5058dff9b0388b2dd0182e69f7faec968b3db22e6c92280a714f0df09bef106faf50394fb01f2fd7cad39ed2183230bc9019a001a01c201ef01010300070bda01ed02000bcb2aed098621f0c2e3f2ed14a9f4ef91db099ed883fcb506e3a6fab0c9038a9dabfee701ecc4e798f17bf3a3e2af38a8e1dba121e5a183c70ba1e0abed099deccbc708fee7f0e10389f9c3ed02ffcda5cb01ecafa8db6bb8b5b54ee58dc923e891e715bebdf10ba0ddaf058ef0a10388f6c70182fced7fc4cb68c5e122eccb2280a714f4ad09c0c306fc8f0395c101f3a77cad39f72183230bcb019e001a01bc01ec01000510bd010bcf2af1098621fc9bf9a88914b0f795cb9f09a1f0acdcb106e5d2b1eeb5038ba5b9c9bb01ed96bc92bd7c9e878fe338bc9ac1ad21f0f6a79b0ba5d28d8909a184cf9b0981f598ed038b81c5890380d1ddcf01ed80f69f57000601b90180a7b523f4c0bb15c5f3bd0ba4cee30f000501b90189fe9b0183aa897ff0cf68e9ed22f8cf2280a714fbc909c3e706fec30396cd01f3fb7cad3a8b2183230bcf2b001a01ba01e50100050c8701e302000bd12af3098614b4b8a8e88109a3bcc18caf06e6e88dcdab038be9c0aee501edbfa6cfa37cb3b8e6bd38c5f6f4b321f6e0f9850ba7cafdd709a2d0d1850983bbecf3038bc5c5d7038193f9d101eda9dd8154000601ba018df4ab23fad7e515c9cea30ba6c7bd0f000501ba018ac2850183c0d7018086d168fbf322fed12280a714ff9709c5b906ffdd03979301f4a57cad3a952183220bd12c001a01ba01e201000501ba01dd02000bd52af7098614bbbacfa1c509a6d4e9ecab06e993c58b97038cf1cdf9b901ee90fbc8ef7cde9c93f138d9afdabf2282b69cd90babbcdef309a5e8d4d90986c994ff038ccdc6f3038298b1d501edfbaac554000601ba01a98e97248786b915d183ef0baab8f10f000501ba018bc9d90183edf30180b2d5699fff238ad52280a71586b309c8dd07829103989f01f4f97cad3aa92183220bd52c001a01ba01dc01000501ba01d302000bdb2afd098614c5fe88f7eb09abb9a6fca506ecd4d8a7f9038ebde2a9b701ef8bbaffa17d9eb197ff38f6c4f3d12293f692970bb1a7b0dd09aaccda97098b9d9191038e99c8dd0383df85db01eef5deeb54000501ba014fd1f4f92499ccb715dc94a10bb0a2ff10000501ba018d95970184b1dd0180f4db69d691239cdb2280a715919d09cdd30785df0399f101f5f77cad3ac721f5220bdb2c001a01ba01d201000501ba01c102000be72b89098614db84fca4b709b582a19c9906f3d6fee1bd0391d68b89b301f180b9ec857e9edba09b39b0efa5f522b6f5fd930bbcfcd4b109b494e5930994c589b50391b1ccb10386ecade701f0eac7b754000601ba01a3c2bd24bed8b315f2b5850bbbf79b0f000501ba0190ac930185b9b10181f8e76ac2b523c0e72280a715a6f10e98a5078cfb039d9501f7f37cad3b8321f5220be72c001a01ba01c001000501ba01af02000bf32b95098614f08befd18309becb9bbc8d06fad9a59b810394eeb3e9af01f2f5b8d8e97f9f85a8b739eb99d89922d9f5e88f0bc8d1f88509bddcf08f099ded81d90394c9d0850389f9d5f301f2dfb08354000501ba0150f5908124e3e4af1688d5e90bc7cbb710000501ba0193c38f0186c1850182fcf36baed923e4f32280a715bcc50e98a507949703a0b901f9ef7cad3bbf21f5220bf32c001a01ba01ae010200000ea302000bfb2b9d098614fe90bcc48b09c4fbecfc8506ffb09496d90396fecefed701f498e2cc817ff4cc839f3a928ba4b122f1a0afb70bd0b5babd09c48cf7b709a487d1f10396d9d2bd038c82c5fb01f482cb8b5a000601bf01abc3d924fcc1d71697c1810bcfae9f0f000501bf0195d2b701879bbd0183d4fb6bf6f123fcfb2280a715cafd0e98a50798ff03a2d101fb977cad3be721f5220bfb2c001a01bf01a201000804e6010e9302000c872ba90986159397aff0d709cec4e79bf90786b2bad09d039a96f7ded301f68de1b8e50180f4f68bbb3accb5d6d52394a09ab30bdc8ade9109cdd582b309adafca950399f1d691038f8fee8701f5f7b3d756000501ec0151fd919d25a1cdd316ade1e50bdb82bb10000501ec0198e9b30188a3910184d9876ce39524a1872280a715e0d109f1df06e6bb03a5f520000601ec01a321f5220c8706001a01ec0192010200004106000510010126082d1d230101040101020101010116000000200213020401181817011818070d04011025000a04b9010c8d2baf0986159ddae9c6fd09d3a9a4abf30789f3cdecff039be38c8ed101f788a0ef970181b58b8fc93ae9caefe723a5e08ff10be1f5affb09d2b987f109b283c6a7039bbdd7fb0390d6c28d01f6f1e7fd52000601bb01a5f7ff25b493d116b8f2970be0ecc90f000501bb019ab4f10188e6fb01859b8d6d99a724b38d2280a715ebbb09f6d506e6bb03a7c720000601bb01c121f5220c8d06001a01bb0189010100000e8502000c912bb3098615a4dd9080c109d6c1cd8bef078c9f85aaeb039ceb99d9a501f7d9f5e8e30181dfeebcfd3afd83d5f323b1b5b3c50be5e7919709d5d18bc509b590eeb3039cc5d9970391dafa9101f7c3b5c15b000601bf01c191eb25c0c2a516c0a7e30be4ddfd0f000501bf019bbcc5018994970185c7916dbdb324bf912280a715f2d709f9f906e6bb03a8d320000601bf01d521f5220c9106001901bf010e8401020000010700810dfd02000c972bb9098615afa0c9d6e709dba68a9be9078fe098c7cd039eb7ae89a301f8d4b59f950182a083c18b3b9a98ef8523c2f5a9830bebd1e38109dab5918309b9e4eac5039e91db810393a1ce9701f8bde9e701a0b4caa352e9f8cd25d388a316cbb8950beac88b06e78a91039d88830189d881018689976df3c524d1972280a715fdc109feef06e6bb03aaa501edb37cad3cf321f5220c970ba70b810983038101e701a5694d372321150f0b07050301130dfc010201c300390101000100
      (by decide) ⟨727, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1409component_01Block65 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1409,1,true⟩,⟨1447,2,true⟩],1545,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 201 0xe8b021508050101090f1817011301010101011519010e0b0116050200000e872000052301ff02640f0202011602181816010118151901010112050dfd020300000df31e00050601ef0100050601e50100050601df0100052201cf02090804171c1809060204022c020309060204030114050200000dc91d00050601c30100050601c10100050601bb0100050601b50100050601b30100050601ad0100050601a101000506018d020100000d87021d02011903042c0906020730090804041005021b00450101000100
      (by decide) ⟨772, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1409component_01Block66 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1409,2,true⟩,⟨1447,1,true⟩],1545,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 208 0xe8b020d042f01010615140601181809020b031300054d010e870200051d01ff021501030f381c220c010f0a010c050dfd1200055d01f30100050601ef0100050601e50100050601df0100051e01cf020b0304193613010103111f130301010110050200000dc91900050601c30100050601c10100052101bd02290403110106710303012d030b05080110050dbb020300000db51c00050601b30100050601ad0100050601a101000506018d020100000d870201051802052808182e01010b0204020203011205021d00450101000100
      (by decide) ⟨772, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1409component_01Block67 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1409,1,true⟩,⟨1447,1,false⟩],1449,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1409component_01Block64 (.cons rankEight1155Head1409component_01Block65 (.nil)))
      28 515 0xfa50200052201a10202030201011818090e6f030501191205010c010c14050200000f97020100000f832300050601f10100050601ed0100050601e70100050601e50100050601dd0100050601d50100050601c10100050601b10100050601a5020100000e93020109002b01010b01e901ab2acd09862192f9b8c98d13f1e2bbc5bb098595bdfcd506d0cbbec1e90381dcbfa9c701e7b7bfcc91799d88f78f378d9baac12187f6e6a70b82d2a28d0984acaea708e5fdb0810381b9ba8d02f7a9e5ab01e7a2bcbb698fd5d54d8bbee923859cc7158391910b81d28f0580dfc10380b9a70180938d7ce4ab66a581228cab2280a714bacd09a6a306e8ef038ce101ee87798b38d72183230bab019a001a01e901a3010100001f0526060416020f0402012f030c010c100000000f0d0301010216320f06341003010203102a000a01c2010bad2acf09862198e683a3db13f5a3cee29d0986e1d2acd306d1e19aa0df0382a0c68ef101e7e0aa88f779b2bacde93796f7ddc7218de1b8910b84cb92db0985f8b09108e7c484870381fdbadb02f7ec81ad01e7cba39d69a29bd34d998bdf238bb3f11586ebf70b83cae90581d0c70380fd910180a9db7cfaad66b7872292ad2280a714be9b09a7f506ea89038da701eeb1798b38e12183230bad0ba70b810983038101e701a5694d372321150f0b07050301130f9f010101b800090101000100
      (by decide) ⟨724, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1409component_01Block68 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1409,1,false⟩,⟨1447,1,false⟩],1449,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1409component_01Block67 (.cons rankEight1155Head1409component_01Block66 (.nil)))
      28 135 0xfa50200051e01a1020e05021f0610022f010e0a170a07080110050200000f97020100000f831f00050601f10100052701ef021302010101121e1811050101250406010f040202010116050eed020300000ee72200050601e50100050601dd0100050601d50100050601c10100050601b10100050601a5020100000e9302010900350101000100
      (by decide) ⟨724, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1409component_01Block69 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1409,1,true⟩,⟨1439,1,true⟩],1567,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      31 2400 0xdff02000c9f2bb9098615ae8bcad2a709dae2adc8a9078faec3c68d039ea0e4c2e301f8c6efc1d5018298f7aecb3b96fc89c523c0fdd2c30beaff9bc109d9f1bac309bfffbadd039dfb93c10395aabe9f01f8b0a5a756000501b80152e5b78d25d181e316ca9ad50be9f5cb10000501b8019cf1c30189d0c10186e19f6ebbdd24e99f21e89f168bf90a85b706e1d303acbd20000601b8019b21dd220c9f06001a01b801fe0100060bd501a32bbd098615b588f5b28b09ddf8b5ae850791d8a790d9039fa891e4d701f9988ad6810182c3bcb99f3baaa78eb123cccad5b70beeee9cbd09dd879db709c38ce2e9039f82b4bd0396aef6a301f981b98b51000601b20180bdd925dda7d716d1cb810bede49f0f000501b2019df8b70189fdbd01878da36edfe924f5a321e89f1693950a88db06e1d303adc920000601b201af21dd220ca306001a01b201f90100060fbf01ab2bc5098609e4a4c4f9bd0796abeea5f103a1b6eca8bf01fabac0fed9018398c6cec73bd0fd988923e3e4db9f0bf6cc9eb509e3b2e39f09c9a7b38103a190f6b50398b7e6ab01faa3e0d34b000601b501b6caf125f5f3bf16e0abd90bf5c1c70f000501b501a0869f018ad7b50187e5ab6fa881258dab21e89f16a1cd0a8fa306e1d303afe120000601b501d721dd210cab06001a01b501ef010005068b01eb02000caf2bc9098609e7baccdf990798d5d1f0bd03a2be99cab301fb8bdc93850183c38bd99b3be4a89cf523efb1de930bfabb9fb109e6c8c69309ccb4db8d03a29897b10399bc9eaf01faf4f4b74f000501cb0153d1d1bd268299b316e7dc850bf9b09b10000501cb01a18d93018b84b1018891af6fcc8d2599af21e89f16a8e90a92c706e1d303b0ed20000501cb013deb21dd210caf07001a01cb01ea0102000002011503160821040428090c0b020e1400070391010dd902000cbd2bd7098609f2c7e8839b07a0e7eeb5c703a697f8818901fda7fb9a9f0184d7fdbec13ca7feedef2497ffa8a90c87ffe2e309f1d4e0a909d7a3a7b703a5f1cae3039d8be2bd01fd90f9d5019fc387fb54b0a8c726ad9e891781c59f0c86f3c106e2a1d903a4e5a9018ca1e30189abbd70cab725c3bd21e89f16c28b0a9e8506e1d303b4d7018a000601b001b121dd210cbd06001a01b001d801000504bb01d502000cc12bdb098609f5ddefe8f707a391d2809303a79fa5a2fd01fdf996aecb018582c2c9953cbba9f2db24a3ccab9d0c8beee3df09f4eac39d09dab0cfc303a6f8ebdf039e909ac101fde28db973accbf753000501db01b9c3fd03000901db01bf89db03000501db018ccedf70eec325cfc121e89f16c9a70aa1a906e1d303b5e318000601db01c521dd200cc106001a01db01d40102000006112b20120301010117100411080104100000000603020128070108701502012f011801102a000a0bf8010cc72be1098609fabefbc1c107a6d0a7b08503a8eaa995eb01fef2ff8d8d0185c2aa99933cd8aab9fd24b4ffefcb0c91d5a59909f9cb97cb09df84cbd503a8c3dd99039fd6eec701fedbeb8f73e3f6c150000501b001cbfceb03000901b001c1dafd03000601b001929971a4d525e1c721e89f16d4910aa69f11000501b001b501000601b001e321dd200cc706001a01b001cd010005048701cb02000cc92be3098609fc89ffb4af07a7e59995ab03a9adffe6e501ff9bccd7a30185d7ccdebd3ce1fffcb324bae6b1850c93cce5d709fb96898509e0cb9fdb03a987add703a0998ac901ff84b58173f6afaf53000501b001d28fe503000901b001c2cbb303000601b001a8d771b6db25e7c921e89f16d7df0aa7f106e1d303b7fb17000501b0013eed21dd200cc907001a01b001ca010005048101c702000ccd2be7098609ffa0879a8b07aa8efcdff703aab5ad88d901ffece7ebcf01868291e9913cf5ab819f24c6b3b3f90c97bbe6d309feabebf909e3d8c7e703aa8eced303a19dc2cd01ffd5c8e5749ba18b53000501a701deb5d903000901a701c4ac9f03000501a7018dd5d371dae725f3cd21e89f16defb0aab9506e1d303b98718000601a7018121dd200ccd06001a01a701c601000603fb01d32bed098607adcdd28fe903ac80b0fbc70280e6d0ca910186c1f9b98f3d92abc8c124d7e6f8a70c9da2a88d0a838cc0a709e8acc3f903abd9c08d03a2e496d30280cfa6bb74d2cbd549000501aa01f0eec703000901aa01c6fdc103000601aa01998d7290f92685d321e89f16e9e50ab08b06e1d303bad917000601aa019f21dd1f0cd306001a01aa01bf01000506ab01bd02000cd52bef098607aee2c3f58f03acc487ccc102818f9e94a70186d79bfeb93d9c818af724ddcdb9e10c9f99e8cb0a84d7b1e109e9f397ff03ac9d90cb03a3a6b2d50280f7f0ad74e584c34ab8f2d326f781c155000901aa01c7edf703000601aa01afcb72a2ff268bd521e89f16edb30ab1dd06e1d303bb9f17000601aa01a921dd1f0cd506001a01aa01bc010200000db702000cdb2bf5098607b2a199a58103ae8f8bbfaf02828986f2e901879783ceb73db981d29924ef80fe8f0ca580aa850a89b8868f09eec7949103ade8828503a4ed86db0281f1ce83759caf8d53000501a70189baaf03000901a701cabf9903000501a7018ef38572d991269ddb21e89f16f89d0ab6d306e1d303bcf118000601a701c721dd1f0cdb06001a01a701b601020000000ce52bff098607b889d29fbf03b0e1bcd4910283d48ae5d7018881b0a9893de9ad9ea7258c81c5b10caed5ecbb0a91aebdb109f6a8b8af03b0ba94bb03a7b892e50283bcbfbd75f8cbb3500005019b01a89991030009019b01cef1a7030005019b018fe3bb73b3af26bbe521e89f178aa30abeed06e1d303bfcf180005019b013ff921dd1f0ce507001a019b01ab010006019b01f92c9309860286ea92cbb30189d689dead3eca84b6c325c682d3f50cc280f1a70aa19babf50a85eb80eb03b5deb9a703acceaaf90286d2a2b177b183ff3d0005019501e5d6d5030009019501d7d5c303000501950191c4a774e7eb26f7f921e89f17aeaf0acfa106e1d303c58b180006019501dd21dd1d0cf906001a0195019501010000000cff2c990986018a95f1aeab3ee784fde525d7b698a30cc7e7b2e10aa5fc80a30a8abefcfd03b7a9aae103ae94feff0287cc808777e8aec94ab8f2d327f88fc314a6e58b0ad1a2d505daa6e502f3a0dd019287e1759dfd2789ff21e89f17b9990ad49706e1d303c6dd01ec8b7bd540fb21dd1c0cff0b9f0b810983038101e701a5694d372321150f0b07050301130d8f010100000d8b020c010101330b050308260a050201aa003b0101000100
      (by decide) ⟨783, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1409component_01Block70 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1409,1,true⟩,⟨1439,1,true⟩],1461,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1409component_01Block69 (.nil))
      31 2483 0xf8f02000bbf2ad9098621b5d3a3e7a11486cbc8d7c7098ed0f2bf8906d7c3edc7ed0384f0a6958301e9a9e3d9b57a9bfdaeeb37c6f395a521aac58ce30b8e9784a1098de6f4e308f5bff8bd0384ccfca102fcbffdbf01e994cac769fddc894ddc98ed23a9f483159992b50b8d95eb0585fea50383cbe3018199a17ec0bf67d9bd22c8bf21e89f14ded909b6d706f4f303929d01f1ab7bd539bb2183230bbf019f001901bb010f8e02000606a101c92ae3098621d2ddc0cbd7149884f3c7810996c885fdaf06ddaca6c2ab0387c2d7a9e501eaf4e7cca37b86aa89bd37f79ee1b321c7c5d4850b97ecc6d70995ddac8508fda19cdb03879f8ed702ff8b89c901eadfbc816ad9f8af4e9fe9ab23c8d2e515abcba30b96eabd058ab0b303869d85018289d77faec968b3db22e6c921e89f14f0df09bef106faf50394fb01f2fd7bd539ed21dd230bc9019a001a01be01fd01000503a601fb02000bcb2ae5098621d8c5f9c695149bc3c8f6f309989389f09d06dec198a7d1038886adfadf01eb9db596b97b9bcccee73880f4a3e921cdac95bf0b99e487950997a89dbf08fee7f0e10387e2df9502ffcda5cb01eb8885f36aecb19d4eadacd123cee5df15afa3b90b98e1e7058ba0e90386e0bf0182a0957fc4cb68c5e122eccb21e89f14f4ad09c0c306fc8f0395c101f3a77bd539f721dd230bcb019e001a01e801fa0102000022160321040c0f0402031417050d0b01100000001b01030530091e091318050c0c0127000b0f8a010bcf2ae9098621e496ebbb9114a2c0f3d6d7099ba991d5f906e0eafbf29d03898ddb9cd301ebeed0aae57bc691d9bb38949fa8d521d8f998b30b9dd38891099abe80b30981f598ed0388ea80910380d1ddcf01ebd999d757000601bf01c8b39d23db8bd315b6d3e50b9cd0bb0f000501bf0187e7b30182cd917ff0cf68e9ed22f8cf21e89f14fbc909c3e706fec30396cd01f3fb7bd53a8b21dd230bcf2b001a01c001f3010100000ef102000bd12aeb098621e9ffa4b5cf14a5ffc986c9099cf495c8e706e1ffedd7c30389d1b1edcd01ec979df4fb7bdbb49ee5389df4eb8b21dedfd9ed0b9fcac8cf099c88f1ed0983bbecf30389add0cf038193f9d101ec81e3c960000601b701d5f6c323e19ecd15baabfb0b9ec7e50f000501b70188aaed0182e3cf018086d168fbf322fed121e89f14ff9709c5b906ffdd03979301f4a57bd53a9521dd230bd12c001a01b701f00100050aac010bd52aef098614acfcf3e6ad09a08a9daec306e4a9d1a28f038ad8df8fc101ece8b989a77c85f9a9b938b19feff721eaacdce10ba3b9c9cb099f9ed4e10986c994ff038ab4f1cb038298b1d501ecd2f7ad51000501be014ef0fd8f23edc4c115c1dca70ba2b6b910000501be0189b1e1018390cb0180b2d5699fff238ad521e89f1586b309c8dd07829103989f01f4f97bd53aa921dd220bd52c001a01be01e9010103000601be010ee102000bdb2af5098614b7b8f3f68309a4eba9878d06e7e8a6d281038ca3e382af01ede2a1e7e97cc5e0f9b738cea0b79921fbe0a18f0ba9a08b8509a3ffa98f098b9d9191038bffe3850383df85db01edccd58355000601bb0199c78123fffdaf15cce4e90ba89cb70f000501bb018afc8f0183d4850180f4db69d691239cdb21e89f15919d09cdd30785df0399f101f5f77bd53ac721dd220bdb2c001a01bb01e00102000001070081000be72b81098614ccb0f495af09aeadc0b8a106eee5d1b1e5038fb9eae88b01efd5f3a4ed7dc5b099b33988a1c5dd229ec7a9eb0bb4ed8df909adc0d1eb0994c589b5038f95c5f90386ecade701efc090af5b000501b7014feadae524a4ef8b15e2f5ed0bb3e8b310000501b7018e90eb0184daf90181f8e76ac2b523c0e721e89f15a6f10e98a5078cfb039d9501f7f37bd53b8321dd220be72c001a01b701cd01000601b701f32b8d098614e1a8f4b4db09b7efd7e9b506f5e2fc91c90392cff2cde701f1c9c4e1f17ec4ffb9af39c2a2d4a122c1aeb2c70bc0ba90ed09b781fac7099ded81d90392aba8ed0389f9d5f301f1b3cbdb50000601b701bbeec924c9e0e715f986f10bbfb4af0f000501b70191a5c70185e1ed0182fcf36baed923e4f321e89f15bcc50e98a507949703a0b901f9ef7bd53bbf21dd220bf32c001a01b701bb01000507df010bfb2b95098614efa3c9f4a309be9be7b4ed06fab6c3a6e10394decd91cf01f2ebfb8ac97f9a89ced739e8f8ddf922d8c8b8af0bc89892e509bdadc0af09a487d1f10394b9eae5038c82c5fb01f2d5f3a351000501d30150f1fbe124e2accf1687e7c90bc791d710000501d30193b3af0186bbe50183d4fb6bf6f123fcfb21e89f15cafd0e98a50798ff03a2d101fb977bd53be721dd220bfb2c001a01d301af010100000919300c06040101170a0a04011502021016000704d6010e9f02000c872ba1098615849bca93cf09c7ddfee6810781b3ee86c50397f4d4f7ab01f4dfccc7cd018099d8eed33aa2f9ecbd22fbafc18b0bd3e595d909c6eee98b09adafca950397cfcdd9038f8fee8701f4c9aecf56000601bb01c38fc525879eab169df8cd0bd2ddd30f000501bb0196c88b0187c2d90184d9876ce39524a18721e89f15e0d109f1df06e1d303a5f520000601bb01a321dd220c8706001a01bb019e010200000e9702000c8d2ba70986158ed7caa3a509ccbf8abecb0784f2c3b6b70399bfd8ea9901f5d9b5a68f0180d9c0bed13abffab3df238ce385b90bd9cbd79309cbcfbdb909b283c6a703999abf930390d6c28d01f5c38ca55b000501b80151ebd9b72599d79916a9818f0bd8c3d110000501b8019892b90188869301859b8d6d99a724b38d21e89f15ebbb09f6d506e1d303a7c720000601b801c121dd220c8d06001a01b8019601020000000c912bab09861595d4f5838909cfd592a4a707879ca78183039ac7868c8d01f6aad0babb01818485c9a53ad3a5b8cb2398b088ad0bddbad88f09cee5a0ad09b590eeb3039aa1e08f0391dafa9101f694a08958000601e20186e08325a5fd8d16b0b1bb0bdcb2a50f000501e2019999ad0188b38f0185c7916dbdb324bf9121e89f15f2d709f9f906e1d303a8d320000601e201d521dd220c9106001a01e20191010100001f0231190507060202181813031200051201220d08050c2414020218180c07060e0f000a01bf010c972bb1098615a090f592df09d4b69dfcf1078adafcb0f5039c9289fefb01f7a4b998fd0181c3ed99a33af0a5ffed23a9e3ccdb0be3a199c909d3c5f4db09b9e4eac5039becd1c90393a1ce9701f78dfddf019fc387fb52afa9f525b8b5fb16bbb9fd0be298a306e2a1d9039ae3db0188f6c9018689976df3c524d19721e89f15fdc109feef06e1d303aaa501ec8b7bd53cf321dd220c970b9f0b810983038101e701a5694d372321150f0b07050301130e89010101b500370101000100
      (by decide) ⟨730, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1409component_01Block71 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1409,1,true⟩,⟨1439,2,true⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 183 0xe93020100000e8b02020a00051001030201015906012605051e010205010201062c651a050200000e811b00050601fb0100050601f10100050601eb0100052101db02070601180412020e050e080718180c0d10050dd9020300000dd51c00052001cf0202060114040a0e180b08020212180716010212050200000dcd1b00050601c70100050601c10100050601bf0100050601b70100050601ad010005060197010005060191020100000d8d02010900450101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1409component_01Block72 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1409,1,true⟩,⟨1439,2,false⟩],1441,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1409component_01Block71 (.nil))
      31 149 0xfbb0200050601b50100050601b10100050601a5020100000f910700050601ff0100050601fb0100052601f5020e2218180b08010101011f0b0501010b010106020101010118050200000ef32100050601eb0100050601e10100050601cf0100050601bd0100050601b1020100000ea102081c02191006025f0a080601180e1b0810050e9f020300000e99020124003b0101000100
      (by decide) ⟨720, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1409component_01Block73 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1409,2,true⟩,⟨1439,1,true⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 177 0xe93020100000e8b0215040618192401040302010b1f071005030112050200000e812200050601fb0100050601f10100050601eb0100052101db020202020101021b0c0c116517032e1a0110050dd9020300000dd51c00052201cf0204030101012c0514040a090101330b020404030114050200000dcd1d00050601c70100050601c10100050601bf0100050601b70100050601ad010005060197010005060191020100000d8d02010900450101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1409component_01Block74 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1409,2,false⟩,⟨1439,1,false⟩],1441,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1409component_01Block73 (.nil))
      31 162 0xfbb0200050601b50100050601b10100050601a5020100000f910700050601ff0100050601fd0100052201f50202020230012a040101290403090410000501010214050200000ef30800050601eb0100052301e3021601010111030412062d010113290204070112050ee11800052701cf0100050601bd0100050601b1020100000ea102050101066113090d17090a050e9f020300000e9902011e003b0101000100
      (by decide) ⟨720, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1409component_01Block75 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1409,1,true⟩,⟨1433,1,true⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 2376 0xe8302000ca32bb7098615a9d1ffd58d09d8dfba83e3078df0d59caf039dcabe81a101f8938bcdc70181fde7cd993b8ad2809723b9cae6c10be8c3cceb09d7eedec109c38ce2e9039da4f4eb0396aef6a301f7fcc68d56000501bb0152d497af25c996a116c5c0c70be7ba9910000501bb019c9bc10189b3eb01878da36edfe924f5a321d6991693950a88db06de8503adc920000601bb01af21cb220ca306001901bb010e8202000510f801f902000cab2bbf098615b7c59bce8509df889897eb0792c1dec4d7039fd88887f901f9b4eb9eaf0182d2c4aeb13bb193b7ff23d0d8bb990bf09dbeb309de96f39909c9a7b381039fb2a6b30398b7e6ab01f99e978555000601b2018a87d725e1d4f916d499af0bef93b10f000501b2019ea899018a8db30187e5ab6fa881258dab21d69916a1cd0a8fa306de8503afe120000601b201d721cb220cab06001a01b201f801000608ce01af2bc3098609e29cc7a1ef0794eaa398eb03a0deed8ba501fa85db86e30182fcf2defd3bc4b493f323dc9fa5c50bf48ab79709e1aafdc509ccb4db8d03a0b8ff970399bc9eaf01f9eeffc1019eedf69d53a4ffeb25edf4a516dbc5e30bf2fffd06ded3af039faec5018aba97018891af6fcc8d2599af21d69916a8e90a92c706de8503b0ed0185000501ad013deb21cb210caf07001a01ad01f301000601ad01bd2bd1098609eda3ec84fd079cf893bfb103a4b6ced6ff01fca0e2b4990184919589873c87e6d5c92484d799df0c81c7ddf509ecb1a1df09d7a3a7b703a490b5f5039d8be2bd01fc89ed9372caa5fd4f000501ad0198e1ff03000901ad01bab2c903000501ad018bd6f570cab725c3bd21d69916c28b0a9e8506de8503b4d718000601ad01b121cb200cbd06001a01ad01e101000601ad01c12bd5098609f0b89b8f81079fa0d893c503a5bdb3daab01fcf1d29ccd0184bbc3b9d33c9b87b1bd24909e848b0c85b4d6d909efc5ac8b09dab0cfc303a5978ed9039e909ac101fcdad5cf72ef84814f000501ad01a581ab03000901ad01bc92bd03000601ad0183d970eec325cfc121d69916c9a70aa1a906de8503b5e317000601ad01c521cb200cc106001a01ad01dd0100050de4010cc72bdb098609f596e1de8707a2ddbf91e303a787cb9fad01fdeaf9f99b0184fb8982c53cb7f8bbab24a1c8a3cd0c8b988bef09f4a3bbcd09df84cbd503a6e193ef039fd6eec701fdd3f2a973a6918750000501e501b7b0ad03000901e501bee2ab03000601e501c6ef71a4d525e1c721d69916d4910aa69f11000501e501b501000601e501e321cb200cc706001a01e501d5010100001a010402031812062a020101012c050c05160006160101180000000303014c12010119220204010201010101021218000b04b001c92bdd098609f6e0f9a38907a3f1e1bbed03a7cafde18301fe93b1edb5018590a09aeb3cc1c8e9a524a7abd8e30c8d8ec8a109f5edc0e309e0cb9fdb03a7a4c0a103a0998ac901fdfca6c773b8c0894f000501b001bdc08303000901b001bfd2a503000501b0018cdda171b6db25e7c921d69916d7df0aa7f106de8503b7fb18000501b0013eed21cb200cc907001a01b001d301000504aa01cf02000ccd2be1098609f9f5a8ad8d07a69aa6908103a8d1e2e4af01fee4a1d5e90185bacecbb73cd4e9c59924b2f2c38f0c90fbc18509f981cb8f09e3d8c7e703a8ab998503a19dc2cd01fecd8f8373dd9e8d53000501a701c9dfaf03000901a701c1b29903000601a7018a8571dae725f3cd21d69916defb0aab9506de8503b98717000601a7018121cb200ccd06001a01a701ce01000604a401d32be7098607a9d78d8e9f03aa9bfaa9b101ffddc9b2b70185fa9494a93cf1dacf8724c49ce2d10c96def69b09fddfdad109e8acc3f903a9f59e9b03a2e496d301ffc6abdd7494ab9349000501d301dc8eb103000a01d301828702000601d301cd9b7290f92685d321d69916e9e50ab08b06de8503bad917000601d3019f21cb1f0cd306001a01d301c7010100001506040412070c2413021b1813060e000000130303020c051522100301021a2709011028000a07d6010cd52be9098607aaebafb8a903aadfaceb8702808681a6d101868fabaccf3cfbaafd8124ca8097e70c98d5b2cd09ffa9dfe709e9f397ff03aab8cacd03a3a6b2d501ffeedffb74a6da954a000501aa01e29e8703000901aa01c4f28103000501aa018de3cd72a2ff268bd521d69916edb30ab1dd06de8503bb9f18000601aa01a921cb1f0cd506001a01aa01c501000502d101bf02000cdb2bef098607aea896b6c703aca9c4b0890280ffa9839f0186cef0f5c13d989c86ef24dbaab7a90c9eb8e7e30a8487efa909eec7949103ac82cfe303a4ed86db0280e7fcd574dde79b4a91958526f4cd8955000901a701c7c1ef03000501a7018ea6e372d991269ddb21d69916f89d0ab6d306de8503bcf118000601a701c721cb1f0cdb06001a01a701be01000503e9010ce52bf9098607b48dc288f903aefac0f8b70282c9c0c8a10187b8e4eeff3dc8adecd124f89bc1970ca88995dd0a8bfa899709f6a8b8af03aed3addd03a7b892e50282b281eb75b9d2a54a000501a401939bb703000901a401cbf1d103000501a4018f96dd73b3af26bbe521d699178aa30abeed06de8503bfcf18000501a4013ff921cb1f0ce507001a01a401b3010100000d9f02000cf92c8d098603b49cba89930285ddefd2a501898ccce1fb3ea8d1b89525b1fdd4f30cbba9f1d10a9bdebcf30a85eb80eb03b3f4e9d103acceaaf90285c68c9776f1a8b94d0005019e01d0b893030009019e01d4d195030005019e0190f6d174e7eb26f7f921d69917aeaf0acfa106de8503c58b180006019e01dd21cb1e0cf906001a019e019e010200000d9902000cff2c9309860286d797aef30189cc92aaed3ec5c2c28325c3a7f4b50cc18da6e70aa0bcccb50a8abefcfd03b5beeee703ae94feff0286bfa8f177a8b5bf470005019501e2e795030009019501d7a183030006019501b9e7759dfd2789ff21d69917b9990ad49706de8503c6dd17000501950140fb21cb1d0cff07001a0195019801020000000d832c9709860189f6c0dbb93ed8e39df725ceeedee10cc4fa9fcb0aa3d0d6e10a8dcca58903b6c5c7cb03af99b78302879091ad77cd93c34a91958527ef86c1149bfa8d0acbcc9305d980f702f1dacb0191e6cb75c28927968321d69917c0b50ad7bb06de8503c7e901eb8d7b93418f21cb1c0d830b990b810983038101e701a5694d372321150f0b07050301130d930101019800390101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1409component_01Block76 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1409,1,true⟩,⟨1433,1,true⟩],1461,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1409component_01Block75 (.nil))
      30 2652 0xbbf2ad3098621a3e8a3f6a713fbf1e2adb10989e2a188ff06d3fba0e4bb0383a0e0add501e8ada09bb379dae08ead37a9a086c32198e083f50b88a081a70988f8dbf508f5bff8bd0382fdc9a702fcbffdbf01e89892b169c593ff4db2dbbb239786d5158deab30b879fad0583a5c30381fcf50180d4a77ec0bf67d9bd22c8bf21d69914ded909b6d706f4f303929d01f1ab7b9339bb21cb230bbf019c001a01bf0199010100000f8902000bc92add098621c0e2fe92a1148da1e5a4c70991d596e28906d9e0ccb6ed0385f1dcf68301e9f7b7e0b57ac4d487eb37d9b1eca521b5d18de30b91f0afa10990eaf5e308fda19cdb0385cea7a102ff8b89c901e9e297c760000501bf014df687ed23b5d58315a099b50b90eeeb10000501bf0184cce30181c4a17faec968b3db22e6c921d69914f0df09bef106faf50394fb01f2fd7b9339ed21cb230bc92b001a01bf0188010200000f8502000bcb2adf098621c6c8a9e4d31490decca2e509939faea78b06daf4eee0f70386b58fb7d901ea9fefd4cf7ad9eba09137e3829a9f21bbb4c2f90b93e6ebd30992b4faf908fee7f0e1038691d3d302ffcda5cb01ea8acbe560000601bf0183c3f723bbe4d915a3efcf0b92e5910f000501bf01858ff90181dad37fc4cb68c5e122eccb21d69914f4ad09c0c306fc8f0395c101f3a77b9339f721cb230bcb2b001901bf010f8402000501bf01ff02000bcf2ae3098621d2938189b71497d89a9fa10996b3ddb18f06dd9db3b58b0387bbf4bb8501eaf0dfbd837b8499d0dd37f6a2f69321c6fbada50b97d3e4b70995c985a50981f598ed038798acb70380d1ddcf01eadbb4a15a000601bf019ebc8b23c8848515ab9c830b96d1dd0f000601bf0196a5018287b77ff0cf68e9ed22f8cf21d69914fbc909c3e706fec30396cd01f3fb7b933a8b21cb230bcf2a001a01c001fe01000501c001fb02000bd12ae5098621d7f8acdbe9149b95819dbf0997fdf4f69106deb1d5df950387ffa6fcdb01eb9997b19d7b99b0e98337fff3a48d21ccdee2bb0b99caa0e90997938abb0983bbecf30387dbd8e9038193f9d101eb83e8bf5a000601c001abf89523ce93db15aef29d0b98c8830f000501c00186d9bb01829de9018086d168fbf322fed121d69914ff9709c5b906ffdd03979301f4a57b933a9521cb230bd12c001a01c001fa01000501c001f502000bd52ae9098621e3c38480cd14a28ecf99fb099b92a4809506e0da9ab3a90389868c808701ebea8799d17bc3df99cf389394808121d8a5cce70b9db799cd099aa794e70986c994ff0388e2b1cd038298b1d501ebd4d0fb5a000601ba01c6f0a923dab38715b69ed10b9cb4cf0f000501ba0187dfe70182cacd0180b2d5699fff238ad521d6991586b309c8dd07829103989f01f4f97b933aa921cb230bd52c001a01ba01f401000507f301eb02000bdb2aef098614acc58494d5099ff0eacf9b06e49781b1c7038ad0a3c58901ece3aef69f7c83a4e2c138b08589ef21e9cfeca90ba39acee3099f85a4a9098b9d9191038aacb6e30383df85db01eccdedd554000501e1014eefa4c723ece28915c1a19f0ba297c110000501e10189a9a901838de30180f4db69d691239cdb21d69915919d09cdd30785df0399f101f5f77b933ac721cb220bdb2c001a01e101ea010200001a07011a4005030f071a0b0204040314000501f7010c01030419060851011701190c0d000b01e701e72afb098614c1b1ee8a8909a9adf7eda706eb90cfae83038de4d2cf8d01eed5feafbb7d82aff4a538e9e79dcb228ca4abad0baee1b98f09a8c1c3ad0994c589b5038dc0c18f0386ecade701eec0a78950000501e7014fc08d832491c08d15d7a6bb0baddda510000501e7018cbcad0184948f0181f8e76ac2b523c0e721d69915a6f10e98a5078cfb039d9501f7f37b933b8321cb220be72c001a01e701d70101000017011504181211030304010101131b010416120000001a0104034a0314010b0d180c04030501102c000a0aa0010bf32b87098614d69ed7ffbd09b2eb858bb306f28a9daabf0390f981d99101f0c8cde8d77e81bb868939a3c9b1a722aef8eab10bbaa8a3bb09b1fde2b1099ded81d90390d4cbbb0389f9d5f301f0b2e0bd51000601b70190f5bf24b69e9115edabd70bb9a3890f000501b7018fcfb101859abb0182fcf36baed923e4f321d69915bcc50e98a507949703a0b901f9ef7b933bbf21cb220bf32c001a01b701c501000508e2010bfb2b8f098614e491f3f8b509b993e39fbb06f6dba6d2e7039386cbdfe901f1eaadb9bf7ed697e7a139ca8ae98f22c686bf890bc282958309b8a5f78909a487d1f10392e1fd83038c82c5fb01f1d4b1b551000501ba0150c6e5e724cedce915fc84bf0bc0fca110000501ba0191dc890185f4830183d4fb6bf6f123fcfb21d69915cafd09e7f306de8503a2d120000501ba013be721cb220bfb07001a01ba01b9010100000ea902000c872b9b098614f8feddede909c2d0f0bdc706fdd4f4cfa303969afae9ed01f3dcfcf2db7fd5a2f9853a83ecfceb22e8dafe8d0bcdc8ffaf09c1e2968d09adafca950395f687af038f8fee8701f3c6eae95a000601bb0197cea324f3baed169289db0bccc2850f000501bb0194ef8d0186faaf0184d9876ce39524a18721d69915e0d109f1df06de8503a5f520000601bb01a321cb220c8706001a01bb01a801000501bb01a102000c8d2ba109861583b592e8c309c7afb78ccd078191dbcdc10397e592aeef01f4d6a4cfa9018094e8c1f73aa0de86d922fa859dcf0bd3acb4c509c6c0a5cf09b283c6a70397c08cc50390d6c28d01f4c087c355000601bb01c082c12585e9ef169d8ca90bd2a4f70f000501bb0196b8cf0187bdc501859b8d6d99a724b38d21d69915ebbb09f6d506de8503a7c720000601bb01c121cb220c8d06001a01bb01a0010200000e9b02000c912ba50986158aaee0e4ff09cac3e696d10783baa0a1d50398ebf7b29b01f5a794b7dd0180bf96f2c33ab3fee2cd2385cc87fb0bd799ada909c9d4affb09b590eeb30398c6e5a90391dafa9101f590efff5b000501bf0151dafad52592899b16a4b8dd0bd691c310000501bf0197befb0187eaa90185c7916dbdb324bf9121d69915f2d709f9f906de8503a8d320000601bf01d521cb220c9106001a01bf019a01000801bf010e9302000c972bab09861594e595dfd909cfa2ace5d70786f7879ff3039ab68ef79d01f6a0bc94ab0180fedcbbb53ad0efecbb2396f6a7bd0bdcfce2bf09ceb2bfbd09b9e4eac5039a90eabf0393a1ce9701f68a8cd956000601bc0183aef325a4b89d16afbbab0bdbf4b50f000501bc019988bd0188adbf018689976df3c524d19721d69915fdc109feef06de8503aaa520000501bc013cf321cb220c9707001a01bc01920102000001070081000c9f2bb3098615a2d8b1d8d109d5cb8af9df078bc890c89b039cc3d8fdf501f7c29be5930181d3b99ccd3af7b1a4a323ae83fc950be4d6d48709d4dad49509bfffbadd039c9e9c870395aabe9f01f7abddd1019eedf69d52b99f9b25bcf6f516be94930be3cdcd06ded3af039b9595018987870186e19f6ebbdd24e99f21d699168bf90a85b706de8503acbd01eb8d7b933d9b21cb220c9f0b990b810983038101e701a5694d372321150f0b07050301130e87010101bf00390101000100
      (by decide) ⟨730, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1409component_01Block77 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1409,1,true⟩,⟨1433,2,true⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 171 0xe9d0200051f0195020101160515037412034c010101010e050e93020300000e89020100000e852000050601f90100050601f50100050601e30100050601df0100050601d70100051e01d50202110829651302020101181214090201101300052601d10100050601c90100052001c702170101011501092909080401013c0206020412050200000dc11b00050601b501000506019f010005060199020100000d9502010900450101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1409component_01Block78 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1409,1,true⟩,⟨1433,2,false⟩],1435,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1409component_01Block77 (.nil))
      33 144 0xfd70200050601c70100050601bf0100050601bb0100050601b101000506019b01000506018b010005060187020100000f810700050601fd0100050601f70100050601ed0100053601d902110205441203050d1111020e0b010e1100051a01c70203050201012f6d1f0203161a09040406010112050200000ebb1b00050601ab020100000ea1020109003f0101000100
      (by decide) ⟨717, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1409component_01Block79 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1409,2,true⟩,⟨1433,1,true⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 177 0xe9d02000521019502740201012f011e0704071815030d0a0210050e93020300000e89020100000e852200050601f90100050601f50100050601e30100050601df0100050601d70100052001d502100b0202193d040601280107090404040301121500052801d10100050601c90100052201c702041318010c39010101181008090402020202030114050200000dc11d00050601b501000506019f010005060199020100000d9502010900450101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1409component_01Block80 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1409,2,false⟩,⟨1433,1,false⟩],1435,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1409component_01Block79 (.nil))
      33 144 0xfd70200050601c70100050601bf0100050601bb0100050601b101000506019b01000506018b010005060187020100000f810700050601fd0100050601f70100050601ed0100053601d90219062f0222030401010203181501020908050102141700051401c702120c02174918150a020705040c050200000ebb1500050601ab020100000ea1020109003f0101000100
      (by decide) ⟨717, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1409component_01Block81 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1409,1,false⟩],1435,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1409component_01Block68 (.cons rankEight1155Head1409component_01Block62 (.cons rankEight1155Head1409component_01Block56 (.cons rankEight1155Head1409component_01Block50 (.cons rankEight1155Head1409component_01Block45 (.cons rankEight1155Head1409component_01Block40 (.cons rankEight1155Head1409component_01Block39 (.cons rankEight1155Head1409component_01Block38 (.cons rankEight1155Head1409component_01Block74 (.cons rankEight1155Head1409component_01Block72 (.cons rankEight1155Head1409component_01Block70 (.nil))))))))))))
      26 743 0x1070081000ba72ac1098620efedf8a9b913dcdbc898ef08fbccc3dce106c9c99888a502fec496c9cb01e5c2c0dfad789cdeeef336d2f0f89d20e4f6fbab0af6fcfeb908fae4a3ab08e2f087f502fea1b6b902f6a5ada701e5add3ef68a0b1e14cb9f1a522e090cb14ecf0ad0af5fdf304fbb99d02fda2ab7f8bb97cb8a76680f52280a721e89f14b3b109a2ff06e6bb038bd501edb3798b38c32183230ba7019f001a01bd01b9010100000fb302000bab2ac5098620fbbeea9eb513e3d8f2f8d308fee2cbc2bd06cbf2fbd2f102ffcbc3ebbf01e693dbf3d978c7a3f9c736e69bfd8920f0c3fe9f0afaebffb508fdfa869f08e5fdb08102ffa8d7b502f7a9e5ab01e5fee7d368c5a3bd4cd4f7f122ecb6bf14f4a0d90af9ecc704fd9a8902fea99f7fb8b57ce4ab66a581228cab21e89f14bacd09a6a306e8ef038ce101ee87798b38d72183230bab01a3001a01bd01b2010200000faf02000bad2ac709862181a7a398f313e797c8a8c50980adcfb5ab06cd87edb89703808f9abcb901e6bca9bdef78dcc6bef136eff1bfbf20f6aabfd90afce3bff308ffc4f7d908e7c4848702ffeca7f302f7ec81ad01e6a7b1c568d7dcab4ce2bb9722f2c9b914f7f8ef0afbe3f104fe8abf02feecd97fcef37cfaad66b7872292ad21e89f14be9b09a7f506ea89038da701eeb1798b38e12183230bad01a3001a01bb01ae01020000000bb32acd09862192e0ce88ad13f1d3c8b89b09858edb8df506d0c6c2e8890381da9eafa701e7b6929cb1799cae8eef378cf286e12187de84870b82ca81ad0984a5cc8708ec9880990381b799ad02f9b2d5b301e7a18f9b698f86f54d8b8589238582a7158381b10b81c9ef0580dbe10380b787018092ad7dbcb366ed9922a4b321e89f14c98509aceb06edd7038ef901efaf798b38ff2183230bb30b9f0b810983038101e701a5694d372321150f0b07050301130fa30101bd001536010eb70200050601b10100050601ad0100050601a701000506019f020100000e8d02010900310101000100
      (by decide) ⟨717, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1409component_01Block82 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1409,1,true⟩,⟨1429,1,true⟩],1601,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      22 1878 0xcc12bd1098609ecf4b7fddd079cd5b1cb9103a4a6e7ff9f01fc97a4e5f901848c99afa73c85c5dba92483a9e9ff0c818df8d509ec81f1ff09dab0cfc303a480d0d5039e909ac101fc80b0b372c5fedd51000501ad0197aa9f03000901ad01ba98a903000501ad018bd1d570eec325cfc121ca9516c9a70aa1a906dbd103b5e318000601ad01c521bf200cc106001a01ad01e301000606a301c72bd7098609f1d1a5f18b07a090f9d2f703a5f0b7a5d901fd90a196cf0184cbc89e913ca2acbc9f2494cdf0f90c86efa5d309f0dea8f909df84cbd503a5ca8dd3039fd6eec701fcf9a1e572fcf88b4f000501e901a9d2d903000901e901bce79f03000601e90194d371a4d525e1c721ca9516d4910aa69f11000501e901b501000601e901e321bf200cc706001a01e901db010100000201050104010113020618186017012b051206011400000016020102010119301402022b0202010a0204020131000607a8011a01000b038d01c92bd9098609f39af597c507a1a4e7809903a6b3d1dd9701fdb8cad1c10184e0d7eddf3cabf9b1f1249aaf9df70c88e589fd09f2a7e5f709e0cb9fdb03a68da1fd03a0998ac901fda1c7cb738fa0c54f000501b001afe09703000901b001bdd6f103000601b001aafd71b6db25e7c921ca9516d7df0aa7f106dbd103b7fb17000501b0013eed21bf200cc907001a01b001d9010100000dd502000ccd2bdd098609f6ae93e4b907a3ccc1dadd03a7ba86cc9301fe899dc7a501858af78cfb3cbf939d9524a5f1f7f30c8cd0d2d109f5badff309e3d8c7e703a793cad103a19dc2cd01fdf2939773b3f1b959000501dd01bbfb9303000901dd01bfb69503000501dd018cd7d171dae725f3cd21ca9516defb0aab9506dbd103b98718000601dd018121bf200ccd06001a01dd01d4010200003c061217010c060301010106030f17010d0c12000000030101012b0301177a0e1c06020a0a03102c000b04b801d32be3098609fb8b81d7e707a78889e2c303a983d5f2cd01ff8299f7fb0185caa5fbe53cdbf9fe8b24b795feed0c92b1ffcf09fa9796ed09e8acc3f903a8dd87cf03a2e496d301feeb84c973eaeae74f000501a701cea3cd03000a01a701858b02000601a7019acf7290f92685d321ca9516e9e50ab08b06dbd103bad917000601a7019f21bf200cd306001a01a701cd01000507d0010cd52be5098607a89bf78fe503a9c6f0aa8b01ffaac3b2ed0185dfb5cbb33ce5c6f3dd24bcf7abeb0c94a7e3f909fbe0d3eb09e9f397ff03a9a09bf903a3a6b2d501ff93aaaf73fd93a14a000501ae01d4b18b03000901ae01c2f4dd03000601ae01b0f972a2ff268bd521ca9516edb30ab1dd06dbd103bb9f17000601ae01a921bf1f0cd506001a01ae01cb01010000010700810dc502000cdb2beb098607abd7bf97cb03ab90bfd0c50280a3bfe3c301869ee4ba9d3d82add4d324ce9bb2e50c9a8990f70a80bd8ae509eec7949103aae9d8f703a4ed86db02808c9be174b48ccf49f6d6d126e6d9c55f000901dd01c5c3d303000501dd018df3f772d991269ddb21ca9516f89d0ab6d306dbd103bcf118000601dd01c721bf1f0cdb06001a01dd01c4010200001b04053012060408050e0005010101290601010f0406160000000601020102021818136a0110010118170d0d1e000c01d301e52bf5098607b1bae1f9f503ade0c3e5fb0281ed8f89fd018788b2c8a33db2aea0ed24eb8293db0ca3d686c90a88acbbdb09f6a8b8af03adb9bec903a7b892e50281d5d8df758fd6f149000501cd01859cfb03000901cd01c9f1ed03000501cd018ee3c973b3af26bbe521ca95178aa30abeed06dbd103bfcf18000501cd013ff921bf1f0ce507001a01cd01b9010100002c0412180102021e1907020a0c0000001402011918130571010402160101180d05071228000b01d701f92c89098603b380cc90e7028580add6f10188dbcee4af3e92afb9a125a4cfd5c70cb6eff1ed0a988b9dc70a85eb80eb03b2d989ed03acceaaf90284e8d2db76c6ebb543000501d101c2a3e703000901d101d2cea103000501d10190c2ed74e7eb26f7f921ca9517aeaf0acfa106dbd103c58b18000601d101dd21bf1e0cf906001a01d101a3010100000b06040301011304120706270101191d130112000000050b030406133c050103022a040201050704030202021632000a02bd010cff2c8f09860285f9aa87c701899afdd3993eaf969a9725b5f3dcc10cbcd19eeb0a9ce7d4c10a8abefcfd03b4a2c6eb03ae94feff0285e1c48d76fde4e33e0005019b01d4cca1030009019b01d59d97030006019b0185eb759dfd2789ff21ca9517b9990ad49706dbd103c6dd170005019b0140fb21bf1d0cff07001a019b019d010005019b010d832c9309860286c9fcfdab0189c59cf2b53ec2b085bb25c1b6b6bd0cc0bce7bf0a9ffacebd0a8dcca58903b5a8efbf03af99b7830286b28fd977a2b5d749f6d6d127e0e79d1494ddb90ac7e7e705d6fcbb02f0d6bf0191b2bf75c28927968321ca9517c0b50ad7bb06dbd103c7e901eab97ae7418f21bf1d0d830b950b810983038101e701a5694d372321150f0b07050301130d990101019800270101000100
      (by decide) ⟨800, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1409component_01Block83 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1409,1,true⟩,⟨1429,1,true⟩],1485,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1409component_01Block82 (.nil))
      33 2747 0xbcf2adf098621c690ba92fb1490bd89a4fd0993908fedf306dae9d8b6ff0386b085a4d101ea9ce9c9977ad89ef5c937e2a5a9e721bafce5f10b93d4a1fb0992a5ddf10981f598ed03868cc9fb0380d1ddcf01ea87c5fd58000601bf0182c1ff23bba9d115a3cc970b92d2c90f000601bf018af10181d8fb7ff0cf68e9ed22f8cf21ca9514fbc909c3e706fec30396cd01f3fb7ae73a8b21bf230bcf2a001a01c00185010100000f8302000bd12ae1098621cbf3dcf5a51493f8d1ace30994d9df94ad06dbfdc5e4a10386f39fdc8f01eac59384897aedaec59737ebf29fb921c0de92ef0b95ca86a50993ef9aef0983bbecf30386cfdea5038193f9d101eaafebe360000601bd018ff9a123c1b78f15a7a1890b94c8970f000501bd0185cdef0181efa5018086d168fbf322fed121ca9514ff9709c5b906ffdd03979301f4a57ae73a9521bf230bd12c001901bd010f8202000507a6010bd52ae5098621d7baa2b9f9149aefe1bcaf0997ecfde1a106dea5a0bee50387f9d4cb8b01eb95e5f9ed7b97cde4b337ff8c8add21cca0eceb0b99b5cef909978294eb0986c994ff0387d686f9038298b1d501eb80b7af57000601bb01aae7e523cdd28b15aecaed0b98b3b30f000501bb0186d3eb01829bf90180b2d5699fff238ad521ca951586b309c8dd07829103989f01f4f97ae73aa921bf230bd52c001a01bb01fb0101000001070081000bdb2aeb098614a5a2b9d3e1099cc9ebd4cf06e1e0e8c6cb0389c3a3f1c501ec8ee2aac37bd6fcd39d389bf2ebd321ddc4f3e50b9f96fbf7099bdecbe5098b9d919103899fc3f70383df85db01ebf9a8e15b000501ba014ed38dcb23dffac515b9c9c30b9e949d10000501ba01889ce50182def70180f4db69d691239cdb21ca9515919d09cdd30785df0399f101f5f77ae73ac721bf220bdb2c001a01ba01f101000508f101df02000be72af7098614ba87ea82c509a683c7bbab06e8d7f8d697038cd6c2beb901ee80db8bef7cd5dab0f138d5c0adbf22808d81d90baad9d5f309a597b9d90994c589b5038cb2bdf30386ecade701edeb8bc554000601ba01a3d9972484cbb915cfc6ef0ba9d5f10f000501ba018baed90183e4f30181f8e76ac2b523c0e721ca9515a6f10e98a5078cfb039d9501f7f37ae73b8321bf220be72c001a01ba01de01000501ba01cd02000bf32b83098614ceed9ab1a909afbda3a28706efcf88e5e3038fe9e18bad01eff2d3ed9b7dd4b88ec5398f8defab22a2d58fcd0bb69cafef09aed0a7cd099ded81d9038fc5b7ef0389f9d5f301efdceea954000501ba014ff4a4e324a99cad15e5c49b0bb597c510000501ba018ec0cd0184eaef0182fcf36baed923e4f321ca9515bcc509e1ab06dbd103a0b920000601ba01bf21bf220bf306001a01ba01cc01000507b801c102000bfb2b8b098614dcdbbad0c109b5e3e0bbef06f49ebe9aeb0391f6cae9a501f193f9d8e37ea8f6ccfd39b5c1c5f322b9dac3c50bbdf3c19709b4f69bc509a487d1f10391d28997038c82c5fb01f0fe85c154000601b701aa81eb24c1d2a515f497e30bbcedfd0f000501b70190ccc50185c4970183d4fb6bf6f123fcfb21ca9515cafd09e7f306dbd103a2d120000501b7013be721bf220bfb07001a01b701c0010006038b01872b97098614f1c0eaffa509bf9dbca2cb06fb95ceaab7039589e9b69901f385f2ba8f7fa7d4aad139ef8f87df22dca2d1b90bc9b69b9309beaf89b909adafca950394e58393038f8fee8701f2efe8a550000501d40150facdb724e6a399168a958f0bc8afd110000501d40193deb90186ca930184d9876ce39524a18721ca9515e0d109f1df06dbd103a5f520000601d401a321bf220c8706001a01d401af0101000005010301011904126e1f03010129130b01011218000805fe01a702000c8d2b9d098614fbf3c396d709c3faaa95f906fed196b29d0396d3b8dcd301f3feeeeae57fe78399bb3a8bf5e8d522edc6d8b30bcf97c89109c38bc0b309b283c6a70396aec0910390d6c28d01f3e8d9d754000601b801a2f39d24f8cbd3169593e50bce90bb0f000501b80195a7b301878d9101859b8d6d99a724b38d21ca9515ebbb09f6d506dbd103a7c720000601b801c121bf220c8d06001a01b801a601000607ba01912ba109861582ead3a6a309c78dc8e2ed0780f8f18ce10397d9edcbcf01f4cfc1e0c9018091a2b8d73a9f8fd3f922f989b2af0bd38390e509c69ebaaf09b590eeb30397b4e8e50391dafa9101f4b9a5a351000601bb01bde1e12584e6cf169cbdc90bd1fbd70f000501bb0196adaf0187b9e50185c7916dbdb324bf9121ca9515f2d709f9f906dbd103a8d320000601bb01d521bf220c9106001a01bb01a1010100000e9902000c972ba70986158d9dabbdd509cbeab6d69b0784b4b994c70399a3bcf28901f5c8be919f0180d0d1a7c13abbf6b4ef238aadb9a90bd8e4bde309cafaf1a909b9e4eac50398fea5e30393a1ce9701f5b296d55b000501bb0151e687c725978f8916a7bc9f0bd7dcc110000501bb0197f6a90187fce3018689976df3c524d19721ca9515fdc109feef06dbd103aaa520000501bb013cf321bf220c9707001a01bb0198010200000e8f02000c9f2baf0986159b8bcbdced09d290f3f083078983eec9cf039bb0a6d08101f6e9e3fce70181a58fe5f93ae2aa8bb723a1b2eda10be0bbcf8b09d1a0e5a109bfffbadd039b8af78b0395aabe9f01f6d3aded5b000601d1019be4cf25afc58116b68fe70bdfb2f90f000501d1019a82a10188d68b0186e19f6ebbdd24e99f21ca95168bf90a85b706dbd103acbd20000601d1019b21bf220c9f06001a01d1018e0102000005181814045a16030216031a18010e14000705da010e8902000ca32bb3098615a282dbecb909d5a492bcf7078babc9a493039cb6dbbefd01f7bab6f2cb0181cfaf85953af5c3f6db23acf5c79d0be4a797df09d4b3df9d09c38ce2e9039c919fdf0396aef6a301f7a3f9b956000601bb01b6d39325bbdffd16bdb9cb0be39e950f000501bb019b889d018982df01878da36edfe924f5a321ca951693950a88db06dbd103adc920000601bb01af21bf220ca306001901bb010e88010200000dff02000cab2bbb098615aff0fc8bd109dbcacfd6df078ffafed99b039ec3c59cf501f8dbdcde930182a3edc3cd3b9bf7cda323c3fafb950bebfea98709dad9d39509c9a7b381039e9df1870398b7e6ab01f8c590d15c000501b20152ecb09b25d495f516cc8d930beaf4cd10000501b2019d94950189dc870187e5ab6fa881258dab21ca9516a1cd0a8fa306dbd103afe120000601b201d721bf220cab06001a01b201fe01020000000caf2bbf098609deddeea3d30792a2d9b3df039fc9fa8bf101f9acafd3f70182ce8ce2e93baf91b8c723cfbdd5910befe9f1db09ddeccd9109ccb4db8d039fa499db0399bc9eaf01f995dc9d019eb5958953879edf25e0b0f116d3b6f70beedfe906dc9f93039e9a91018a88db018891af6fcc8d2599af21ca9516a8e90a92c706dbd103b0ed018c000501ad013deb21bf210caf07001a01ad01f901000501ad010cbd2bcd098609e9e199b0e9079aadd6f0cd03a3a0b390a301fbc6d1f0950183e1fa908b3bf2abf08523f7e790830bfda2b08109e8eef88309d7a3a7b703a2faa881039d8be2bd01fbafe4e772a1ade949f6d6d1268b8fa31494ddb90ac7e7e705b8b98502f0d6bf018ba58170cab725c3bd21ca9516c28b0a9e8506dbd103b4d701eab97ae73eb121bf200cbd0b950b810983038101e701a5694d372321150f0b07050301130de7010101aa00410101000100
      (by decide) ⟨742, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1409component_01Block84 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1409,1,true⟩,⟨1429,2,true⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 250 0xea302000506019b01000506018f020100000e8b02100307151b2408010101010722050d080202010114050e89020300000e812600050601fb0100050601e90100050601e50100050601dd0100051c01db02472d04270403010111072508030f00077401d70100052201cf02061512221001050101181c080104020201010101141700053b01cd020100000dc70203040101010161184401010159041005070112050dc5020300000dbb0220032c1c0109080729060103010508083500062f01a502020402050101180184232a060e0b010e12000518019f021904141821060207150216020e0a010110050200000d9b02011b00450101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1409component_01Block85 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1409,1,true⟩,⟨1429,2,false⟩],1431,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1409component_01Block84 (.nil))
      35 173 0xfeb0200050601df0100052301cf0202010501161406180e03150912150502030112050fcd1800053701c70100050601c30100050601b90100050601a30100050601910100051f018f0215021602012f18011811100804040e050f8d020300000f87020100000f832000050601fd0100050601f30100050601e10100050601cf0100050601c30100050601b1020100000ea9021103010219093a02160431010c050ea702031a00430101000100
      (by decide) ⟨715, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1409component_01Block86 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1409,2,true⟩,⟨1429,1,true⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 240 0xea302000506019b01000506018f020100000e8b02060401010c500202011602130401180110050e89020300000e812200050601fb0100050601e90100050601e50100050601dd0100051e01db020302012f0116080b0501191206091000081e01d70100051e01cf0219030a121813120404032d01010a0f1100073d01cd020100000dc7027503180c05070c0c0d040301010101170117011914050dc5020300000dbb02190b0d182b0230020109030104060101103800051601a5020602020101303129020203090c0410000616019f020c080802010c250438081b0a0f010e050200000d9b02011900450101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1409component_01Block87 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1409,2,false⟩,⟨1429,1,false⟩],1431,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1409component_01Block86 (.nil))
      35 183 0xfeb0200050601df0100052701cf021504010301010114040a0e24010403020101220e110816050fcd1c00053901c70100050601c30100050601b90100050601a301000506019101000521018f020318120501150102601104310212060110050f8d020300000f87020100000f832200050601fd0100050601f30100050601e10100050601cf0100050601c30100050601b1020100000ea902110202140205182904020118170d090410050ea702031e00430101000100
      (by decide) ⟨715, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1409component_01Block88 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1409,1,true⟩,⟨1427,1,true⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      34 2687 0xe9d02000c972ba509861589b9b6acd309ca8ebbcebd078393928ef10398da93efbf01f59cbf8fd90180b9cbddc73ab1b9d989238489829f0bd6d8abb509c99f8a9f09b9e4eac50398b583b50393a1ce9701f5869bd356000501b80151d7b3f12590babf16a3bcd90bd5d0c710000501b80197ad9f0187e4b5018689976df3c524d19721c49315fdc109feef06dab703aaa520000501b8013cf321b9220c9707001a01b8019c01000602f3019f2bad09861597a598defb09d0b3e8ab950787e1ddcaa9039ae6cdb98701f6bdc888d101818dfb8acf3ad7e6bf81239b8aa5e70bdeae8ccd09cfc3ede709bfffbadd039ac1a4cd0395aabe9f01f6a795fb51000601bb018d87a925a8ec8716b28dd10bdda5cf0f000501bb0199b8e70188bdcd0186e19f6ebbdd24e99f21c493168bf90a85b706dab703acbd20000601bb019b21b9220c9f06001a01bb0191010100000e8d02000ca32bb10986159e9b89f88f09d3c6bed9c1078a8983a885039becea9deb01f78e8cc58d0181b892e1933aeafcf1fd23a6caf7cb0be298fd9909d2d69fcb09c38ce2e9039bc7b5990396aef6a301f6f7d38f5b000601b801a7f18525b584eb16b9b68d0be190930f000501b8019abecb0188ea9901878da36edfe924f5a321c4931693950a88db06dab703adc920000601b801af21b9220ca306001a01b8018c01000602f701ab2bb9098615ac86ecaab709d9ebebb699078ed7cee3bd039df9a3e7b301f8af95be8501828cc28e9b3b91a9d7f523bdcc9b930be9eedeb109d8fb839309c9a7b381039dd3d6b10398b7e6ab01f898cdb751000601bf01ddc4bd25cdb6b316c887850be8e59b0f000501bf019cca930189c3b10187e5ab6fa881258dab21c49316a1cd0a8fa306dab703afe120000601bf01d721b9220cab06001901bf010e8101010400070f9401fd02000caf2bbd098615b2fcddc3cb09dcfec1e4c50790fef4c199039effc0cc9701f8ffd9fac10182b6d9e4df3ba4c08af123c98cecf70bedd9cefd09dc8db4f709ccb4db8d039ed9e6fd0399bc9eaf01f8e98acb019e98e4bf52f8ae9925d9cf9716cfafc10beccfdf06db8585039dcff70189effd018891af6fcc8d2599af21c49316a8e90a92c706dab703b0ed018f000501ad013deb21b9220caf07001a01ad01fc01000605d301bd2bcb098609e7fff086df079988b8c99b03a2d5a5acf501fb99c9ce930183caacd3cd3be7cebda323f1af8b950bfb8fd98709e78de39509d7a3a7b703a2afa187039d8be2bd01fb82e0d1728cf1df4f000501b00184a5f503000901b001b7bca303000601b0018c8770cab725c3bd21c49316c28b0a9e8506dab703b4d717000601b001b121b9200cbd06001a01b001eb01000505d301e702000cc12bcf098609eb92c6b58b079bafdea6f703a3dbc291d901fbea8e8acf0183f4c4aa913bfae4f09f23fcefdcf90bfefac9d309eaa094f909dab0cfc303a3b5b1d3039e909ac101fbd39de572b1bc8b53000501c60190bed903000901c601b99b9f03000601c601b8d370eec325cfc121c49316c9a70aa1a906dab703b5e317000601c601c521b9200cc106001a01c601e601020000140201031e0d14011b051206171a0e1400070dab010ddf02000cc72bd5098609efeec7facd079eead6f3c103a5a4eda8ef01fce2f4e5a90184b3e7ebf73c97c6bcd9248e90d7cf0c84daf2c509eefbdfcf09df84cbd503a4fecac5039fd6eec701fccbf9c372e8abcd54000501b001a2e3ef03000901b001bbe9d903000501b0018bfbc571a4d525e1c721c49316d4910aa69f12000501b001b501000601b001e321b9200cc706001a01b001de010005048d01dd02000cc92bd7098609f1b7f391e3079ffea9e2af03a5e7fbdba101fd8b9783c70184c8f3d7993ca191d6972493f180c10c86d0aaeb09f0c4f8c109e0cb9fdb03a5c1d2eb03a0998ac901fcf4988d72fad0e353000501ad01a8f0a103000901ad01bcd99703000601ad0191eb71b6db25e7c921c49316d7df0aa7f106dab703b7fb17000501ad013eed21b9200cc907001a01ad01dc010006048d01cd2bdb098609f4cac9c08f07a2a5cfc08b03a6ee98c08501fddbdbc0830184f38baddd3cb4a88993249fb1d2a50c8abb9bb709f3d7aaa509e3d8c7e703a6c7e3b703a19dc2cd01fdc4d5a1739f9b8f4f000501b001b5898503000901b001beb89303000501b0018cbeb771dae725f3cd21c49316defb0aab9506dab703b98718000601b0018121b9200ccd06001a01b001d7010005048701d102000cd32be1098609f9a6cb85d107a5e0c88cd503a8b7c3d79b01fed4c29add0185b2aeefc33cd189d5cd24b0d2ccfb0c909bc4a909f8b2f4fb09e8acc3f903a890fca903a2e496d301febdb0ff73d68ad153000501b001c7ae9b03000a01b00186cd02000601b00181a97290f92685d321c49316e9e50ab08b06dab703bad917000601b0019f21b9200cd306001a01b001d0010005048101cf02000cd52be3098609faeff69ce707a6f49afbc303a8fad289cd01fefce4b8fb0185c7badae53cdad4ef8b24b6b2f5ed0c9290fccf09f9fc8ded09e9f397ff03a8d484cf03a3a6b2d501fee5cfc973e8afe753000501a701cdbacd03000901a701c1f68b03000601a70197cf72a2ff268bd521c49316edb30ab1dd06dab703bb9f17000601a701a921b9200cd506001a01a701ce01000506b9010cdb2be9098607aaaf93c88d03aac3fda0e301fff5cb93d5018686de9ccb3cf7b6bbc524c7d3f0c30c97f1a5c109fed7d8c309eec7949103aa9d9dc103a4ed86db01ffdeaba7749f9fa94a000501aa01dfdfe303000901aa01c4c4c503000501aa018ddac172d991269ddb21c49316f89d0ab6d306dab703bcf118000601aa01c721b91f0cdb06001a01aa01c7010100000dbd02000ce52bf3098607b091b1f2b303ad93c59cdd0281bef6aaeb0186f099b4f53da7aebafb24e4b5bcfd0ca1bcbeff0a86c5d4fd09f6a8b8af03acecc6ff03a7b892e50281a7c49974fad99749e9b7b726fe9ddd5b000901a401c8f1fb03000501a4018ec9ff73b3af26bbe521c493178aa30abeed06dab703bfcf18000501a4013ff921b91f0ce507001a01a401bc010200000da702000cf92c87098603b2b2d594d10284d1ccd9970188c38fe5c93e879eb9e7259df8d5f10cb4d2f1fb0a96a1cdf10a85eb80eb03b28b99fb03acceaaf90284b9f5fd76b1ccf34d000501a201bb99d103000901a201d1cce703000601a201a8fb74e7eb26f7f921c49317aeaf0acfa106dab703c58b17000601a201dd21b91e0cf906001a01a201a601000901a201a102000cff2c8d09860285cab3b3f1018982b3a7af3ea48086a125af99d0c70cbab39aed0a9afd98c70a8abefcfd03b3d4b2ed03ae94feff0285b2d1db76e8bcb541000501a201cdbee703000901a201d49ba103000501a20190ebed759dfd2789ff21c49317b9990ad49706dab703c6dd18000501a20140fb21b91d0cff07001a01a201a001020000010700810d9d02000d832c91098602869af7f0ad0189accafdf33eb796b99d25badaa2ab0cbe9e8bb90a9e8fcaab0a8dcca58903b4dac3b903af99b7830286838eef778d86e149e9b7b727d9d7cb14918f8f0ac5f5d105d5fa9d02f094b9019198b975c28927968321c49317c0b50ad7bb06dab703c7e901ea8f7ad1418f21b91d0d830b930b810983038101e701a5694d372321150f0b07050301130d9c010201a500410101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1409component_01Block89 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1409,1,true⟩,⟨1427,1,true⟩],1453,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1409component_01Block88 (.nil))
      29 2623 0xbad2abb098620de899388d713d285bed28108f6dfcb82af06c681ea9bab02fcf59980e501e4c6a8cda377dbd8a8bd36b5a892b320d3988b850af18883d708f5f7e38508e7c4848702fcd2cbd702f7ec81ad01e4b1c78167e7fdaf4c90c2ab22cda9e514e1cca30af089bd04f8e1b302fbd4857ec6d77cfaad66b7872292ad21c49314be9b09a7f506ea89038da701eeb17ad138e12183230bad019b001a01d101c501010000180e242603021d180e0505010c1200070dce010fbb02000bb32ac1098620efafee87c913dcb6a8b7df08fbbbccc7f106c9bce2e7f502febec497fb01e5bf8fa7fd789afbeaa336d289deed20e4b985db0af6e8acc908fad3addb08ec98809902fe9be4c902f9b2d5b301e5aaa2df689eecf14cb8e0f522dfcefb14ecc8fd0af5e9a304fbafed02fd9cdb7f89c97dbcb366ed9922a4b321c49314c98509aceb06edd7038ef901efaf7ad138ff21b9230bb3019e001a01be01ba010200000fa502000bbf2acd09862191fda485ad13f197fc839b0984f3cfd2f506d0b2d481890381d19ac6a701e7b0dcddb17999c2edef378bccf7e12186fafb870b82a8fead09848ac38708f5bff8bd0381ae96ad02fcbffdbf01e79bda9b698ccbf54d899e89238499a71582c2b10b81a8ef0580cce10380ae8701808fad7ec0bf67d9bd22c8bf21c49314ded909b6d706f4f303929d01f1ab7ad139bb21b9230bbf01a4001a01bc010611f6010bc92ad7098621aee8bbd8eb1482bed7828d098ce2a7c6e306d694f2abaf0384a0e2c2a101e8fa87f4c77a82fe869937bbc4f79721a3dcc7c10b8bf497eb098bf8bfc108fda19cdb0383fdbfeb02ff8b89c901e8e4f38d57000601bc01cca6af23a2d7a11594e7c70b8af3990f000501bc0182fcc10180feeb7faec968b3db22e6c921c49314f0df09bef106faf50394fb01f2fd7ad139ed21b9230bc92b001a01bc019301000601bc01cb2ad9098621b4cada83911485f9cfced7098eabd2ddf906d7a8c59a9d0384e3f0f4d301e9a2aa92e57a9889f1bb37c59090d521a9bcf0b30b8de9d091098dc1d8b308fee7f0e10384c0c89102ffcda5cb01e98d91d756000601bc01d9db9d23a8e3d31598bbe50b8ce8bb0f000501bc0183bfb3018195917fc4cb68c5e122eccb21c49314f4ad09c0c306fc8f0395c101f3a77ad139f721b9230bcb2b001a01bc018f01000601bc01cf2add098621c08f96d7dd148cefc0e7eb0991bea98ca506d9cfeaf7f90385ea8dd9b701e9f2eecfa17ac2a1c7ff37d8a6c3d121b4fdc2970b91d4c0dd0990d48a970981f598ed0385c6d8dd0380d1ddcf01e9ddceeb56000501bc014df4c4f923b4fcb7159fe4a10b90d2ff10000501bc0184c5970181c1dd7ff0cf68e9ed22f8cf21c49314fbc909c3e706fec30396cd01f3fb7ad13a8b21b9230bcf2b001a01bd018901000601bd01d12adf098621c5f1b582831490aab9b4b5099387d4a3bb06dae3bde6e70386ad9c8be901ea9b90edbf7ad7adb3a137e1f1dd8f21baddeb890b93c9f98309929da3890983bbecf3038689e183038193f9d101ea85edb556000601bd0181f9e723bb88e915a3b8bf0b92c8a10f000501bd018588890181d883018086d168fbf322fed121c49314ff9709c5b906ffdd03979301f4a57ad13a9521b9230bd12c001901bd010f8502000601bd01d52ae3098621d1b5f1d6cf1497a0aacdc909969aaad1e706dd8ae3c4c30387b3b8f0cd01eaebd5a9fb7b81c589e537f588908b21c69ebced0b97b4e9cf0995afd4ed0986c994ff03878ff1cf038298b1d501ead6aac956000601bd019ce3c323c7a1cd15aae0fb0b96b2e50f000501bd01868ded018284cf0180b2d5699fff238ad521c4931586b309c8dd07829103989f01f4f97ad13aa921b9230bd52c001a01bd01ff01010000000bdb2ae9098621e2dcccd5c114a1d194b3a7099af6ac97a906e0c5dc918d0388fce487e301ebe4bc84d57bc0e8cbcb3891e9dcc521d7bfb7c30b9d9592c1099a8b9fc3098b9d91910388d98ac10383df85db01ebcf86a75d000501ba014ec5828d23d9c6e315b5ddd50b9c92cb10000501ba0187d6c30182c7c10180f4db69d691239cdb21c49315919d09cdd30785df0399f101f5f77ad13ac721b9230bdb2c001a01ba01f501000504e001e302000be72af5098614b6b2e7fee309a4aeafa2ad06e7bbcdaaa1038c8fbab68f01edd689ba897cbfafcf9738cbacf5b921fa81acef0ba8d5e4a509a3c2b4ef0994c589b5038bebbca50386ecade701edc0bde354000601eb0195bfa123fe918f15cbd7890ba7d2970f000501eb018ae7ef0183cda50181f8e76ac2b523c0e721c49315a6f10e98a5078cfb039d9501f7f37ad13b8321b9220be72c001a01eb01e2010200000605040101010414390604410108030110000000090c0103050e0307151b1701032d12030202122c000501010701bd0100000bf32b81098614cb94bbca9f09ade6b2adb106eeb1bec3b5038fa290e4bb01efc7d6efbd7dbdf6d2e33984f08ead229cc3a29b0bb496b68909acf9ca9b099ded81d9038efdee890389f9d5f301efb1f59f53000501bb014fe5fcb524a2dbbb15e1d0bd0bb391e310000501bb018df99b0184d3890182fcf36baed923e4f321c49315bcc509e1ab06dab703a0b920000601bb01bf21b9220bf306001a01bb01cf0101000001070081000bfb2b89098614d9809dfcc709b48bdf8a8906f38089feed0391aecaae8301f0e8dfe8b57e92a5ffeb39ab9cf4a522b3c4c5e30bbbec97a109b39eade309a487d1f103918a8fa1038c82c5fb01f0d2efc75b000601ba019bcfed24bb8d8315f0a1b50bbae6eb0f000501ba019084e30185aca10183d4fb6bf6f123fcfb21c49315cafd09e7f306dab703a2d120000501ba013be721b9220bfb07001a01ba01c301000502f101b302000c872b95098614ede1f1c88309bdc3e2958d06f9f5fb98810394c1a0dcaf01f2daad9de97f90ed83b739e4e08d9922d686bb8f0bc7ace98509bcd5c38f09adafca9503949cc185038f8fee8701f2c4a78354000501b70150ec8d8124dfd7af16869ae90bc6a6b710000501b70193968f0186b2850184d9876ce39524a18721c49315e0d109f1df06dab703a5f520000601b701a321b9220c8706001a01b701b201000502f1010c8d2b9b098614f892dbade109c29fe3dacf06fdb0f3e4cb03968acbf3c501f3d393f8c37fd090c59d3a81c1d9d322e7a7b5e50bcd8d91f709c1b18de509b283c6a70395e5d9f70390d6c28d01f3bd82e151000601ba0194abcb24f1fcc5169197c30bcc869d0f000501ba0194dee50186f4f701859b8d6d99a724b38d21c49315ebbb09f6d506dab703a7c720000601ba01c121b9220c8d06001a01ba01a9010100000ea502000c912b9f098614ff88ccc6f509c5b2ba88fb06ffd899c2a7039790e8d8a901f4a3d8b4ff7ffaa89be13a94d88ccf22f2e887c90bd0f882c309c4c3bfc909b590eeb30396ebeac30391dafa9101f48dbff5019e98e4bf51af95a724fe95a91698bfff0bcff0e106db85850395e4c90187a1c30185c7916dbdb324bf9121c49315f2d709f9f906dab703a8d301ea8f7ad13cd521b9220c910b930b810983038101e701a5694d372321150f0b07050301130ea4010201bd00370101000100
      (by decide) ⟨726, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1409component_01Block90 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1409,1,true⟩,⟨1427,2,true⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 160 0xea702000506019d01000506019301000506018d020100000e830700052301ff02020115160604140902060202330c0901010212050dfd1800052901ed0100050601e70100052301e1021d03010101490906020202010e091404140812050ddf020300000ddf1e00050601d90100050601d30100050601cf0100050601c90100050601bd0100050601a90100050601a1020100000d9d02010900450101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1409component_01Block91 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1409,1,true⟩,⟨1427,2,false⟩],1429,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1409component_01Block90 (.nil))
      36 229 0xff70200054401ef02421e110716021107290403090602060210050fed1600052301e3021802150339020402020203180f0206010f0201010201010218050fe11e00053d01d30100051c01cb020e040418471910040303020708080e050200000fc71700052101bd0216062e020e130602061912061102020410050fbb020300000fa71c000506019501000506019101000506018b010005060187020100000f810700050601f70100050601e30100052201d1021104031231110203030201151b0109040202070114050200000ec51d00050601b5020100000eab02010900450101000100
      (by decide) ⟨714, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1409component_01Block92 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1409,2,true⟩,⟨1427,1,true⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 156 0xea702000506019d01000506019301000506018d020100000e830700052101ff0212120d0d020202023310030101011000052701fd0100052701ed0100050601e70100052101e1020d0417103304021b11070c010405010210050ddf020300000ddf1c00050601d90100050601d30100050601cf0100050601c90100050601bd0100050601a90100050601a1020100000d9d02010900450101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1409component_01Block93 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1409,2,false⟩,⟨1427,1,false⟩],1429,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1409component_01Block92 (.nil))
      36 228 0xff70200053a01ef021b0116020a0b190f040403250803160310050fed1600051901e3020b300c17180219180a0a020101010e050fe11400054501d30100052601cb020e29010519130800050a0129070208060500060101010218050200000fc70900051f01bd0205013b0b035812080201033017020e050fbb020300000fa71a000506019501000506019101000506018b010005060187020100000f810700050601f70100050601e30100052401d1020711071825020202020101131b02010904040501010116050200000ec51f00050601b5020100000eab02010900450101000100
      (by decide) ⟨714, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1409component_01Block94 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1409,1,false⟩],1429,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1409component_01Block81 (.cons rankEight1155Head1409component_01Block80 (.cons rankEight1155Head1409component_01Block78 (.cons rankEight1155Head1409component_01Block76 (.cons rankEight1155Head1409component_01Block87 (.cons rankEight1155Head1409component_01Block85 (.cons rankEight1155Head1409component_01Block83 (.nil))))))))
      21 2346 0xfe902000b992aa9098620aa988fb48d13b2f4efd2bb08e8ccb2dfd506bbd1cff0e902f899bbcac701e1dc8a9391769df9908f35df88c1c1209fb8a7a70adfe88d8d08e7e5efa708d881bbcb02f7f7a58d02f2d5e99901e1c7c9bb66c3b8d54b97ede92296bdc714c0d8910adeeb8f04f0f6c102f6faa77cfe8d7b9e996582cb21d69921ca95149a8f0997c106de850387eb01eb8d798b37fd2183230b99019e001a01bd01e801000507cf01dd0100050cb001af098620bbc1f7db8b13bda7c7e9ed08eda9a0d38306bf8d97f8cf02f9e38af18101e2d586c3e776dda7fef935fbefa2b720b0dcaea10ae5c9ba8b08ecc2a6a14000060cb001f9c0e28b0400060cb001e2c0baed66fab2834bc093cf22a8e68114cbd6e70ae4cbf904f3c5b702f8c3a17dc18b23000a0cb001ca950200180cb0011a01dd01dc010200000401031504170f1c010301191304010b0105010102010102181e00080ad301cd02000ba72ab7098620d2cf82e4b313cb95e8898508f3cfddeceb06c3dccdadd702fbeff4cef901e3f6acafaf77b1e6bdb136a2a2f8ff20c7e1e2990aeda0cbb308f2e89a994600060c8d01fbcdb3b30400060c8d01e3e1d28567c3d3eb4bf5f0d722c19bf914daaaaf0aeca2b104f783ff02facf997e9ab323000a0c8d01ca9502000f0c8d017ae70200070c8d011a01ba01cc01020300050c8d01060ad30195c8a98713d28cf898d108f6e2fcb9df06c684a8889b02fcf6a9bdf501e4c6ffa59377dc85dccd36b5bce4a320d3a4bc950af18c948708f5fb94953b00060c8d01fcd3dc870400060c8d01e4b29dd167e8a4df4c90df9b22cdb6f514e1d4930af08dcd04f8e3a302fbd5957ec78723000a0c8d01ca9502000f0c8d017ae70200080c8d01950100190ad3010c0c8d01bd098620e3f8eb8bb113d5c8c0a0b708f8accbe09906c79895b5bd02fdb9c3f5b301e4efa8e08577f195ac9b36bf89d9f520d985e9930af381f8b108f7c4d1934000060c8d01fd96f0b10400060c8d01e4dac3b767facd994c9e96bd22d3c4b314e5a9850af2839b04f9d2f502fc98937eddb123000a0c8d01ca9502000f0c8d017ae70200070c8d011a01bd01c10100050c8d01b70100050c8d01c3098620f5a2d3b2af13dffb98b7e908fd89b9d3c706cad3ddbda302ff83939bed01e5e8a590db78b0c49b8536dbf0baeb20eaa9f08d0af8e3a5af08fca1888d4000060c8d01fee0adaf0400060c8d01e5d3b4e968b1c6c74cc6bca322e5eced14f0a7db0af7e48504fca1eb02fde18d7fa0af23000a0c8d01ca9502000f0c8d017ae70200070c8d011a01be01b6010200000fa102000bbf2acf09862197f6a480ab13f4e0c8e6cd0986c395baa306d1caedccef038296b1e8e101e7da9df28779afa1f8d93795bdfcd7218cf1fe810b84a5ffab0985d9f68108f5bff8bd0381f3a7ab02fcbffdbf01e7c597cd699fb9a34d9787ef238abde11586a5870b83a5d90581bfd70380f3810180a6ab7ec0bf67d9bd22c8bf21ca9514ded909b6d706f4f303929d01f1ab7ae739bb21bf230bbf01a4001a01bc01a001000604e001c92ad9098621b4e6d1ebfd14868ab18dcb098eb3a1fac506d7ae90af990384e6b5fe9701e9a3ed98c17a98f086df37c5bec8f121a9d8def70b8df2f4fd098dc9a6f708fda19cdb0384c38cfd02ff8b89c901e98ed4cb56000601c301da9c9923a981971598cdc10b8cf1df0f000501c30183c1f7018195fd7faec968b3db22e6c921ca9514f0df09bef106faf50394fb01f2fd7ae739ed21bf230bc92b001a01c3018f0100080698010f8d02000bcb2adb098621bac9f4cea71489c5f995b1098ffcf1a0ff06d8c1fddcbb0385a9d0b5d501e9cc96d3b37aadffd6ad37cf8bbec321afba8bf50b8fe8d9a7098f92e3f508fee7f0e1038586a1a702ffcda5cb01e9b6fab1019eb595894de7d3bb23af8ed5159ca2b30b8ee7ad06dc9f93038484f50181aca77fc4cb68c5e122eccb21ca9514f4ad09c0c306fc8f0395c101f3a77ae739f721bf230bcb0b9501a2001801e1018c01000a07d0011e07c8010fd502000b9f2ab3098620c792e9d08713c4a4f2c9d108f0bfa8b8df06c1b6fbc39b02faeab892f501e3a6a1d8937787ed89cd368f9aa7a320bca9b1950ae9b8bb8708efd8899508dcd5b7dd02fac8838702f49cbd9f01e391ced1679fa3df4bdb9a9b22b58bf514d387930ae8bacd04f5a6a302f9ca957dee877be09f65b8dd21e89f21d69914a4f9099cb706e1d30389bd01ec8b798b389b2183230b9f019e001a01ba01d401000505ef010ba72abb098620dea89899cf13d2988ec2c908f6e886cce706c68884ebc302fcf88299cd01e4c881a8fb77dcc9eae536b5dbdf8b20d3b785ed0af192accf08f6809ded08e2f087f502fcd5b4cf02f6a5ada701e4b39fc967e8dfe74c918ac322cdcacd14e1dffb0af093e504f8e68b02fbd6ed7ec7cf7cb8a76680f52280a721d69914b3b109a2ff06e6bb038bd501edb3798b38c32183230ba7019a001a01ba01c501010000000bab2abf098620e9f2efbeb313d991dcbf8508f9fcb5d6eb06c8b0c9bfd702fdfee79cf901e598f191af7886f89bb136c8fcbaff20defdf0990af4ffa5b308f994a89908e5fdb08102fddc8db302f7a9e5ab01e5848885688dbdeb4cac82d722d9e9f914e98caf0af480b104fac5ff02fcdd997ef4b37ce4ab66a581228cab21d69914bacd09a6a306e8ef038ce101ee877b9338d72183230bab01a0001a01be01bd0101000001070081000bad2ac1098620efd89b90e513dccec3bda308fbc6cd9bed06c9c4ebe9e102fec299decf01e5c1a985c9789c8fb3d736d2cce8f920e4e1a5af0af6f5e1e508fadeadaf08e7c4848702fe9fb9e502f7ec81ad01e5acbca3689feced4cb9bee122dff9cf14ece2c90af5f6d704fbb5f902fda0af7f8ae57cfaad66b7872292ad21d69914be9b09a7f506ea89038da701eeb17b9338e12183230bad01a4001a01bd01b9010100000faf02000bb32ac709862181889e87fb13e784f8b7fd0980a593eaf306cd81d2e7ff03808cb1a3d101e6bad0e29778dbd4fcc936efbdf2e720f68bc4f10afcd996fb08ffbcbcf108ec98809902ffe9befb02f9b2d5b301e6a5d8fd68d6f9f34ce1f2ff22f2a8d114f7e5970afbd9c904fe85e702fee9f17fcdfb7dbcb366ed9922a4b321d69914c98509aceb06edd7038ef901efaf7b9338ff2183230bb30b990b810983038101e701a5694d372321150f0b07050301130fae010201c0001d0101000100
      (by decide) ⟨714, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1409component_01Block95 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1409,1,true⟩,⟨1423,1,true⟩],1581,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 2282 0xe8302000caf2bb9098615aba68094a709d9bfe8e6a9078eb7aadc8d039deacdcce301f8a6aec7d5018287f3e8cb3b8f9dafc523bcab9cc30be9b989c109d8cf84c309ccb4db8d039dc581c10399bc9eaf01f88fe7a7019de083ab52dacd8d25cc8be316c7a0d50be8afcb06d8d0e9039cbbc30189bec1018891af6fcc8d2599af21b88f16a8e90a92c706d88303b0ed0190000501e7013deb21ad220caf07001901e7010e820102000004191305061b0303010201020101012f010c03030103010218000000090e022f0106121501010118160e3000050a8a01011402000b0a8d01bd2bc7098609e4bd9db2cb0796bdfbfab703a1bf89e69901fabfb98a8f01839b91dad13bd293d7df23e4bf81b90bf6eaab9309e3cbb9b909d7a3a7b703a1999393039d8be2bd01faa8d8a571e3f9cb49cef98325f6d39957000901b001b5c2df03000501b0018ada9370cab725c3bd21b88f16c28b0a9e8506d88303b4d718000601b001b121ad200cbd06001a01b001f101000502dd01ed02000cc12bcb098609e7cee3a3e70798e4b7dec303a2c4f6b6cd01fb8fe0d3fb0183c59a9fe53be5a39a8b23effbc2ed0bfad3ebcf09e6dcdaed09dab0cfc303a29ef3cf039e909ac101faf8f8c97288b6e753000501ad0182e7cd03000901ad01b7a18b03000601ad0186cf70eec325cfc121b88f16c9a70aa1a906d88303b5e317000601ad01c521ad200cc106001a01ad01ec01020000000cc72bd1098609eca98c8dd1079c9e91b4d503a48dd9af9b01fc889c82dd018484a787c33c81fabdcd248196a4fb0c80b28ca909ebb6ccfb09df84cbd503a3e7c4a9039fd6eec701fbf1a8ff72bf92d156000501b00195869b03000901b001b9eecd03000601b001c9a971a4d525e1c721b88f16d4910aa69f11000501b001b501000601b001e321ad200cc706001a01b001e501000502e101e302000cc92bd3098609edf1ef869f079db1afa6db03a4d0cfd7b501fcb0afe7d3018499abaa8d3c8bc29ee32486f4c5d50c82a6ecc709ecff9dd509e0cb9fdb03a4aab4c703a0998ac901fc99b99172d1b19f53000501b1019b90b503000901b101badde303000501b1018bdfc771b6db25e7c921b88f16d7df0aa7f106d88303b7fb18000501b1013eed21ad200cc907001a01b101e201000807a401000ccd2bd7098609f183b4f7bb079fd7eb8ae703a5d6bca7e901fd80d7b1bf0184c3b3efa13c9ed1e18f2492b187890c8690ad8309f090bf8909e3d8c7e703a5b0958303a19dc2cd01fce9d9b572f5eebb51000501b001a7a4e903000901b001bcbc8f03000601b0018c8371dae725f3cd21b88f16defb0aab9506d88303b98717000601b0018121ad200ccd06001a01b001dd01000504c901d702000cd32bdd098609f5dddde1a507a391c4e0f903a79f9fa0b701fdf992e0a1018582c0d6ff3cbba984d124a3cbe9970c8beecddd09f4eab19709e8acc3f903a6f8e5dd03a2e496d301fde289eb73accaa553000501b001b9c3b703000a01b00189d102000601b001cedd7290f92685d321b88f16e9e50ab08b06d88303bad917000601b0019f21ad200cd306001a01b001d601000505eb01d502000cd52bdf098609f7a6c0d9f307a4a4e2d2ff03a7e295c8d101fea1a6c597018597c4f9c93cc4f0e5e724a9aa89f10c8de3adfb09f6b381f109e9f397ff03a7bbd5fb03a3a6b2d501fe8a99fd73bee8f353000501e901bfcdd103000901e901bff8e703000501e9018ce4fb72a2ff268bd521b88f16edb30ab1dd06d88303bb9f18000601e901a921ad200cd506001a01e901d401020000100b04020218011113070543160301041000000002020202021e00060101010d0402030101013c0603020115330c060102020117014819241a000a05c7010cdb2be5098607a7debca99103a9aaf8c19f01ff99e1f3f90185d6d1e1a73ce1c889a924bac4ebff0c93c1ced509fb8cf3ff09eec7949103a984a6d503a4ed86db01ff82cab373f5c4dd4a000501aa01d1ec9f03000901aa01c2c6a903000501aa018da7d572d991269ddb21b88f16f89d0ab6d306d88303bcf118000601aa01c721ad1f0cdb06001a01aa01cd010100000dc302000ce52bef098607adbed1e3af03abf9c88aa10280e2c4ecc70186bfe78e993d91aeef9724d79c8fc10c9d89afeb0a82f887c109f6a8b8af03abd2d7eb03a7b892e50280cb9b8d74d0dde349cef98326f09fa15b000901a801c6f29703000501a8018e96eb73b3af26bbe521b88f178aa30abeed06d88303bfcf18000501a8013ff921ad1f0ce507001a01a801c201020000010700810dad02000cf92c83098603b196e79ca50283f48adde301889291e7fd3df0fcbaf32590cad6c50cb098f2970a92ceaec50a85eb80eb03b0efba9703acceaaf90283dcbcc176878fef51000501a401ad85a503000901a401cfc9f303000501a4018ff59774e7eb26f7f921b88f17aeaf0acfa106d88303c58b18000601a401dd21ad1e0cf906001a01a401ac010200000da702000cff2c89098603b2dfca94f30284ecc68cc50188d19ecfdb3e8dd3deb525a1e5b8d30cb5f792f10a97a8a0d30a8abefcfd03b2b88af103ae94feff0284d4ecf776bdebd94d000501c501bfa3f303000901c501d297b503000601c501b7f1759dfd2789ff21b88f17b9990ad49706d88303c6dd17000501c50140fb21ad1e0cff07001a01c501a6010200001306240302791818051808080312000512011706010519251c190c01060401010e0f000a02bd010d832c8d09860285bcedd6b10188fba794ef3ea0e3a0e125ada1fa870cb9e0d3ad0a9ab9c2870a8dcca58903b3bdebad03af99b7830285a58d9b76e2a8f53e0005019b01cbb8a7030009019b01d3f5e1030006019b01e4ad75c28927968321b88f17c0b50ad7bb06d88303c7e9170006019b018f21ad1d0d8306001a019b01a1010005019b010d852c8f09860285e581bba7018990abb7b93eaaab81f725b3809ae10cbbd5b3cb0a9c8292e10a8f92f98f03b480dbcb03afdbd3850285cd9dad76f4c7c349cef98327d1c2c11489f2bb0ac291a505d4e4f702ef90ad0190facb75d48f279c8521b88f17c4830ad98d06d88303c8af01e9bb7aa5419921ad1d0d850b8f0b810983038101e701a5694d372321150f0b07050301130d9f0101019800330101000100
      (by decide) ⟨790, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1409component_01Block96 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1409,1,true⟩,⟨1423,1,true⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1409component_01Block95 (.nil))
      30 2657 0xbcb2ad5098621a8cca4ece513fee0fcc1a3098b8995d7ed06d4f5d495e10383d8b1f2cf01e8ced191c979ec9ea7d737b199b4f9219dc2b9af0b89ebbde5098a9fc1af08fee7f0e10383b595e502ffcda5cb01e8b9c0a358000601bf01bdeae1239c8dcf1590eec90b88ead70f000501bf0182b4af0180e6e57fc4cb68c5e122eccb21b88f14f4ad09c0c306fc8f0395c101f3a77aa539f721ad230bcb2b001a01bf019701000503ae019102000bcf2ad9098621b48ccfe1a11485d4afedc7098e9adbc98906d79c8ff9ed0384de9ec38301e99ef8dbb57a96a6eceb37c4a8f7a521a8fefae30b8dd4fea1098db0e2e30981f598ed0384baf6a10380d1ddcf01e989e0c75a000601ee01d8caed23a8a283159894b50b8cd3eb0f000601ee01b9e3018193a17ff0cf68e9ed22f8cf21b88f14fbc909c3e706fec30396cd01f3fb7aa53a8b21ad230bcf2a001a01ef0190010200002704010101011918180f04030214040f08010c0604010101180000003a401f030e091202010202010c2e000a13bb010bd12adb098621b9ece59bbf14898e89c3d9098fe3bec1d706d8afadebf30385a194eb9d01e9c78cc0ab7aabab8fb537cdf0d8bb21aedd9bbd0b8fc9debf098ef9b3bd0983bbecf30384fde6bf038193f9d101e9b1f0d957000501c0014de5faf323aeac9d159be7ab0b8ec8b510000501c00183fcbd0181a9bf018086d168fbf322fed121b88f14ff9709c5b906ffdd03979301f4a57aa53a9521ad230bd12c001a01c0018d010100000f8702000bd52adf098621c5ad908ffb149081bceffd0992f584b2f306dad5e9cfff0386a781bbd101ea97b48a977ad5b3d4c937e1809ae721ba99dcf10b93b39efb09928ad4f10986c994ff038683c6fb038298b1d501ea8290fd60000601c00180daff23bac0d115a38d970b92b1c90f000501c0018581f10181d5fb0180b2d5699fff238ad521b88f1586b309c8dd07829103989f01f4f97aa53aa921ad230bd52c001901c0010f86020005098c01fd02000bdb2ae5098621d6cdd0bed5149aaec9f2b30997cfad9cdd06de8fc3a6910387efe4b49f01eb8fefb8f97b94c0bca737fdd7bea921cbb4beff0b9991bfd50996e4c6ff098b9d91910387cc97d50383df85db01eafac1b35a000601b701a8eb9123ccdf9f15ae85f90b988fa70f000501b70186c9ff018298d50180f4db69d691239cdb21b88f15919d09cdd30785df0399f101f5f77aa53ac721ad230bdb2c001a01b701fc01000504db010be72af1098614af88e3f79f09a183fef0b106e582f6d2b5038b81aaa5bb01ed80e696bd7c92da8be338b78685ad21edea839b0ba4ce818909a098ab9b0994c589b5038addb9890386ecade701eceba29f51000501d2014ef98bb523f19cbb15c3f7bd0ba3cae310000501d20189da9b01839e890181f8e76ac2b523c0e721b88f15a6f10e98a5078cfb039d9501f7f37aa53b8321ad220be72c001a01d201e9010100000611022c0d0303020101020101013e0b15000901d201d702000bf32afd098614c3e2fdfc8b09aab8d0c48506ebf6a9fed9038e92f096d701eef1dcf4817d90f3db9f38f0b4ccb122909fc7b70bb08ac2bd09a9cc8fb7099ded81d9038deedabd0389f9d5f301eedc838b54000601d201c9abd92495d9d715d9e9810baf869f0f000501d2018ceab70184a3bd0182fcf36baed923e4f321b88f15bcc509e1ab06d88303a0b920000601d201bf21ad220bf306001a01d201d6010200001705181006020f030103013112010501101600070bdb010ecb02000bfb2b85098614d1c9e4d4d309b0dbdca6bd06f0c3a1c6f103909ec9b7bf01f092ac87d97de584e5c73996d3d18922a798ca9f0bb7ddc3b509afeed29f09a487d1f1038ffa9bb5038c82c5fb01effcc3d355000501b7014ffeebf124ae82bf15e8b4d90bb6d8c710000501b7018ef59f0184fcb50183d4fb6bf6f123fcfb21b88f15cafd09e7f306d88303a2d120000501b7013be721ad220bfb07001a01b701ca01000605e601872b91098614e6a3fed9bf09ba90adfa9106f7b6d4f3950393b08fa8db01f283a2e59d7ee39eb58339d082988d22c9ce8ebb0bc39a84e909b9a2b6bb09adafca9503938bbce9038f8fee8701f1eda4bf50000601ba01cf8c9524d2bfdb15fea69d0bc294830f000501ba019285bb018681e90184d9876ce39524a18721b88f15e0d109f1df06d88303a5f520000601ba01a321ad220c8706001a01ba01b9010100000eb102000c8d2b97098614f0d18bdbf509beead6e3fb06faf0aec9a70394f8f2a1a901f2fbde93ff7fa2ab9ce139ecd9bbcf22dae8f0c90bc8f8a5c309bdfca8c909b283c6a70394d48dc30390d6c28d01f2e5d4f55a000501ba0150f79ca724e4dea916899eff0bc7f1e110000501ba0193cdc90186c4c301859b8d6d99a724b38d21b88f15ebbb09f6d506d88303a7c720000601ba01c121ad220c8d06001a01ba01b001000501ba01ab02000c912b9b098614f7c4bf889909c1fc9cd59706fd96eaadb30395fedef1dd01f3cc85ddeb7fccb3e1f539ffe8fdfb22e6a5b1fd0bcce1e5ff09c18dc9fd09b590eeb30395d9edff0391dafa9101f3b5f59954000601bb0191fcb324f0f2dd1690c4eb0bcbdaf50f000501bb0194d2fd0186f0ff0185c7916dbdb324bf9121b88f15f2d709f9f906d88303a8d320000601bb01d521ad220c9106001a01bb01aa010200000ea302000c972ba109861581f1cc8acf09c6d6c5bf810780d0c483c50397c7c1eaab01f4c4c18ccd01808bc0c9d33a9cc0a1bd22f7c0948b0bd2c086d909c5e7bc8b09b9e4eac50397a2bed90393a1ce9701f4aea5cf5b000601b801ba8cc5258391ab169bbdcd0bd1b8d30f000501b801969b8b0187b3d9018689976df3c524d19721b88f15fdc109feef06d88303aaa520000501b8013cf321ad220c9707001a01b801a201000504b6010c9f2ba90986158fd8b2e39709ccf9d1a1b907859dbbcbdd0399d39b8b9301f5e590a0a50180dfd1d3fb3ac2dfa695238eb996f30bda9387d109cc89fef309bfffbadd0399adffd10395aabe9f01f5cee69752000501bf0151efccdd259bba9316aa89a50bd98afb10000501bf0198a5f301888cd10186e19f6ebbdd24e99f21b88f168bf90a85b706d88303acbd20000601bf019b21ad220c9f06001a01bf0197010103000701bf019302000ca32bad09861596cbe68fbb09d08b9792d50787c3f7afe9039ad987dbc701f6b5b7ea91018189da998f3ad5eee8c12399f5d8a70bddfcc88d09cf9ba0a709c38ce2e9039ab3e08d0396aef6a301f69f86bb55000601bf018aace925a7cec716b1af910bdcf48f0f000501bf0199aba70188b98d01878da36edfe924f5a321b88f1693950a88db06d88303adc920000601bf01af21ad220ca306001a01bf019201020000010700810e8902000cab2bb5098615a4b2cce88309d6aea2f58d078c90eef881039ce4e0fcaf01f7d686fde90181ddeba3b73afc8ded9923b0eedb8f0be5cfc98509d5bde38f09c9a7b381039cbfa1850398b7e6ab01f7bfc783019de083ab52bfed8125bff7af16bffae90be4c6b706d8d0e9039bb68f018992850187e5ab6fa881258dab21b88f16a1cd0a8fa306d88303afe101e9bb7aa53dd721ad220cab0b8f0b810983038101e701a5694d372321150f0b07050301130e88010201c200390101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1409component_01Block97 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1409,1,true⟩,⟨1423,2,true⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 203 0xea50200050601990100052f01950202010102020700070101015b04012e240105020102010101304716041e050e93020300000e89020100000e852200052201f30215030302041b102b0802110a11070b080202011500074001ed0100050601e70100050601e50100050601df0100050601d90100050601d50100052201cf0213021b0e0a1810010202030a0c19010904040701141700052601c30100050601ad0100050601a7020100000da30215080d2a1617022f01010d0c0c050200000da102011d00430101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1409component_01Block98 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1409,1,true⟩,⟨1423,2,true⟩],1433,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1409component_01Block97 (.nil))
      36 204 0xff70200050601eb0100050601db0100050601d30100052201cf020e03121d0118130900053f011619010210030301140900053801c30100050601af01000506019d010005060199010005060193020100000f8f02182a06180f0731030208050214000501010112050200000f890800050601ff0100050601eb0100053c01d902120403161a210804300309030301010810050ed71600051b01cd02150105101e032905011916021104010310050ecb020300000ebb1c00050601b3020100000ead02010900450101000100
      (by decide) ⟨716, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1409component_01Block99 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1409,2,true⟩,⟨1423,1,true⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 180 0xea502000506019901000523019502020202020118445d0202021332150710080112050e93020300000e89020100000e852400051401f3020c1e47010217060900053c01ed0100050601e70100050601e50100050601df0100050601d90100050601d50100051e01cf021813051f0f020d0405012a05010a0f1100072b01c30100050601ad0100050601a7020100000da3020702040b0f011b0190191809020507010110050200000da102012200430101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1409component_01Block100 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1409,2,true⟩,⟨1423,1,true⟩],1433,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1409component_01Block99 (.nil))
      36 206 0xff70200050601eb0100050601db0100050601d30100052001cf0201021815031204171b15010101090c020101121500053a01c30100050601af01000506019d010005060199010005060193020100000f8f02140202230c022405020202171a020b030104030114050200000f892300050601ff0100050601eb0100053e01d902130623330402020218011203030a0704030112050ed71800051b01cd020402280923060501170217010b02040810050ecb020300000ebb1c00050601b3020100000ead02010900450101000100
      (by decide) ⟨716, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1409component_01Block101 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1409,1,false⟩,⟨1423,1,false⟩],1425,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1409component_01Block96 (.cons rankEight1155Head1409component_01Block98 (.cons rankEight1155Head1409component_01Block100 (.nil))))
      22 1799 0x15140183020100000fff020109000a0f9c01108102000b932a9d09862087c7cc8e9d139e91add5ab08df93c3a6e506b4db8f9cb902f586c18cf701dfeaa787e1759fa6dfbf35a5c094911ffcf3a5d70ad4a6b79d08deadedd708d3adbfb902f4e4cf9d02f18f959301dfd5fcab65d5cfe54ac7a9b921f1eff714aadce10ad3aabf04ebd99102f3e8d77bf89d7adc9364ccb921c49321b88f148fa50992cb06dab703869901ea8f798b37df2183230b93019e001901bd01108002000501bd01fd02000b952a9f0986208da7e1c8bb13a1cb87abbd08e0dca69fb306b5eead8ebf02f5c9b7b59101e092baecd775b4ab828935af87f5a72082d1c6b10ad69b97bb08dff6beb108d4f493bf02f5a7bfbb02f1d1b19501dffe8cbd65e7eeb34ad4d9bf21f7fa9114aeafd70ad59f8904ecc8a702f4abb17c8ebb7af29564debf21ca9521b88f1492f309949d06dbd10386df01eab9798b37e92183230b95019d001a01bd01fc01000501bd01f502000b992aa309862098e88cbcf713a8bebad7e108e3edec90cf06b894e8f2cb02f6cfa485c501e0e2e2b6c375deb3c79d35c297b7d3208e8e87e50ada84d7f708e387dfe508d881bbcb02f6ad9ff702f2d5e99901e0ceace1668cabcf4aefb9cb22848ec514b5d5c30ad9889d04eea6d302f5b0e57cbaf77b9e996582cb21d69921b88f149a8f0997c106de850387eb01eb8d798b37fd2183230b99019d001a01bd01f401000501bd01e902000b9f2aa9098620aa88ccebd113b2ebc7da9708e8c894fab906bbcec2c8dd02f89886fe9301e1db9de5a5769dc0aefb35deeedb95209fa8e9f30adfe2f8d108e7e1d1f308dcd5b7dd02f7f5f0d102f49cbd9f01e1c6dd9766c387b94b97c9dd2296ad9314c0cea50adee5fb04f0f49502f6f8f37cfdd17be09f65b8dd21e89f21b88f14a4f9099cb706e1d30389bd01ec8b7aa5389b2183230b9f019d001a01bd01e801000506a401d902000ba72ab1098620c189a2d4c913c0d2aeb2df08eeeba0dcf106c09bba90f502faa3e09efb01e2fbecf8fd76f1d1b9a336858ddfed20b6a1ecdb0ae7b5f9c908ee8494db08e2f087f502fa81b1c902f6a5ada701e2e79ddf678c81f14bcd89f522aed5fb14cf99fd0ae6b8a304f4b0ed02f983db7dd6c97cb8a76680f52280a721b88f14b3b109a2ff06e6bb038bd501edb37aa538c32183230ba7019d001a01ba01d801000507e3010bab2ab5098620ccc9cdc98513c7c5e1df8308f1fce6ce8d06c2c1f5f58102fba9ccefaf01e3cc94c2e9779bd9feb736989da29920c1deae8f0aeb9fba8508f195b68f08e5fdb08102fb87928502f7a9e5ab01e3b7be8367b0bf8d4be7ea8122baeaaf14d6bfe90aeaa1b704f68f9902fa898f7e83857ce4ab66a581228cab21b88f14bacd09a6a306e8ef038ce101ee877aa538d721ad230bab019a001a01ec01d101010000101e1a0213023317010211060c0000001b2a031301030f09011502012c040e0105020201142a000501010601c0010000000bad2ab7098620d2a9e383a313caffbbb59508f3c5c9c6db06c3d593e78702fbecc397c901e3f4a8a7df77b0dea18136a1e583af20c7bccee90aed949aa308f2de86e908e7c4848702fbca82a302f7ec81ad01e3dfce9567c2dddb4bf59a8722c0f4c914da92df0aec968104f6feaf02facbe97e99a37cfaad66b7872292ad21b88f14be9b09a7f506ea89038da701eeb17aa538e121ad230bad019d001a01c101cd01010000010700810fc302000bb32abd098620e3caa3b1fd13d5acc8b7cb08f89ff2b0c506c78eedbd9902fdb5a6909701e4ece3d6c177efeb88df36bebca6f120d8d7b0f70af2f2bafd08f7b7f8f708ec98809902fd92d2fd02f9b2d5b301e4d7fecb67f9b9c54c9daa9922d3939714e58bc10af1f3df04f9cbf102fc93f77edbfd7dbcb366ed9922a4b321b88f14c98509aceb06edd7038ef901efaf7aa538ff21ad230bb301a7001a01bd01c201000501bd01ad02000bbf2ac9098621868ba48fb113ea86e2bcb70981d4c4849906ce82a0e9bd0380c6ec81b301e6dddab48578ee84d89b36f7eaedf520fb8cf5930afeaefcb10980ebdd9308f5bff8bd0380a3f4b102fcbffdbf01e6c8dfb768e6f1994cedcabd22f7d0b314fafd850afdaf9b04fee6f502ffa4937fe1b17ec0bf67d9bd22c8bf21b88f14ded909b6d706f4f303929d01f1ab7aa539bb21ad230bbf019d001a01bf01ac010200000f9b02000bc92ad3098621a2ec8fb2c713fba7a2eb910989c0b2df9f06d3e2b6a3db038395bbcab501e8a6bdacd379d79a858d37a7d1d3e32197e498d50b87f6ddc70988d6f0d508fda19cdb0382f2a5c702ff8b89c901e891b091019de083ab4db0badb239683b5158d9bd30b86f68d06d8d0e90381f1d50180d0c77faec968b3db22e6c921b88f14f0df09bef106faf50394fb01f2fd7aa539ed21ad230bc90b8f0b810983038101e701a5694d372321150f0b07050301130f9a010201c200290101000100
      (by decide) ⟨712, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1409component_01Block102 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1409,1,false⟩],1411,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1409component_01Block101 (.cons rankEight1155Head1409component_01Block94 (.cons rankEight1155Head1409component_01Block93 (.cons rankEight1155Head1409component_01Block91 (.cons rankEight1155Head1409component_01Block89 (.nil))))))
      20 956 0xff502000b952aa309862098eea78d8f13a8c297bb8908e3efc4eca706b89687e98302f6cfeca48d01e0e38de2bb75decaa1a535c2a1e0cb208e94a0ad0ada86e08f08e389b8ad08d4f493bf02f6ade88f02f1d1b19501e0ced889668cbfa74aefc8832284958d14b5d9bb0ad98aa504eea7cb02f5b1ad7cbb8f7af29564debf21ca9521c4931492f309949d06dbd10386df01eab9798b37e92183230b95019e001a01d101f401020000012909181404012b040d080511000901d101ed02000b992aa7098620a4b2e3e1db13afb888d49d08e7829b9ad306babdadc6df02f7d68988f101e1b3d29ef77688e1f7e935d5b893c72099d4f2910addf1d0db08e69bea9108d881bbcb02f7b3f8db02f2d5e99901e19f959d66b189d34b8ab1df2290adf114bd81f70adcf4e904f086c702f6b7917ce7db7b9e996582cb21d69921c493149a8f0997c106de850387eb01eb8d798b37fd2183230b99019d001a01d101ec010200002e04171104051315071801010c12000703ab010fe102000b9f2aad098620b5d9bee0cd13b9e8f2b9fb08ebde9ce09506bdf8a693a902f99fb4a08701e2acb8f9d176c885b9cf35f299e08120aaf5ece70ae3d1f9cd08eaf7b4e708dcd5b7dd02f8fd91cd02f49cbd9f01e297f0fb66e7f9954bb2d0a922a2d38714c7fed10ae2d4cf04f2d58102f7ffe77daacd7be09f65b8dd21e89f21c49314a4f9099cb706e1d30389bd01ec8b798b389b2183230b9f019e001a01bd01e0010200000fd102000ba72ab5098620cce2b889e513c7d4d4eca308f283c9bced06c2c6f1cee102fbabede9cf01e3cdc1f2c9779cb4e6d73698c6c5f920c1f790af0aeba7dae508f19c98af08e2f087f502fb89b2e502f6a5ada701e3b8eba367b18ded4be8a3e122bb84cf14d6cfc90aeaa9d704f692f902fa8baf7e83e57cb8a76680f52280a721c49314b3b109a2ff06e6bb038bd501edb37ad138c32183230ba701a3001a01ed01d00102000003030301031813050189051a13040311030117000516011803120b20020102021009180c03030302021213000a01c1010bab2ab9098620d8a6f4deb113cecac685b708f5969feb9906c4ee97acbd02fcb28aceb301e49e86af8577c6ccbd9b36abdcf8f520cdb7e2930aef92cbb108f4aeca9308e5fdb08102fc8fc3b102f7a9e5ab01e489a8b767d5d8994c838dbd22c79db314ddf8850aee949b04f7f1f502fb91937eb0b17ce4ab66a581228cab21c49314bacd09a6a306e8ef038ce101ee877ad138d72183230bab0b930b810983038101e701a5694d372321150f0b07050301130fc9010101b7001f0101000100
      (by decide) ⟨705, rfl⟩ (by decide +kernel)
end

theorem rankEight1155Head1409component_01_closed : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1409,1,false⟩],1411,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  rankEight1155Head1409component_01Block102

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H3_R1_H3_R1.H1 := by
  change rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1409,1,false)] 1411 3 (10^21)
  exact box_closedBelow_iff_raw.mp rankEight1155Head1409component_01_closed
