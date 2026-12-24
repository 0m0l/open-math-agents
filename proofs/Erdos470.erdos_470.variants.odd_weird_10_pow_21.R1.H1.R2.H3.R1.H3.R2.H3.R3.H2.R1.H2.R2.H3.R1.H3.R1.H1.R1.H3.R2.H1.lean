import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H3_R1_H1_R1_H3_R2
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
  private theorem rankEight1155Head1361component_02Block0 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1429,1,true⟩],1581,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      32 2606 0xecd02000caf2b8f098614d9aff9d0ad09b4a1b7a4c306f38ffdf08f0391b5e7e1c101f0ed8b87a77e94c8ebb939aca18df722b493eee10bbc86cfcb09ddeccd9109a2c8969d039fa499db038bc2dcdf01f995dc9d71a192d347b4a8a125e0b0f161000901b201b2abc703000501b2018a88db76daa52599af21ca9516a8e90f000701b201b0ed02000501b2013deb21bf210caf07001a01b201cc010006049d01bd2b9d098614f0e78eeb9709bef4d899b906faf7daa3dd0394fc9db39301f2fddeb8a57fa3b1bbfb39ed96be9522db8dbef30bc984bfd109e8eef88309ad87b2e703a2faa881038f82bbcd01fbafe4e772a1ade954000501b5018b8fa303000901b501b8b98503000601b501a58176daa525c3bd21ca9516c28b0e000701b501b4d702000601b501b121bf210cbd06001a01b501b9010005049e01b502000cc12ba1098614f7c082cea309c1fa98baed06fd95abc4e10395fe8893cf01f3cbd1d8c97fcc98c0d739ffdccbf922e69dfaaf0bccdfa8e509ec81f1ff09b08796b303a480d0d5039082b29101fc80b0b372c5fedd58000501b60197aa9f03000901b601ba98a903000501b6018bd1d576daa525cfc121ca9516c9a70f000701b601b5e302000601b601c521bf210cc106001a01b601b4010200000ead02000cc72ba709861581c5b0a2f509c6c2b8ecfb0780c1e5b6a70397c0e8a4a901f4c0bec8ff018089b387e13a9bc5e0cf22f6f6d3c90bd2a7c6c309f0dea8f909b4c6ebe503a5ca8dd30391c2a3f701fcf9a1e572fcf88b5f000501b301a9d2d903000901b301bce79f03000601b30194d376daa525e1c721ca9516d4910e000801b301b501000601b301e321bf210cc706001a01b301ac01000602e901c92ba909861584f1ea94bb09c88598fdd50781d0ce86e9039881ddd4c701f4e7b8999101809de6ca8f3aa4e8e7c122fcbef1a70bd494fb8d09f2a7e5f709b686ddcb03a68da1fd0392829f9901fda1c7cb738fa0c555000501b601afe09703000901b601bdd6f103000601b601aafd76daa525e7c921ca9516d7df0e000701b601b7fb02000501b6013eed21bf210cc907001a01b601a901000502e301a502000ccd2bad0986158bcaddf7c709cb8ad99f890783ee9fa7ed039983c8b58301f5b5abb9b50180c6cdceeb3ab7aef5a52387cface30bd7efe4a109f5badff309b986c19703a793cad103938295dd01fdf2939773b3f1b959000501ad01bbfb9303000901ad01bfb69503000501ad018cd7d176daa525f3cd21ca9516defb0f000701ad01b98702000601ad018121bf210ccd06001a01ad01a401000605e201d32bb3098609cfd2f9d19707879ad999b3039ac6a8c5dd01f6aa98a9eb018183e895f53ad39889fb2398a885fd0bddb881ff09fa9796ed09bdc696c903a8dd87cf0394c287c301feeb84c973eaeae74f000501b001cea3cd03000a01b001858b02000601b0019acf76daa52685d321ca9516e9e50e000701b001bad902000601b0019f21bf200cd306001a01b0019d0100050385019b02000cd52bb5098609d195d9e1f10788a9c1e9f5039b879df5fb01f6d191f9fd0181989bd8a33adcbb90ed239df0a3db0bdfa5b6c909fbe0d3eb09bf8688af03a9a09bf903958282e501ff93aaaf73fd93a153000501d501d4b18b03000901d501c2f4dd03000601d501b0f976daa5268bd521ca9516edb30e000701d501bb9f02000601d501a921bf200cd506001a01d5019a0102000013141f061e0e18220c030a0000000201141c0e1606010201012b010518011024000a0be0010cdb2bbb098609d5ddfa93ff078bd5fbdbbb039cc9fe86d501f7c5feeab30181d5b69fad3af8a4a5c323aec8fcf50be4edd4a70a80bd8ae509c3c5dde103aae9d8f70396c1f4cb02808c9be174b48ccf47b4a8a126e6d9c558000901b001c5c3d303000501b0018df3f776daa5269ddb21ca9516f89d0f000701b001bcf102000601b001c721bf200cdb06001a01b00193010100000e8702000ce52bc5098609ddabdae7c10791a086ee85039f8ec8f7eb01f988defb8d0182bbb7eb933ba6d3c7fd23cab291cb0bee90db990a88acbbdb09cb8596df03adb9bec9039981dcf50281d5d8df758fd6f159000501a701859cfb03000901a701c9f1ed03000501a7018ee3c976daa526bbe521ca95178aa30f000701a701bfcf02000501a7013ff921bf200ce507001901a7010e8602000503fb010cf92bd90986079cb49d939903a497deda9701fc8e9f9cc1018487bb82df3c83b28cf1248284baf70c80d6e8fd0a988b9dc709da8488db03b2d989ed039e81adc90284e8d2db76c6ebb54a000501aa01c2a3e703000901aa01d2cea103000501aa0190c2ed76daa526f7f921ca9517aeaf0f000701aa01c58b02000601aa01dd21bf1f0cf906001a01aa01ef010100000de902000cff2bdf0986079fe0d784df03a5dabeeaf101fd838c8cf70184c4d5c9e93c9f9ba1c72492dd94910c869f86db0a9ce7d4c109dec3de8d03b4a2c6eb039fc19faf0285e1c48d76fde4e353000501aa01d4cca103000901aa01d59d9703000601aa0185eb76daa52789ff21ca9517b9990e000701aa01c6dd02000501aa0140fb21bf1f0cff07001a01aa01e8010200000de502000d832be3098607a1fea8a5e303a6dca9cbad01fdd0ffad9b0184edbccec53cb1e1afab249dedcfcd0c89f9efef0a9ffacebd09e1c3c1d903b5a8efbf03a0c195f30286b28fd977a2b5d753000501a701e0e79d03000901a701d6fcbb03000601a701b2bf76daa527968321ca9517c0b50e000701a701c7e902000601a7018f21bf1f0d8306001a01a701e401020000000d852be5098607a38d90f6a503a79d9efbcb01fdf7f8fdad018581f090f33cbb84b69d24a3b5edab0c8be7a4b90aa1c48bbb09e383b3bf03b5ec83e903a18191950286dab5bf77b4de9147b4a8a127e6f4db58000901a201d7ec8d03000501a20191c8e976daa5279c8521ca9517c4830f000701a201c8af02000501a201419921bf1f0d8507001a01a201e101000601a2019d2bfd098603ada89fbeb30281cbacbf850186f6daad9b3daaa988f524e698d2930ca2889bb10ab4b5e7a309f582898703bc91f7e103a780d8ad028abdfb873f000a019c01b096c3030009019c01e2a7e5030005019c0193d4e177acd727e49d21ca9517efab0f0007019c01cef7020006019c019121bf1e0d9d06001a019c01c7010006019c01a12c8109860282999fdfa901879fc1b1f73dbcef96d924f1a98dcf0ca5e384c50ab7c8e19f09f881ecd303bd98a0b503a880cef1028b8ec6d339000a019c01bcb1bf03000a019c018789020006019c0181b577d0e327f0a121ca9517f6c70e0008019c0183010006019c01a521bf1d0da106001a019c01c3010005019c010da32c8309860282c099afbb0187b3f4f4a53dc6929dcb24f6f1abad0ca7d0b98f0ab9929e9d09f9c1deb903bddbb4df03a8c0ca93028bb6ecb9019982b1d947b4a8a128c2befd13bce8890a99e19705e4f6db02e48eef019497df77e2e927f6a321ca9517fa950ddab506dbd103d0c901eab97ae742af21bf1d0da30b950ad10983038101e701a5694d372321150f0b07050301130dc101010199003d0101000100
      (by decide) ⟨790, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_02Block1 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1429,1,true⟩],1473,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1361component_02Block0 (.nil))
      32 2722 0xff302000bc92aa9098620a38dbcfd8d13aed4f1b1bb08e6d590d0d506ba9ca5e5e902f7c785c5c701e1aad09091768485b38f35d3a5aec12098b082a70addbad68d098dc9a6f708d68deacb0384c38cfd02f284ce9901e98ed4cb5b000601bf01da9c9923a981971598cdc10b8cf1df0f000501bf0183c1f7018195fd7b839968b3db22e6c921ca9514f0df0ddab506faf50394fb01f2fd7ae739ed1ff3230bc92b001a01bf01f201000501bf01ef02000bcb2aab098620a8d7c88fd713b281aba38108e897f0e1af06bbab8eb6ab02f887faf5e501e1d1c9e0a37698b8f5bd35dcc8b5b3209df8a0850adfa88ad7098f92e3f508d7cddcb1038586a1a702f2c4c9bb01e9b6fab15a00060c8801e7d3bb23af8ed5159ca2b30b8ee7ad0f000501bf018484f50181aca77b98bb68c5e122eccb21ca9514f4ad0ddab506fc8f0395c101f3a77ae739f71ff3230bcb2b001a01bf01ee010200000fe702000bcf2aaf098620b3ebdeb4eb13b8da9f868d08eb9db182e306bdc8dfd7af02f989e5d6a101e29fbd80c776c19ffa9935ef8ec39720a988dbc10ae382f3eb0992a5ddf108dacdbffd03868cc9fb02f3c4bfff01ea87c5fd60000601bc0182c1ff23bba9d115a3cc970b92d2c90f000601bc018af10181d8fb7bc2ff68e9ed22f8cf21ca9514fbc90ddab506fec30396cd01f3fb7ae73a8b1ff3230bcf2a001a01bc01e601000606a401d12ab1098620b9b5e9c7b513bc86d8f7d308ece09193bd06bed7c8a7f102f9cadb86bf01e2c6b6d0d976d5d3bcc735f8b1ca8920aed0f99f0ae4f0a8b50993ef9aef08dc8db1e30386cfdea502f484bba101eaafebe356000601f0018ff9a123c1b78f15a7a1890b94c8970f000501f00185cdef0181efa57bd8a168fbf322fed121ca9514ff970ddab506ffdd03979301f4a57ae73a951ff3230bd12b001a01f001050ede010202191601240604010101180e0601100804120000000402010201020a10170111074827040401180c25142b000a1198010bd52ab5098620c4c9ffecc913c2dfccdadf08efe5d1b4f106c0f599c8f502faccc5e6fb01e394a9f0fd76febac1a3368af7d7ed20b9e1b4db0ae8cb91c909978294eb08df8d95af0387d686f902f584b1e501eb80b7af57000601bc01aae7e523cdd28b15aecaed0b98b3b30f000501bc0186d3eb01829bf97c82e5699fff238ad521ca951586b30ddab507829103989f01f4f97ae73aa91ff3230bd52b001a01bc01db0100050bbc010bdb2abb098620d5a8a1a4a713cce4faafb108f4adf1e6ff06c4a1d3babb02fc8fa5f7d501e48996e1b377bbd588ad36a6e0ecc320caba8df50aee93afa7099bdecbe508e3cceae103899fc3f702f6c4a3cb01ebf9a8e157000501bf014ed38dcb23dffac515b9c9c30b9e949d06bef88303889ce50182def77cc2cb69d691239cdb21ca9515919d0ddab50785df0399f101f5f77ae73ac71ff3230bdb40001a01bc01d101000502f501bd02000be72ac7098620f6e4e493e313e0efd5d8d508fdbeb2cb9b06cafac79dc702ff94e6998901e5f2f0c29f78b68a96c136deb395ef20ebebc0a90af9a3eae309a597b9d908eccc95c5038cb2bdf302f9c4879701edeb8bc55a000501b9014bc0e7eb2484cbb914cbede30c000501b90192f8bf03000501b90183e4f36ac2b523c0e721ca9515a6f10ddab5078cfb039d9501f7f37ae73b8321bf220be724001a01b901bc01000502ef010bf32ad309862198a1a7839f13f4fab181f90986cef3afb706d1d3bb80d303829aa6babd01e7dccaa38b79b0bfa4d5379685bf9b218d9cf2dd0b84b4a69f09aed0a7cd08f5cbc0a9038fc5b7ef02fcc3eae301efdceea957000601b6018dc8c724a99cad14e0e59f0b000501b6019896ab03000501b60184eaef6baed923e4f321ca9515bcc50f000701b601a0b902000601b601bf21bf220bf306001a01b601a7010100000f9b02000bfb2adb09861482ac98c891098cd9f3f29f06d68eddc2db03849dfbfbb501e8f8b0e3d37a828dae8d37bb91dae321a3bde9d50b8be9f8c709b4f69bc508fbcb87c10391d2899702fec3d7eb01f0fe85c15a000501b3014cc0deaf24c1d2a514eedfc70c000501b3019bd4f303000501b30185c4976bf6f123fcfb21ca9515cafd0f000701b301a2d102000501b3013be721bf210bfb07001a01b3019a01000604a301872ae709861496b6f3f1b50995eab4d6bb06dce7d1a5e70387a3bc9ce901eae28ac4bf7afcc2bca137f2e4848f21c4ef9c890b96fab48309beaf89b90984cab2a50394e583930381c3bbb701f2efe8a550000601b6018dbf8b24e6a3991583d7830b000501b601a0f2df03000501b60186ca9376daa524a18721ca9515e0d10f000701b601a5f502000601b601a321bf210c8706001901b6010f87020005078601ff02000c8d2aed098614a0bca1c687099ab2d588c906e0948b97ad0388e69cadc301ebd6f7b4f57bb9dd83ab388ecd98e521d5c7f5a30b9cc2d1e109c38bc0b309898a87d70396aec091038383ad9d01f3e8d9d754000601ba01b3efb924f8cbd3158e92e10b000501ba01a3c1d503000601ba018d9176daa524b38d21ca9515ebbb0e000701ba01a7c702000601ba01c121bf210c8d06001a01ba01fe01020000010700810ef902000c912af1098614a79595a993099db895a9fd06e2b1dcb8b10389e8878dff01eca4ead5997be2c4888738a193a6c921e0d8b0df0ba09dbaf509c69ebaaf098c89eba30397b4e8e5038483a3e101f4b9a5a3019982b1d94dcdbaad2584e6cf15958ff56f000501b201a5a0f903000601b201b9e576daa524bf9121ca9515f2d70e000701b201a8d302000601b201d521bf210c9106001a01b201f801000505cb010c972af7098614b19ac2fde509a280b5dc8b06e5de96a9f7038baae79ed901ed99d7c5cf7c9fdecf9138bcfcbb9f21f1b189f90ba5e5d8d309cafaf1a90990c9c0d50398fea5e30385c395c701f5b296d56fc5ad9b55000501b201978f8903000901b201a7efef03000501b20187fce376daa524d19721ca9515fdc10f000701b201aaa502000501b2013cf321bf210c9707001a01b201ef01000601b2019f2aff098614beccaac3fd09a88bb69ef306ea99b8ebff038daebcdfd101eeb5be86977cf1acd8c938e288d6e72287d280f10bad9baafb09d1a0e5a10996c987ed039b8af78b0387c382cf01f6d3aded708ecf8354000501b201afc58103000901b201abaeb703000501b20188d68b76daa524e99f21ca95168bf90f000701b201acbd02000601b2019b21bf210c9f06001a01b201e301010000000ca32b83098614c5a59ea78909ab90f6c0a706ecb78a8d83038eb0a7c08d01ef83b1a6bb7d9a93dda538f4cee4cb2292e2bcad0bb0f6948f09d4b3df9d0999c8ebb9039c919fdf0388c2f99301f7a3f9b970b39ff75b000501b501bbdffd03000901b501ad8ddb03000601b50182df76daa524f5a321ca951693950e000701b501adc902000601b501af21bf210ca306001a01b501dd010100000ed302000cab2b8b098614d2d785eda109b19bf7838f06f0f2accf8b0390b3fd818501f09f97e7837debe1e6dd3999db809322a983b3a50bb8abe6b709dad9d395099fc8b2d1039e9df187038ac2e69b01f8c590d170fcc1df47b4a8a125d495f513bce8890a99e19705b0cca302e48eef0189dc8776daa5258dab21ca9516a1cd0ddab506dbd103afe101eab97ae73dd721bf210cab0b950ad10983038101e701a5694d372321150f0b07050301130ed2010201b8003d0101000100
      (by decide) ⟨736, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_02Block2 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1429,2,true⟩],1571,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 138 0xedf0200050601d50100050601cf0100050601bb0100050601b70100050601af0100050601ab0100050601a701000506019f01000506019d020100000e95020d07010730210305061306060b04031910050200000e891f00050601f10100050601eb0100050601e50100050601e30100050601c90100050601c5020100000dc302010900430101000100
      (by decide) ⟨785, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_02Block3 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1429,2,true⟩],1449,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1361component_02Block2 (.nil))
      35 187 0x10af0200051c01ab02171b1628050202191008050c07011000051c01109f020100001087022004020919181811070f091802170e1800053601f50100050601f10100050601e90100050601e50100052401dd02110712060c020a12060b04020202330d01010205020116050200000fd31f00050601bd0100050601a901000506019d010005060189020100000f810700051d01fb0204021b120e6e171b17010c0d0c050ef9020300000ef1020100000ee502012000450101000100
      (by decide) ⟨724, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_02Block4 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,2,true⟩,⟨1429,1,true⟩],1571,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 140 0xedf0200050601d50100050601cf0100050601bb0100050601b70100050601af0100050601ab0100050601a701000506019f01000506019d020100000e950202020118151b5f0c0a02010423080314010212050200000e892100050601f10100050601eb0100050601e50100050601e30100050601c90100050601c5020100000dc302010900430101000100
      (by decide) ⟨785, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_02Block5 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,2,true⟩,⟨1429,1,true⟩],1449,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1361component_02Block4 (.nil))
      35 189 0x10af0200052201ab021402033015030a0303010402191503090c021400075001109f0201000010870217302a05010129040a02040404040e1800053401f50100050601f10100050601e90100050601e50100052201df02150407181813050f0402031613040c010706010114050200000fd31d00050601bf0100050601a901000506019d010005060189020100000f810700051d01fb020202030b0d183016191206020c050ef9020300000ef1020100000ee502012000450101000100
      (by decide) ⟨724, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_02Block6 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1427,1,true⟩],1601,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 2483 0x1b011a260a0b0604032f01070e040e0000001c03040118060c0105150310030302181b1005011427000b04c701c12b9f098614f3dfffdef509c09ffff0fb06fbf5aacaa70395b5aad0a901f39ffffcff7fb5aad3e139f5aad4cf22dfffffc90bcad5aac309eaa094f909b08796b303a3b5b1d3039082b29101fbd39de572b1bc8b54000501b20190bed903000901b201b99b9f03000601b201b8d376c58325cfc121c49316c9a70e000701b201b5e302000601b201c521b9210cc106001a01b201b701000601b201c72ba5098614fde3c791b309c4e7b7cddd06ffa197db910396f7e7ef9f01f494d7f5f97ff2ba9fa73a918eeba922f0d5d9ff0bd09cc8d509eefbdfcf09b4c6ebe503a4fecac50391c2a3f701fccbf9c372e8abcd54000501b301a2e3ef03000901b301bbe9d903000501b3018bfbc576c58325e1c721c49316d4910f000801b301b501000601b301e321b9210cc706001a01b301af0100050ba8010cc92ba7098615818fb4a29d09c6a9f4ecd30780afe6e0df0397b8d1cef101f4bbcac8f7018086ea8de93a9ab09dc722f69cf8910bd289d2db09f0c4f8c109b686ddcb03a5c1d2eb0392829f9901fcf4988d72fad0e356000501e301a8f0a103000901e301bcd99703000601e30191eb76c58325e7c921c49316d7df0e000701e301b7fb02000501e3013eed21b9210cc907001a01e301ad010100000607030119186c1a0a1716030d020802100000002002022c0418050e04012f05080502040101122c000a11a7010ccd2bab09861587e78ec3f109c9aeefaabf0782cd84ebfb0398baa58e9501f589afeef30180afc9eaed3aacf382832381abb4b50bd5e3e6e709f3d7aaa509b986c19703a6c7e3b703938295dd01fdc4d5a1739f9b8f56000501b001b5898503000901b001beb89303000501b0018cbeb776c58325f3cd21c49316defb0f000701b001b98702000601b0018121b9210ccd06001a01b001a701000502e101a102000cd32bb1098609cdf6a787a10785f8f1fce50399fce2ad8b01f5fe87e7ed0180ecd9b6b33ac8d798dd2392818eeb0bdbab84f909f8b2f4fb09bdc696c903a890fca90394c287c301febdb0ff73d68ad153000501b101c7ae9b03000a01b10186cd02000601b10181a976c5832685d321c49316e9e50e000701b101bad902000601b1019f21b9200cd306001a01b101a00100080bfd01000cd52bb3098609cfb8e4a697078787c182b3039abdcc8cdd01f6a4fabaeb01818189a4f53ad1f8cafb2397c8acfd0bdd988eff09f9fc8ded09bf8688af03a8d484cf03958282e501fee5cfc973e8afe751000501b001cdbacd03000901b001c1f68b03000601b00197cf76c583268bd521c49316edb30e000701b001bb9f02000601b001a921b9200cd506001a01b0019d010100000e9702000cdb2bb9098609d4809c82f9078ab3ae939d039c8089abd301f799d2b3e50181be98f0bb3aeddce1d523a89e87b30be2dfad9109fed7d8c309c3c5dde103aa9d9dc10396c1f4cb01ffdeaba7749f9fa959000501b001dfdfe303000901b001c4c4c503000501b0018ddac176c583269ddb21c49316f89d0f000701b001bcf102000601b001c721b9200cdb06001a01b00196010200000e8b02000ce52bc3098609dbccce9dc7078ffcb9afa3039ec49a89ed01f8dc8fd2db0182a48899853b9c83dceb23c4829e8d0bec80dfaf0a86c5d4fd09cb8596df03acecc6ff039981dcf50281a7c49974fad99747a7c2e726fe9ddd61000901aa01c8f1fb03000501aa018ec9ff76c58326bbe521c493178aa30f000701aa01bfcf02000501aa013ff921b9200ce507001901aa010e8a02000505a201f302000cf92bd70986079b8ecfe7af03a3ccbbc6a101fbe18a90c70183efe6ea993bf8d1d39723fbcacbc10bfec3c3eb0a96a1cdf109da8488db03b28b99fb039e81adc90284b9f5fd76b1ccf34d000501a701bb99d103000901a701d1cce703000601a701a8fb76c58326f7f921c49317aeaf0e000701a701c58b02000601a701dd21b91f0cf906001a01a701f20100050982010cff2bdd0986079ebabcf89903a58ef8e59701fcd5e289c10184acf6b5df3c94b5e9f1248ca0a5f70c848ae1fd0a9afd98c709dec3de8d03b3d4b2ed039fc19faf0285b2d1db76e8bcb54a000501a701cdbee703000901a701d49ba103000501a70190ebed76c5832789ff21c49317b9990f000701a701c6dd02000501a70140fb21b91f0cff07001a01a701eb01010000000d832be1098607a0d7db83b503a690cca4bb01fda3c7afbd0184d5d692e33ca6f8cead2497aee29b0c87e4f6890a9e8fcaab09e1c3c1d903b4dac3b903a0c195f30286838eef778d86e150000501aa01d9d7cb03000901aa01d5fa9d03000601aa0198b976c58327968321c49317c0b50e000701aa01c7e902000601aa018f21b91f0d8306001a01aa01e7010100000de502000d852be3098607a1e6aa898303a6d1b6848d01fdcaba82bb0184ea8681a53cb09a80cb249cf680ad0c89d2808f0a9fd8e39d09e383b3bf03b59dcbdf03a18191950286abadb9779fabf747a7c2e727dfe3fd5b000901a501d6e9db03000501a50191aedf76c583279c8521c49317c4830f000701a501c8af02000501a501419921b91f0d8507001a01a501e401000501a501cb02000d9d2bfb098603acdbaaffe502819d99e6a30186dec4afbd3d9faadbb324dfccea850c9feef8d70ab2c78df509f582898703bbc2afa703a780d8ad028a8e9cb143000a01a501a8f8d503000901a501e1a3c303000601a501baa777acd727e49d21c49317efab0e000701a501cef702000601a5019121b91e0d9d06001a01a501ca010200000dc702000da12bff098603addcfebf890281eaff8c9f018787a48cc13db1edbfef24eadba6a90ca3c98ce30ab5d9bfd909f881ecd303bcc8bff303a880cef1028aded9c549000a01a301b591b903000a01a30182bf02000601a301e6f377d0e327f0a121c49317f6c70e000801a3018301000601a301a521b91e0da106001a01a301c601000901a301c502000da32c810986028291f1df9d01879bd3fb833dbb8ef28d24f0a2c4bb0ca5b696e90ab7a2d8cb09f9c1deb903bd8bc89903a8c0ca93028b86f88f3d000a019d01bb9deb030009019d01e3f1fd030005019d0193fd9977e2e927f6a321c49317fa950f0007019d01d0c9020006019d01af21b91d0da306001a019d01c401020000010700810dbb02000dad2c8b0986018881c3a3cd3de9b5eda3258c86db950caed7c9870abf90d5850a818197b703bfdaf1d703ab80b2bd028cd091810198e6fcef47a7c2e728d9dbe513b9a9bf0a97f7a105e89fb302e3cf890194ecd778bd872894ad21c493188c9b0ddab506dab703d3a701ea8f7ad142e121b91c0dad0b930ad10983038101e701a5694d372321150f0b07050301130dba010201a000370101000100
      (by decide) ⟨800, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_02Block7 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1427,1,true⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1361component_02Block6 (.nil))
      24 1979 0xbf32ad109862192a89fadd913f1b1dfcecf0984ffabbb8106d0bb9fefc50381d58ebeab01e7b388d8cd799adffdd3378c94adbd2187a5e88b0b82b7a2d909acf9ca9b08f5cbc0a9038efdee8902fcc3eae301efb1f59f58000601d6018dc8c724a2dbbb14e0e59f0b000501d601979fad03000501d60184d3896baed923e4f321c49315bcc50f000701d601a0b902000601d601bf21b9220bf306001a01d601ab0101000011021915031502017502011804140c0903011218000701e6010f9f02000bfb2ad9098621a8cccc9df113fee19491f7098b89a0b6d906d4f5dc85fd0383d8b5bcf301e8ced3a4c579ec9fb7db37b199f6b5219dc2e0d30b89ebcaf109b39eade308fbcb87c103918a8fa102fec3d7eb01f0d2efc75b000501df014cc0deaf24bb8d8314eedfc70c000501df019adda503000501df0185aca176c58323fcfb21c49315cafd0f000701df01a2d102000501df013be721b9220bfb07001a01df019e01020000140e3419041b02170102120202010e0000001d15030e1d010202180903070302031627000c07d401872ae509861492e8a2f6f30994988ff09d06dbcdb6a7d10386ddaffadf01eab88396b97ae6becee737e8e2a3e921beee95bf0b94fa879509bcd5c38f0984cab2a503949cc1850381c3bbb701f2c4a78350000601b6018dbf8b24dfd7af1583d7830b000501b6019ffa9903000601b601b28576c58324a18721c49315e0d10e000701b601a5f502000601b601a321b9210c8706001a01b6018b010100000f8302000c8d2aeb0986149cebeaa9b10998dfc7ccff06def9a3b8bb03889fed99d501ebacdb8fb37ba3ce9aad3884c6bac321cfc3eff50b9ac1a5a709c1b18de509898a87d70395e5d9f7038383ad9d01f3bd82e10198e6fcef4db3efb924f1fcc5158e92e16b000501b201a2c8d303000501b20186f4f776c58324b38d21c49315ebbb0f000701b201a7c702000601b201c121b9210c8d06001901b2010f82020006038701912aef098614a3c3c4cb85099be4c28aeb06e196c1c3d70389a1c0d8f901ebfac0b5af7bccadf7b13897899eff21dad2ac990b9e9bb9b309c4c3bfc9098c89eba30396ebeac3038483a3e101f48dbff56efabffb47a7c2e724fe95a95c000901d501a4a7cf03000601d501a1c376c58324bf9121c49315f2d70e000701d501a8d302000601d501d521b9210c9106001a01d501fb01000603870102010102010101182b05541c0201030130010c090202181700070397010ef302000c972af5098614adc78bfdc309a0abf9e7cd06e4c2aed4c1038ae3fdf7ef01ecef98aea97c89bdc2f738b2edb5d921eba886cf0ba3e2d7c509c99f8a9f0990c9c0d50398b583b50385c395c701f5869bd36fb1afbd59000501b20190babf03000901b201a6f68903000501b20187e4b576c58324d19721c49315fdc10f000701b201aaa502000501b2013cf321b9210c9707001a01b201f201000606b5019f2afd098614baf6c0c0eb09a6b5eee3a506e8fceaeaf9038ce7a4f6b701ee8ae2faa17cdafcfcff38d7f2fed12281c4ff970bab96ffdd09cfc3ede70996c987ed039ac1a4cd0387c382cf01f6a795fb6ffac49554000501e401a8ec8703000901e401aab48103000601e401bdcd76c58324e99f21c493168bf90e000701e401acbd02000601e4019b21b9210c9f06001a01e401e701000503ca010306020202031602130516750419110711070114000000040202051312020418150201301502021028000a068a010ca32b81098614c1ce9ae2bf09a9bae9a19106eb9a88f695038de8f8b5db01eed8c8a09d7d83dcda8338eab5e38d228cd3bbbb0baef193e909d2d69fcb0999c8ebb9039bc7b5990388c2f99301f6f7d38f709f8ec155000501e601b584eb03000901e601ac92fd03000501e60188ea9976c58324f5a321c4931693950f000701e601adc902000601e601af21b9210ca306001a01e601e1010100000801030101010a0e15031278030205390b011200000014033124040203022d01020102110501102c000501010601b8010000000cab2b89098614cefdcfa5e709afc4de9ce906efd4c58ccd038fec9fb4a301eff492ec957dd59c948b398fbbac8522a2f0b4830bb6a5bc8109d8fb8393099fc8b2d1039dd3d6b1038ac2e69b01f898cdb770e8a39958000501b901cdb6b303000901b901afd0f503000601b901c3b176c583258dab21c49316a1cd0e000701b901afe102000601b901d721b9210cab06001a01b901d501010000010700810ed102000caf2b8d098614d5d5a9c7bb09b2c9d8dad506f1f1e397e90390edf2f3c701f0c1f892917dfdfbf18f39a1fe90c122adfef0a70bb9ffd08d09dc8db4f709a2c8969d039ed9e6fd038bc2dcdf01f8e98acb718cedc547a7c2e725d9cf976a000901b201b1aff103000501b20189effd76c5832599af21c49316a8e90f000701b201b0ed02000501b2013deb21b9210caf07001a01b201d001020000000cbd2b9b098614ed88a5bda109bd9b85b38f06f9d88cbf8b0394b3d7918501f2d29ad7837f8ccaf6dd39e2e7f09322d4f1c3a50bc6fb96b709e78de39509ad87b2e703a2afa187038f82bbcd01fb82e0d1728cf1df47a7c2e72684a5f513b9a9bf0a97f7a105b7bca302e3cf89018b8c8776c58325c3bd21c49316c28b0ddab506dab703b4d701ea8f7ad13eb121b9210cbd0b930ad10983038101e701a5694d372321150f0b07050301130ebd010101b5002f0101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1361component_02Block8 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1427,2,true⟩],1579,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 174 0xed70205080105011818125a281301180c010c101400052201d10100050601bf0100051c01b90212020548260a23010106020201010e1100052601b10100050601af0100052001a902060203032a0715740205041301250802010112050200000ea11b000506019f010005060197020100000e8b0700050601f30100050601ed0100050601e90100050601e70100050601cd0100050601c90100050601c5020100000dbb02010900430101000100
      (by decide) ⟨789, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_02Block9 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1427,2,true⟩],1453,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1361component_02Block8 (.nil))
      35 256 0x10af0201000010a3020c0c171901171701011e0b04030513011005020000108b2000052301f902180e0a18100102021902180b03010206010112050ff71800052101f50100052101ed020f021d2c04110202020307220415040310050feb1600053b01e90100050601e10100050601d70100050601c10100050601ad020100000fa1021f16021101060e050101010101161719020112050f9f020300000f8d021a130507291302032e01090501050202010112050200000f833e00050601fd0100052101f5020804022809181103020117140302190110050ef3020300000ee9020100000ee3022418120f0b1504011a1b100203010e05023400450101000100
      (by decide) ⟨726, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_02Block10 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1427,1,true⟩],1429,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1361component_02Block7 (.nil))
      28 2679 0xb9529f309861f8cbd9087bf12d4a4d6b7d908bdcaed8dd7069c8c9ce7f302e9eea4af9d01d98efc9cab71dd96b3b533d8f2f4bb1f8291dfbd0aabb0cabf08e389b8ad08af90dbef02f6ade88f02e585c9a501e0ced889668cbfa74aefc8832284958d14b5d9bb0ad98aa504eea7cb02f5b1ad7cbb8f76daa564debf21ca9521c4931492f309949d06dbd10386df01eab974fb37e91ff3230b95019b001a01d301e1010100000504310e0a301403010e070201010e14000707e20110d902000b9929f709861f97cfa6bfcb12dafcb0d9ad08c0cfe7cbc3069ea9baf38f02eaeff7eec101d9dce1c2a77285f690b933ebb5d8f71f8da09be10aaf8adecb08e69bea9108b290bfbb02f7b3f8db02e685bfe901e19f959d66b189d34b8ab1df2290adf114bd81f70adcf4e904f086c702f6b7917ce7db7784e96582cb21d69921c493149a8f0997c106de850387eb01eb8d74fb37fd1ff3230b99019e001a01bb01d80100060dff019f29fd09861fa8aac893dd12e4fff88beb08c5979fa8a506a1d5a883f902ecb2b58db701dad1b9bba172c385dbff348799efd11f9df5f6970ab4d1fcdd08eaf7b4e708b6d094ed02f8fd91cd02e7c5b1cf01e297f0fb56000601be01b2d0a922a2d38714c7fed10ae2d4cf0f000501be01f7ffe77daacd77c4cf65b8dd21e89f21c49314a4f9099cb706e1d30389bd01ec8b74fb389b1ff3230b9f2a001a01be01cb0101000010bb02000ba72a8509861fbecef583f512f2afaccf9308cba194a3fd06a68fe49ab102eeb5dc8bff01dbed8487997394c5968734ac9fb8c91fb492eedf0abc86a4f508f19c98af08bccfdc8502fb89b2e502e9c59ed701e3b8eba360000610fc01e8a3e122bb84cf14d6cfc90aeaa9d70f000501bf01fa8baf7e83e57899d76680f52280a721c49314b3b109a2ff06e6bb038bd501edb374fb38c31ff3230ba72a001a01bf01ba01020300080cc201ab2a8909861fc9e18bbc8112f98786f0e708cea68ee1e906a8ad82a5cd02efb7afcba301dcbae9ad9573bda4f38b34bee29d851fbfa1ab830abfe0b98108f4aeca9308bfcfbfd102fc8fc3b102eac5959b01e489a8b756000601bb01838dbd22c79db314ddf8850aee949b0f000601bb0191937eb0b178c49b66a581228cab21c49314bacd09a6a306e8ef038ce101ee8774fb38d71ff3230bab29001a01bb01b101000603ae01ad2a8b09861fcfaa96d88712fcb2f481d108cfe8cc80df06a9bbd1ab9b02eff899aaf501dce1dc809373d1d4e1cd34c883cfa31fc4e8c9950ac1cdc38708f5f7e38508c18fb1b702fcd2cbd702eb8590bd01e4b1c78156000601f30190c2ab22cda9e514e1cca30af089bd0f000501f301fbd4857ec6d778d9bd66b7872292ad21c49314be9b09a7f506ea89038da701eeb174fb38e11ff3230bad2a001a01f301ad010100001a0a30230602020227060101040d040101010102140000000912022709040c09301501020c02040302021230000501010709960100000bb32a9109861fe085b8ac991386b6bbb48f08d4b083ddc106ace7bebc8502f1bad6c9eb01ddd6b3f98d748ee4ad9334e3e7e5fd1fd5bea3cb0ac794e19908fad3addb08c5cf86e902fe9be4c902ecc582a301e5aaa2df59000501bb014cb8e0f522dfcefb14ecc8fd0af5e9a306bde39502fd9cdb7f89c97999a366ed9922a4b321c49314c98509aceb06dab7038ef933000501bc0138ff1ff3230bb307001a01bc01a10100050c8d010bbf2a9d09862081bbfbd4bd139abdca998b08ddbef3978506b3bf98ddd902f4bfd187d701dfbfe3eb81758983c49f359bb093b11ff6e9d8b70ad2a39dbd09848ac38708ceceb1cd0381ae96ad02efc4e5ef01e79bda9b57000601c301899e89238499a71582c2b10b81a8ef0f000501c30180ae8701808fad7a98ef67d9bd22c8bf21c49314ded909b6d706dab703929d01ea8f74fb39bb1ff3230bbf2b001901c30110890200080699010ff702000bc92aa70986209da9b3e0db13ab98ebed9d08e58ba5b1d306b988a3f9df02f783e1e5f101e182a189f775eef2ece935c9d78ec72092cdef910adbc4cfdb098bf8bfc108d68deacb0383fdbfeb02f284ce9901e8e4f38d5b000601bf01cca6af23a2d7a11594e7c70b8af3990f000501bf0182fcc10180feeb7b839968b3db22e6c921c49314f0df0ddab506faf50394fb01f2fd7ad139ed1ff3230bc92b001a01bf01f6010200000ff302000bcb2aa9098620a2f2befce113aec4d8fe8708e6cde2d0c906ba96f2ffad02f7c4cbc5c301e1a993dcf57683a2dbab35d2f8c0e52098958da30addb1d9e1098dc1d8b308d7cddcb10384c0c89102f2c4c9bb01e98d91d760000601db01d9db9d23a8e3d31598bbe50b8ce8bb0f000501db0183bfb3018195917b98bb68c5e122eccb21c49314f4ad0ddab506fc8f0395c101f3a77ad139f71ff3230bcb2b001a01db01f201020000150a0101010101180c08042e0119130515020101141a000707b8010feb02000bcf2aad098620ae84d5b4ed13b59cb39fdb08e9d2dd8eb506bcb4918ac902f8c69f84e701e1f6f982f176ac82b8af35e5bba5a120a3a3c9c70ae18beded0990d48a9708dacdbffd0385c6d8dd02f3c4bfff01e9ddceeb5b000501bc014df4c4f923b4fcb7159fe4a10b90d2ff10000501bc0184c5970181c1dd7bc2ff68e9ed22f8cf21c49314fbc90ddab506fec30396cd01f3fb7ad13a8b1ff3230bcf2b001a01bc01ea01000604bb01d12aaf098620b3cde0d0f313b8c8a0b0c508eb959aadab06bdc2e0909702f98788e4b901e29debd5ef76c0b2a6f135eedcd7bf20a8eae7d90ae2f8f7f309929da38908dc8db1e3038689e18302f484bba101ea85edb556000601c00181f9e723bb88e915a3b8bf0b92c8a10f000501c0018588890181d8837bd8a168fbf322fed121c49314ff970ddab506ffdd03979301f4a57ad13a951ff3230bd12b001a01c001e70101000001070081000bd52ab3098620bedff788ff13bf9ffad29908ee9a94eb9706bfdffe9bb302fa88dca3dd01e2ebd0fbeb76e99283f536819fbbfb20b3f9a3fd0ae6d38bff0995afd4ed08df8d95af03878ff1cf02f584b1e501ead6aac961000601bf019ce3c323c7a1cd15aae0fb0b96b2e50f000501bf01868ded018284cf7c82e5699fff238ad521c4931586b30ddab507829103989f01f4f97ad13aa91ff3230bd52b001a01bf01df010100000fd502000bdb2ab9098620cfbb98dd9113c9a3c284d708f2e1ccc7f906c38bebac9d02fbcb99c2d301e3e0a8f4e577a6a1cfbb369d83d2d520c4cefeb30aec9aaa91099a8b9fc308e3cceae10388d98ac102f6c4a3cb01ebcf86a760000501bc014ec5828d23d9c6e315b5ddd50b9c92cb06bde3950387d6c30182c7c17cc2cb69d691239cdb21c49315919d0ddab50785df0399f101f5f77ad13ac71ff3230bdb40001a01b901d401020000000be72ac5098620f0f1dc85b513ddaad0e9d308fbf0bc81bd06c9e3c5cdf102fed09480bf01e5c9d8e6d978a0c0e6c736d4cc808920e5fab39f0af7a8e6b509a3c2b4ef08eccc95c5038bebbca502f9c4879701edc0bde30198e6fcef4bc0e7eb23fe918f14cbede30a97f7a1059282b902e3cf890183cda56ac2b523c0e721c49315a6f10ddab5078cfb039d9501f7f37ad13b8321b9220be70b930ad10983038101e701a5694d372321150f0b07050301130fbf010101bc00350101000100
      (by decide) ⟨714, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_02Block11 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,2,true⟩,⟨1427,1,true⟩],1579,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 221 0xed7020405130716020c0a321c05100c1000053f01d30217193e01031f0b060b0c04010101010110050ed1020300000ebf1c00052401b902071807110e170301030101012e0201090701050101011800062a01b10100050601af0100052401a90215040202210c0625040301031818090701020201010216050200000ea31f000506019f010005060199020100000e8b0700050601f50100050601ed0100050601e90100050601e70100050601cd0100050601c9020100000dc702050101114e1943041233100408190e050dc5020300000dbb02012200430101000100
      (by decide) ⟨789, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_02Block12 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,2,true⟩,⟨1427,1,true⟩],1453,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1361component_02Block11 (.nil))
      35 247 0x10af0201000010a3022012061812040f04041b1105010a010707011205020000108b2200051f01f9020c261117081502230b020e0404040e050ff71400052301f50100052301ed02200a0e1206180d04071812040202090c010112050feb1800053301e90100050601e10100050601d70100050601c30100050601ad020100000fa102040d461e020110080d240a050f9f020300000f8d0202020102180a0182120a3009070101050210050200000f853500050601fd0100052101f5021817022e020d0208013209020404010310050ef3020300000ee9020100000ee302160301010b4f072b0509040403050e05023400450101000100
      (by decide) ⟨726, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_02Block13 (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,false⟩],1431,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,false⟩],1429,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons hcut01 (.cons rankEight1155Head1361component_02Block1 (.cons rankEight1155Head1361component_02Block3 (.cons rankEight1155Head1361component_02Block5 (.nil)))))
      21 1404 0x10d702160616020d0a19150219120501020701090203011418000b3001b9010010300110d7020e0305010106100241072a050109040c100502000010c90201000010b70221000f0bb5013e051b1a0c0c1302032803050d0c0e000000240f06032e0a1018150302080803010101011225000b069c019929f909861f9d9bb1bf9d12deaa848cab08c2938dbfe5069fb8d6d9b902ebb184bff701da83e98ce1729ab0fabf33f4dc89911f92eab8d70ab0f8e89d08e7e5efa708b290bfbb02f7f7a58d02e685bfe901e1c7c9bb66c3b8d54b97ede92296bdc714c0d8910adeeb8f04f0f6c102f6faa77cfe8d7784e96582cb21d69921ca95149a8f0997c106de850387eb01eb8d74fb37fd1ff3230b990199001a01be01d3010005069d01c702000b9f29ff09861fadf9d2f6fb12e8afb1e0fd08c6dbadf1f306a2e590caff02ecf3e4d0d101daf8d5fd9772d7cbc1c93490c59de71fa3c391f10ab6c185fb08ecc2a6a108b6d094ed02f9c0e28b02e7c5b1cf01e2c0baed019a8bb9eb4bc093cf22a8e68114cbd6e70ae4cbf96f000501bb01f8c3a17dc18b77c4cf65b8dd21e89f21ca9514a4f9099cb706e1d30389bd01ec8b74fb389b1ff3230b9f2a001a01bb01c601020000000ba72a8709861fc4a1ffc1a312f5e199a79508cce6aeb4db06a7a0b38d8702eef7ba91c901dc94bcbddf73a999cb8134b5d1b9af1fb9e488e90abdf6d8a308f2e89a9908bccfdc8502fbcdb3b302e9c59ed701e3e1d285019af98d934bf5f0d722c19bf914daaaaf0aeca2b172000501bb01facf997e9ab37899d76680f52280a721ca9514b3b109a2ff06e6bb038bd501edb374fb38c31ff3230ba72a001a01bb01b501000506c8010bab2a8b09861fcfb695e6b712fcba8d8aa108cfebeed68f06a9be84ae8b02eff9a4f28501dce2afde8373d280cfdd34c897c7931fc4f4c4a50ac1d1c1b708f5fb949508bfcfbfd102fcd3dc8702eac5959b01e4b29dd1019baff6e74c90df9b22cdb6f514e1d4930af08dcd6c000501e901fbd5957ec78778c49b66a581228cab21ca9514bacd09a6a306e8ef038ce101ee8774fb38d71ff3230bab2a001a01e901ad01010000191503180c0b0104141404030e041300061401630c211503160c0e1815030e050203011011000b03a301ad2a8d09861fd580a0f98112ffe6c6fbe708d1aecee6e906aaccecfecd02f0ba9aa2a301dd89a9ae9573e6b4928b34d1bace851fcabce2830ac3bef68108f7c4d19308c18fb1b702fd96f0b102eb8590bd01e4dac3b7019bcbabd14c9e96bd22d3c4b314e5a9850af2839b6b000501be01fc98937eddb178d9bd66b7872292ad21ca9514be9b09a7f506ea89038da701eeb174fb38e11ff3230bad2a001a01be01a901010000109d02000bb32a9309861fe5dec2b0df1389ebf4d0b908d5f6ef98f706adf9a6f09302f1fcfab2fd01ddfe969ecb74a3ced99534eda3e2db1fdb95bb9d0ac98793df08fca1888d08c5cf86e902fee0adaf02ecc582a301e5d3b4e9019c9dca8f4cc6bca322e5eced14f0a7db0af7e48506bef88302fde18d7fa0af7999a366ed9922a4b321ca9514c98509aceb06dbd1038ef90198000501e60138ff1ff3230bb307001a01e6019c01020000201a1a0c070e06040401151805170e0000000216170c0d13032c0405150102010e26000a01c3010bbf2a9f098620879b85a09b139df6cff9dd08df87affd9306b4d29ad39f02f582bad4b101dfe7efffb7759e83e7a935a4f68c871ffcc6edd10ad497cf9b0985d9f68108ceceb1cd0381f3a7ab02efc4e5ef01e7c597cd019982b1d94d9787ef238abde11586a5870b83a5d906bef8830380f3810180a6ab7a98ef67d9bd22c8bf21ca9514ded909b6d706dbd103929d01eab974fb39bb1ff3230bbf0b950ad10983038101e701a5694d372321150f0b07050301131085010101b900210101000100
      (by decide) ⟨714, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_02Block14 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1423,1,true⟩],1599,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 2497 0xebf02000cc12b9b098614ec9ffa809909bcebcedd9706f9b5a8d5b30394a3efc9dd01f2c8dcc5eb7f87cef9f539e0c6e5fb22d3c489fd0bc6c1adff09e6dcdaed09b08796b303a29ef3cf039082b29101faf8f8c97288b6e759000501b90182e7cd03000901b901b7a18b03000601b90186cf769abf25cfc121b88f16c9a70e000701b901b5e302000601b901c521ad210cc106001a01b901be0100081180010eb702000cc72ba1098614f69ff4eeaf09c1b1b58fa106fcdffca4e50395e5e7858b01f3bd8acfed7fc4c8ceb339fca180dd22e493e6eb0bcc86ccf909ebb6ccfb09b4c6ebe503a3e7c4a90391c2a3f701fbf1a8ff72bf92d159000501b20195869b03000901b201b9eecd03000601b201c9a9769abf25e1c721b88f16d4910e000801b201b501000601b201e321ad210cc706001a01b201b601000513ae010cc92ba3098614f9cac8bde109c2f3accacf06fdee9894cb0396a6b9c3c501f3e3efa8c37fd8f1959d3a85bf89d322e9d985e50bcdf381f709ecff9dd509b686ddcb03a4aab4c70392829f9901fc99b99172d1b19f55000501b6019b90b503000901b601badde303000501b6018bdfc7769abf25e7c921b88f16d7df0f000701b601b7fb02000501b6013eed21ad210cc907001a01b601b3010100000eaf02000ccd2ba7098615809fefdcc509c5f79bc1ab07808acff4970397a7dec0b901f4b1b8d9ef018081c2a2f13a97fb9bbf22f4e3c3d90bd1cbebf309f090bf8909b986c19703a5b0958303938295dd01fce9d9b572f5eebb5f000501d001a7a4e903000901d001bcbc8f03000601d0018c83769abf25f3cd21b88f16defb0e000701d001b98702000601d0018121ad210ccd06001a01d001ae01020000180101081018210603010301012f160101021218000707a6010ea702000cd32bad0986158a9feacadb09cabd81f3b50783b5a3c3c90398e9d5fbe701f5a5e6e3f10180bebbf7af3ab3d5b6a12385b3a0c70bd7918aed09f4eab19709bdc696c903a6f8e5dd0394c287c301fde289eb73accaa55a000501b001b9c3b703000a01b00189d102000601b001cedd769abf2685d321b88f16e9e50e000701b001bad902000601b0019f21ad210cd306001a01b001a601000501b001a502000cd52baf098609cbfef9aee30784c3bfb3af0399aaa8baa101f5cccbbcc70180d2e4be993abcf3bf97238af8bfc10bd8fdbfeb09f6b381f109bf8688af03a7bbd5fb03958282e501fe8a99fd73bee8f353000501b001bfcdd103000901b001bff8e703000501b0018ce4fb769abf268bd521b88f16edb30f000701b001bb9f02000601b001a921ad200cd506001a01b001a401000501b0019d02000cdb2bb5098609d0c4dfe0ed0787ee9382e1039aec9ff5cf01f6c0f9c6c901818fde92d73ad8cdd9f9239bc89caf0bdec2dee509fb8cf3ff09c3c5dde103a984a6d50396c1f4cb01ff82cab373f5c4dd53000501b001d1ec9f03000901b001c2c6a903000501b0018da7d5769abf269ddb21b88f16f89d0f000701b001bcf102000601b001c721ad200cdb06001a01b0019c010200000e9102000ce52bbf098609d88eb589d3078db59eb1df039dafbcadf101f882f181f70181f5a8f4e93b86e486c723b7a2b7910be7e0e7db0a82f887c109cb8596df03abd2d7eb039981dcf50280cb9b8d74d0dde3478df7f326f09fa161000901b001c6f29703000501b0018e96eb769abf26bbe521b88f178aa30f000701b001bfcf02000501b0013ff921ad200ce507001901b0010e9002000505da01f902000cf92bd3098609e7a1dfdb9f0798c3b58fdb03a2b5f59eb501fb86dff8d30183c0beb98d3be390dfe323eed6ecd50bfa9cf9c70a92ceaec509da8488db03b0efba97039e81adc90283dcbcc176878fef53000501d901ad85a503000901d901cfc9f303000501d9018ff597769abf26f7f921b88f17aeaf0f000701d901c58b02000601d901dd21ad200cf906001a01d901f80102000014010314020b0f181102010102011818030e04020101160000000603042c1d1402082901100302040e2e000a098b010cff2bd90986079bee88df8d03a3f7ecd9e301fbfb8e82d50183fdb88dcb3bfeeafac523ffa6c9c30bffe298c10a97a8a0d309dec3de8d03b2b88af1039fc19faf0284d4ecf776bdebd94a000501a701bfa3f303000901a701d297b503000601a701b7f1769abf2789ff21b88f17b9990e000701a701c6dd02000501a70140fb21ad1f0cff07001a01a701f101010000000d832bdd0986079e8ac0bed903a4f991d6d701fcc8d7b4810184a6899b9f3c91a78cb1248ab187b70c83bb82bd0a9ab9c28709e1c3c1d903b3bdebad03a0c195f30285a58d9b76e2a8f550000501aa01cbb8a703000901aa01d3f5e103000601aa01e4ad769abf27968321b88f17c0b50e000701aa01c7e902000601aa018f21ad1f0d8306001a01aa01ed010100000deb02000d852bdf0986079f98dcaebf03a5b9e4959101fcefbc8cd70184bab1e2893c9ac595a7248ff6a6b10c85a7b7bb0a9c8292e109e383b3bf03b480dbcb03a18191950285cd9dad76f4c7c3478df7f327d1c2c15b000901a501d4e4f703000501a50190facb769abf279c8521b88f17c4830f000701a501c8af02000501a501419921ad1f0d8507001a01a501ea01000502ce01d102000d9d2bf7098603abc1c282c90280c0f4b4df0186ae98b4813d89ae80af24d2b599e90c9bbcb3a30aaee9db9909f582898703baa39eb303a780d8ad0289aedf8543000a01a9019abcf903000901a901df9aff03000601a90185b377acd727e49d21b88f17efab0e000701a901cef702000601a9019121ad1e0d9d06001a01a901d001020000010700810dcd02000da12bfb098603acc2e6ffbd02818ebde68b0186d6e9c1d53d9bea929b24ddbfd7dd0c9f959d9f0ab1fafccd09f881ecd303bba8feef03a880cef10289feffa94d000a01a501a6d1ad03000901a501e0f9ab03000601a501b1ef77d0e327f0a121b88f17f6c70e000801a5018301000601a501a521ad1e0da106001a01a501cc01000501a501cb02000da32bfd098603ad83b9bdf70281b5a2bee10186eb9288bf3da5889b9124e384f6d70ca181d29d0ab3c3cda709f9c1deb903bbebef8d03a8c0ca93028aa78fbb43000a019901acdbc7030009019901e1e8c103000501990193c88d77e2e927f6a321b88f17fa950f0007019901d0c9020006019901af21ad1e0da306001a019901ca010200000dc102000dad2c8709860187d0dcead13dd39ec7df24fedf91b90caa9fdb930abbaee0e90a818197b703bebaa0a303ab80b2bd028befe0950198b0939b478df7f328cb8ec913b2acab0a94a3b505e694af02e2cfbd0194b7a378bd872894ad21b88f188c9b0ddab506d88303d3a701e9bb7aa542e121ad1c0dad0b8f0ad10983038101e701a5694d372321150f0b07050301130dc00102019c00390101000100
      (by decide) ⟨799, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_02Block15 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1423,1,true⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1361component_02Block14 (.nil))
      35 2859 0xffb02000bcb2aa509862097a8acd6f513a7cbb4b49308e3b9c6aefd06b7eebc91b102f6bdece4ff01e0d8a7d69975d8f6a78735bfd8d7c9208ccee7df0ad9c4f7f5098a9fc1af08d7cddcb10383b595e502f2c4c9bb01e8b9c0a35b000601bf01bdeae1239c8dcf1590eec90b88ead70f000501bf0182b4af0180e6e57b98bb68c5e122eccb21b88f14f4ad0ddab506fc8f0395c101f3a77aa539f71ff3230bcb2b001a01bf01fa0100050aa801f302000bcf2aa9098620a2b6c3b4f113aea0dbd2f708e6bdb5a5d906ba8af3f0fd02f7bf91e1f301e1a5f187c57681c7b4db35d294e9b52097d9a5d30add9de1f1098db0e2e308dacdbffd0384baf6a102f3c4bfff01e989e0c75a000601bc01d8caed23a8a283159894b50b8cd3eb0f000601bc01b9e3018193a17bc2ff68e9ed22f8cf21b88f14fbc90ddab506fec30396cd01f3fb7aa53a8b1ff3230bcf2a001a01bc01f20100050a9f010bd12aab098620a7fdcee3ef13b1cbafa2a908e7fface18706bb998fe0e302f7ffe4a0ad01e1ccd5e09b7695effbc535dbb2f2ab209d9ec4cd0adf8a96ef098ef9b3bd08dc8db1e30384fde6bf02f484bba101e9b1f0d957000608e601e5faf323aeac9d159be7ab0b8ec8b50f000501bc0183fcbd0181a9bf7bd8a168fbf322fed121b88f14ff970ddab506ffdd03979301f4a57aa53a951ff3230bd12b001a01bc01ef01000604b801d52aaf098620b38be5c1eb13b8a0d6c18d08eb839bd7e306bdb5c7c0af02f981899da101e29a9f91c776bec1899935edef849720a8a982c10ae2e380eb09928ad4f108df8d95af038683c6fb02f584b1e501ea8290fd56000601bf0180daff23bac0d115a38d970b92b1c90f000501bf018581f10181d5fb7c82e5699fff238ad521b88f1586b30ddab507829103989f01f4f97aa53aa91ff3230bd52b001a01bf01e701000504b501dd02000bdb2ab5098620c3e187cee513c2a0d1afa308efc98289ed06c0e09b8fe102fac380d8cf01e38ecd9bc976fbbaddd73689c99ef920b8f8dfaf0ae8a89fe50996e4c6ff08e3cceae10387cc97d502f6c4a3cb01eafac1b35a000501c0014ea8eb9123ccdf9f15ae85f90b988fa706bbb9b90386c9ff018298d57cc2cb69d691239cdb21b88f15919d0ddab50785df0399f101f5f77aa53ac721ad230bdb40001a01bd01dc01020300070ffc010be72ac1098620e58bcbe8d913d6a0c78bcf08f8d4ceee8106c7b5c2aec502fdc6efcfab01e4f7a9afcd77f5ae86d336c0fdd4bd20da98998b0af3b2ddd909a098ab9b08eccc95c5038addb98902f9c4879701eceba29f57000501b9014bc0e7eb23f19cbb14cbede30c000501b9019096ad03000501b901839e896ac2b523c0e721b88f15a6f10ddab5078cfb039d9501f7f37aa53b8321ad220be724001a01b901c701000505dd010bf32acd09862186b69082cd13eaa0bce7fb0981e09bd29506ce8ae9cda90380cadec68701e6e085c3d178efa1afcf36f8b28a8120fbb7d2e70afebd9bcd09a9cc8fb708f5cbc0a9038deedabd02fcc3eae301eedc838b57000601bc018dc8c72495d9d714e0e59f0b000501bc0195b1b103000601bc01a3bd6baed923e4f321b88f15bcc50e000701bc01a0b902000601bc01bf21ad220bf306001a01bc01b3010100000fa702000bfb2ad50986219cd2bdbec513f7cb8ba5c30987e7f9bfcd06d2c3d98cc10382cda8bfef01e7fb98a6a979c0c3caf7379daaadd92191cccecf0b85eeefc509afeed29f08fbcb87c1038ffa9bb502fec3d7eb01effcc3d360000501b6014cc0deaf24ae82bf14eedfc70c000501b60198ee8903000501b60184fcb5769abf23fcfb21b88f15cafd0f000701b601a2d102000501b6013be721ad220bfb07001a01b601a6010200000f9302000c872ae10986148bcb8181ef0990f3c6a3e106d99980aba50385d197b6cb01e9e3f4baad7abab6f3f337d4dee39d21b2ec88ab0b90f9adb909b9a2b6bb0984cab2a503938bbce90381c3bbb701f1eda4bf0198b0939b4d8dbf8b24d2bfdb1583d7836b000501b2019e898d03000601b20181e9769abf24a18721b88f15e0d10e000701b201a5f502000601b201a321ad210c8706001a01b2019201020000000c8d2ae709861495cafbf0850995b9acd5eb06dcc3d3fad70387938ef1f901ead8a2c4af7af7b0c8b137f0b8fdff21c3bbe5990b96beccb309bdfca8c909898a87d70394d48dc3038383ad9d01f2e5d4f56eae9afb5b000501b201e4dea903000901b201a0d6cf03000601b201c4c3769abf24b38d21b88f15ebbb0e000701b201a7c702000601b201c121ad210c8d06001a01b201890100050a98010c912aeb0986149ca0a38ee90998bd9bccc706dee08bdaa3038894b3eeed01eba5ebf5db7ba081d6853882f58feb21cec6a38d0b9a97b6af09c18dc9fd098c89eba30395d9edff038483a3e101f3b5f5996ed2d897478df7f324f0f2dd5d000901b501a2b4fb03000501b50186f0ff769abf24bf9121b88f15f2d70f000701b501a8d302000601b501d521ad210c9106001901b5010f83010100000efb02000c972af1098614a6a09dfcff099d8381fed106e28adfa9d50389d6abaa9b01ec9a99ffdd7bdcfbaac3389ecfaacd21df95fffb0b9fdcd5a909c5e7bc8b0990c9c0d50397a2bed90385c395c701f4aea5cf6f89b4815f000501b5018391ab03000901b501a582bd03000501b50187b3d9769abf24d19721b88f15fdc10f000701b501aaa502000501b5013cf321ad210c9707001a01b501fa01000501b501ef02000c9f2af9098614b3caecbac709a38adfec8906e6c3cee8ed038bd8f5a48301edb5ace2b57cae9dc5eb38c3c7cea521f5aafbe30ba78ea9a109cc89fef30996c987ed0399adffd10387c382cf01f5cee6976fd2aeb958000501b5019bba9303000901b501a8bf9503000601b5018cd1769abf24e99f21b88f168bf90e000701b501acbd02000601b5019b21ad210c9f06001a01b501ee01000501b501e902000ca32afd098614baa093d9ab09a68ecee2e506e8e086c8b9038cda9aa0f701ee82f693e17cd6eed3bf38d683e0912280b5b9d70baae7939d09cf9ba0a70999c8ebb9039ab3e08d0388c2f99301f69f86bb6ff6ebd558000501b501a7cec703000901b501aa9dc103000501b50188b98d769abf24f5a321b88f1693950f000701b501adc902000601b501af21ad210ca306001a01b501e8010200000edd02000cab2b85098614c7cae296f309ac96acd09d06ed98f687d1038edce49adf01ef9e88f6b97da890eee738fafc83e92296cab5bf0bb298e79509d5bde38f099fc8b2d1039cbfa185038ac2e69b01f7bfc78370bfe68d5e000501dc01bff7af03000901dc01adda9903000601dc019285769abf258dab21b88f16a1cd0e000701dc01afe102000601dc01d721ad210cab06001a01dc01dc01020000060202020101101e1b541e01020318061e0d120000000314010f1e382b1601020a26000a02ef010caf2b89098614cea089b5d709af9a9bc6f906efb5ade79d038fde8997d301efebd2a7e57dd0e1fcbb398db895d522a1d4f3b30bb5f1d19109d8cf84c309a2c8969d039dc581c1038bc2dcdf01f88fe7a770e4a3a955000501b601cc8be303000901b601afb8c503000501b60189bec1769abf2599af21b88f16a8e90f000701b601b0ed02000501b6013deb21ad210caf07001a01b601d70101000001070081000cbd2b97098614e5cad2e1b509b9e7dfe6bb06f798f0f5e70393a2cacce901f1fb9394bf7edefdeca139ce8ad48f22c8b9cc890bc2e8c48309e3cbb9b909ad87b2e703a1999393038f82bbcd01faa8d8a571e3f9cb478df7f325f6d39913b2acab0a94a3b505b5c2df02e2cfbd018ada93769abf25c3bd21b88f16c28b0ddab506d88303b4d701e9bb7aa53eb121ad210cbd0b8f0ad10983038101e701a5694d372321150f0b07050301130ec3010101b900410101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1361component_02Block16 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1423,2,true⟩],1579,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 242 0xedf0200052601d90222012011230105020a000501bc01120616010102070803030218050200000ec51200050601c10100052901b902210201210f18090802010101011801130202010c0504030118050eb71e00052d01b50100050601b10100052701a9020f020204010b0d46010129050101090303020501010116050ea7020300000ea722000506019f020100000e930700050601fb0100052001f3021d031c0a1d18040203181601010d0703010112050200000def1b00050601ed0100050601d30100051f01cf02140f041801010101012f0d0a01020e050dcd020300000dcb020100000dc102012200430101000100
      (by decide) ⟨789, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_02Block17 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1423,2,true⟩],1453,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1361component_02Block16 (.nil))
      35 138 0x10b90200052401ab021204011a151404030f02062e0101010c010702010101160502000010930201000010812500050601fd0100050601f50100050601f10100050601e90100050601df0100050601c90100050601b50100050601a701000506019501000506018b020100000f850700050601fb0100050601ef020100000eeb02010900450101000100
      (by decide) ⟨726, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_02Block18 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,2,true⟩,⟨1423,1,true⟩],1579,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 215 0xedf0200051e01d902012f0118581d0217170304010c04010310050200000ec51900050601c10100052101b902190403381012080005010101112f080110050eb70900052501b50100050601b10100051f01a902041f15260501040101122f0503010e050ea7020300000ea71a000506019f020100000e930700050601fb0100051c01f3020d030418182b02030803240a0f010e050200000def1700050601ed0100050601d30100052101cf02242926020402020101010c0c140f0d0110050dcd020300000dcd020100000dc102012400430101000100
      (by decide) ⟨789, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_02Block19 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,2,true⟩,⟨1423,1,true⟩],1453,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1361component_02Block18 (.nil))
      35 136 0x10b90200052201ad020b07072d02191103020129020609010304040301140502000010930201000010812300050601fd0100050601f50100050601f10100050601eb0100050601df0100050601c90100050601b50100050601a901000506019501000506018b020100000f850700050601fd0100050601f1020100000eeb02010900450101000100
      (by decide) ⟨726, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_02Block20 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1423,1,false⟩],1425,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1361component_02Block15 (.cons rankEight1155Head1361component_02Block17 (.nil)))
      21 1819 0x10f10200050601ed0100050601e30100050601d70100050601c50201000010bd02010900180fab0101070081000b9329ed09861efbe1eeb3ad12caa18f859b08b983b5b0f50698e0afd78902e8abe790a701d89aa4a3b171a086e7ef33bd8edde11ef1bc85870aa5e9acad08deadedd708add0ea8902f4e4cf9d02e4c5ce8301dfd5fcab65d5cfe54ac7a9b921f1eff714aadce10ad3aabf04ebd99102f3e8d77bf89d76c58364ccb921c49321b88f148fa50992cb06dab703869901ea8f74fb37df1ff3230b93019f001a01bd01ef01000502f801eb02000b9529ef09861f81a8f9e2ab12cdcbe2d4cd08bac5aceca30699eecbc6ef02e8ecb9cee101d8c188fc8771b4afaed933c6ace6d71ef781a4810aa7d5e1ab08dff6beb108af90dbef02f5a7bfbb02e585c9a501dffe8cbd65e7eeb34ad4d9bf21f7fa9114aeafd70ad59f8904ecc8a702f4abb17c8ebb76daa564debf21ca9521b88f1492f309949d06dbd10386df01eab974fb37e91ff3230b95019d001a01bb01ea0100050c9a010b9929f309861f8cb790c0a712d4a189f3b108bdc99be2ff069c8b83a6bb02e9eddecbd501d98ed2adb371dd80bcad33d8e8f8c31f828be1f50aabaecba708e387dfe508b290bfbb02f6ad9ff702e685bfe901e0ceace157000501be014aefb9cb22848ec514b5d5c30ad9889d10000501be01f5b0e57cbaf77784e96582cb21d69921b88f149a8f0997c106de850387eb01eb8d74fb37fd1ff3230b992a001a01be01e10101000010d502000b9f29f909861f9d8cb2cda112dea184e1c708c28f829589069fb5d6f5ed02ebafd6878301da8380b7b57299fa90eb33f4c393a51f92dbbee30ab0f3eaa108e7e1d1f308b6d094ed02f7f5f0d102e7c5b1cf01e1c6dd9760000601be0197c9dd2296ad9314c0cea50adee5fb0f000501be01f6f8f37cfdd177c4cf65b8dd21e89f21b88f14a4f9099cb706e1d30389bd01ec8b74fb389b1ff3230b9f2a001a01be01d401000501be01c302000ba72a8109861fb3a8e0899912ebcbd39f8f08c896e082c106a3eec6b58502edb2a080eb01db9e939a8d72eb9cac933499bbb6fd1fa8f0bacb0ab8a5be9908ee8494db08bccfdc8502fa81b1c902e9c59ed701e2e79ddf5a000601be01cd89f522aed5fb14cf99fd0ae6b8a30f000501be01f983db7dd6c97899d76680f52280a721b88f14b3b109a2ff06e6bb038bd501edb374fb38c31ff3230ba72a001a01be01c201000501be01bb02000bab2a8509861fbeb6f6e79512f2a0fabdf308cb9acef99d06a68afe94d102eeb3c4fddf01dbebdccbb97393edb9e734abf7c8e91fb3faf8bf0abbfea89508f195b68f08bfcfbfd102fb87928502eac5959b01e3b7be835a000601be01e7ea8122baeaaf14d6bfe90aeaa1b70f000601be01898f7e838578c49b66a581228cab21b88f14bacd09a6a306e8ef038ce101ee8774fb38d71ff3230bab29001a01be01ba0102000010b702000bad2a8709861fc3fe82969312f5cbce8da508ccdcc6b4cb06a7999a84b702eef497bc9901dc92c1a48f73a89680d134b595d1df1fb9c097b90abdeadd9308f2de86e908c18fb1b702fbca82a302eb8590bd01e3dfce9560000501ed014bf59a8722c0f4c914da92df0aec968110000501ed01facbe97e99a378d9bd66b7872292ad21b88f14be9b09a7f506ea89038da701eeb174fb38e11ff3230bad2a001a01ed01b6010200001d3004130106270101010507010a0101100000002803020105151503131d1814040f040201010101142e000a04bc010bb32a8d09861fd4d3a4a38d12ffcbc8fbbb08d1a2ace6d506aac3edd3e902f0b68ef7c701dd86efae9173e58fd58f34d0efecc11fca8ff4a70ac3affc8d08f7b7f8f708c5cf86e902fd92d2fd02ecc582a301e4d7fecb57000601bb019daa9922d3939714e58bc10af1f3df0f000501bb01fc93f77edbfd7999a366ed9922a4b321b88f14c98509aceb06d883038ef901e9bb74fb38ff1ff3230bb32a001a01bb01a901010000000bbf2a9909861ff5fde8bd811393cbbed7e708daadf9cae906b19994f2cd02f3b9fdeea301deefcbc29574df82fe8b3588a4a2851febafae830acebaba810980ebdd9308ceceb1cd0380a3f4b102efc4e5ef01e6c8dfb75d000501be014cedcabd22f7d0b314fafd850afdaf9b06bbb9b902ffa4937fe1b17a98ef67d9bd22c8bf21b88f14ded90ddab506f4f303929d01f1ab7aa539bb1ff3230bbf3f001901bf011091010100000fff02000bc92aa309862091e1a1a7f713a4a0e0e4e108e1f7cef3cf06b6e0a0a1cb02f5fd9aa6c501e0b1c2fdc375c4cde09d35b6baced3208789c8e50ad7d8c2f70988d6f0d508d68deacb0382f2a5c702f284ce9901e891b0910198b0939b4db0badb239683b5158d9bd30b86f68d06bbb9b90381f1d50180d0c77b839968b3db22e6c921b88f14f0df0ddab506faf50394fb01f2fd7aa539ed1ff3230bc90b8f0ad10983038101e701a5694d372321150f0b07050301130ffe010201c300270101000100
      (by decide) ⟨712, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_02Block21 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1409,1,true⟩],1611,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      28 2324 0xec702000ccd2b99098614e5e6c3f2eb09b9f4b691a506f7a296d0f90393a6e7b0b701f1fdd7d0a17ee0a7e6ff39ced7f4d122c8e7f9970bc2f7fddd09e3d8c7e709b986c19703a19dc2cd03938295dd01faaba7fb71e5929546b4b1dd25f7868761000901b501b5ca8103000501b5018adbcd7585d125f3cd218e8116defb0f000701b501b98702000601b501812183210ccd06001a01b5010513af010ebf02000cd32b9f098614efd9f2f1f509beb4bfedfb06fac8d0fba70394e6eacfa901f2f0f395ff7f9cd4dae139ea8f9dcf22d9a2dec90bc8b69fc309e8acc3f909bdc696c903a2e496d30394c287c301fba2c0e5729ba98b59000501b201898dd903000901b201b8949f03000601b2019dd37585d12685d3218e8116e9e50e000701b201bad902000601b2019f2183210cd306001a01b201be01000507a1010cd52ba1098614f380ad9ca309bff4c38ced06fbd5b9dee10395a6ebd9cf01f397a782c97fb0e3d6d739f3a1d5f922dee180af0bcaa0aae509e9f397ff09bf8688af03a3a6b2d503958282e501fbca9eb372adb0dd55000501b5018f909f03000901b501b982a903000601b501b3d57585d1268bd5218e8116edb30e000701b501bb9f02000601b501a92183210cd506001a01b501bb010100000eb502000cdb2ba7098614fcf3dc9bad09c4b4cce9c306fefbf4898f0396e6eef8c101f48ac2c8a77fed90cab93a8ed8fef722ef9be5e10bcfdecccb09eec7949109c3c5dde103a4ed86db0396c1f4cb01fcc1b79d72e3c7d35e000501d901a197f103000901d901bbccc703000501d9018bf5db7585d1269ddb218e8116f89d0f000701d901bcf102000601d901c72183210cdb06001a01d901b4010200001506042f06101a04010138040704010110000000091a034104020a0f1d07070202020e28000a09f1010ce52bb1098609cbf4dd83fd0784bbfffab10399a6f4abff01f5cac5e7990180d1dbb6873abcb598c9238ad38edf0bd8f184f509f6a8b8af09cb8596df03a7b892e5039981dcf501fe888ba373bdeded50000501ad01bfa4cf03000901ad01bff2f903000501ad018ce3e57585d126bbe5218e81178aa30f000701ad01bfcf02000501ad013ff92183200ce507001a01ad01a7010005048e010cf92bc5098609daf4fdb8f1078fbc97dcf5039ea6ff92fb01f8cacca4fd01829af18da33b97edcbed23c1c1e0db0beb95f5c90a85eb80eb09da8488db03acceaaf9039e81adc9028195b3af74f2baa146b4b1dd26fbbe8b58000901b401c8bfdd03000501b4018ebff97585d126f7f9218e8117aeaf0f000701b401c58b02000601b401dd2183200cf906001a01b4018f01010000010700810e8902000cff2bcb098609dfb58795c70792e2d287a3039fe782b1ed01f9bde7eadb0182d79e81853bb3a4f4eb23d1fcc68d0bf0d497af0a8abefcfd09dec3de8d03ae94feff039fc19faf02828ccc9975a8d1975d000501ad018dc5dd03000901ad01cb89fb03000601ad0181ff759dfd2789ff218e8117b9990e000701ad01c6dd02000501ad0140fb2183200cff07001a01ad0188010006048501832bcf098609e2b58dd3ab0794fca3ce9703a0e784c6b901fa8acfc3ef0182ffbbf8f13bc5c9e5bf23dcf989d90bf4a8adf30a8dcca58909e1c3c1d903af99b78303a0c195f30282dc87b575cce0bb4f000501ad0199cae903000901ad01cce68f03000601ad01ae8375c289279683218e8117c0b50e000701ad01c7e902000601ad018f2183200d8306001a01ad018301000605d801852bd1098609e3f590f29d0796898cb1d103a1a785d0df01fab183b0b9018393caf4e73bcedc9de923e2b7abbf0bf692b9950a8f92f98f09e383b3bf03afdbd38503a1819195028383e58375dee88d4f000501ab019fcdaf03000901ab01cdd49903000501ab018fc48575d48f279c85218e8117c4830f000701ab01c8af02000501ab0141992183200d8507001901ab010e8102000505cd01e702000d9d2be9098607a3a2f5db8903a7a792cca701fdfdf1c7b1018584fec3ef3cbcb9c1e124a4a2c1870c8c8bc0ad0aa1e2e9d709f582898703b5f6a39d03a780d8ad0286e0c8ab49000a01a801e7ebf703000901a801d7fd9103000601a801cc9d77acd727e49d218e8117efab0e000701a801cef702000601a8019121831f0d9d06001a01a801e601000506d4010da12bed098607a5bcc7a1fd03a8a794e0f301fecad9a0c50185ad9cbbdb3ccedeb2b524af9f84d30c8fdfd6f10aa4f091e309f881ecd303b6fadba103a880cef10287b083c746000a01d801f3f18303000901d801d9d9a503000501d80191f8a177d0e327f0a1218e8117f6c70f000801d8018301000601d801a521831f0da106001a01d801e101010000061306170118541b2113020303090902010112000000140101011918181401010101110601100802110401011632000a04fd010da32bef098603a8e795eb9901fef18d8d8f0185c1abb7d13cd7f0eadf24b4dda6b90c91c9e2930aa6b6e5e909f9c1deb903b7bcf7a303a8c0ca930287d7e19540000901a20127f9f3c904000901a201dac7af03000601a2018ea377e2e927f6a3218e8117fa950e000701a201d0c902000601a201af21831e0da306001a01a201df01010000000dad2bf9098603aba79b9ed70280b190ac810186a5f6a39f3d85cd84b124d094cfb70c9adc9abd0aae988a870a818197b703ba8883ad03ab80b2bd02899eb59b46000a0199019880a7030009019901deede103000501990192fcad78bd872894ad218e81188c9b0f0007019901d3a702000501990142e121831e0dad07001a019901d5010100000dc902000db92c85098601879ed08ae33dbcbbd6ad24f18a9a9b0ca5d8de890ab7c082ab0a8a80c29b03bd95abb903ae809689028b8ce6ef3d000a019901bc8fcb03000a019901829d02000601990180b979a9ab28b8b9218e8118a1ef0e0007019901d6cb0200060199019d21831c0db906001a019901c8010200000dc702000dbb2c8709860187b2df86d93dc5ce8ed724f6c8bc810ca7c2e9ab0ab986d6b10a8bc0b48103bdd7c7bb03aec091ab028bb4c4bd0196f0a1b546b4b1dd28c292911399f6a50a87bdfb05e4f0a702df90f3019496bb79bbb128bebb218e8118a5bd0ddab506cfcd03d79101e795798b43a721831c0dbb0b810ad10983038101e701a5694d372321150f0b07050301130dc60102019c00350101000100
      (by decide) ⟨805, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_02Block22 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1409,1,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1361component_02Block21 (.nil))
      30 2194 0xbfb2ac7098620f2e789f0eb13debdecaa8d08fcb3b19ee306ca94cee3af02fee6bb8aa101e5d789ecc778a7c28e9936d7e3ef9720e7ef8fc10af7faafeb09a487d1f108fbcb87c1038c82c5fb02fec3d7eb01edcea9fd6c80d8f35c000501b801809dd103000901b80192a8e703000501b80183d4fb6bf6f123fcfb218e8115cafd09e7f306cfcd03a2d118000501b8013be72183220bfb07001a01b801c101000601b801872ad309862193e7d198b713f2a4caa8a10985b3c4d88f06d0e1c3b88b0381e6c1c88501e7bdc0f88379a09bf5dd378ed2c1932188e4daa50b82f6f3b709adafca950984cab2a5038f8fee870381c3bbb701efbcdbd16ced86df5a000501b201a4acf503000901b20197bda303000501b20184d9876ce39524a187218e8115e0d109f1df06cfcd03a5f518000601b201a32183220c8706001a01b201ad01000605f5018d2ad9098613fc97f9a7ab0989f3ceb4e506d487fde2b90383a6c4e6f701e8b0dcbde179dcc8e9bf37aa89ea9121999fbfd70b88b5959d09b283c6a709898a87d70390d6c28d038383ad9d01f0b3f4bb6da39dd554000501dc01b6b4c703000901dc019a87c103000601dc019b8d6d99a724b38d218e8115ebbb09f6d506cfcd03a7c717000601dc01c12183210c8d06001a01dc01a3010100002d053013020101240f03070304060e0000000302260a06081c0201010146020225000c0d9d01912add09861482e4edfc87098cf3d4f2c906d6a1cfa9ad0384a6c6fbc301e8fdc496f57a84e6e1ab37bcaedae521a49c83a30b8c89abe109b590eeb3098c89eba30391dafa91038483a3e101f183afd76dc7acf954000501b501c2b9d303000901b5019be3d503000501b50185c7916dbdb324bf91218e8115f2d709f9f906cfcd03a8d318000601b501d52183210c9106001a01b5019d010100000f9502000c972ae30986148cd89cfb910991b3decf9f06d9c889d3db0385e6ca9ab501e9f0dfdcd37ac193d58d37d7e683e321b4d6e8d50b91c7cdc709b9e4eac50990c9c0d50393a1ce970385c395c701f1fac8c16dfdc3ef5e000501b201d4c1a503000901b2019eadf303000601b20189976df3c524d197218e8115fdc109feef06cfcd03aaa517000501b2013cf32183210c9707001a01b2019401020000000c9f2aeb09861499f286a4c90997b3ebcae706ddfbace1c30387e6cec3cd01eb8aaf8efb7b91cfc4e537fcafe58b21cacfefed0b98effacf09bfffbadd0996c987ed0395aabe9f0387c382cf01f399bef96ec5e2b75b000501b201eccbbd03000901b201a1e69b03000501b20186e19f7585d124e99f218e81168bf90f000701b201acbd02000601b2019b2183210c9f06001a01b2018701000601b201a32aef098614a0befaf9a5099ab3f288cb06e094fea8b70388e6d0d89901ebd796e88f7bb9edbcd1388ed4d5df21d5ccb3b90b9cc4919309c38ce2e90999c8ebb90396aef6a30388c2f99301f3e8fa956ee9f1db46b4b1dd24f8d0c95c000901b201a3c2af03000601b2018da37585d124f5a3218e811693950e000701b201adc902000601b201af2183210ca306001901b2010f810200050984010cab2af7098614add8e4a2dd09a0b3ff849306e4c8a1b69f038ae6d581b101ecf0e69ab77c8aa9aca938b39eb78721ebc5bad10ba3ecbe9b09c9a7b381099fc8b2d10398b7e6ab038ac2e69b01f587f0cd6fb290a355000501b50190dae103000901b501a6fad703000501b50187e5ab7585d1258dab218e8116a1cd0f000701b501afe102000601b501d72183210cab06001a01b501f5010100000ef102000caf2afb098614b4a5d8f7b909a3b485c1f706e6e1f2fd93038be6d795fd01edbdcdf3cb7cb2c7a49538c5c3a7db21f6c1fe9d0ba7c0d4df09ccb4db8d09a2c8969d0399bc9eaf038bc2dcdf01f5d7abe96fd69fc75e000501b5019cdfed03000901b501a8d6eb03000501b5018891af7585d12599af218e8116a8e90f000701b501b0ed02000501b5013deb2183210caf07001a01b501f0010200000edd02000cbd2b89098614cbb2f19ffb09adf49c9a9506eebbd0b5a9038fa6dede8701efcab8ebd17dbfb087cf3985c4b281229cf5eae70bb4a7a3cd09d7a3a7b709ad87b2e7039d8be2bd038f82bbcd01f7edbb8b70d4d5855e000501cf01c6f1d703000901cf01aed9b103000601cf01abbd7585d125c3bd218e8116c28b0e000701cf01b4d702000601cf01b12183210cbd06001a01cf01dc0102000023190a0806180f0202021b0e0a0f0602010112180007039a010ed702000cc12b8d098614d1ffe5f4d709b0f4a2d7f906f0d5a1fc9d0390a6e0f2d301f097a0c4e57de7cdffbb3997e9a2d522a7f2aeb30bb7fbba9109dab0cfc309b08796b3039e909ac1039082b29101f8bcf6a770f8e4a959000501b901d2f6e303000901b901b0b5c503000501b90189d7c17585d125cfc1218e8116c9a70f000701b901b5e302000601b901c52183210cc106001a01b901d601020000010700810ecf02000cc72b93098614dbf394f3e109b5b4acb4cf06f3fbdca6cb0391e6e491c501f18abc8ac37ea3faf39d39b3a0cbd322b8ad93e50bbdb9dbf709df84cbd509b4c6ebe5039fd6eec70391c2a3f701f9b48f9171aefb9f62000501e001e4feb503000901e001b2ffe303000601e00199c77585d125e1c7218e8116d4910e000801e001b501000601e001e32183210cc706001a01e001ce0102000012040318090f18110201011a11080c010b01120000000102011818186a0b020112200e090e2a000a01b9010cc92b95098614df99cf9e8f09b6f4afd3c106f588c58a850392a6e59beb01f1b0eff78d7eb889ef9339bcb383fd22bdebb5cb0bbfa3e79909e0cb9fdb09b686ddcb03a0998ac90392829f9901f9dbecdf71c182f146b4b1dd25eb80fb1399f6a50a87bdfb05b3eded02df90f3018aafc97585d125e7c9218e8116d7df0ddab506cfcd03b7fb01e795798b3eed2183210cc90b810ad10983038101e701a5694d372321150f0b07050301130ecb010101af00330101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_02Block23 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1409,1,true⟩],1435,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1361component_02Block22 (.nil))
      29 2491 0x10f502000b9f29eb09861ef5e2e796cf12c6d4f18dc908b7b29c91e70697c6fb84c302e7e689b0cd01d7f0b8e9fb718a91c9e533b393d08b1eebbefced0aa3eaa9cf08dcd5b7dd08b6d094ed02f49cbd9f02e7c5b1cf01dfaad7f95b000601be01b8f2d321eba8bd14a6e58b0ad1a2d50f000501be01f3a0dd7be09f77c4cf65b8dd21e89f218e8114a4f9099cb706e1d30389bd01ec8b74fb389b1ff3230b9f2a001a01be01f40100050c8d01e302000ba729f309861f8be396dbd712d3eedab78108bdb2a98daf069bfa9e92ab02e9e68dd9e501d98a889ca371dacdb9bd33d7ddb1b31f81b884850aab92d6d708e2f087f508bccfdc8502f6a5ada702e9c59ed701e0c9ceb15a00060fa201edefbb2283b2d514b59eb30ad8ebad0f000501e701f5a8f57cb8a77899d76680f52280a7218e8114b3b109a2ff06e6bb038bd501edb3798b38c31ff3230ba72a001a01e701e201020000040104180e06040b0b780106380c0e0000001603021206031602141b0118180e07041028000a128a010bab29f709861f96e3aebe9b12dabbcf8bdd08c0b2afcb93069e93efd99f02eae68feeb101d9d6eff5b77282ebb1a933ea82a2871f8cb4c7d10aaee6ed9b08e5fdb08108bfcfbfd102f7a9e5ab02eac5959b01e19989cd57000601bb0188adef228fb7e114bcbb870adccfd90f000601bb01ad817ce4ab78c49b66a581228cab218e8114bacd09a6a306e8ef038ce101ee87798b38d71ff3230bab29001a01bb01d901000604b401ad29f909861f9ca3baafbd12dde289b68b08c1f2b2ea85069fa0d8bcd902eba690f8d701d9fda3e2817296faad9f33f394dab11f91f2e9b70ab0d0f8bd08e7c4848708c18fb1b702f7ec81ad02eb8590bd01e1c0e79b56000601be0195cd892295baa714c089b10adec1ef0f000501be01f6ef877cfaad78d9bd66b7872292ad218e8114be9b09a7f506ea89038da701eeb1798b38e11ff3230bad2a001a01be01d501000505ef01c902000bb329ff09861face3de83a312e7d5b8b59508c6b2bcc6db06a2c792e78702ece69497c901daf0bfa7df72d3a7a181348ecc83af1fa2adcee90ab68f9aa308ec98809908c5cf86e902f9b2d5b302ecc582a301e2b880855a000501bb014bbdaad722a7c1f914caf4af0ae498b110000501bb01f8b5997dbcb37999a366ed9922a4b3218e8114c9850ddab506edd7038ef901efaf798b38ff1ff3230bb32a001a01bb01c8010006098701bf2a8b09861fcde4a5aaef12fbbc96b3a908cfb2d0808706a99487bbe302efe69ad5ad01dcd6f6b39b73cc8188c534c5bad5ab1fc3a399cd0ac18bddef08f5bff8bd08ceceb1cd02fcbffdbf02efc4e5ef01e4a6b1d956000601bb018ce5f322cbd19d14e0caab0aefc5b50f000501bb01fbc1bd7ec0bf7a98ef67d9bd22c8bf218e8114ded90ddab506f4f303929d01f1ab798b39bb2183230bbf2a001a01bb01af01000601bb01c92a9509861fe9a4e0e199138bfcba878f08d6f2e09ac106aed493ad8502f2a6a088eb01de96f9d28d74b0cbf49334f396eefd1fdedac2cb0aca9e969908fda19cdb08d68deacb02ff8b89c902f284ce9901e5ed85df56000601bb01cf81f522e9ddfb14f2d1fd0af980a30f000601bb018bdb7faec97b839968b3db22e6c9218e8114f0df0ddab506faf50394fb01f2fd798b39ed2183230bc929001a01bb019b01000607ca01cb2a9709861feee4ecd2bb138fa2f4b1bd08d8b2e3b9b306afe0fc90bf02f2e6a1939101debdadbed774c4daf08934fca9a7a71fe498e4b10acc88a1bb08fee7f0e108d7cddcb102ffcda5cb02f2c4c9bb01e694e3ad56000601be01dca18f22efe0c114f6a0a70afaf2b90f000501be01fecde17fc4cb7b98bb68c5e122eccb218e8114f4ad0ddab506fc8f0395c101f3a7798b39f72183230bcb2a001a01be019701010000109102000bcf2a9b09861ff9e584b4ff1395efe9869908dbb2e9f79706b1facdd7b302f3e6a3a7dd01df8a9597eb74ecf8e7f5358ece97fb1fef95a7fd0acfdcb7ff0981f598ed08dacdbffd0380d1ddcf02f3c4bfff01e6e49ec960000501be014cf6dfc322fbe5cd14fdbcfb0afed6e506b3a7b702ffd1ed7ff0cf7bc2ff68e9ed22f8cf218e8114fbc90ddab506fec30396cd01f3fb798b3a8b2183230bcf3f001a01bf019001020000108d02000bd12a9d09861fffa590a6a1139996a3b0c708dcf2ed968906b387b6baed02f4a6a4b28301dfb0c984b5758187e3eb3597e0d0a51ff4d3c9e30ad1c6c3a10983bbecf308dc8db1e3038193f9d102f484bba101e78bfc9760000601d90183fedd2381e89315818ba50b80c8fb0f000501d9018093f3018086d17bd8a168fbf322fed1218e8114ff970ddab506ffdd03979301f4a5798b3a952183230bd12b001a01d9018c010200000604040118180e08026e0801190a09030e0d1218000704cc01108502000bd52aa10986208aa5a888e5139fe39885a308dff2f3d3ed06b5a18881e102f5a6a6c6cf01dffdb0ddc975a9a5dbd735aa85c0f91fffd08daf0ad59ad9e50986c994ff08df8d95af038298b1d502f584b1e501e7dbb7b35b000501bc014d9ebd91238ded9f1588a7f90b84ada710000502f5018197ff0180b2d57c82e5699fff238ad5218e811586b30ddab507829103989f01f4f9798b3aa92183230bd52b001901b901108402000504c8010bdb2aa70986209ae5cbdccb13a9d6c784ad08e4b2fdb0c306b8c7c2ac8f02f6e6a9e5c101e0f0cca3a775e5d2cfb935c5bce9f720908af2e10adad8fbcb098b9d919108e3cceae10383df85db02f6c4a3cb01e8d2d09d57000501b9014af4878f239ff4f114b6f6a70c0005038f0184c7c7030005038f0180f4db7585d1239cdb218e8115919d0ddab50785df0399f101f5f7798b3ac72183220bdb24001a01bc01f901010000000be72ab3098620bbe693849713bdbda582c108edb390e9ef06bf94b780eb02f9e6b0a3a501e2d783aee376deacb6fd35fcabbbf320b180bdc50ae5d5bf970994c589b508eccc95c50386ecade702f9c4879701eac181f10196f0a1b54e95d5fb23c4849515a8e8f30b95b0ed06b3a7b70385eab50181f8e77dc2976ac2b523c0e7218e8115a6f109d7bf06cfcd039d950196000601d301832183230be706001a01d301e301010000131c010e06032c0201010130150101021016000701c0010fcf02000bf32abf098620dce6daabe313d1a48380d508f6b3a4a39b06c5e1abd5c702fce6b6e18901e4bdbaba9f77d7869ec136b39a8def20d1f688a90af0d282e3099ded81d908f5cbc0a90389f9d5f302fcc3eae301ecafb3c56bb8baab46b4b1dd23e893b91399f6a50a87bdfb058ef0bf02df90f30182fcf36baed923e4f3218e8115bcc509e1ab06cfcd03a0b901e795798b3bbf2183220bf30b810ad10983038101e701a5694d372321150f0b07050301130fce010201b900330101000100
      (by decide) ⟨717, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1361component_02Block24 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1409,2,true⟩],1585,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 220 0xedf0200055a01d902040d0d040e14310101152a0b0c050ed71200051d01d10229050101181818100602180908050204130212050ecf020300000ecd02640d0303011711082d031811070902010104020101010102183800053001c90100050601c10100050601bd0100050601b50100051e01a90209181602153340081804140d0301070110050200000e91190005060189010005060185020100000e830700050601e70100050601e30100051c01e1021d0e0409042f0111050135090b010e050200000dd71700050601cb020100000dc902010900430101000100
      (by decide) ⟨792, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_02Block25 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1409,2,true⟩],1461,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1361component_02Block24 (.nil))
      36 172 0x10b302000506019f01000506019b01000506019301000506018f0201000010870206010111030417011503160101181a150101120510851e00052501fb0100050601e50100051f01d1020908042c130c15220e020b0b03010e050fcf020300000fc31a00050601af0100050601a50100051c019f0218410202020a022201010e0901020e050200000f95170005060189020100000f830700050601f7020100000ef102010900450101000100
      (by decide) ⟨730, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_02Block26 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,2,true⟩,⟨1409,1,true⟩],1585,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 221 0xedf0200055e01d9026d04060c0d18270103010101010118120201030d040816050ed71c00051f01d102130202020112430404010101181107150101010114050ecf020300000ecd020d04020203141c1240070403090e2f00083001c90100050601c10100050601bd0100050601b70100051e01a9020d0a1f3e06181601090107050101010110050200000e91190005060189010005060185020100000e830700050601e70100050601e30100051c01e102040d073d0a1501030f1e03090f010e050200000dd71700050601cb020100000dc902010900430101000100
      (by decide) ⟨792, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_02Block27 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,2,true⟩,⟨1409,1,true⟩],1461,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1361component_02Block26 (.nil))
      36 174 0x10b302000506019f01000506019b01000506019301000506018f020100001087021e0212100c02151004072e0202080807100510851c00052701fb0100050601e50100052101d102041202180e0a170118150302040a070210050fcf020300000fc31c00050601af0100050601a50100051e019f0229120204030201210905010a0106070210050200000f97190005060189020100000f830700050601f7020100000ef302010900450101000100
      (by decide) ⟨730, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_02Block28 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1409,1,false⟩],1411,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1361component_02Block23 (.cons rankEight1155Head1361component_02Block25 (.nil)))
      19 830 0x119b02000506019301000506018d0201000011850202021b1701161a260304010211020204100511830203000010f72200050601e50100052201dd02150716140518010708020402012d030c01010308140502000010d70201000010cb020125001001011206980101070081000b8f29db09861ec9e2888cbf12aca19ebad908abb2829ad7068ee0b4e8f302e3e680de9d01d5bd9a85ab6fe999eab532ea808dbb1ebfcceebd0a9599cfbf08d0a097ad08aad186bd02f08add8f02e3c5d7bf01dceceb8964b1bca749cef98321bb948d1489f2bb0ac291a504e3f0cb02ef90ad7ab08f769abf64a8ad21b88f218e81148889098fa706d88303858d01e9bb74fb37cb1ff3230b8f019f001a01bd019901010000119102000b9329df09861ed4e29fef8312b2ee938fb508aeb288d8bb0690fa86afe702e4e682f2e901d68a81debf7091b7e2a132fca4fe8f1ecac9b2890a98ede68308d3adbfb908add0ea8902f18f959302e4c5ce8301ddbca6a564d5cbcb49e9b7b721c7999914918f8f0ac5f5d174000601bb0194b97adc9376c58364ccb921c493218e81148fa50992cb06dab703869901ea8f74fb37df1ff3230b9329001a01bb0190010005038d010b9529e109861edaa2abe0a512b694cdb9e308aff28bf7ad069286ef93a102e5a683fd8f01d6b0b5cb8970a5c6de973385b7b6b91ed087d3ef0a9ad7f1a508d4f493bf08af90dbef02f1d1b19502e585c9a501dde483f357000501d20149f6d6d121cd9bdf1494ddb90ac7e7e710000501d201f0d6bf7af29576daa564debf21ca95218e811492f309949d06dbd10386df01eab974fb37e91ff3230b952a001a01d2018b010100000f0a18120605260401180b260c12000701c301118302000b9929e509861ee5a2c3c2e912bce1c28ebf08b2f292b5910694a0c0da9502e6a68691db01d6fd9da49d70cde4d6833397dca78d1edb8497bb0a9eac87e908d881bbcb08b290bfbb02f2d5e99902e685bfe901deb3bf8f0196f0a1b54a91958521d9a0eb149bfa8d0acbcc9306b3a7b702f1dacb7b9e997784e96582cb21d699218e81149a8f0997c106de850387eb01eb8d74fb37fd1ff3230b990b810ad10983038101e701a5694d372321150f0b07050301131182010201bc00110101000100
      (by decide) ⟨705, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_02Block29 (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,false⟩],1431,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,false⟩],1411,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons (rankEight1155Head1361component_02Block13 hcut01) (.cons rankEight1155Head1361component_02Block10 (.cons rankEight1155Head1361component_02Block9 (.cons rankEight1155Head1361component_02Block12 (.cons rankEight1155Head1361component_02Block20 (.cons rankEight1155Head1361component_02Block19 (.nil)))))))
      17 146 0x10f10200050601ed02010300093001d70100050601c501000649010801a9011d5e010406010e0a170117011102020101191114040701141500145a01b502191106010a0e13010102191516020301100510b30203180014450110e30200052101db0212030d12172c010101010d0c12061207100510d90203000010cd1c00050601bd0201000010b3020109001f0101000100
      (by decide) ⟨705, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_02Block30 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1399,1,true⟩],1623,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      23 1945 0x3c161a040f010301320a040302040e00000016030209120e1012140202300c04050201011225000b038d01db2b9d098614e9ecd0dfeb09bbdff694a506f8cef09ff90393f5a7b1b701f2ace4b7a17ef8fddfff39d9f3abd122cfc59a970bc59788dd09e5cc98e709c3c5dde103a1eeddcd0396c1f4cb01fadc84fb71fba59545f4b6bb25feb7875c000901b501b6d18103000501b5018af6cd749ba7269ddb20eff716f89d0f000701b501bcf102000601b501c720e5210cdb06001a01b501c5010005038801b902000ce52ba7098614fa9df5c1d509c3999e929b06fe89fcc0c70396b38a868901f3ebb99d9f7fdced9bc13a87a680ef22eae3cda90bcea199e309eda6b6d909cb8596df03a4b7bcf3039981dcf501fca1a4c572d4f9ab58000501d3019ca8b903000901d301baf3bf03000501d3018be3f3749ba726bbe520eff7178aa30f000701d301bfcf02000501d3013ff920e5210ce507001a01d301b80100060bd90133331f040e0c08000000190214211313030217140403070b0203101b000a0389010cf92bbb098609d28bee8e870789809581e3039baecfafad01f6e8e2e99b0181a4cc92c53ae28babab23a1a0b3cd0be0b5bbef09fcdaf2bd09da8488db03a9c8fbbf039e81adc901ffabe3d97488a1d750000501b001d88b9d03000901b001c3b8bb03000501b0018dbebf74e7eb26f7f920eff717aeaf0f000701b001c58b02000601b001dd20e5200cf906001a01b0019f010100000e9902000cff2bc1098609d6c7ecc081078ca3cfc8c5039ceda495ab01f7db95d9cd0181e0c29cd33afda9debd23b1cc9f8b0be5eedfd90a81aad19b09dec3de8d03ab8e9b89039fc19faf0280a2909f74be87b159000501d901ea82bb03000901d901c680ad03000601d9018089759dfd2789ff20eff717b9990e000701d901c6dd02000501d90140fb20e5200cff07001a01d90198010200001101120618161022180d020203010301100000006f0859051b1305040806030101020e28000b04b501832bc5098609d9c5968bfd078ebba1a2b1039decb283ff01f8a7b7cf99018288bbce873b8fbe80c923bcbee6df0be9bfccf50a84b590af09e1c3c1d903ac91dae503a0c195f30280f183a374e1f5ed4f000501ad01f5fccf03000901ad01c7daf903000601ad01abe575c28927968320eff717c0b50e000701ad01c7e902000601ad018f20e5200d8306001a01ad019301000604b001852bc7098609db83eaf1fb078fc78a8fa7039eabf8fba901f8cdc8c9ff01829cb8a6e13b98c891cf23c1f88ac90beba883c30a85faaff909e383b3bf03acd3bad303a1819195028198bce574f3ed8b45f4b6bb26fbf9d957000901af01c8c89f03000501af018ec1d375d48f279c8520eff717c4830f000701af01c8af02000501af01419920e5200d8507001901af010e91010104000705d001f702000d9d2bdf0986079cd4f4aaaf03a4a6cc93a101fc97948bc701848c90cf993c85c1de972483a7b8c10c818d92eb0a98b9aaf109f582898703b2e8b8fb03a780d8ad0284f1eefd49000a01d401c3d6d103000901d401d2e7e703000601d401c7fb77acd727e49d20eff717efab0e000701d401cef702000601d4019120e51f0d9d06001a01d401f6010200001e0f09170104141302010101330e030102021200000013347503042c01020f0106010c28000a06be010da12be30986079eecc6849b03a5a5da81f501fce3b681930184b48a80cd3c97d680a3248e9a80950c84de80870a9bc3ea8509f881ecd303b3ebf8d703a880cef10285c0e28146000a01a801cfd0e503000901a801d4c2b303000501a80190f3d777d0e327f0a120eff717f6c70f000801a8018301000601a801a520e51f0da106001a01a801f101010000000da32be50986079ff8aef19103a5e5a0f99f01fd89c6fbf90184c886d9a73ca0e091a92493d3a3ff0c86c6b6d50a9d8989cf09f9c1deb903b4add8c503a8c0ca930285e89bc34c000a01a501d5cdef03000901a501d5afd903000601a50189c577e2e927f6a320eff717fa950e000701a501d0c902000601a501af20e51f0da306001a01a501ef010100000de502000dad2bef098603a8a383cdf101fec89be1f70185abf694e93cce92e6c724aef1d7910c8fd0c7db0aa4e3a7c10a818197b703b6f6b7eb03ab80b2bd0287adbb8d49000901a30127f3bfa104000901a301d9d29703000501a30191f6eb78bd872894ad20eff7188c9b0f000701a301d3a702000501a30142e120e51e0dad07001a01a301e401020000010700810dd902000db92bfb09860280ad81c2db0186a3e2a9853d84cfcceb24cfc9ae8d0c9ac38faf0aae82e4fd0a8a80c29b03ba80f6ff03ae80968902899a949947000a019f0197addd030009019f01dee1fb030005019f0192f9ff79a9ab28b8b920eff718a1ef0f0007019f01d6cb020006019f019d20e51d0db906001a019f01d8010200000dd702000dbb2bfd09860280d392bdc10186b7df81df3d8dd9ddf124d582d1f70c9cabc5fd0aafc884c70a8bc0b48103bac2d6ed03aec091ab0289c1cddb0195e799a345f4b6bb289daae71388bdb309feacad05dfcfa102dcd1f501938fed79bbb128bebb20eff718a5bd0ddab506c9cb03d79101e5c3789d43a720e51d0dbb0af70ad10983038101e701a5694d372321150f0b07050301130dd6010201a2002b0101000100
      (by decide) ⟨811, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_02Block31 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1399,1,true⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1361component_02Block30 (.nil))
      36 2922 0xff902000be72aa90986209ea6eabcb113abe48cd7b708e5adbff99906b9a1aef2bd02f78f95a8b301e1898ce58575f2bdc79b35cba7cef52093cafc930adbeea9b1098c9bf1a308eccc95c5038489a5e102f9c4879701e8ebfd870195e799a34dced4ad23a3e0c31595b9f50b8b9eab06adbf91038388a3018182e17dc2976ac2b523c0e720eff715a6f109d7bf06c9cb039d950194000601b8018320e5230be706001a01b801f80100050795010bf32ab5098620bf89b4808513bfb8ec808308eea5bcdd8d06bfe8a4808102fa8cbef4af01e2edf2c5e976eaa9dbb73681e4b59920b4a2d38f0ae6e0f1850995bbaedf08f5cbc0a9038793e4f502fcc3eae301ead8d6936ad6ecfd5b000501b801c7ceff03000901b8018a9dc903000601b80185f56baed923e4f320eff715bcc509e1ab06c9cb03a0b917000601b801bf20e5220bf306001a01b801e301000501b8010bfb2abd098620d4f5e582bd13ccc6d69b8b08f4a08ff58506c497c7b3d902fc8adad1d701e486b6b18177ba9cbe9f36a68cf9b120ca87e2b70aee82cbbd099bd0ad8708fbcb87c103899ae4ad02fec3d7eb01ebf6bc9b6b9ec9f545f4b6bb23dfc3a763000901b8018dd2e103000501b80182ddad6bf6f123fcfb20eff715cafd09e7f306c9cb03a2d118000501b8013be720e5220bfb07001a01b801d501000601b801872ac9098620f5d8aec69113e09bb5c3d708fd988cd8f906cadebcc19d02ff88849dd301e5eb9c91e578b288d2bb36dcc9dfd520eadfb9b30af8f5939109a4efeac30984cab2a5038ca5a3c10381c3bbb701ede395a76c8a95a95a000501b80183b1e303000901b80192e2c503000501b80183e0c16ce39524a18720eff715e0d109f1df06c9cb03a5f518000601b801a320e5220c8706001a01b801c101000513e8010c8d2acf0986218689d3a7fb13ea85e597fd0981d48b8af306ce81f787ff0380c6d983d101e6ddcf829778edfedcc936f7e892e720fb8ba4f10afeaeb6fb09a9bfc9a109898a87d7038deac38b038383ad9d01eed9c1ed6cbffb835b000501b50195a98103000901b50195aab703000601b501a28b6d99a724b38d20eff715ebbb09f6d506c9cb03a7c717000601b501c120e5220c8d06001a01b501b701000502e701b102000c912ad3098613f0ccdaa5c10984d1b4d6ef06d099c8e1eb0381c5e6f2a501e7a9f0f7e37995f88dfd3789fcb4f32185fdecc50b81ffa49709acca88b5098c89eba3038eee82e7038483a3e101efa8b4f16ce3e9bf58000501b201a1a39503000901b20197858303000501b20184cde76dbdb324bf9120eff715f2d709f9f906c9cb03a8d318000601b201d520e5210c9106001a01b201b00100060ba901972ad9098613fab789f9e709898db388e906d3bd83a8cd038384bbd8a301e89ca3e89579d1ee988b37a59ae8852196a9d8830b87b8c88109b199e7930990c9c0d50390b3a2b10385c395c701f09ee1b76d99cf9954000501b501b39ab303000901b50199ccf503000601b5018fb16df3c524d19720eff715fdc109feef06c9cb03aaa517000501b5013cf320e5210c9707001a01b501a7010100000f9b02000c9f2ae109861487c4f494ef098f8886a0e106d7eca6dca5038582d7b5cb01e9b4e7d3ad7aa1e0faf337c9c3ac9d21ac8ee7ab0b8edaa2b909b7aee5bb0996c987ed0392baa1e90387c382cf01f1bcc7bf6de1ac915e000501b501cb8edb03000901b5019d828d03000501b50185e6e96ebbdd24e99f20eff7168bf90a85b706c9cb03acbd18000601b5019b20e5210c9f06001a01b5019a01000501b5019502000ca32ae50986148e8be9a2b3099285afecdd06da83f8b691038681e5a49f01ea8189c8f97ac9daaca737dbd7cea921b781aeff0b92ab8fd509bab9a4cf0999c8ebb90393bde1c50388c2f99301f28bbac36e859acd58000501b501d788ef03000901b5019edcd903000601b50192c56edfe924f5a320eff71693950a88db06c9cb03adc917000601b501af20e5210ca306001a01b5019401000501b5018902000cab2aed0986149b99d3bdbb0998808384d506deb39be9e90388808181c701eb99cdb4917b99cd8f8f38808092c121cce6bea70b99ccea8d09c0cea2f7099fc8b2d10395c4e0fd038ac2e69b01f3a9a0cb6eccf7c558000501b501eefd9703000901b501a291f103000501b50186e9fd6fa881258dab20eff716a1cd0a8fa306c9cb03afe118000601b501d720e5210cab06001a01b50188010200000f8302000caf2af1098614a1e0c8caff099afdacd0d106e0caedc3d50388ff8ef09b01ebe5efa9dd7bc1c6c0c3389294b4cd21d7d985fb0b9d9dd7a909c3d8e28b09a2c8969d0396c8a0d9038bc2dcdf01f3f893cf6ef0e68145f4b6bb24faf7ab66000901b501a3ecbd03000501b5018795d9749ba72599af20eff716a8e90a92c706c9cb03b0ed18000501b5013deb20e5210caf07001901b5010f8202000501b501ef02000cbd2aff098614b8d8e2baad09a5b3fe9ac306e89dcbbe8f038cbbffb3c101edf0e685a77ccdafadb938d1dbabf721fdea80e10ba9f8d5cb09cebdbf9109ad87b2e7039a94bfdb038f82bbcd01f68ca69d6feea8d358000501b501a4e2f103000901b501a9e9c703000601b501aedb749ba725c3bd20eff716c28b0e000701b501b4d702000601b501b120e5210cbd06001a01b501ee010200000ee902000cc12b83098614bf9fd7c7f109a8b1a7e6bf06eab59d97fb038dbb8da29501eebd87faf37cf5a8deed38e3efce832288dcc8b50badc9c2e709d1c7fea509b08796b3039b97ffb7039082b29101f6db99a17092978f5e000501b901b0dd8503000901b901abc49303000501b90188dab7749ba725cfc120eff716c9a70f000701b901b5e302000601b901c520e5210cc106001a01b901e801000904a001e102000cc72b89098614c98a879c9709aceda698b906edd8d7dedd038ef9e2889301efafbaeba57db19ee8fb38ff8e8195229988b3f30bb382e6d109d697dd8309b4c6ebe5039cdd9f810391c2a3f701f7d1c5e770c7fce958000501b201c2d4a303000a01b2018c8502000601b2019c81749ba725e1c720eff716d4910e000801b201b501000601b201e320e5210cc706001a01b201e001000604a001c92b8b098614ccadc1e2f909aeabfafeb706eee4c0cbd3038fb9a8ffbd01efd5cbe68b7dc59bc1d5398898929b229ec1d7dd0bb4eb9d9f09d7dcfccd09b686ddcb039d9efeef0392829f9901f7f8ffa970d9f48754000501b501c8d1ad03000901b501aef9ab03000601b501b1ef749ba725e7c920eff716d7df0e000701b501b7fb02000501b5013eed20e5210cc907001a01b501dd010100000ed902000ccd2b8f098614d2f4b6f0bd09b1a9a4cab306f0fc92a5bf0390b8b6ee9101f0a1eddbd77ded94f389399aacb4a722a9b49fb10bb8bc8abb09dae7bbe109b986c197039ea2becb03938295dd01f8c7f2ad70fde2c35e000501b901d4cbc103000901b901b0d3f703000501b90189ddcb749ba725f3cd20eff716defb0f000701b901b98702000601b9018120e5210ccd06001a01b901d801020000010700810ed102000cd32b95098614dcdee6c4e309b5e5a2fcad06f49fcceca10391f78bd48f01f194a0cc897ea98afd9739b5cae7b922b9e08aef0bbdf5aea509dfb79abf09bdc696c9039fe7de950394c287c301f9be9ef371b3c89d62000501b201e6c2df03000901b201b39be903000601b2019f95749ba72685d320eff716e9e50e000701b201bad902000601b2019f20e5210cd306001a01b201d001020000000cd52b97098614e082a18bc509b7a3f7e2ab06f5abb5d9970392b6d2cbb901f1bab1c6ef7ebd87d5f139bed4f8bf22bf99aed90bbfdde4f309e0fcba8909bf8688af03a0a9be8303958282e501f9e5d8b571c5bfbb45f4b6bb25ecbfe91388bdb309feacad05b4898f02dcd1f5018ab583749ba7268bd520eff716edb30ddab506c9cb03bb9f01e5c3789d3fa920e5210cd50af70ad10983038101e701a5694d372321150f0b07050301130ecd010101b500450101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1361component_02Block32 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1399,1,true⟩],1435,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1361component_02Block31 (.nil))
      25 2212 0x118d02000b9f29e109861ed9d7b1a6b912b5e7d0e3ef08afddd3a1e10691f7f0a1a502e59f9be0cb01d6acaaa0ad70a3b4cdf33384bae99d1ecfbcf2ab0a9abefbb908d4df80bb08b6d094ed02f1caaae902e7c5b1cf01dddfe6bf5b000501be0149f5a29521ccc9db1494ac9d0ac7ce8310000501be01f0cfbb7aefe977c4cf65b8dd21e89f20eff714a4f9099cb706e1d30389bd01ec8b789d389b1ff3230b9f2a001901be01118c0200050e9e01fb02000ba729e909861eefc3e2a8f112c2f5bafef708b5d8a6b9d90696a793d4fd02e79db7bdf301d7c4ee8bc570f3a7b0db33a8e3adb51ee5a281d30aa1e0d5f108daf3fee308bccfdc8502f3d1aaa102e9c59ed701defdccc75a000601e501a9eeed21e4be8314a2d8b50acf8feb0f000501e501f2d5e37bc7a17899d76680f52280a720eff714b3b109a2ff06e6bb038bd501edb3789d38c31ff3230ba72a001a01e501fa010200003618130518181301010303050c0101010101120000000c080f071931042916070a26000b03a701ab29ed09861efab9faea8d12c9bcb08cbb08b8d5d085d50698bee5aee902e89cc5acc701d891908191719ba0e28f33baf7cfc11ef094c9a70aa5b1c38d08ddfebdf708bfcfbfd102f4d4e9fd02eac5959b01dfccbfcb56000601be01c4959921f0b89714a9eec10ad2f0df0f000501be01f3d8f77bf2fd78c49b66a581228cab20eff714bacd09a6a306e8ef038ce101ee87789d38d720e5230bab2a001a01be01f101000503a701ed02000bad29ef09861efff5878adb12ccdfead39d08ba94a4ebd30699cace9bdf02e8dc8ca3f101d8b7a0fbf771af9dbae933c481e0c71ef5cded910aa799f9db08dfc3ddc108c18fb1b702f596c9eb02eb8590bd01dff3f98d5a000601e901d1a8af21f6b5a114adb9c70ad4e1990f000501e901f49ac17c88eb78d9bd66b7872292ad20eff714be9b09a7f506ea89038da701eeb1789d38e120e5230bad2a001a01e901ec010200000d05181601012e011925080102010e000000140104040c0d0e092b030201051318150202122a000a0cb0010bb329f509861f90a6abecc512d6ca9aa7c308bed0a39dcd069cee88e2c102ea9ae189ef01d9a9d3eca971eb93c4f733dfa093d91f85f9d8cf0aacd39dc508e493bc9f08c5cf86e902f6dbe9b502ecc582a301e0eaa5d357000607d701f8e1f12288acbf14b89ad90adab2c70f000501be01f5df9f7ccab57999a366ed9922a4b320eff714c9850ddab506edd7038ef901efaf789d38ff20e5230bb32a001a01be01df0101000010c702000bbf2a8109861fb188f5b09912ea9ef9d08f08c7c8a081c106a3b4fdf08502ed988ad5eb01db8eb9cd8d72e2ffd9933495dcf9fd1fa6d1afcb0ab7c5e59908edb2f9db08ceceb1cd02f9e6a8c902efc4e5ef01e2d6fedf60000501bf014bc7d4f522ac9afb14cddcfd0ae5d5a310000501bf01f8e8db7dcdc97a98ef67d9bd22c8bf20eff714ded90ddab506f4f303929d01f1ab789d39bb20e5230bbf2a001a01bf01c60102000001070081000bc92a8b09861fccb0b2d39f12fad09eb1f908cf81c7ffb706a8f08a90d302efd5edaabd01dccd8eb38b73c6ef94d534c38fcf9b1fc1efe2dd0ac0cff69f08f58d97cd08d68deacb02fcaf87ef02f284ce9901e49c9ea961000606950189b4e322ca8cad14dfd49b0aef87c50f0005069501fbb0cd7ebaef7b839968b3db22e6c920eff714f0df0ddab506faf50394fb01f2fd789d39ed20e5230bc92a001a01b701b101010000000bcb2a8d09861fd1ebbef3ed12fdf3d8f8db08d0c09ce5b506a9fbf2fdc902f095b4a1e701dcf39fadf173daebedaf34cc99e0a11fc7a986c70ac2b8aced08f6d2b79708d7cddcb102fcf0e7dd02f2c4c9bb01e4c3d7eb67f09ca54a8ddbbf22d089b7149b81d76d000501d001f993d103000501d001d0dd749ba722eccb20eff714f4ad0ddab506fc8f0395c101f3a7789d39f720e5220bcb23001a01d001ad01010000320a16100a1818140103060609040e14000801cf01a702000bcf2a9109861fdce1d7b5891384bace869f08d3bdc6b1b106ac93c4d7b502f194c290bb01ddbfc1a3bd7482e59ee334deae82ad1fd29bce9b0ac6899a8908f9dcf6ab08dacdbffd02fdf4a7b902f3c4bfff01e592caef68948ae14aa7a6b322dc83cb14a1feeb6a000501d001faee9d02dcd1f57efcb9749ba722f8cf20eff714fbc90ddab506fec30396cd01f3fb789d3a8b20e5220bcf2b001a01d001a601020000030109091d01018b04013015040c130008039701a302000bd12a9309861fe29ce3d5d71387de88cd8108d4fc9b97af06ad9fadc4ab02f1d48987e501dde5d29ea37496e1f7bd34e7b893b31fd7d4f2850ac7f1d0d708fba295f508dc8db1e302feb687a702f484bba101e5ba84b15a000501bb014ab48bed22e280d514a5bdb509feacad04fbdbc302dcd1f57f92a7749ba722fed120eff714ff970ddab506ffdd03979301f4a5789d3a9520e5220bd13c001a01be01a201020000109b02000bd52a9709861fed92fc96f3138ea4fddac508d7f9c4e3ab06afb6ff9e9702f2d396f6b901deb1f493ef74bedba8f134f9ccb5bf1fe2c7b9d90acbc2bdf308feacd58908df8d95af02ffb9c78302f584b1e501e688f7b560000601dc01d8a7e722edfae914f596bf0afaaaa10f000501dc01feba897fbe837c82e5699fff238ad520eff71586b309c8dd06c9cb03989f1e000601dc01a920e5230bd506001a01dc019a010200000404191402010113051102020101012b110203040202161c000701c301108f02000bdb2a9d09861ffdc4a0f8dd13988fadaeeb08dcb5c395a506b2dab9e4f902f491ebdcb701dfa4a784a174fad1b2ff3594eae8d11ff2f3a5970ad0fbe1dd0982fcb3e708e3cceae10380fee6cd02f6c4a3cb01e6ffa3fb0195e799a34cffe1a922fff28714fff7d10afffbcf06adbf9102fffee77fffcd7cc2cb69d691239cdb20eff715919d09cdd306c9cb0399f101e5c3789d3ac720e5230bdb0af70ad10983038101e701a5694d372321150f0b0705030113108e010201bc002b0101000100
      (by decide) ⟨717, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_02Block33 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1399,2,true⟩],1585,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 216 0xef10200050601eb0100051f01e3021309183b0802010217010b04061c0e050ee1020300000edf1a00050601db0100050601d10100050601cf0100051e01c7021b04040128082c081004180d06020301101300052001bb0100052001a102100d0202122001181302023109040402030314000620019b020100000e95020101050113062405071402011911070d0b011a000526010e930200050601f70100052001f302150201041004041c0c080908071811070d0c12050200000df11b00050601e70100050601d9020100000dd702010900430101000100
      (by decide) ⟨792, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_02Block34 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1399,2,true⟩],1461,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1361component_02Block33 (.nil))
      36 192 0x10c90200052101b502170216131c0c081f070e030c06050101100510b31600051f01b10100053601a9020a0e081a041415032a06150101020e0510a71400051701a5020b0b1e161a171710070f09040c0510a302030000101700054b011091020801011815017e1319150102020211041005108f020300000ffb1d00050601e50100050601d70100050601c30100050601b90100050601b30100050601a901000506019d01000506019701000506018b020100000f8502010900450101000100
      (by decide) ⟨730, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_02Block35 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,2,true⟩,⟨1399,1,true⟩],1585,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 225 0xef10200050601eb0100051f01e30206490b0801020114030c0d1207010e050ee11400052201df0100050601db0100051c01d302018d150813081c0a0703010a050ed1020300000ecf1700051a01c702194125170801010a020102010c0f00051e01bb0100051e01a10204021b1a2e01010b0d0e0703090707021013000520019b020100000e95020f04060118170d17040402020c2203090f0112050200000e932100050601f70100051e01f3020c010402121f04230402032d0c07050410050200000df11900050601e70100050601d9020100000dd702010900430101000100
      (by decide) ⟨792, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_02Block36 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,2,true⟩,⟨1399,1,true⟩],1461,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1361component_02Block35 (.nil))
      36 210 0x10c90200052701b5020301010101180a0c0212065e0e05110c1a0a0c010101160510b31c00051d01b10100053a01a9020716250c19290103030f08020c0510a71200051d01a502290403160215030810110402011602110719120510a302030000101d0005530110910203050103020119301601015804020101520d0102080b03011805108f020300000ffb2500050601e50100050601d70100050601c30100050601b90100050601b30100050601a901000506019d01000506019701000506018b020100000f8502010900450101000100
      (by decide) ⟨730, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_02Block37 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1399,1,false⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1361component_02Block32 (.cons rankEight1155Head1361component_02Block34 (.nil)))
      21 1071 0x11d90200050601b50100050601ab0201000011a7020e020602181701210f182e030c0511a51800051b019d020e0301040211072d14180717100201071005119b02030000118f1c00050601fd0100052201f30201010101181206761305180b09060d0801010101140502000010ef0201000010e3021201140a17011104030908040318150101010d0406021605023d001d01010b04d3018129c309861e87e0f9bda71284d3e2beb10899b1dba7ff0681c6cbbfbb02dde5f3e2d501d1f0abeeb36df7e69bad31fca2e9c31dfde1d8f509ffa0c8a708bdd0a6e508a091e9f302e9f08cf702e085f8d101d99087e162d8e0cf48b082cb20f2f5c513dec6c30aabb79d04d9c7d302e8f7e578a7f77585d163aa83218e8120eff713eee70983e906cfcd0381a301e79574fb37851ff3230b810199001a01bd01d50101000011b302000b8f29d109861eadfecfa1c9129bcbfcaddf08a3e8acf1f1068999a9b9f502e1a2e4a5fb01d3fba2c9fd6f83cf88a332bbe9e0ed1ea3f2d3db0a8bfbc6c908c8b583eb08aad186bd02edbcabf902e3c5d7bf01dba49aaf63d6a3a1498c88e5219ce18b13f7d3ed0ab8cab304dfc4dd02ecc2eb79c0f9769abf64a8ad21b88f20eff7148889098fa706d88303858d01e9bb74fb37cb1ff3230b8f01a3001a01be01b20102000011a902000b9329d509861eb8f4e7e2e512a292f1bba308a6e5d6bded068bb0fb93e102e2a1f294cf01d4c7c4bfc96fabc8b9d732cdfe82f91eaee59baf0a8fccb3e508cbbfc2ff08add0ea8902eebfebd502e4c5ce8301dbf38db360000601d901a6af9121a8db9f13fee9f90abcaba70f000501d901edc5ff79ecd576c58364ccb921c49320eff7148fa50992cb06dab703869901ea8f789d37df1ff3230b932a001a01d901a8010200002c02021818050a040401141a020c060103010101141a000a0398010b9529d709861ebeaff483b312a5b6ac828508a8a4aba3eb068cbce480d702e2e1b98bf901d4edd5baaf6fbfc592b132d78893ff1eb49ebf990a91b4eab308cd84e2c908af90dbef02ef81cbc302e585c9a501dc9ac6f557000601d601b3c2a721aed8a91482b4ff0abe9be10f000501d601ee87c97a82c376daa564debf21ca9520eff71492f309949d06dbd10386df01eab9789d37e91ff3230b952a001a01d601a3010100000534010f0602170101181302021504011016000701c301119b02000b9929db09861ec9a68cc4cf12abfda18fc908aba1d4efe7068ed4b5dac302e3e0c6facd01d5b9f7affb6fe7bec3e532e99cb68b1ebf9186ed0a9585d7cf08d08fa1dd08b290bfbb02f0858b9f02e685bfe901dce9b9f90195e799a349cde8d321bad2bd1489cb8b0ac1fcd506adbf9102ef8add7aae9f7784e96582cb21d69920eff7149a8f0997c106de850387eb01eb8d789d37fd1ff3230b990af70ad10983038101e701a5694d372321150f0b0705030113119a010201bc00150101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_02Block38 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,false⟩,⟨1399,1,false⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1361component_02Block37 (.cons rankEight1155Head1361component_02Block36 (.nil)))
      21 153 0x11d90200050601b50100050601ab0201000011a702131d022a060a09020340010302010101100511a51c00051d019d020118181615020102290403020b03010103041205119b02030000118f1e00050601fd0100052201f3020c010b0e180a0b035f0b0b011a1602090d0101150006220110ef0201000010e3020c071701370f04020201110106180901030407011405022000270101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_02Block39 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1381,1,true⟩],1615,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      32 2443 0xcd32b83098614bace83c0a909a6a3bbe38706e8efabeae3038ce193f6ad01ee878bfa9b7cd986a1c538d782ecab228181dacd0bab80c8ef09cfb0e9bd09bdc696c9039abaf8bf0394c287c301f6a3aed96ff8e6d756000501b501a8a29d03000901b501aaa9bb03000601b501bbbf72dbf52685d320b9e516e9e50ab08b06bee103bad917000601b5019f20af210cd306001a01b501f101000507a501ef02000cd52b85098614bdec8ba0cf09a7dfd6c98106e9f9aeb5c5038d9ff298ab01eeacde8ecd7cece287d338dffe83bd2286b2828b0bace680d909d0f3c49b09bf8688af039afbec8903958282e501f6caa79f708ac0b158000501b501ae95bb03000901b501ab95ad03000501b50188d18972dbf5268bd520b9e516edb30ab1dd1200050f98019f01000601b501a920af210cd506001a01b501ee01000507a001e702000cdb2b8b098614c7c6a2c1c109ac94a6faef06ed97b695eb038edc8cfea501ef9dd4cbe37da7f5b9fd38faefc8f32296c2f8c50bb296a89709d5bbd4b509c3c5dde1039cbec6e70396c1f4cb01f7bf90f170bfcdbf58000501b201bfef9503000901b201add98303000601b20191e772dbf5269ddb20b9e516f89d0ab6d31100050f8501f101000601b201c720af210cdb06001a01b201e601000508c6010ce52b95098614d7dcc9a2ff09b3c1acf8d106f2c9c38bd5039195e4a89b01f0d9efb1dd7e8ac0b8c339a7d7bccd22b1b4bdfb0bbb91bfa909dd899a8b09cb8596df039f8388d9039981dcf501f981ebcf71988e814581a5b125ddafab5d000901ac01b1f4bd03000501ac0189fdd973b3af26bbe520b9e5178aa30abeed06bee103bfcf18000501ac013ff920af210ce507001a01ac01d901000508bc010cf92ba9098609c29bb8f49506fdaddcf7a903968992fc8701f3d2a4fdd17fcfd6b5cf3a81a7a48122e797c8e70bcd87edcd09eca4a5b709da8488db03a48c8cbd039e81adc901fc87a18b72c98f854f000501dd0198afd703000901dd01baabb103000501dd018bd5bd74e7eb26f7f920b9e517aeaf0f000701dd01c58b02000601dd01dd20af200cf906001a01dd01bf01010000760212060f0912061503181401030d060501120000001818120618170112020416020301080d102c000a0ed1010cff2baf098609c6d089a6830780cbe4d7cf0397c5ade28101f4c39bbae701808ae9e7f93a9c98e9b722f7a8bfa10bd2b8958b09f0ecb5d109dec3de8d03a5cee79b039fc19faf01fcfc8add72fe9c9350000501b001aa89b103000901b001bcef8703000601b001969b759dfd2789ff20b9e517b9990e000701b001c6dd02000501b00140fb20af200cff07001a01b001b701000506db01b302000d832bb3098609c9c8bef1f70782dfe9ed930398c2eaa5fd01f58ebfe3cb0180b2a1b4953aae8f97db2382898e9d0bd68384df09f3f1eb8d09e1c3c1d903a6d0ceaf03a0c195f301fdc9fbe973a1cfc753000501b001b5efed03000901b001bec6eb03000601b001c1af75c28927968320b9e517c0b50e000701b001c7e902000601b0018f20af200d8306001a01b001b201000501b001b102000d852bb5098609cb84d9d7f10783e9ecb7f5039981c8c7fb01f5b491f7fd0180c5fd9aa33ab78aaeed2387b9b5db0bd7e8bcc909f5b4c5eb09e383b3bf03a791c1f903a181919501fdf0f4af73b3a9a14581a5b126bbe38b5b000901ab01bfb2dd03000501ab018cd6f975d48f279c8520b9e517c4830f000701ab01c8af02000501ab01419920af200d8507001a01ab01b0010200000e9502000d9d2bcd09860790e28bb98d039ef2b3dfe301f8f7ebecd50182b2cae3cb3ba2d0c4c523c7fd8fc30beda9dac10a87d586d309f582898703ad9cacf103a780d8ad0281c49af74f000a01a80182c9f303000901a801c9c1b503000501a8018ed9f177acd727e49d20b9e517efab0f000701a801cef702000601a8019120af1f0d9d06001a01a8019401000603fb01a12bd109860792f690ced1039feff0a3df01f9c39095b90182da82afe73bb4c6f2e923d2dddebf0bf0f4ca950a8adabc8f09f881ecd303ae9e948503a880cef10282928c8345000a01a8018eb0af03000901a801cb999903000601a801858577d0e327f0a120b9e517f6c70e000801a8018301000601a801a520af1f0da106001a01a8018f01000603f501a32bd309860794809399b303a0aecec5dd01f9e8e2a9eb0182edde95f53bbdc289fb23d88e85fd0bf2da81ff0a8c9d96ed09f9c1deb903aedf87cf03a8c0ca930282b984c945000a01ab0194a3cd03000901ab01cc858b03000501ab018f9acf77e2e927f6a320b9e517fa950f000701ab01d0c902000601ab01af20af1f0da306001a01ab018d010100000e8302000dad2bdd09860799b2a08f9d03a2e8a5efd301fba4fd8fe50183d0a994bb3beaa9fdd523f2ffcbb30bfbd599910a93eadcc30a818197b703b1a3c9c103ab80b2bd0283fbdfa74f000a01a201b1e3e303000901a201d0a0c503000501a2019086c178bd872894ad20b9e5188c9b0ddab506bee103d3a718000501a20142e120af1f0dad07001901a2010e8201020000000db92be9098603a5e0dbbbc701fd86ea8a910184c6cff98f3ca08d88c12493a1b8a70c86b5e88d0a9cfafcf70a8a80c29b03b4a8fefd03ae8096890285e5b2cb47000a01a201d5979703000901a201d5a7f103000601a20187fd79a9ab28b8b920b9e518a1ef0b83e106bee103bbd917000b01a201b901001a01a201f501010000000dbb2beb098603a69fb9ddc501fdacbc9ec30184daabdf9d3ca9889fd32498d1dfe50c889b9ff70a9ebdd7d50a8bc0b48103b4e9f2c703aec091ab02868cab9146000a019f01db8ab5030009019f01d693e3030005019f01919dc779bbb128bebb20b9e518a5bd0b85b306bee103bc9b180009019f011e0dbb03001a019f01f3010100000de902000dc52bf5098601fee8d784bd0185bcf6dde33cd5f093ad24b3c3a59b0c9196b7890aa68b9dab0a92ffecff03b7aeb4b903b0fff9d50287cf85ef43000a019901f8cacb030009019901daaf9d03000601990189b97a95cf28dcc520b9e518b7c30b8dcd06bee103bee51700090199011d0dc503001a019901e8010005019901e102000dcd2bfd098601868be5f69b3cf9dceff524c984c3930c98ac96b10aac9688a30a98ffb49703b9b282e103b2ffe6dd0288eae8870193f0bde94581a5b127c5e6b712e98a9909edf38705d38ed102d893df0192dfe172dbf528f4cd20b9e518c5fb0b949506bee103c0ed01e2c976d735f920af1c0dcd0ae50ad10983038101e701a5694d372321150f0b07050301130de0010200000ddb0213051010040c0b04011d02010807010110050dd9020301b1003d0101000100
      (by decide) ⟨807, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1361component_02Block40 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1381,1,true⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1361component_02Block39 (.nil))
      34 2524 0xbf32aa309862089c7eefe8f139fab8fb28908dfd9b5c5a706b58eafe68302f59de7978d01dff8a4a7bb75a6cffca535a8ea95cb1ffef2f3ad0ad4fbd18f0986aee69d08f5cbc0a903828fccdf02fcc3eae301e7d694b969a794f75c000501b8018d86fd03000901b80181eedb03000501b80180afdf6baed923e4f320b9e515bcc509e1ab06bee103a0b918000601b801bf20af220bf306001901b80110890200050bbe010bfb2aab0986209f90a2d5b713aca3aeb3a108e5caa0dd8f06b9b6ba918b02f798e09f8501e18eecf98375f5bf94dd35ccd6f2932094b491a50adc91b0b7098cb9d19508fbcb87c10384939b8702fec3d7eb01e8f1f6d169edfbdf5b000501bb01a4d3f503000901bb01859ea303000501bb018186876bf6f123fcfb20b9e515cafd09e7f306bee103a2d118000501bb013be720af220bfb07001a01bb01fb01000505ea01e702000c872ab7098620bfbcf098b313bfd7dcf58508eeb3c1c0eb06bff2c9d1d702fa9195eaf901e2f0d9f3af76ebe5f9b13682b9fcff20b4d5fe990ae6f1ffb30995c9f1c90984cab2a5038798d0c30381c3bbb701eadbc9f56ad895fb5e000501bb01c887a903000901bb018aa5cf03000601bb0187c36ce39524a18720b9e515e0d109f1df06bee103a5f517000601bb01a320af220c8706001a01bb01e601000505e401dd02000c8d2abd098620cfd396f9f113c9b1f495f708f2e891f2d906c390d1b1fd02fbcdb0d0f301e3e1d0b0c577a6f9abdb369dabc2b520c4e6f4d30aeca2a6f1099a9281e309898a87d70388dbaba1038383ad9d01ebd0b3c76b8da3895e000501b801d9e18303000901b8018ce9a503000601b801c8a16d99a724b38d20b9e515ebbb09f6d506bee103a7c717000601b801c120af220c8d06001a01b801dc01000605de01912ac1098620dab7b0e5c513cfee83d6c308f5e0c7becd06c5a4d6c7c102fccaed94ef01e4acf4d9a977ceb0f7f736afa1f0d920cfc7c3cf0aefed96c5099d97b79f098c89eba30389dd92b5038483a3e101ec9ea4d36bb0d6bd5a000501bc01e5c7bf03000901bc018ec18903000501bc0182f3b56dbdb324bf9120b9e515f2d709f9f906bee103a8d318000601bc01d520af220c9106001a01bc01d50101000001070081000c972ac7098620eacdd7c78313d9c89af7b508fa9597f0bb06c8c2dea7e702fe8787fae901e59deb96bf7889c4aaa136ca93b68f20dfd8ba890af59dbe8309a1dfc7b90990c9c0d5038b9fed930385c395c701ed938ea56be5e3cb4581a5b123f7a1996d000901b5019184df03000501b50183b4936df3c524d19720b9e515fdc109feef06bee103aaa518000501b5013cf320af220c9707001a01b501cb01000505ce01bf02000c9f2acf098613e6c0b9f8cd0980868388a306cceae8d2ef0380828182e101e6b4b3e88778d8b3c2d936ee8092d720f599d8810afcb39dab09a7eab2b10996c987ed038da3bbbb0387c382cf01eeaef0bd6caccab358000501b5018eee9103000901b50194b4a703000601b5018abb72dbf524e99f20b9e5168bf90a85b706bee103acbd17000601b5019b20af210c9f06001a01b501be010005079b01b902000ca32ad3098613ecfcc9b9990982feb8d49706cefeede8b30380ffbdc6dd01e6ffd890eb78ffeb8ef536fff6c0fb20fffaa6fd0afffe8cff09aaefe7ed0999c8ebb9038ea5a2cf0388c2f99301eefce1c96ccffde758000501b2019ad4cd03000901b201968c8b03000501b20184b5cf72dbf524f5a320b9e51693950a88db06bee103adc918000601b201af20af210ca306001a01b201b8010006079b01ab2adb098613f9f4e8bab10988efa3ebff06d3a6f893bb0382fab6ced501e896a0e2b379cedaa7ad37a3e39dc32195bbc4f50b8793eca709b0fad2e5099fc8b2d10390a8f0f7038ac2e69b01f098c3e16d96e4cf54000501b201b2a1c503000901b20199bbd303000601b2018bf772dbf5258dab20b9e516a1cd0a8fa306bee103afe117000601b201d720af210cab06001a01b201ab0100050986010caf2adf09861480b0f7fafd098be7d9b7f306d5bafda8ff0383f7f392d101e8e1c58b9779f691f3c937b5d9cbe721a09c93f10b8adedbfb09b48088a109a2c8969d0391aad88b038bc2dcdf01f0e6b4ed6dba988355000501b501be888103000901b5019b93b703000501b50185b78b72dbf52599af20b9e516a8e90a92c706bee103b0ed18000501b5013deb20af210caf07001a01b501a5010100000f9102000cbd2aed0986149783ae9d8709968d9581c906dd818fb4ad0387af8780c301eae98499f57b8094beab37f4b7ede521c5eea8a30b97a4e2e109bed383b309ad87b2e70394f18191038f82bbcd01f2f780d76eb68bf95e000501cd01e7aed303000901cd01a186d503000601cd01ce9172dbf525c3bd20b9e516c28b0a9e8506bee103b4d717000601cd01b120af210cbd06001a01cd0190010200000806010301100108120a1202760149011016000704d3010f8b02000cc12af10986149dbfbdddd3099985cacdbd06df9594c9f10388acc3c4bf01ebb4a8c2d97ba7cc8ac73886ae9c8921d0cef79f0b9aefd2b509c1d8b8ef09b08796b30395f2e8a5039082b29101f3c4f1e36ed9bfad4581a5b124f3958f61000901b501a2deb903000501b50186f9a572dbf525cfc120b9e516c9a70aa1a906bee103b5e318000601b501c520af210cc106001a01b5018a010200000f8302000cc72af7098614a799d4fec5099dba9affab06e2b39caa970389e8deaab901eca59effef7be2dfbcf138a19fe1bf21e0dfedd90ba09ff9f309c6a0c98909b4c6ebe50397b5c3830391c2a3f701f4b9dbb56f8eccbb5e000501b20184eee903000901b201a5a28f03000601b201ba8372dbf525e1c720b9e516d4910aa69f11000501b201b501000601b201e320af210cc706001901b2010f8201020000000cc92af9098614aab7dcdeeb099ef6b5e5a506e3bd9ef4f9038aa7bcccb701eccaf194a17bf6bba2ff38aa9af8d121e69095970ba285b1dd09c7e3a3e709b686ddcb0397f6b6cd0392829f9901f4e0d3fb6fa0a6955c000501eb018ae28703000901eb01a68e8103000601eb01cfcd72dbf525e7c920b9e516d7df0aa7f106bee103b7fb17000501eb013eed20af210cc907001a01eb01ff01010000060603010102050d0618018907151b0309070401011400000002020201010102020118062a700203021910081302041635000a01b9010ccd2afd098614b0f3ec9fb709a1eeebb19906e5d1a48abd038ba4f990b301ed9695bd857c9df2ef9b38bc91a6f521f0f0e4930ba5d0a1b109cae8d9a309b986c1970398f89de103938295dd01f5aec5876fc3d9c94581a5b12596c8c312e98a9909edf38705a7e5e502d893df0187fae172dbf525f3cd20b9e516defb0aab9506bee103b98701e2c976d73f8120af210ccd0ae50ad10983038101e701a5694d372321150f0b07050301130ef9010101af003b0101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_02Block41 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1381,1,true⟩],1425,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1361component_02Block40 (.nil))
      32 2780 0xb9329c309861e86e382e6af1284889ba3e908998fafa7c70681adb3e1a302dddabab7ed01d1e9bcd4db6df499d78531fad1beeb1dfce48c8d09fef6d9af08bdace2fd08add0ea8902e9e4a0ff02e4c5ce8301d988fa9958000601be01add3b320f1ebdd13ddf3eb0aab8bf50f000501be01e8ebfd78a3ff76c58364ccb921c49320b9e5148fa50992cb06dab703869901ea8f76d737df20af230b932a001a01be01d701000504b701d302000b9529c509861e8c958fdc991287a6a3848f089acbca8dc10682b7b6ac8502de9998d9eb01d28f8ee98d6e87f5bd933283ccd5fd1e8294b3cb0a80dc919908beefbddb08af90dbef02eaa594c902e585c9a501d9aff2df5a000601be01bad0f520f7defb13e1b8fd0aacf9a30f000501be01e9acdb78b9c976daa564debf21ca9520b9e51492f309949d06dbd10386df01eab976d737e920af230b952a001a01be01d20102000011c902000b9929c909861e96f9a9c7ed128de2b2c4db089dc3ffd9b50684cbbbc1c902df96d59de701d2dab391f16eafad89af3295c384a11e8cf582c70a84a780ed08c1f4f39708b290bfbb02eba6fbdd02e685bfe901d9fde3eb60000601bb01d4cbf92183c5b713e8c3a10ab0d3ff0f000501bb01eaae9778e4dd7784e96582cb21d69920b9e5149a8f0997c106de850387eb01eb8d76d737fd20af230b992a001a01bb01c801000605fa019f29cf09861ea78fd0a9ab1297bcc9e5cd08a1f8d08ba30687e9c3a1ef02e0d2f083e101d3cba9cf876eeac0bbd932b0b4c9d71e9d85f9810a89d7a8ab08c6bd83b108b6d094ed02ece9d6bb02e7c5b1cf01daf2cdbd56000501be0148fbc4bf21959f9113f392d70ab69c8910000501be01ebf0b179a5bb77c4cf65b8dd21e89f20b9e514a4f9099cb706e1d30389bd01ec8b76d7389b20af230b9f2a001a01be01b90101000011a702000ba729d709861ebcd88480d312a4b4e8e6e508a7e9bba38b068c91cdccf702e2cde98bd901d4e1f2a0cf6fb9afd49132d4a1a69f1eb2c796f90a90ed87d308ccc7eea908bccfdc8502eeeda4e302e9c59ed701dc8eafd560000601bf01afbac721acec891481a79f0abdd1c10f000501bf01edf3a979fbe37899d76680f52280a720b9e514b3b109a2ff06e6bb038bd501edb376d738c320af230ba72a001a01bf01a601000a068e01ab29db09861ec7bc9deca712aaf0f8a7b108aae1f0eeff068ea5d2e2bb02e3cba5cfd501d5ad96c9b36fe0e7a0ad32e697d4c31ebda7e5f50a94b7f7a708cfcda3e508bfcfbfd102efef8bf702eac5959b01dcdca0e156000601c201c9b5cb21b8d2c51488b1c30ac1ac9d0f000501c201eef4e57aa6f778c49b66a581228cab20b9e514bacd09a6a306e8ef038ce101ee8776d738d720af230bab2a001a01c2019d010008068e01119902000bad29dd09861ecceeaae29112ae8f8087d708ac9e8bd4f9068fafd5ad9d02e48a83f1d301d5d2e8dde56ff4c386bb32ef92ebd51ec2d88db30a969daf9108d18ffec308c18fb1b702f0afffc102eb8590bd01dd8399a75b000504cc0149d6b38d21bec5e3148bf6d50ac399cb10000504cc01efb5c37abcc178d9bd66b7872292ad20b9e514be9b09a7f506ea89038da701eeb176d738e120af230bad2a001a01b701980100050dc9010bb329e309861edd84d1c3cf12b7e997a8c908b0d2dc86e70692cddd8dc302e5c69ed7cd01d6c3df9afb70afd6b8e5338a84b18b1ed2e983ed0a9bcdd6cf08d5d88edd08c5cf86e902f1f2da9f02ecc582a301ddf882f964f0deb748f49a8721d09fbd13f192df67000501d601e6f29b02d893df7afd9f72dbf522a4b320b9e514c9850ddab506edd7038ef901efaf76d738ff20af220bb32b001901d601118b010100000a0e18180e190404012e0101020f030101010101141b00080abc01f102000bbf29ef09861efdb19f86cb12cb9dc5eaad08b9bbfceac3069989ecce8f02e8bed4a3c101d8a5cc95a771a5fd9db933bfe7bbf71ef38af0e10aa6aea5cb08dee8af9108ceceb1cd02f4f88fdb02efc4e5ef01dfe1d69d65daf8d349c0fae321f3d2f114868a9b6a00050abc01ebf9c702d893df7bfedb72dbf522c8bf20b9e514ded90ddab506f4f303929d01f1ab76d739bb20af220bbf2b001a01bf01f0010203000801bf01c929f909861f98abdfd3dd12dbb3eccbeb08c0e982e8a5069ebbf9c3f902eaf8abcdb701d9e1e6fba17288c89bff33eccfafd11f8dfcb6970aafa9bcdd08e6b5f4e708d68deacb02f7bcd1cd02f284ce9901e1a4b0fb56000601bf018c90a92291938714bdbed10add94cf0f000501bf01f6bfe77ceacd7b839968b3db22e6c920b9e514f0df09bef106bee10394fb1e000601bf01ed20af230bc906001a01bf01db01000a01bf01cb29fb09861f9dddecc9c712ded1f4ac9108c2a59dce9f069fc5fc8edb02ebb789efb501da87b98fd3729ca4828d33f5cac6e31f93acddd50ab18ef4c708e7f8cfc508d7cddcb102f7fdc59702f2c4c9bb01e1cba9c156000601bf01998deb229786a514c183e30adf81fd0f000501bf01f780c57d80977b98bb68c5e122eccb20b9e514f4ad09c0c306bee10395c11e000501bf0139f720af230bcb07001a01bf01d70101000001070081000bcf29ff09861fa8c286b59b12e58e83ecdd08c59dd39a9306a1da81a49f02ecb4c6b3b101dad2ddb8b772c3dbcea93487c0f5871f9e8dacd10ab4d9e49b08eafe858108dacdbffd02f8ffacab02f3c4bfff01e2999acd61000601bb01b388ef22a2ece114c88e870ae2dcd90f000601bb0182817dabab7bc2ff68e9ed22f8cf20b9e514fbc909c3e706bee10396cd1d000601bb018b20af230bcf06001a01bb01cf01000601bb01d12a8109861fadf493ab8512e8ac8bcd8308c6d9ee808d06a2e483ef8102ecf3a4d5af01daf8afcce972d7b7b4b73490bc8c991fa3bdd48f0ab6bf9c8508ecc0dfdf08dc8db1e302f9c09ff502f484bba101e2c0939356000601bb01c086b122a8dfff14cbd3990ae4ca870f000501bb01f8c2df7dc0f57bd8a168fbf322fed120b9e514ff9709c5b906bee10397931e000601bb019520af230bd106001a01bb01cb01000601bb01d52a8509861fb8d8ad96d912eee89b8dcf08c9d2a3cc8106a4f88984c502edf0e199ab01dbc3d3f5cd72feef80d334a2b2babd1fae9ea38b0aba8a8bd908efc6959b08df8d95af02fac2878902f584b1e501e38e849f56000501bb014bda81b522b4c6bb14d2ddbd0ae8a4e310000501bb01f9c49b7dec897c82e5699fff238ad520b9e51586b309c8dd06bee103989f1e000601bb01a920af230bd506001a01bb01c301010000000bdb2a8b09861fc8eed3f89712f8c2b2aec108ce86f3fdef06a89690e4eb02efacfbffa501dcb4cab2e373ba82b2fd34bda3fff31fbeaf99c50abfbab39708f48ea5b508e3cceae102fc84e1e702f6c4a3cb01e482edf10193f0bde94c80f9fb22c6a09514ddacf30aedeced06a383b302fb86b57eace77cc2cb69d691239cdb20b9e515919d09cdd306bee10399f10195000501ce013ac720af230bdb07001a01ce01b7010100002d05101a0615032f010e0a010c12000701bf0110a102000be72a9709861fe99ba1bb93138bf6e0f0a508d6f094e1cb06aed2a0a5b702f2a5b1cb9901de96b7ad8f74b0a997d134f3878adf1fded186b90aca9b829308fd9ec5e908eccc95c502ff8a97a302f9c4879701e5ecc19568bcfadb4581a5b122e9d3c912e98a9909edf38704fce7af02d893df7faea36ac2b523c0e720b9e515a6f109d7bf06bee1039d9501e2c976d73b8320af220be70ae50ad10983038101e701a5694d372321150f0b070503011310a0010201b800390101000100
      (by decide) ⟨712, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_02Block42 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1381,2,true⟩],1609,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 166 0xf810200052001fb021807141c0907010202010129110301040701121500053e01f30100050601f10100050601e90100050601db0100050601c10100052601b902020402020201010117010e09011004641102040118180d0c18050200000eb52100050601b301000506019501000506019101000506018f020100000e830700050601f70100050601f50100050601eb0100050601e1020100000ddb02010900430101000100
      (by decide) ⟨804, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_02Block43 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1381,2,true⟩],1485,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1361component_02Block42 (.nil))
      37 152 0x10d10200050601cd0100050601c50100050601b90201000010a3021d150a240c4203020109080403010e0510a102030000108d2000050601fd0100050601e90100050601df0100050601d70100050601cd0100050601c10100050601bb0100050601ad0100050601a7010005060193020100000f8d0247312b02031812030203130201010e050f8b020300000f8502012200470101000100
      (by decide) ⟨742, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_02Block44 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1381,2,false⟩],1383,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1361component_02Block43 (.nil))
      27 221 0x12a5020c020403020112144f1b130101010102100512a3020300001289020602010302191503150162041202170126090101140512873600054f01e5020334037415050c32010406020c0502000011db1500050601d50100050601cb0100050601bd0100050601a90100052301a10239010217012906011514050b0503010301031205119f02030000119b02010000118d0201000010f3021e051719010e07180201140411040616100510f13f00052101df027501011911070e0a1001020101020118181302020101160510dd0203000010d902012400330101000100
      (by decide) ⟨691, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_02Block45 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,2,true⟩,⟨1381,1,true⟩],1609,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 155 0xf810200051e01fb02050d06010c0b192f010b1e07090708011200063601f30100050601f10100050601e90100050601db0100050601c10100051e01b902040601180a040608270201011801211010050200000eb51900050601b301000506019701000506019101000506018f020100000e850700050601f70100050601f50100050601eb0100050601e3020100000ddb02010900430101000100
      (by decide) ⟨804, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_02Block46 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,2,true⟩,⟨1381,1,true⟩],1485,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1361component_02Block45 (.nil))
      37 158 0x10d10200050601cd0100050601c50100050601b90201000010a3020401011918270202020102160c08051204020101140510a102030000108d2600050601fd0100050601e90100050601df0100050601d70100050601cd0100050601c10100050601bb0100050601ad0100050601a7010005060193020100000f8d0217011824170b01012c0103020f080e050f8b020300000f8502012200470101000100
      (by decide) ⟨742, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_02Block47 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,2,false⟩,⟨1381,1,false⟩],1383,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1361component_02Block46 (.nil))
      27 236 0x12a5020a08030d0e41191c020c05080c0512a3020300001289020406010a0b03171715020219171101020204120512873000055501e502291f18180a07020203082701090805010101120502000011db1b00050601d50100050601cb0100050601bd0100050601a90100052301a10204141e15030d04071816010b0303010601011205119f02030000119b02010000118d0201000010f302012f01117807181b011201020c0510f13b00052101df0212040218170118040904072e010e0402120005010101160510dd0203000010db02031602181804111b1503130401010e0510d902032000330101000100
      (by decide) ⟨691, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1361component_02Block48 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1373,1,true⟩],1613,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 2708 0xccd2af5098614a1e5aed0df099affc3def106e0ccba9af50388ffebf4fb01ebe6a792fd7bc1e3dfa33892a1d9ed21d7e182db0b9da0abc909c3db82eb09b986c1970396c980f903938295dd01f3f8cdaf6ef180a144ce8fc924fb808b5e000901b501a3eddd03000601b50195f97286ed25f3cd20a1dd16defb0aab10000515c501b98702000601b501812097210ccd06001a01b50189010100000f8102000cd32afb098614abb8ace981099fb0f1bbaf06e3e88ef8ab038abafb93e501ecd6c9f2a37bfccba3bd38acffa7b321e7e5fe850ba2ccd4d709c89fe1f509bdc696c903988acba70394c287c301f4ece0b16fa5e55d000615ab018cccd503000901b201a6afc303000601b201d6a77290f92685d320a1dd16e9e50ab010000515ab01bad902000601b2019f2097210c05001a15ab010f01000611d2010cd52afd098614aed481c6b709a0ec80da9906e4f1ab97bd038af9aaf3b301ecfc8092857c9098ba9b38b5f3ebf521ed92a7930ba4b0e2b109c9e1aca309bf8688af0398cb8ee103958282e501f593bc876fb7b2c955000501b20192bbc303000901b201a79ae503000501b20187ebe172a2ff268bd520a1dd16edb30ab1dd1200050ef5019f01000601b201a92097210cd506001a01b201fd0100050afa010cdb2b83098614b8a6ffded909a59daeb6d706e88cfff4f3038cb4ba929d01edeca2f1ab7ccafffeb538d0d1b9bb21fd97a2bd0ba9dd8bbf09cea68bad09c3c5dde1039a8cd98f0396c1f4cb01f687cf896fec98a755000501b501a4888d03000901b501a9dccb03000501b50188ac8f72d991269ddb20a1dd16f89d0ab6d31200050eee01f101000601b501c72097210cdb06001a01b501f501000502e501e902000ce52b8d098614c8b1a7b1e709acc4fad0e906edbb8d90cd038eeca8f0a301efa7b290957dad81f08b38fd9890852297f4f0830bb2d1d08109d5edff9309cb8596df039ccfaab1039981dcf501f7c999b770c4979958000501b001c1b2b303000901b001adf4f503000501b0018997b173b3af26bbe520a1dd178aa30abeed06b9f903bfcf18000501b0013ff92097210ce507001a01b001e80102000001070081000cf92ba1098609bb9493858d06f897a7c8810393dc86acaf01f29dd0cde97ef185d3b739d6a5bd9922cdb08b8f0bc4bad98509e4fde6df09da8488db03a1d4ccf5039e81adc901faccae9371f494fd5900050fe201fc86ff03000901af01b6a5c903000501af018aedf574e7eb26f7f920a1dd17aeaf0acfa106b9f903c58b18000601af01dd2097200cf906001a01af01cd01000502db01c702000cff2ba7098609bfc5c0e1cb06fbb2fca5b703959795cb9901f38df3ad8f7fabed97d139f1838adf22ddb586b90bc9e7829309e9c2c5e909dec3de8d03a39697a3039fc19faf01fbc0c19572a8fadb52000501ac018dd3c903000901ac01b8e7af03000601ac01aea3759dfd2789ff20a1dd17b9990e000701ac01c6dd02000501ac0140fb2097200cff07001a01ac01c6010006048c01832bab098609c2bbdf9f9f06fdc5b4e3db039693f58ab501f3d8dfecd37fd387c58d3a82ec93e322e88dd8d50bcdaf9dc709ecc5dac509e1c3c1d903a4979e9703a0c195f301fc8df8c172cc93ef4e000501af0199b1a503000901af01babdf303000601af01d99775c28927968320a1dd17c0b50e000701af01c7e902000601af018f2097200d8306001a01af01c101000506d801bf02000d852bad098609c3f6eebe8906feced182ed0396d2a4ea8301f3fe968cb57fe6d4dbeb3a8be0d8a522edba81e30bcf93aba109ee87a4f309e383b3bf03a4d7e1d103a181919501fcb4d49772dde0b952000501b1019fa09303000901b101bba99503000501b1018beed175d48f279c8520a1dd17c4830f000701b101c8af02000501b10141992097200d8507001a01b101be01000506d401a302000d9d2bc5098609d5bca5b081078bbda3f8c5039cbee1e5ab01f7bfa189cd0181d1f2ecd33af6d78ebd23adcdef8b0be4c4cfd90a809aa19b09f582898703aade8b8903a780d8ad028085a09f4f000a01a801e5d2bb03000901a801c5b0ad03000501a8018df08977acd727e49d20a1dd17efab0f000701a801cef702000601a801912097200d9d06001a01a801a201000606ce01a12bc90986078dcfdcb6e9039dbbc1a4c701f88a8dc9910181f98d9a8f3b88c097c123b8a6c1a70be88ceb8d0a839db5f709f881ecd303abdf91fd03a880cef10280d2d7cb45000a01a801f1b09703000a01a80186f102000601a8019afd77d0e327f0a120a1dd17f6c70e000801a8018301000601a801a520971f0da106001a01a8019d01000601a801a32bcb0986078ed8f8d5fb039df9f1849501f8afc3e8f301828cdab0ed3b91b4dc8323bdd2eab50be9f0f8e70a84df80a509f9c1deb903ac9fd5b703a8c0ca930280f9b3a145000901a80126f79f8504000901a801c7f29303000501a8018eb0b777e2e927f6a320a1dd17fa950ddab506b9f903d0c918000601a801af20971f0da306001a01a8019b01000605a001ad2bd5098607948785f1d503a0b1dfe29b01f9ead387dd0182eedca2c33bbdfbb2cd23d8b0b7fb0bf2e5bda90a8ca6f48b0a818197b703aee2a6d903ab80b2bd0282bafdcf45000a01ab0194c9ab03000901ab01cc8abd03000501ab018f9bd978bd872894ad20a1dd188c9b0de9f106b9f903d3a718000501ab0142e120971f0dad07001a01ab018f010100000e8302000db92be10986079abeafacc103a3a7fe9fef01fbcb98c6a90183e4abaaf73bf3b6cdd923f8baaecf0bfdbe8fc50a95b0b29f0a8a80c29b03b1e5bbb503ae8096890284a3a3d34f000a01ab01b7e2bf03000a01ab018e8902000601ab019cb579a9ab28b8b920a1dd18a1ef0b83e106b9f903bbd917000b01ab01b901001a01ab0182010200000e8102000dbb2be30986079bc7cbcbd303a3e6adffbd01fbf0cee68b0183f7f8c1d53bfcab929b23fde6d7dd0bffa29d9f0a96f1fccd0a8bc0b48103b2a5feef03aec091ab0284c9ffa94f000a01a201bdd1ad03000901a201d1f9ab03000501a20190b1ef79bbb128bebb20a1dd18a5bd0b85b306b9f903bc9b18000901a2011f0dbb03001901a2010e8001020000000dc52bed098603a69e9cddc301fdabde84f50184d9fab3ab3ca8f1e8e52498c4a5a30c8896e1e10a9eb9f0b30a92ffecff03b4e8d09103b0fff9d502868bc9d747000a019c01dafbd3030009019c01cfe5a9030006019c019d917286ed28dcc520a1dd18b7c30b8dcd06b9f903bee5170009019c011e0dc503001a019c01f5010006019c01cd2bf5098601fec1b783fd0185a8af8ea33cccc3faed24adf5c9db0c8fa798c90aa4c099eb0a98ffb49703b6eaddf903b2ffe6dd0287a6b8af019382eac144ce8fc927c5e6b7460008019b0105d38ed1040005019b0191f2f97286ed28f4cd20a1dd18c5fb0b949506b9f903c0ed18000b019b01cd01001a019b01ed01010000000dd32bfb098601ffb1d9e3a30185e396d2bd3ce7a1c8b324bdfac5850c94d3c1d70aa984f8f50a9dbf89c903b8aca8a703b4bfd8c302889acbb1788c8aff44ce8fc925df9d8712db8ff109e6cbaf04baa2a102d694c70192b3a77286ed2986d320a1dd18d0e50b998b06b9f903c2b301e1a175ff35d120971d0dd30add0ad10983038101e701a5694d372321150f0b07050301130de7010100000de102050c040d0f24100801080a050ddf020301b300430101000100
      (by decide) ⟨806, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_02Block49 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1373,1,true⟩],1545,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1361component_02Block48 (.nil))
      23 1939 0x15190213020201040d01067502191b16100000001304011b0c06131b0102191918010e23000b04d6018d2ab5098620b7bafc908913baf097a39f08ec9bdc84b106bea5b2b6b502f9b3f481bb01e2b8df9abd76cebe87e335f590c9ad20acd6df9b0ae49cf5890993a8b7ab09898a87d70386b892b9038383ad9d01eaa1d7ef6abdede15a000501bb01bfa4cb03000901bb0189859d03000501bb0181e7b96d99a724b38d20a1dd15ebbb09f6d506b9f903a7c718000601bb01c12097220c8d06001a01bb01ed01000509ba01e702000c912ab9098620c29796c7bd13c1a7c0de8b08ef91fac28506c0b7eaf4d902fab0d3c0d701e383cbda8176f5d8b59f3686f9d2b120b7afb1b70ae7e590bd0996abcc87098c89eba30387b999ad038483a3e101eaef8f9b6ae186f55e000501bb01cb82a703000901bb018adbe103000601bb0192ad6dbdb324bf9120a1dd15f2d709f9f906b9f903a8d317000601bb01d52097220c9106001a01bb01e601000504ea01dd02000c972abf098620d2a1be9acb13cafabef6ad08f3c3a89ec306c3d3bfd28f02fbebe2dfc101e3f3eeb9a777b0bff9b936a1d79ff720c7b4ace10aed91b9cb099af0ab910990c9c0d50388fae3db0385c395c701ebe3a29d6b95ecd35e000501e001dccef103000901e0018d9dc703000501e00182d2db7286ed24d19720a1dd15fdc109feef06b9f903aaa518000501e0013cf32097220c9707001a01e001dc01020000231207052b0f04051817030f02020301100000000b1213181d2f071002010a24000b04ea019f2ac7098620e7d9f389b313d7e991ec8508f9afe599eb06c7f8b0ced702fde5a1ddf901e589c7b8af77fef4d4b136c5a9b1ff20dce5d1990af4a1f0b309a0f6d4c90996c987ed038afcf1c30387c382cf01ecfe90f56bdc9efb5a000501cf01f48aa903000901cf0190cacf03000601cf01a8c37286ed24e99f20a1dd168bf90a85b706b9f903acbd17000601cf019b2097220c9f06001a01cf01cf01010000080d040130111006030103010613151a0101121800070396010fc902000ca32acb098613dea0bba6f108fca683d7bf06ca8ae98cfb02fee2819d9501e5d4b3f7f378a68f81ed36d792bb8320e7bea3b50af7ea8be709a3f9e9a50999c8ebb9038bfdf8b70388c2f99301edcbc8a16bffb88f44ce8fc923ffe88561000901b50192a19303000501b50183d3b77286ed24f5a320a1dd1693950a88db06b9f903adc918000601b501af2097210ca306001a01b501c801000504ca01bd02000cab2ad3098613eb8f8e9cc9098292c0d2e706ceafda89c30380dbc09bcd01e6ea8cf6fb78f4c3dce536fae4cd8b20fcefc7ed0afefac2cf09aa8092dd099fc8b2d1038e80869f038ac2e69b01eee6b6f96cc5eab758000501e00197a3bd03000901e00195ce9b03000601e001a99f7286ed258dab20a1dd16a1cd0a8fa306b9f903afe117000601e001d72097210cab06001a01e001bc01020000070c041b0510010112051701010118240102040614000000172f011013090202012d05170c2a000a0787010caf2ad7098613f1c6b7d7b5098588df90bb06d0c292c7e70381d89fdae901e7b4f9b6bf799bde8aa1378ccdd68f2187c89a890b82c2de8309ad83a7b909a2c8969d038f818d93038bc2dcdf01efb3eea56ce983cb55000501b501a3819903000901b50197a4df03000501b50184d4937286ed2599af20a1dd16a8e90a92c706b9f903b0ed18000501b5013deb2097210caf07001a01b501b5010100000fa102000cbd2ae5098614888888e5af098fa6c9e8a106d882d8a1e503858cedf88b01e9baf594ed7aa4faa9b337cafdb5dd21acfeb9eb0b8effbdf909b7ceaffb09ad87b2e70392c4e5a9038f82bbcd01f1c2efff6de49bd15e000501b501cc899b03000901b5019d93cd03000501b50185eaa97286ed25c3bd20a1dd16c28b0a9e8506b9f903b4d718000601b501b12097210cbd06001a01b501a0010200000f9b02000cc12ae90986148ebfb2a09b09929ce8a5f506da9590e089038689cdb7a701ea85e1d4b17acc94d6ef37dce6bee121b7d78c870b92c7d9ad09bad1c4d709b08796b30393c5ec9d039082b29101f290a7ab6e87b4e55e000501b201d7e6f703000901b2019eea9103000601b201959d7286ed25cfc120a1dd16c9a70aa1a906b9f903b5e317000601b201c52097210cc106001a01b2019a01020000000cc72aef0986149892b0b8bd0996ce9682b306ddb0e5bdbf0387c4dcd69101eaf684b3d77b86fc9b8937f7c48ca721c7dc87b10b97f482bb09bf96a3e109b4c6ebe5039587b6cb0391c2a3f701f384baad6ebc9ac35b000501b201e9b3c103000901b201a1abf703000601b201d5cb7286ed25e1c720a1dd16d4910aa69f11000501b201b501000601b201e32097210cc706001a01b2019101000501b2010cc92af10986149bae8595f3099889a5a19d06deba81dcd10388838cb5df01eb9bbad3b97b9ac9b1e73880b8d0e921cd88b0bf0b99d8909509c0d7ee8f09b686ddcb0395c7fa850392829f9901f3ab96836ecde78d44ce8fc924efa2af12db8ff109e6cbaf05a2979902d694c70186eb857286ed25e7c920a1dd16d7df0aa7f106b9f903b7fb01e1a175ff3eed2097210cc90add0ad10983038101e701a5694d372321150f0b07050301130f8f010101af002d0101000100
      (by decide) ⟨772, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_02Block50 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1373,1,true⟩],1455,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1361component_02Block49 (.nil))
      27 2173 0x1521171504182402050202010d070401100000000e0416031637290e0602010201010e23000a10f1010bb329db09861ec6a0a9b1b712aa93b2b7a108aab7ae998f068e86bbbd8b02e3bd8fb38501d5a4d685836fdcad88dd32e494be931ebc8ca5a50a94848cb708cfa1a59508c5cf86e902efe0b78702ecc582a301dcd3bad164a5f7df48f49a8721b7a7f513f192df6700050ac901e3aaa302d694c77aa2877286ed22a4b320a1dd14c9850ddab506edd7038ef901efaf75ff38ff2097220bb32b001a01be019f01010000118502000bbf29e709861ee6b4f8d7d312bdb9aee7e508b39a89d28b0694bde4f7f702e6b3adf0d901d7859bc3cf70d1fc91913399cfd99f1edc969bf90a9edcded308d8aae3a908ceceb1cd02f2e3cbe302efc4e5ef01debbe0d560000601bf0193f5c721dac189149cda9f0acbfec10f000501bf01f1e8a97ba2e37a98ef67d9bd22c8bf20a1dd14ded909b6d706b9f903929d1e000601bf01bb2097230bbf06001901bf0111840102000001070081000bc929f109861f819bbae29512cdc3d6baf308bac1d5ec9d0699ebf293d102e8eb9ccedf01d8c0aae2b971b3fe82e733c696afe91ef6f3e9bf0aa7d1a39508dff2d78f08d68deacb02f5a69d8502f284ce9901dffdab8362000601be01d4b98121f7ebaf14aea6e90ad59ab70f000601be01aa8f7c8e857b839968b3db22e6c920a1dd14f0df09bef106b9f90394fb1d000601be01ed2097230bc906001a01be01ef0101000010eb02000bcb29f309861f86c9c7fdef12d0dfab98a908bbfce58b87069af58eb2e302e9a9ccaead01d8e5e1829b71c7cb99c533cf8af4ab1efca092cd0aa9b5b0ef08e1b4a1bd08d7cddcb102f5e6e0bf02f2c4c9bb01e0a486d960000601be01e1acf321fdda9d14b1e9ab0ad786b50f000501be01f4eabd7ca3bf7b98bb68c5e122eccb20a1dd14f4ad09c0c306b9f90395c11e000501be0139f72097230bcb07001a01be01ea010005039601e302000bcf29f709861f91a5e2b5a312d796d4d39508bef383c8db069d87c6f18702eaa6abedc901d9b0cdc1df71eee5c78133e0f3fdaf1f86f8e4e90aacfdcca308e4b7b69908dacdbffd02f6e7e7b302f3c4bfff01e0f1be855a000501d8014afb94d72289b7f914b8eeaf0adadeb110000501d801f5eb997cceb37bc2ff68e9ed22f8cf20a1dd14fbc909c3e706b9f90396cd1e000601d8018b2097230bcf06001a01d801e201020000140101020f1f030e040613052c02010115041218000804cc01df02000bd129f909861f96d3efd0fd12dab2a9b0cb08c0ae92e7c5069e90e3909902eae4dbcd9701d9d683e1c17282b2dddf33e9e8c1f11f8ca58df70aaee1d9fd08e5f980c708dc8db1e302f7a8aaed02f484bba101e19899db5a000601be018888c9228fa6e714bcb0f10adccaaf0f000501be01f6abc77ce3ed7bd8a168fbf322fed120a1dd14ff9709c5b906b9f90397931e000601be01952097230bd106001a01be01de01000501be01d702000bd529fd09861fa1b08a88b112e0e9d2ebb708c3a4b1a59906a0a39bcebd02ebe1bb8cb301daa0f0a18572a9cd8b9b33fbd1caf51f96fde0930ab2a9f5b108e8fc95a308df8d95af02f8a9b1e102f584b1e501e1e5d187019382eac14ba1f0ad229b84c314c3b5f50ae0a2ab069eaffb02f7aca37d8ee17c82e5699fff238ad520a1dd1586b309c8dd06b9f903989f0192000601ba01a92097230bd506001a01ba01d60102000010cb02000bdb2a8309861fb1bab1dbbf12eabcd183d908c7d5df81d706a3bef0abf302ed9ccaab9d01db919380ab72e4b4cfb53496af98bb1fa782dbbd0ab7d69ebf08edc0f4ad08e3cceae102f9eafc8f02f6c4a3cb01e2d9e4896785f3a764000501d001acd18d03000901d001f48bcb02d694c77dcf8f69d691239cdb20a1dd15919d09cdd306b9f90399f11f000501d0013ac72097220bdb07001a01d001ca01020000660d3516020f09140415021702010e14000704d90110b302000be72a8f09861fd1cf8181db12fde2cdb49d08d0b8babad306a9f699e6df02f092e8e8f101dcf1d8bef773da83d7e934cbeab3c71fc78cd2910ac2aef0db08f6cab2c108eccc95c502fcee90eb02f9c4879701e4c28a8d67efbee35f000501b701cfeaa103000901b701f98f9702d694c77ecfeb6ac2b523c0e720a1dd15a6f109d7bf06b9f9039d951f000601b701832097220be706001a01b701b201020000000bf32a9b09861ff1e3d0a7f7139188c9e4e108d99b95f3cf06b0adc3a1cb02f38987a6c501ded29dfdc374cfd2e09d3581a5ced31fe796c8e50acd87c2f708ffd3f0d508f5cbc0a902fff1a5c702fcc3eae301e6aab09168d98a9f44ce8fc922f383b569000801b70104fe92e302d694c77fd0c76baed923e4f320a1dd15bcc509e1ab06b9f903a0b920000601b801bf2097220bf306001a01b8019b01000503a2010bfb2aa3098620879c8596df139df79cdab908df87d2eef706b4d2b49e9302f582c6a4fd01dfe7f6fccb759e87bb9535a4f7e0db1ffcc7ed9d0ad497f9df0985da9a8d08fbcb87c10381f3b3af02fec3d7eb01e7c59ee9699fbcc75b000501ea018abeed03000901ea0181bfeb03000501ea0180a6af6bf6f123fcfb20a1dd15cafd09e7f306b9f903a2d118000501ea013be72097220bfb07001901ea01108d010100002604050f040618290718180d05040102100000001602010104181818100301042606011601020102142f000a01bf010c872aaf098620a7b0d4bcfb13b19d998afd08e7eaaea7f306bb89ddd8ff02f7f8e4e2d101e1c8bcbb977693d6c3c935dab2fbe7209cd1e3f10adef0cbfb098ee3d8a10984cab2a50384f6c88b0381c3bbb701e9adc4ed6a89888344ce8fc923add88112db8ff109e6cbaf0586c3b702d694c70181a78b6ce39524a18720a1dd15e0d109f1df06b9f903a5f501e1a175ff3ca32097220c870add0ad10983038101e701a5694d372321150f0b07050301130ff7010101b5002d0101000100
      (by decide) ⟨727, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_02Block51 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1373,2,true⟩],1613,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 120 0xf8b020100000f830800050601ff0100050601f70100050601e90100050601cf0100050601c90100050601c30100050601c10100050601a301000506019f01000506019d010005060191010005060185020100000e830700050601f70100050601ef0100050601e9020100000de302010900430101000100
      (by decide) ⟨806, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_02Block52 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1373,2,true⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1361component_02Block51 (.nil))
      36 251 0x10e1021508190611030316190101260a0f02010403120510df1900052701d90100050601cd0100052101b50215080105012e1a11040201180f091603100510b302030000109f02010000108f2200053401fb02020412030616121b02190224010c0e1100051801ef021b01102818180f09110501010d090201101300052001e90100050601df0100053701d1021a0919290f101712060e0b010c0f00053f01cb021c270405180908061108160407030203070112050fc9020300000fbf1e00052201b9020b08040101011714051e0b02020101013d08020214050200000fa31d000506019d010005060193020100000f9102010900470101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_02Block53 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1373,1,true⟩],1375,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1361component_02Block50 (.nil))
      25 2079 0xae5298d09861cf59aa5f98111acdcc9fbe70cb29dc78fa507f1b5dbe6e905e49eedfecd02d0bcc9a2a301c9f192ae9569dfeb928b3088d3ce851cebcbe28309cec3f6810894a3d193088b93b0df02dc8bf0b102d986baf501d0edc3b75ef7cd9945cf96bd1fd2c4b312fea98509f9839b04c2d2f502db989373ddb172dbf561adaf20b9e520a1dd13bca308eced06bee102f9cf01e2c974fb35f91ff3240ae501a1001a01c3010506b50112b902000af7299f09861da5b99cf2ab11c9d5c4c4cd0cc6f3fa8cb707fec9e4fca305edf1ec96ef02d4edf6fee101ccc1facc876b90a1ded930d8ecb6d71d9bdad48109dec8f1ab08a1f1eeb10898d2b0f502e0d0cfbb02ddc690a701d3c9fcbd6095feb346c3a9bf2087aa91139dffd70a89cf8904ca98a702dfdbb1759ebb749ba762cfe520eff720a1dd13dce108fbcf06c9cb02fec501e5c375ff36d32097240af701a4001a01dd01b801020000730419181404040e06181503020210020216000906dc01129d02000b8129a909861dc09fdefced11d9dfec97db0cd2b296b5c10885f1b196b505f39ff9b2c902d7a5e5dce701cdfd89eaf16bf2a3d0af3185b38da11db6b8a1c709e7bdb5ed08a9b9e29708a091e9f302e393a0dd02e085f8d101d58bc6eb60edfda54783ecf920a4d4b713afcca10a92eaff04ceb0d102e29d977689dd7585d163aa83218e8120a1dd13eee70983e906cfcd0381a301e79575ff37852097240b8101a4001901d601129c010200000101011502012e02541a06021505180c020b18000c04ff018f29b709861de5e2bbbee311f0a1bda5d508908f9bee9b05fae0bf8cc702dadab3fa8901d08385c99f6cfbbfefc131c3e2ecef1ddbeec1a909f3fa95e308b484ead908aad186bd02e6d6f8f302e3c5d7bf01d79ac8c561e995ab47de989720cddcb913c89def0a9fdef16a000501bf01e5dfd9779ff3769abf64a8ad21b88f20a1dd148889098fa706d88303858d01e9bb75ff37cb2097230b8f2a001a01bf01f70101000001070081000b9329bb09861df0bed5f69711f6d8e6e0c1089385baabef05fcf2f7caeb02dbd793b9a501d0cdf288e36da2da9cfd31d5cbf5f31de6c793c509f7c2b19708b787ffb508add0ea8902e7d7ffe702e4c5ce8301d7e7fff161000501d60147f7fffb20d9ba9513cfa2f30aa3b6ed10000501d601e6e0b577cae776c58364ccb921c49320a1dd148fa50992cb06dab703869901ea8f75ff37df2097230b932a001a01d601ed01010000130103010e060443020315011a1305011016000701ec0111e902000b9529bd09861df5ece391f111f9f4bbbdf70894c0c9cad905fdfc93e9fd02dc95c398f301d0f3a8a8c56db6a7b3db31dec0bab51debf3bcd309f9a6bef108b8c9c9e308af90dbef02e898c3a102e585c9a501d88edbc75b000601eb0184f3ed20dfa98313d2e5b50aa5a2eb0f000501eb01e7a0e377e0a176daa564debf21ca9520a1dd1492f309949d06dbd10386df01eab975ff37e92097230b952a001a01eb01e8010200006e051904130401051102160101300d0c100000000302020110050317011503171701011d1301122c000b038e019929c109861e80c8fdc9a51280abe4f8e30897b6e888ad06808ecca8a102dd92a2d88f01d1be94e8896dddc1e19731f0a9c3b91df6cc8eef09fceedaa508bbccdebf08b290bfbb02e999ca9502e685bfe901d8dc92f356000601bb019edbd120eb86df13d9eab90aa8fae70f000501bb01e8a1bf788b957784e96582cb21d69920a1dd149a8f0997c106de850387eb01eb8d75ff37fd2097230b992a001a01bb01dd01000506b5010b9f29c709861e90d3a59cb31289fee39185089be895e4eb0683aaa185d702decdb1f6f901d2aeb7c7af6e98a9a5b1328b8790ff1e86d18a990a829b83b308c091bdc908b6d094ed02eadb94c302e7c5b1cf01d9d0a5f557000601d301c5b7a720fcd3a913e4b1ff0aaebee10f000501d301e9e2c978cbc377c4cf65b8dd21e89f20a1dd14a4f9099cb706e1d30389bd01ec8b75ff389b2097230b9f2a001a01d301cf0101000004022f02150274010229090c0c010e14000b03a701a729cf09861ea68bda8b9b1296edb686dd08a1d4d2e0930687cf92829f02e0c6f0f5b101d3c490c6b76ee6de80a932aed9a3871e9c82aed10a89abba9b08c697e78108bccfdc8502ecdda2ab02e9c59ed701daeb94cd56000501be0148f986ef21948ee113f2bc870ab5eed910000501be01ebe48179a1ab7899d76680f52280a720a1dd14b3b109a2ff06e6bb038bd501edb375ff38c32097230ba72a001a01be01bb0101000011b302000bab29d309861eb0e7f4c2cf129da4dfc1c908a4caf19de70689e1cac0c302e1c3d0b4cd01d48efd85fb6f8df8ade532c0c2ac8b1ea6db80ed0a8cf3d5cf08c99afbdd08bfcfbfd102eddea99f02eac5959b01dbb8cbf960000601e90192eed3219fecbd13f9c18b0ab9c6d50f000501e901ece4dd79cc9f78c49b66a581228cab20a1dd14bacd09a6a306e8ef038ce101ee8775ff38d72097230bab2a001a01e901b20102000009141c0117011601141903010c010101040401011400000016020110301d0301170218190c2a000a01c2010bad29d509861eb69681dea912a0c0b49eff08a68680bcd1068aeae6dfd502e28280949b01d4b4b3a5dd6fa1c5c4c332c9b6f0cd1eac87a9fb0a8ed7e3a908cadcc68b08c18fb1b702ee9eecd902eb8590bd01dbdfa7cf019382eac1499fe2c521a5dbab13fd83cd0abbb2d3069eaffb02eda58b79e1d978d9bd66b7872292ad20a1dd14be9b09a7f506ea89038da701eeb175ff38e12097230bad0add0ad10983038101e701a5694d372321150f0b070503011311ad010101b800290101000100
      (by decide) ⟨687, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_02Block54 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,2,true⟩,⟨1373,1,true⟩],1613,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 120 0xf8b020100000f830800050601ff0100050601f70100050601eb0100050601cf0100050601c90100050601c30100050601c10100050601a301000506019f01000506019d010005060191010005060185020100000e830700050601f70100050601ef0100050601e9020100000de302010900430101000100
      (by decide) ⟨806, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_02Block55 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,2,true⟩,⟨1373,1,true⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1361component_02Block54 (.nil))
      36 248 0x10e102010204050131700c120101132a030702100510df1700052b01d90100050601cd0100052501b50242040218180a0c02170118120302010208080601140510b302030000109f02010000108f2600053201fb02040303010a0a04482a060603040301081200063801ef0206011816020c380f160807010c0f00052401e90100050601df0100053701d10212261119061303010118170109080602101300053901cb02110324080e0c0217191107020a0d0e050fc9020300000fbf1a00052001b9020406191602180d04040201170c010903091012050200000fa31b000506019d010005060193020100000f9102010900470101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1361component_02Block56 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1373,1,false⟩],1375,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1361component_02Block53 (.cons rankEight1155Head1361component_02Block52 (.nil)))
      32 257 0x12f10200050601bb02010000129f0213030101171917021205120601110a0e020203011405129d2000051701fb020603011815790926032a06010c0511f91200052701ef0100054101eb0210030403110502150318170111051703110101020301160511e91c00053f01e1021217010419011301041601011c14020b0b01121500054701d10100052501bf020f040301022f160311072d010101090305010502140511bd0203000011b50201000011b10211061911062a02020216120601010d0107023900081c01a3020304020112041a11041803181113010404010102140502000011871d00050601f10100050601ed0201000010e5020109003d0101000100
      (by decide) ⟨687, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_02Block57 (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,false⟩],1431,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,false⟩],1375,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1361component_02Block38 (.cons (rankEight1155Head1361component_02Block29 hcut01) (.cons rankEight1155Head1361component_02Block28 (.cons rankEight1155Head1361component_02Block27 (.cons rankEight1155Head1361component_02Block47 (.cons rankEight1155Head1361component_02Block44 (.cons rankEight1155Head1361component_02Block41 (.nil))))))))
      25 742 0x17021511180104020219161006050e0f000a03cb010af729a709861dbba5cdf4e311d6e3aedfd50cd0a2b3d6cf0884c4b8949b05f2a18fcac702d6ec92dc8901cddabeb79f6be094c1c130fd94faef1db1bfe3a909e5eacbe308a886ecd90898d2b0f502e2d7cef302ddc690a701d4e7e2c560dddbab46f7f697209f9eb913acabef0a9190f104cdcdbf02e1e1d975f5f3749ba762cfe520eff720b9e513dce108fbcf06c9cb02fec501e5c376d736d31ff3240af701a0001a01db01a1010100000f0503020e0a2719060217190c0804011016000701f101128702000b8129b109861dd6a08ec1f511e6f9d5c1930cdbe998c0e9088bf1be91fd05f7d39cc0b102d9a5ea85ff01cf96d99d996cc2dfc08731a9fceec91dccb1a8df09eee5e2f508afd4b2af08a091e9f302e59c90e502e085f8d101d6aabda361b69bed47b8e9e120bcdecf13be85c90a9ab3d704d1e8f902e4a5af76e1e57585d163aa83218e8120b9e513eee70983e906cfcd0381a301e79576d737851ff3240b8101a4001901ea0112860102000001011917110a7303021319040d090201100000001304100603170f2001141d03090901010101122d000a01c1010b8f29bf09861dfbfee8fadb11fdcc8be39d089696f9dbd305ff99aecbdf02dcdcfdf3f101d19e98abf76dcce28ae931e8db90c71df283bd9109fbabe9db08baa7adc108aad186bd02e8e2b9eb02e3c5d7bf01d8bb898d62b28fe34893d8af20e685a113d6e9c70aa7b19906a383b302e7eac177f8eb769abf64a8ad21b88f20b9e5148889098fa706d88303858d01e9bb76d737cb20af230b8f0ae50ad10983038101e701a5694d372321150f0b070503011311e10101b600137e01119d0207020d0b16130619290502010c05119b02030000119319000506018d020100001185020204020209110160410401421d130504100511830203000010f72200050601e50100051e01dd02090a03031918180810250704090c0301100502000010d70201000010cb020121002f0101000100
      (by decide) ⟨687, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_02Block58 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1367,1,true⟩],1639,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      28 2164 0xcf92b9b098614dcf3becdc909b5eed6d1e706f4a6bfc4c30391fa9cf0cd01f19691a9fb7eaa8989e539b684908b22ba82bced0bbe80e9cf09dfc0f7dd09da8488db039feafd9f039e81adc901f9c097f971b4b9b756000501dc01e6e8bd03000901dc01b3a19b03000601dc01a09f74e7eb26f7f9208fd717aeaf0acfa106b6ab03c58b17000601dc01dd2085210cf906001a01dc01d901010000010501010305180f09175f18020e1a0e060d120000000603011804130517493013230c0401022b000b0df8010cff2ba1098609ba9dcaaea106f7c0adffe50393b4c3ba8b01f285f5a2ed7ee4cfdbb339d0d2e3dd22c9febbeb0bc3aa93f909e48391fb09dec3de8d03a1abdba9039fc19faf01fab3e9ff71e981d14f00050ded01f8ab9b03000901af01b5e1cd03000501af018ae0a9759dfd2789ff208fd717b9990ad49706b6ab03c6dd18000501af0140fb2085200cff07001a01af01d101000502df01cd02000d832ba5098609bd9297c19d06f9d1ccfcd10394b0dd95df01f2d0b7f3b97f8bd491e739e2b1f0e922d4d190bf0bc6f0b09509e784ce8f09e1c3c1d903a2ac9a8503a0c195f301fb80f683728c878d52000501b0018482af03000901b001b7b79903000601b0018b8575c289279683208fd717c0b50ad7bb06b6ab03c7e917000601b0018f2085200d8306001a01b001cc01000a049201852ba7098609beccbe8adb06fada9cbb870394eeea83c901f2f5d99bdf7f9f96ad8139eba1b7af22d9fabae90bc8d3bea309e8c5ac9909e383b3bf03a2ecb9b303a181919501fba7bc85729dc9eb4e000501b10189edf903000901b101b8a1ff03000501b1018ba0b375d48f279c85208fd717c4830ad98d06b6ab03c8af18000501b10141992085200d8507001a01b101c9010005049401ad02000d9d2bbf098609d0888cfcc30787c1d6a88f039ad884a9c101f6b4e8ffa7018189b0f3b93ad5dc85f72399eab6e10bddf8e7cb09face959109f582898703a8efb1db03a780d8ad01fef6849d4f000a01b101cff8f103000901b101c2a3c703000601b101a0db77acd727e49d208fd717efab0e000701b101cef702000601b101912085200d9d06001a01b101ac01000506e101a902000da12bc3098609d2fcda8fbf0789d2f5a4fb039bd49e859501f6ffabcff30181b0b5a9ed3ae7bb938323a4bd8bb50be1bf83e709fdcfd1a509f881ecd303a9eff0b703a880cef101ffc390a14f000a01b201dbd08503000901b201c3f99303000601b201cbb777d0e327f0a1208fd717f6c70e000801b2018301000601b201a52085200da106001a01b201a80102000001070081000da32bc5098609d4b780d8fd078adbc4e3b1039c92aaf2ff01f7a4ccf8990181c3f7c5873af0aad9c923a9e6b5df0be3a291f509ff90afaf09f9c1deb903aab08fe503a8c0ca9301ffe9d6a356000a01ab01e1bbcf03000901ab01c4e3f903000501ab018de0e577e2e927f6a3208fd717fa950ddab506b6ab03d0c918000501ab0142af2085200da307001a01ab01a501000502d3019b02000dad2bcf0986079086d29bbf039ec8eb989101f8def3c1d70182a5c2cd893b9cd8baa723c4b589b10bec91d8bb0a86d485e10a818197b703acf1accb03ab80b2bd0281aab4ad49000901a80126fed5c104000901a801c8f9f703000501a8018ecbcb78bd872894ad208fd7188c9b0af9f506b6ab03b8cd18000b01a801ad01001a01a8019a01020000000db92bdb09860796baaf928303a1bdb8ab8d01fabebbb3bb01839acff0a53bd1f5e1cb23e4ad87ad0bf6e4ad8f0a8fd8ba9d0a8a80c29b03aff2e8df03ae809689028391d8b94c000a01ab01a1dafd03000901ab01cdfadb03000601ab01cbdf79a9ab28b8b9208fd718a1ef0b83e106b6ab03bbd917000b01ab01b901001a01ab018d010100000e8b02000dbb2bdd09860797c2fed0b903a1fbc598f701fae3dcdbe10183ae928bbf3bdae5a89123e9d6b1d70bf8c7bb9d0a919998a70a8bc0b48103b0b3888d03aec091ab0283b89ebb4f000a01a501a7c6c703000901a501cee5c103000501a5018fe18d71c78728bebb208fd718a5bd0b85b306b6ab03bc9b18000901a5011f0dbb03001a01a5018a010200000e8102000dc52be7098603a4b285be8901fc9e83a59f01848fdd93c13c879388ef2484a585a90c81b781e30a98dceed90a92ffecff03b2f4a4f303b0fff9d50284f8fcc50192b0cc8344a7df9b27c4e0b956000801d70105cfe5a904000501d70190cbf371c78728dcc5208fd718b7c30b8dcd06b6ab03bee518000b01d701c501001901d7010e80010200000c09040101031503122706030103012b06060603040202021800000013030301171505062503141d011003061033000b01cd01cd2bef098603a6aab8f5b101fdb388c6b70184dde680a93caad1a3872499caaed10c88c3ba9b0a9edfe7810a98ffb49703b4f5a2ab03b2ffe6dd02869394cd7794aca343000501c701b9cc8b03001201c701a1ab71c78728f4cd208fd718c5fb0b949506b6ab03c0ed17000901c7011e0dcd03001a01c701f70101000002030101420114030103011913020f0d10000000090d020211201e0d04250b1103060e28000a02b7010dd32bf5098601fea2ecbfa9018598acd1f73cc59ff6d924a9c6adcf0c8dece4c50aa3a2819f0a9dbf89c903b6b680b503b4bfd8c3028786e6d377c8f4bd3e0005019501ca8ed503001101950191e1b571c7872986d3208fd718d0e50b998b06b6ab03c2b31800090195011d0dd303001a019501f10100050195010dd92bfb09860185d2f3a3c53cdfeecaab24b9c2accd0c93968eef0aa7e49bbd0aa1fedefb03b7f6debf03b5ffcaa90287fab8d977fdbcd744a7df9b25dad19f12d0d49309e18dcd04b7e3a302d4d5950192a1bf71c7872998d9208fd718dbcf0b9e8106b6ab03c3f901e0a375bd35b320851c0dd90ad70ad10983038101e701a5694d372321150f0b07050301130deb0101019200330101000100
      (by decide) ⟨819, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_02Block59 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1367,1,true⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1361component_02Block58 (.nil))
      27 2082 0xca32ac5098620e082fbe9f513d39bb0d99308f7a3dbf9fd06c6b3e5c8b102fd8bf3fdff01e4d3f8e59977e2e9f88736b8c7b6c920d591a0df0af1db8af5099ee1aaaf0999c8ebb9038aa0b8e50388c2f99301ecc6d5a36bc383ed44a7df9b23ebd6cf64000901cb018fb0f903000601cb0189e571c78724f5a3208fd71693950a88db06b6ab03adc917000601cb01af2085220ca306001a01cb01d501010000130202010212360f05041c2b0112000a0ac801c902000cab2acd098613e082eac69b08fd8cf69ff506cad6a3c28902ff84a7b5a701e5e8fe86b178b0f2e4ef36dc85d0e120eab6ca870af8e7c3ad09a4e4a2d7099fc8b2d1038ca1b69d038ac2e69b01ede0edab6c898ee558000501c9018384f703000901c90192dc9103000501c90183df9d71c787258dab208fd716a1cd0a8fa306b6ab03afe118000601c901d72085210cab06001a01c901c8010200001601020730121305170f091a0c12000808ff01c302000caf2ad1098613e6b6c7bcdf098081c3b2f106cce7c2bef5038080c190fb01e6b3c0d6fd78d7f79ba336ede4dded20f5899edb0afcaddfc909a7e5deeb09a2c8969d038da1f4f9038bc2dcdf01eeadf9af6cac94a158000501b5018edc8b03000901b50194b1dd03000501b5018489f971c7872599af208fd716a8e90a92c706b6ab03b0ed18000501b5013deb2085210caf07001a01b501c201000501b501ad02000cbd2adf098613fcebccdbcd098a99d1b5a306d4a3eef3ef0383b39b91e101e8b8a9f18779e0c6d9d937abf1cbd7219aaac7810b88e3c2ab09b2aaf1b109ad87b2e70390e3d0bb038f82bbcd01f0bbe3bd6da6e7b358000501b501b7cd9103000901b5019a9da703000601b5019fbb71c78725c3bd208fd716c28b0a9e8506b6ab03b4d717000601b501b12085210cbd06001a01b501ac010200000fa702000cc12ae3098614839fa9d291098d8e9ec89f06d6b58df0db0384afb4edb501e982ecc1d37a87cb908d37bdd0d8e321a4fd9bd50b8ca9dec709b5acadc509b08796b30391e48f97039082b29101f188efc16dc9ecef5e000501e601c3a4a503000901e6019bf2f303000501e60185ca9771c78725cfc1208fd716c9a70aa1a906b6ab03b5e318000601e601c52085210cc106001a01e601a6010203000504ca0101290711071701131804010d0a0101120000001e1201161203020201151a010201150123000608f9010705e70100000cc72ae90986148cecf583f70991bd92a4d906d9cefcabfd0385e9dbb6f301e9f2d0bac57ac291e1db37d89facb521b4f99ad30b91d388f109b9eec7e309b4c6ebe50393a4eda10391c2a3f701f1fcc1c76dfeb58957000501b201d4e78303000901b2019eb3a503000601b2018aa171c78725e1c7208fd716d4910aa69f11000501b201b501000601b201e32085210cc706001a01b2019d01000601b201c92aeb0986149086e3bf990992f7b8ee9706dad7cbeab30386a7e8a4dd01ea97f1e2eb7ad5d3fcf537e18ef2fb21baa2c4fd0b93b696ff09bbafa5ed09b686ddcb0393e58ccf0392829f9901f2a387c96e8ff7e754000501b201dad2cd03000901b2019f9e8b03000601b2019fcf71c78725e7c9208fd716d7df0aa7f106b6ab03b7fb17000501b2013eed2085210cc907001a01b2019b01000604b301cd2aef09861496bac0b5dd0995ec86819306dce8eae79f0387a48280b101eae2b4b3b77afcd8b3a937f2ee808721c4f599d10b96fcb39b09beb0e28109b986c1970394e5cbab03938295dd01f2f093cd6eb2fda354000501cb01e6a9e103000901cb01a0f3d703000501cb0186caab71dae725f3cd208fd716defb0aab9506b6ab03b98718000601cb01812085210ccd06001a01cb0195010100000c050115151e600f09052b0414010e14000704c7010f8d02000cd32af5098614a0888be7c3099a9af9ddcd06e082d9a2c10388dea8c9ef01ebd298aca97bb79f84f7388dbcd3d921d4f198cf0b9ca5ddc509c2f2fc9f09bdc696c90396a6a9b50394c287c301f3e3e5d36ee7c5bd59000501b601f7ecbf03000901b601a3b48903000601b6018ab57290f92685d3208fd716e9e50ab08b06b6ab03bad917000601b6019f2085210cd306001a01b6018c0102000001070081000cd52af7098614a3a1faa2e5099bd5a0a78b06e18ba8e0f703899cb5b7d901ebf7b9d4cf7bcae1a0913896ac9a9f21da9ac2f90b9e88ebd309c4b3daa909bf8688af0396e6c8e303958282e501f48aabd56ef9889b44a7df9b24fdd88967000901b201a49eef03000601b2019fe372a2ff268bd5208fd716edb30ab1dd06b6ab03bb9f17000601b201a92085210cd506001a01b201890100050390010cdb2afd098614acefc5d4cb09a0849483c506e4a5979c99038ad6dc819701ece79dcdc17c85a7f1df38b0faedf121ea96c1f70ba3b295fd09c8f5f4c709c3c5dde10398a7a6ed0396c1f4cb01f4fdfddb6fadd0b555000501de018f9ae703000901de01a6dfa103000501de0187dfed72d991269ddb208fd716f89d0ab6d306b6ab03bcf118000601de01c72085210cdb06001901de010f81010100002001081342062d010203031002010e000000660a03020101180642191404150101021029000a01b9010ce52b87098614bcf0edfcf509a7a7d4f2fb06e9d0a4d4a7038d8d9ca6a901eea1c496ff7ce6f2f9e138dda8cecf2284e595c90baca1dcc309d0b9caf909cb8596df039ae8c3d3039981dcf501f6bedbe570859e8b44a7df9b25acb4d912d0d49309e18dcd05aaf59f02d4d5950188cad373b3af26bbe5208fd7178aa30abeed06b6ab03bfcf01e0a375bd3ff92085210ce50ad70ad10983038101e701a5694d372321150f0b07050301130ef3010101af002d0101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_02Block60 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1367,1,true⟩],1487,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1361component_02Block59 (.nil))
      24 2179 0x515032d0219170d0101070101020e000000120105030e1f0318061101052b0c0307010224000c088a01cf29f109861efff0c7b5a912ccdd919fff08ba9387ebd10699c9db8ad502e8dbd7f99b01d8b781c8dd71af8d81c333c3faa3cd1ef5c9aefb0aa798baa908dfc2bb8b08dacdbffd02f59693d902f3c4bfff01dff3d8cf56000601bb01d19dc521f6b0ab14adb6cd0ad4dfd30f000601bb019a8b7c88d97bc2ff68e9ed22f8cf208fd714fbc909c3e706b6ab0396cd1d000601bb018b2085230bcf06001a01bb01f101010000000bd129f309861f859bd4edb712cff6ffdba108bbcdaeb58f069ad2aac98b02e999e4e78501d8dca2f18371c2cf9cdd33cce9ea931efaf2d9a50aa8fbc8b708e183999508dc8db1e302f5d6b38702f484bba101e09a9ed10192b0cc834ade8a9b21fc9bf514b0f7930ad6cacd069af1b102f4da957c9e877bd8a168fbf322fed1208fd714ff9709c5b906b6ab0397930195000601ba01952085230bd106001a01ba01ed01000506cb01e502000bd529f709861f8ff1efddd312d6aadcd1e508bec1fbc88b069ce3c9c5f702ea95fec2d901d9a6e5c1cf71e9d3d39133dec8f79f1f85c5adf90aacc1e4d308e484d5a908df8d95af02f6d6f1e302f584b1e501e0e7aad56697d99b5e000501d40187f38903000901d401eeebef02d4d5957cc8e3699fff238ad5208fd71586b309c8dd06b6ab03989f1f000601d401a92085220bd506001a01d401e401020000140401180e1f030f040526090d02070215000b01d401d902000bdb29fd09861f9ff39885fd12dff8a883cb08c2f0efa4c5069ffdb8819902ebd0a58c9701da96c9bac172a49aa4df33f997caf11f95c1acf70ab1eb8efd08e8c6efc708e3cceae102f897cfed02f6c4a3cb01e1dafcdb66cca1b55e000501d40199b5e703000901d401f1aca102d4d5957d88ed69d691239cdb208fd715919d09cdd306b6ab0399f11f000501d4013ac72085220bdb07001a01d401d801020000050f0528081008151b1304010c03040415000a01ea0110c102000be72a8909861fbff5e8d6d112f393bee79708cbced6ddb906a6b194f7dd02eec4f29f9301dbf691aca57399a7c7fb34aeb4f2951fb5b9aaf30abcbde3d108f1cba48308eccc95c502fb998c8102f9c4879701e3c2a0e767b5b1e95f000501e901bcbba303000901e901f6ad8502d4d5957e89816ac2b523c0e7208fd715a6f109d7bf06b6ab039d951f000601e901832085220be706001a01e901c001000503a30126092803010102010104100416020d0a02120000006e05021b1202040e060405110218260901011228000a039b010bf32a9509861fdff8b9a7a51386aed5cae308d4acbe96ad06ace4f1eea102f1b9bfb28f01ddd5d99e89748eb4eb9734e3d299b91fd5b1a8ef0ac790b8a508facfd8bf08f5cbc0a902fe9ac89502fcc3eae301e5a9c4f3689ec29d5b000501ba01dfc0df03000901ba01fbade903000501ba0189956baed923e4f3208fd715bcc509e1ab06b6ab03a0b917000601ba01bf2085220bf306001a01ba01a901010000109b02000bfb2a9d09861ff5a4ef87dd1393968fb7eb08da95d8bca506b187afe7f902f3b1f2e9b701deeadebfa174dcbdd7ff358790b3d11fead6d2970ace9cf0dd0980d2d0e708fbcb87c103809bc5cd02fec3d7eb01e6c3dcfb68e4cd9544a7df9b22f6ef876c000801e10104fed98102d4d5957fdecd6bf6f123fcfb208fd715cafd09e7f306b6ab03a2d120000501e2013be72085220bfb07001a01e2019a01020000011905130e7d0103011602100a0a0b0210000000050a082f2f021627080201020c26000a07a9010c872aa909862095a7bfd8b113a6b1a69bb708e2f3bff59906b7bb8cdebd02f6a6bffcb301e0caa6b18575d1cafb9b35bcaddaf5208aced0930ad8efc5b10989d785a30984cab2a503839d81e10381c3bbb701e8ab818769cdddc95b000501bb0199f4c303000901bb0183d9e503000501bb0180dee16ce39524a187208fd715e0d109f1df06b6ab03a5f518000601bb01a32085220c8706001901bb01108502000504af01fb02000c8d2aaf098620a5a8e880db13affef1cd9d08e7a2b3d1d306bad4fb99df02f7e0e6c5f101e1ba8aa9f7768c91cce935d6fcaec7209acacf910ade98efdb098e999fc109898a87d70384dddfeb038383ad9d01e99ed38d6a82a5e35e000501b801abb7a103000901b801869a9703000601b8019eeb71c78724b38d208fd715ebbb09f6d506b6ab03a7c717000601b801c12085220c8d06001a01b801fa01000504af010c912ab3098620afff82f0f713b6b2cec3e108ea9780e4cf06bce69a96cb02f8dd80a1c501e284ccfac376b396839d35e8dbbbd320a59da3e50ae1df8bf709919adbd5098c89eba30385de9ec7038483a3e101e9ebdf916aa5ab9f5b000501bc01b78eb503000901bc0187efe303000501bc0181c9c771c78724bf91208fd715f2d709f9f906b6ab03a8d318000601bc01d52085220c9106001a01bc01f30101000001070081000c972ab9098620c080ab99a113c08099f5c708eec5f4c18906c08088d1ed02fa97a6eb8301e2f4b0f3b576eddcd4eb3683aa8fa520b599a2e30ae788b6a10995dcf5f30990c9c0d503879efcd10385c395c701eadfb1976ad9f3b965000501bb01c8d19303000901bb018ab09503000601bb0189d171c78724d197208fd715fdc109feef06b6ab03aaa517000501bb013cf32085220c9707001a01bb01e9010100000fdd02000c9f2ac1098620d5ace0f9d913cce7d3e2cf08f4af8ee78106c4a2c6cbc502fc8fdaa2ab01e489b694cd77bbe5c1d336a6e8a9bd20cabecc8b0aee94eed9099bdfee9b0996c987ed03899ffa890387c382cf01ebf9c99f6b9ffeb144a7df9b23dfffbb12d0d49309e18dcd058ddbad02d4d5950182df8971c78724e99f208fd7168bf90a85b706b6ab03acbd01e0a375bd3d9b2085220c9f0ad70ad10983038101e701a5694d372321150f0b07050301130fdc010201be002d0101000100
      (by decide) ⟨743, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_02Block61 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1367,1,true⟩],1411,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1361component_02Block60 (.nil))
      23 2231 0x128902000b8f29b109861dd58d99b1e911e6a1c2b7bf0cdbaa9d95ad088bc9b5bc9105f7b5ebbd9502d998bcbedb01cf8ed7bf9d6cbec69b8331a888d28d1dcb9ee4bb09eeb4f6e908afaaf8cb08aad186bd02e58ea89902e3c5d7bf01d6a2988f61b2b9c147b6888520bbbdeb13bda58d0a9a819375000501bb01e497cb76dd99769abf64a8ad21b88f208fd7148889098fa706d88303858d01e9bb75bd37cb2085240b8f2a001901bb0112880200061089019329b509861ddfe3b4a28511ecd59fae83088ebe82cf8d05f9c78aba8102da94d69aaf01cfd99a8fe96ce5cad1b731b9e7df991dd5f1b98f09f1fb938508b2acb4df08add0ea8902e68ee6f502e4c5ce8301d6efa49356000601d801cfe1b120c794ff13c4a6990a9dd7870f000601d80197df7787f576c58364ccb921c493208fd7148fa50992cb06dab703869901ea8f75bd37df2085230b9329001a01d801fd0101000014070116040f091503120501181a0c0802011218000801d401f902000b9529b709861de58ec1da9311efef8de9a5088ff8a998cb05facfd9f8b702dad2e3889901cffebbb88f6cf98cecd131c2d7a5df1ddb9ae3b909f3dea19308b3ed92e908af90dbef02e6cf86a302e585c9a501d795ea955a000601d401dcce8720cd80c913c7e6df0a9fc2810f000501d401e5d7e9779da376daa564debf21ca95208fd71492f309949d06dbd10386df01eab975bd37e92085230b952a001a01d401f80102000028151904170115031602020c0a010e140008058201ef02000b9929bb09861defe4dccaaf11f6a2eadfe90892ecf6abc705fce0f8f5a302dbcefce3ed01d0c8fe88db6da091a38531d4b6b2eb1de5edb88d09f7a4bdaf08b6eecefd08b290bfbb02e7cfc4ff02e685bfe901d7e2f6995a000501bf0147f6a7b320d8d7dd13cee7eb0aa397f510000501bf01e6d7fd77c7ff7784e96582cb21d699208fd7149a8f0997c106de850387eb01eb8d75bd37fd2085230b992a001a01bf01ee010203000705aa010b9f29c109861dffe684f2d911fff0b691cf08979bea888105fffae7b0c502dd89a3adab01d1b8e281cd6ddad7f4d331ef8586bd1df5e9b78b09fccde7d908bbb0e99b08b6d094ed02e990a38902e7c5b1cf01d8d6c89f57000601ed019cedb520ea9abb13d9a9bd0aa8d8e30f000501ed01e8989b78888977c4cf65b8dd21e89f208fd714a4f9099cb706e1d30389bd01ec8b75bd389b2085230b9f2a001a01ed01df0101000003011405171f0b0202031305180c0101030202010102160000000302020219260a0e04062913020b0e2e000a0af3010ba729c909861e9592bad391128cd7effed7089d8584adf906849da5aa9d02df81d6e4d301d2cde7a2e56ea8e0e1bb3292c3a0d51e8b8ee0b30a83daa09108c1b3e1c308bccfdc8502eb91a0c102e9c59ed701d9f0e0a757000601d601d0a08d2181c8e313e7abd50ab084cb0f000501d601ea98c378ddc17899d76680f52280a7208fd714b3b109a2ff06e6bb038bd501edb375bd38c32085230ba72a001a01d601cb01010000050e2216130202032c0e0401040203011016000701e60111c302000bab29cd09861e9fe8d5c3ad12938bccf59b089ff9d1c0f50686aec4a78902dffdf0c0a701d398a9f3b16ecfe597ef32a4a2ade11e95e1b5870a87a0bcad08c4b59dd708bfcfbfd102ec91df9d02eac5959b01dabdecab5b000601e901e9f9b9218d9ff713eeace10ab3dabf0f000601e90198d779889d78c49b66a581228cab208fd714bacd09a6a306e8ef038ce101ee8775bd38d72085230bab29001a01e901c2010200001108130713140433020d080101120005120107011815011503021601013c0b020e0f000707b801010700810000000bad29cf09861ea593e2fbbb1296a5bbb0bd08a1b3f88ab30687b793e5bf02e0bbfdae9101d3bdcb9bd76ee3a7b38932ad91f4a71e9b8adfb10a8983cabb08c5f5fbe108c18fb1b702ecd1fecb02eb8590bd01dae4b2ad5e000501bb0148f6e68f21938bc113f1eda70ab5c5b910000501bb01ebd8e1799dcb78d9bd66b7872292ad208fd714be9b09a7f506ea89038da701eeb175bd38e12085230bad2a001a01bb01bd01000505f2010bb329d509861eb5958ba3e5129ff386e2a308a5e2ebe6ed068ad182a0e102e1f6a3f7cf01d4adaf94c96f9dee84d732c7e0c7f91eab86deaf0a8eacf4e508cab895ff08c5cf86e902ee92dcd502ecc582a301dbd884b357000601be019dac9121a4ce9f13fcaef90abb86a70f000501be01ed98ff79ddd57999a366ed9922a4b3208fd714c98509aceb06b6ab038ef91e000501be0138ff2085230bb307001a01be01af01010000119502000bbf29e109861ed597dbf4b912b38e9dc5ef08aec0d39fe1069184df97a502e4eaf18acb01d68cf786ad7092fba7f332fcfdef9d1ecafedcab0a98ffc9b908d3bccabb08ceceb1cd02f19498e902efc4e5ef01ddbfa8bf60000501be0149eab89521c7d3db1491b29d0ac6888310000501be01f099bb7adde97a98ef67d9bd22c8bf208fd714ded909b6d706b6ab03929d1e000601be01bb2085230bbf06001901be0111940102000010ff02000bc929eb09861eefef9f8cff12c38fc5ee9908b5e4948f970696afeccfb302e7a1b1afdd01d7c79dcfeb70f4c6aff533a9abcffb1ee5cdaffd0aa1ef8fff08db80a0ed08d68deacb02f3d5b5cf02f284ce9901df8086c961000601bb01aad7c321e4edcd14a2f4fb0acf9ee50f000501bb01f2d9ed7bc8cf7b839968b3db22e6c9208fd714f0df09bef106b6ab0394fb1e000601bb01ed2085230bc906001a01bb01fe01020000000bcb29ed09861ef59aacc58d12c6a9b4a9bb08b79ebad8d50697b8bc8de902e7dfbe9dc701d7ecbef891718888cb8f33b29b96c11eeaf6daa70aa3d29e8d08dcc0fef708d7cddcb102f495d4fd02f2c4c9bb01dfa6cccb0192b0cc834ab7c49921ead99714a6b5c10ad189df069af1b102f399f77bddfd7b98bb68c5e122eccb208fd714f4ad09c0c306b6ab0395c101e0a375bd39f72085230bcb0ad70ad10983038101e701a5694d372321150f0b070503011310f9010101be002d0101000100
      (by decide) ⟨705, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_02Block62 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1367,2,true⟩],1613,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 213 0xf970200051f018f0202030133101b02191003061205030e050f8d020300000f8b020100000f832000052001f5020202030e4b02042d01020a03010301040301121500052201db0100052201d302020201011917010f080130340d040201131c0e0c14050200000ecf1d00050601cb0100050601af0100050601ab0100050601a701000506019d01000506018f01000506018d020100000e81020100000df902030319172e110a1104030d0c0c1b00051801f302023001041301541b01073e080101010110050200000ded02011b00430101000100
      (by decide) ⟨806, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_02Block63 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1367,2,true⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1361component_02Block62 (.nil))
      36 272 0x10ef0200050601e70100055201db0201012a050f0813030102191109170e0510d91400051b01c3021e050128081110080501191403031304100510c10203000010ad020d0106041414191a011821030104020610050200001033000501ab0110870216032901072904121f020d0a01010e050200000ffd1800050601f70100050601eb0100050601df0100050601d70100053a01cb020e061c0e17060d2303170a050fc91000051f01c50203030430100813021b0e0305010d02060201010114050fc3020300000faf2000050601a9020100000fa10221031107180427030218181008010e050f9f020202040202020316170201167306011813050d06050116050400000f9d02013a00470101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1361component_02Block64 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1367,2,false⟩],1369,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1361component_02Block63 (.nil))
      33 315 0x139d02010101040101011101960f060342080e05139b0203000013831c00050601cd0100052101b102301c04025f0f04040101151d0a050404100512af02030000128b02010000128122000501bb01fb0203050302010f07012f03542202062a020a0b0101140511f91a00052101f1020e2002041102012b0201010116021503020f01030301160511ef1c00051d01e302041206111806120202031514071101010204120511e11800053501cf0211021f15022f01052b010c0107020102100502000011c5026e0307181816020e03020203151b0e050303120511c30203000011c1021304281b1c0f05150a010a0511bf021d061911041b4411050303010c0504000011b35900050601970201000011810700050601fd0201000010f30215190616011913020101010f0405180c010c1205021d003f0101000100
      (by decide) ⟨684, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_02Block65 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,2,true⟩,⟨1367,1,true⟩],1613,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 215 0xf970200051d018f020d06071e0f0314340c0b19010c050f8d020300000f8b020100000f831e00051e01f502130501180112060c0c040d0739070702101300051c01db0100051c01d302081d300a08020814160b090303010e050200000ecf1700050601cb0100050601af0100050601ab0100050601a701000506019d01000506018f01000506018d020100000e81020100000df9020e0005270119180c0b591c04110721070108120e00051e01f302140b140517120711030201013906010312000501010116050200000ded02010a00430101000100
      (by decide) ⟨806, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_02Block66 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,2,true⟩,⟨1367,1,true⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1361component_02Block65 (.nil))
      36 280 0x10ef0200050601e70100055c01db0216031c13130611330103020b04010601100510d91600051f01c3020d0a020a081e25040718160101020b0301010502140510c10203000010ad020401010404010101520a1c470111490f0d0101011405020000103b000501a901108702310c240d040202072b0a03040501010210050200000ffd1a00050601f70100050601eb0100050601df0100050601d70100053a01cb020d160a041118050101161a020908020410050fc91600051901c5020c0716130e1417020318170118010e050fc3020300000faf1a00050601a9020100000fa1021c01022a0b2702031814031702010e050f9f020e04040d2303180d0406190c0c090707010112050400000f9d02013600470101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_02Block67 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,2,false⟩,⟨1367,1,false⟩],1369,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1361component_02Block66 (.nil))
      33 328 0x139d0203040101020101130501180a3e41070a0d01181205021605139b0203000013832300050601cd0100052101b1020e0303151b0a020a02171917030e0801100512af02030000128b02010000128122000501bf01fb0206220b6317010a25040f05020c0511f91200051b01f1020a080501230a03162f02190211020301100511ef1600051f01e302060402010111011d0b08065f1801110717050c09140511e11a00053d01cf02030102030103020101170137050b15044004020101690f01180502000011c5023b0606131d17021302010105111407130204120511c30203000011c102300c2314041b1602110205010c0511bf02710104181406180b0c013009070103020102120504000011b36900050601970201000011810700050601fd0201000010f3020502020203181119067203011a170109030a01021405021f003f0101000100
      (by decide) ⟨684, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_02Block68 (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,false⟩],1431,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,false⟩],1369,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons (rankEight1155Head1361component_02Block57 hcut01) (.cons rankEight1155Head1361component_02Block56 (.cons rankEight1155Head1361component_02Block55 (.nil))))
      34 249 0x12f10200050601bb02010000129f021819170116150202011712100403010103041205129d1e00051b01fb02120805010a3e12061205011811050102100511f91600052701ef0100053f01eb020c070718150218011102020201151b0a030401010204160511e91c00053701e1021602151a120402010a020c1505070f011200063d01d10100051f01bf020c080402114802012620010202020e0511bd0203000011b50201000011b1021301040c240c1b02021f18090b020102103200051c01a3021207050215030b0c012d03121c010a0103030108140502000011871d00050601f10100050601ed0201000010e502010900410101000100
      (by decide) ⟨684, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_02Block69 (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,false⟩],1431,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,false⟩],1363,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons (rankEight1155Head1361component_02Block68 hcut01) (.cons rankEight1155Head1361component_02Block67 (.cons rankEight1155Head1361component_02Block64 (.cons rankEight1155Head1361component_02Block61 (.nil)))))
      16 781 0x50203130102022f011104181b14010102011213000a06ae010add28ff09861ccfd7c9b78b11969af8eded0ca2939fbc9707e797f18f8305dcdea8a4cf02cd87fb858101c7eb96cfe768d6cef2f92fcaa3eeb71cc695c2a109c287968b0889d8c8d1088593e9c702d8c8989b02d786cded01cedec1dd5dfcb59344f4eb9f1fa9bcb112e5d7b709ec8fa904bce48702d7d5d172c79b7286ed60e59720a1dd208fd713adeb08e6a506b9f902f7b701e1a175bd35d11ff3240add01a0001a01c3019901010000138102000ae5298709861ce583ff97c311a382b2daf50caba6a49caf07ed818bb4fb05e180e69ea702cf80aebca901c9809bf0ff69a4d7dfe12fede288cf1cdbbaebc909c993cec3088fdbc0f9088b93b0df02dac995d302d986baf501cff8d9e55ec2c08b45a89df71fc0ead912f3d9cf09f3bb9104c08f9f02d9d5f9739cd372dbf561adaf20b9e5208fd713bca308eced06bee102f9cf01e2c975bd35f91ff3240ae501a9001901c7011380010200000107008112cb02000af7299909861d9587f890c111bfeb94f0a70cbff18ef4e507fa8de6caa905eaceb1d08d02d3afa298e301cbcfc7dbd56ad4abd4cb30bdce83c51d8baee8c309d98fcdc1089da28fd30898d2b0f502df8baff102ddc690a701d2d3cff75fe098d9469beffd1ff5b2f313939ec50a83fddb04c7d0b502de96d374dcf1749ba762cfe520eff7208fd713dce108fbcf06c9cb02fec501e5c375bd36d32085240af701ae001a01dd01ca010200004503171402021911040214021b020a0304061218000701c80112af02000b8129a309861dafdfbba98711cfecbd98d10ccba8f4ed830881b1a7b9df05eff9bf889b02d5e5e2bdf501cd89eea5936bb5f6dccd30e9fbe4a31da5fdbc9509e1ff948708a4e5e68508a091e9f302e1ccccd702e085f8d101d494ae8160b7e6af46dc8fab2092cce513a4e1a30a8d94bd04cbe6b302e0d78575c7d77585d163aa83218e81208fd713eee70983e906cfcd0381a301e79575bd37852085240b810ad70ad10983038101e701a5694d372321150f0b070503011312ae010201c100190101000100
      (by decide) ⟨681, rfl⟩ (by decide +kernel)
end

theorem rankEight1155Head1361component_02_closed (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,false⟩],1431,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,false⟩],1363,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  (rankEight1155Head1361component_02Block69 hcut01)

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H3_R1_H1_R1_H3_R2.H1 := by
  change (rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1361,1,false)] 1431 3 (10^21)) → rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1361,1,false)] 1363 3 (10^21)
  intro hcuts
  have hcut01 := box_closedBelow_iff_raw.mpr hcuts
  exact box_closedBelow_iff_raw.mp (rankEight1155Head1361component_02_closed hcut01)
