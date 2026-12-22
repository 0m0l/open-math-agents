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
  private theorem rankEight1155Head1361component_01Block0 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,false⟩],1585,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      13 498 0x1e1c01050601d3020100000cd1020109000d02ef01d902000cc12cc9098602909da1e591018ecca3fe8f40e8bef3c126f1f2c5a70cfba6978d0b8092f9f709b08796b303d5b0fdfd039082b2910299d0cbcb01abb7f0f55df099992ad5f49719cd92c10db4ccdf07a2f9f703d494f7019c86fd0184ff9170eec325cfc125c3bd16c9a70aa1a906b2dd03b5e3770006019b01c51ff31e0cc106001a019b01d801020000010700810cd302000cc72ccf09864187caddc72784c6b8910d81c292db0b85b6b8c109b4c6ebe503d79292eb0391c2a3f7029ad7d88d01ac8a8fb35e9d9daf2aeab0a119d9b6c70dbb849907a6b8c103d5f5c1019cd1eb0185bef771a4d525e1c725c3bd16d4910aa69f06b2dd03b7b501dfa574fb3ee31ff31c0cc70cbd0ad10983038101e701a5694d372321150f0b07050301130cd20102019e00053101020101011010100c010101010f0c0202010503010202020218050ccd02031e000a010109200115040501011148040201101d03090404010102041405021700075401cf0273050302020202013c010501020101021013000858012103180902012112040301013009040101040301010116000000020402020102020b0864470101183a1901010903142f000923010ccd020d01010101010d031005190101100807010d02021405021a00110101000100
      (by decide) ⟨792, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_01Block1 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1579,1,false⟩],1581,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      16 984 0xcff0200050601f10100050601ed0100050601e5020103000505d2010101000506ef01010100050886010101001a01010703ff01ff02000caf2ca5098607cfe9cfceb103bbc7a497ff028a9195db99018bb3d4c2873faee0ccc92682b9fadf0cd693a8f50ae0cfe4af09a2c8969d03caeff6e5038bc2dcdf0293a9c7a301a9c195bb5be397e129dbd0cf1983e3c90d8e95d70798be9903c9d7af0198c7e50183bfdf6fcc8d2599af258dab16a8e90a92c706b2dd03b0ed0183000501a6013deb1ff3200caf07001a01a601fe01020000000cbd2cb3098603bfbdb3b1ad028cbeb8b79b018cd1bc84c53ff6be99ab26adbef5cd0ce4bfd1ef0aece694bd09ad87b2e703cef7b1bf038f82bbcd0295e19dd901ab8187a15ccb89f32a8aed9d19a08eab0d9d81b507a0d09b03cdddbd0199f4bf0184d4cd70cab725c3bd258dab16c28b0a9e8506b2dd03b4d70180000601a601b11ff31f0cbd06001a01a601ef01010000000cc12cb7098603c0cceecaf1028d94c2acf7018cfec7a9e9408afdc1c726b9e4f4910ce8cca6db0af0a3b4c109b08796b303d08be6eb039082b2910296baa48d01abb7f0f55ce8e1af2a98aca119a89ac70da1a09907a2f9f703cef1c1019aa5eb0184ff9170eec325cfc1258dab16c9a70aa1a906b2dd03b5e30180000601a701c51ff31f0cc106001a01a701eb01010000010700810ce502000cc72cbd0986028e95d19dc1018dc298a1df40a9dcbdf126cc9df1f70ceedfa5fd0af5bfa4c709b4c6ebe503d1eab6ed0391c2a3f70297bfeddb01ac8a8fb35d95a4c92aaccae719b4acf10da7ceaf07a6b8c103d0cfc7019aefed0185bef771a4d525e1c7258dab16d4910aa69f7b000501a301b501000601a301e31ff31e0cc706001a01a301e401000501a301e302000cc92cbf0986028ec0d698af018dd8ddf4b140b3fc91ff26d2b0f1990cf0e5d0b30af79df4c909b686ddcb03d2b4d1c30392829f990297ecb0f501aca5c49d5da490a72ab3aaa919b8b2ff0da9dde107a7cdaf03d199c9019b88c30185d49971b6db25e7c9258dab16d7df0aa7f106b2dd03b7fb770005019d013eed1ff31e0cc907001a019d01e2010005019d01df02000ccd2cc30986018e85e999d540c8bbba9b26ded6efdd0cf4f2a59f0afadb94cd09b986c19703d3c986ef03938295dd0298c5b7a901acdcadf15dc1e7e32ac0e9ad19c0bf9b0dadfcc507a9f78b03d2adcd019bb9ef0185fedd71dae725f3cd258dab16defb0aab9506b2dd03b98701dfa574fb3f811ff31d0ccd0cab0ad10983038101e701a5694d372321150f0b07050301130cde010200000cd902440902091f090c02012103020301060210050201b2001d0101000100
      (by decide) ⟨790, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_01Block2 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,false⟩],1581,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1361component_01Block0 (.nil))
      15 809 0x73001e90100050601e301000e3001153101ed0202000601d0010101000502f301010100050490010100000cdb020107001506ce010cbd2cb7098603c0cebff5c9028d95bff9df018cff898f81408b9bb5af26b9f6ece90ce8d2a4a30af0a8be9909ad87b2e703d08dbfb3038f82bbcd0296bba68501ab8187a15ce98cd72a98bff919a8a6af0da1a6b107a0d09b03cef399019aa6b30184d4cd70cab725c3bd2599af16c28b0a9e8506b2dd03b4d77a000601a901b11ff31f0cbd06001a01a901eb010100000ce702000cc12cbb098603c1dea9d1bd028debe5e48b018daca383d5409fe1b09b26c6a0e9dd0cece0a39f0af3e6eecd09b08796b303d1a2a4ef039082b291029794c9a901abb7f0f55d86ede32aa683ad19b0b59b0da5c6c507a2f9f703d087cd019ad7ef0184ff9170eec325cfc12599af16c9a70aa1a906b2dd03b5e30183000601a301c51ff31f0cc106001a01a301e601000501a301e102000cc72cc10986028eed9ec3cd018df089f2d340becaa8bd26d8dfe58b0cf2f5a1d90af984b79b09b4c6ebe503d381bd890391c2a3f702989abe9f01ac8a8fb35db3bfb52abaa8bb19bccbbd0dabf6e307a6b8c103d1e69b019ba2890185bef771a4d525e1c72599af16d4910aa69f71000501a301b501000601a301e31ff31e0cc706001a01a301e0010200000cdf02000cc92cc30986028f98b1b8e3018e86d6ecfd40c8eda5f326def4e3c50cf4fca1970afae3cfb509b686ddcb03d3cbefe70392829f990298c78ff101aca5c49d5dc2affb2ac18a9519c0d2f30dae86ed07a7cdaf03d2b0b5019bbae70185d49971b6db25e7c92599af16d7df0aa7f106b2dd03b7fb7d000501a1013eed1ff31e0cc907001a01a101de01000801a1010cdb02000ccd2cc70986018eb3f0e1d140ddb3a0df26eb9ee0b90cf98aa0930afea1ffe909b986c19703d4e0d5a303938295dd0299a0b39501acdcadf15de091872acecdc919c8e1df0db2a78107a9f78b03d3c4e9019beca30185fedd71dae725f3cd2599af16defb0aab9506b2dd03b98701dfa574fb3f811ff31d0ccd0caf0ad10983038101e701a5694d372321150f0b07050301130cda010200000107008101a100190101000100
      (by decide) ⟨790, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_01Block3 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1571,1,false⟩],1573,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      19 1388 0xd8d020100000d890800050601f90100050601f50100050601ef0100050601ed0100050601e90100050601e3020100000ce1020800240be5010cab2c99098607c8b6e2bfbd03b898f2cbb302888ef7fa85018aacb2d29b3ef1a2d3f525ddc7ff930cc9edaab10ad69884a3099fc8b2d103c7b2d6e1038ac2e69b02919eb48701a98aabe75b8a91ad29b393c318ebbef50d81b9ab079694bd03c69ba30197b3e10183959b6fa881258dab24f5a316a1cd0a8fa306b2dd03afe10180000601ac01d71ff3200cab06001a01ac018b01000603ff01af2c9d098607caf0e4ed9903b9a7d0e0970288e4ca86c1018ad9a0d8df3f85d4d6f125e9e680f70ccdf7aafd0ad9d383c709a2c8969d03c8c6abed038bc2dcdf0291f780db01a9c195bb5ba7d5c929c0c9e718f3c5f10d85d5af0798be9903c7aec70197e4ed0183bfdf6fcc8d2599af24f5a316a8e90a92c706b2dd03b0ed7f000501ad013deb1ff3200caf07001901ad010d8701010000010700810cf902000cbd2cab098603bd9b9aa8f5028b90a9b293018bf6a1efcd3fcd83e1a32694cf87950cdc9aad870ae5e1c18509ad87b2e703cccb95d7038f82bbcd0294ad8d8101ab8187a15c8f84ab29efc7e5198fdea30d94b7bd07a0d09b03cbb285019990d70184d4cd70cab725c3bd24f5a316c28b0a9e8506b2dd03b4d70188000601a601b11ff31f0cbd06001a01a601f801020000000cc12caf098603bea9f8bdd9028be5fbbecf018ca38ff6913fe1b5e49f26a0ed88f90ce0a4add30ae99cc0a909b08796b303cddeeae3039082b291029585d9d501abb7f0f55cacc8c729fcfe891997e59f0d98d3c107a2f9f703ccc5a90199c1e30184ff9170eec325cfc124f5a316c9a70aa1a906b2dd03b5e30180000601a601c51ff31f0cc106001a01a601f301000601a601c72cb5098603c08085dcef028ce6b6d1a9018ce6b4fff7408080e8d926b39a8bcf0ce6b3aec50aeeb4ff9f09b4c6ebe503cfbcaab50391c2a3f702968accd301ac8a8fb35cd8eef12a918fbf19a3efd90d9efdc707a6b8c103cea29f019a8bb50185bef771a4d525e1c724f5a316d4910aa69f73000501a601b501000601a601e31ff31f0cc706001a01a601ed01000601a601c92cb7098603c0c7b4e7a1028d919fd7c7018cfcec8399408a99ea9726b9a98cc10ce8b8aeeb0af092bef109b686ddcb03d08694fb0392829f990296b6f2fd01aca5c49d5ce7d0ff2a97ead119a7f3970da18bc907a7cdaf03ceebf1019aa3fb0185d49971b6db25e7c924f5a316d7df0aa7f106b2dd03b7fb79000501a0013eed1ff31f0cc907001a01a001eb01000601a001cd2cbb0986028de6f1e483018da9da89dd409ecbed9326c5c78ea50cecc2afb70af3cdbe9509b986c19703d199ea8703938295dd02978fbfd101acdcadf15d85959b2aa5a0f519affa930da5a7cd07a9f78b03cfff95019ad5870185fedd71dae725f3cd24f5a316defb0aab9506b2dd03b987730006019a01811ff31e0ccd06001a019a01e7010006019a01d32cc10986018decff93c340bd96f1cd26d7f490fb0cf2d1b0a90af8e5fd8b09bdc696c903d2f7a9d90394c287c3029894b2cf01adaeccaf5db1bbc52ab9b2ab19bc84cd0dabd1d307adb5d503d1dc8b019b9ed90186bec37290f92685d324f5a316e9e50ab08b06b2dd03bad96d00060194019f1ff31d0cd306001a019401e10100050194010cd52cc3098640c7aff38b26de8391ed0cf4d6b0cf0afac3bcdd09bf8688af03d3c1949f03958282e50298c0d8f901adca81995dc09dd32ac08dbd19c0888b0daddfd507aecac303d2a5dd019bb79f0186d3e572a2ff268bd524f5a316edb30ab1dd06b2dd03bb9f01dfa574fb3fa91ff31c0cd50ca30ad10983038101e701a5694d372321150f0b07050301130cdf0101019100230101000100
      (by decide) ⟨786, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_01Block4 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1567,1,true⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      22 1558 0xca32c8d09860a9ec688a79507c188dbb6a903b4ecd88d8702868e81d4d10189a5e8becf3eb48ccb8125b8edf9e70cbdcfa8cd0acbe786b70999c8ebb903c3f7d7bd0388c2f993028f94ce8b01a89cd8bf5ab1c4d9298af0d718d3aa810cf4e59f0791c18503c2e1b70196a0bd0182c0936edfe924f5a324e99f1693950a88db06b2dd03adc90187000601af01af1ff3210ca306001a01af0199010100000d9102000cab2c95098607c5fb93bac103b789b7b1ef0287b8ee84a90189ffa7acf73edce3abd925d1a280cf0cc5e0d5c50ad2dae49f099fc8b2d103c69ea1b5038ac2e69b0290c5add301a98aabe75aecb9f129a5d4bf18e3b2d90cfd9ac7079694bd03c5879f019782b50183959b6fa881258dab24e99f16a1cd0a8fa306b2dd03afe10189000601af01d71ff3200cab06001a01af0190010200000d8d02000caf2c99098607c8b4afbccd03b897e784a302888ea49c95018aac86e48b3ef18edc8525ddbc84830cc9e9ac810ad694d39309a2c8969d03c7b1c6b1038bc2dcdf02919dddb701a9c195bb5b89f4bd29b386b318ebb7850d81b59b0798be9903c69a930197b3b10183bfdf6fcc8d2599af24e99f16a8e90a92c706b2dd03b0ed0189000501af013deb1ff3200caf07001901af010d8c010200000cfd02000cbd2ca7098607d0fcd1c3f703bc8a8de4d9028ab9a1efcf018bc8d4e5913fb8a6c59f2688978ff90cd887dad30ae29f97a909ad87b2e703cbb587e3038f82bbcd0293d384d501ab8187a15bf181c729e1f5891987c69f0d9092c107a0d09b03ca9ca90198dee30184d4cd70cab725c3bd24e99f16c28b0a9e8506b2dd03b4d7018a000601ad01b11ff3200cbd06001a01ad01fc01020000010700810cf902000cc12cab098603bd98bdb78d028b8ed887bb018bf5b49ca53fccd1f5cb2694b193ad0cdc90b18f0ae5d9869d09b08796b303ccc8acdf039082b2910294abb4b901abb7f0f55c8ebc9329efa6fd198fcacb0d94ad9507a2f9f703cbaf9d01998fdf0184ff9170eec325cfc124e99f16c9a70aa1a906b2dd03b5e30187000601a601c51ff31f0cc106001a01a601f801020000000cc72cb1098603beee84f2db028c8ee9ab9d018cb8c3af833feb92fe8d26a6d898bb0ce29db2e90aeaefeccb09b4c6ebe503cea5a4990391c2a3f70295affc8f01ac8a8fb35cbad4852a83b1eb199bd18d0d9ad59307a6b8c103cd8bcb0199d9990185bef771a4d525e1c724e99f16d4910aa69f7a000501a601b501000601a601e31ff31f0cc706001a01a601f101000601a601c92cb3098603bfb59cdbf5028cb9c4b793018ccef38acd3ff5a8d6a326ace59a950ce4a1de870aeccce48509b686ddcb03ceeef6d70392829f990295dc948101aca5c49d5cc9b1ab2a8a8ae5199fd3a30d9ce2bd07a7cdaf03cdd5850199f1d70185d49971b6db25e7c924e99f16d7df0aa7f106b2dd03b7fb79000501a0013eed1ff31f0cc907001a01a001ef01000602ee01cd2cb70986028d8efaceff018cfbd2c1e14089d486cf26b8ff9dc90ce8aab4c30af086d2f909b986c19703d0829bd303938295dd0296b4c3e501acdcadf15ce6ebf72a97bcd919a7d7cf0da0fd9107a9f78b03cee7f9019aa2d30185fedd71dae725f3cd24e99f16defb0aab9506b2dd03b98773000601ce01811ff31e0ccd06001a01ce01eb0101000015020700060101011701300e0101030203170a0a05170218000000050303021810201003310101010c010902021227000a02b3010cd32cbd0986018dbee1d4bf40a8958f9126cba6a2d70ceeb7b69d0af59db9a709bdc696c903d1df938d0394c287c30297b98bbb34000501960150f3cea72aabc7c71688a0ff0bc7afe106869cc11400050196019aec8d7290f92685d324e99f16e9e50ab08b06b2dd03bad91800060196019f1ff31c0cd306001a019601e50100050196010cd52cbf0986018dd591b08940b2aae7a726d1b3a4b10cf0bbe1bb0af6fab0e109bf8688af03d2a8e5cb03958282e50297e5a3ad01a7e5eeeb5180b3e12ab2a0c1168bdfc90bc999d7068796f70386c0ed019b84cb72a2ff268bd524e99f16edb30ab1dd06b2dd03bb9f01dfa574fb3fa91ff31c0cd50c9f0ad10983038101e701a5694d372321150f0b07050301130ce30101019300250101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_01Block5 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1567,1,false⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1361component_01Block4 (.nil))
      21 84 0xd9b020005060191020100000d8d0700050601fd0100050601f90100050601f30100050601f10100050601ed020100000ce702100102071701210f080d270c0b0a030110050200000ce502012100270101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_01Block6 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,false⟩],1569,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1361component_01Block2 (.cons rankEight1155Head1361component_01Block1 (.cons rankEight1155Head1361component_01Block3 (.nil))))
      21 138 0xd8d020100000d890800050601f90100050601f50100050601ef01000b5b01e90100050601e301000672012678010d8102171417201201020219081f010601010110050cff1700052901f10100050601ed0100052301e7020102021a010f090d1804020203170128070212050ce5020300000ce51e00050601e1020100000cdb02010900250101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_01Block7 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1559,1,true⟩],1561,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      24 1913 0xc9f2c8109860a94c4dbc1c107b9dd87b08503b1c1c995eb02848ddf8d8d01889fca99933df78ab9fd25949fefcb0cb1b5a5990ac1b9b9db0996c987ed03c0bde8c90387c382cf028d8bbedf01a7e5eeeb59d994f528e2dafb18bb9cfd0ce895a3078f97a903bfa8db01958dc9018295cf6ebbdd24e99f24d197168bf90a85b706b2dd03acbd0187000601e0019b1ff3210c9f06001a01e001a7010100001807041702145f0e0501020201010202100000000a0201180c07057219040a0f18100306102a000b04bc01a32c8509860a97edd3aabd07bc94d6daf103b2cf9be3bf0284e2ddbbd90188cc8cb1c73e8ba8c58925a0b1f69f0cb5bba7b50ac4f187ef0999c8ebb903c1d0ada50388c2f993028de3b4e301a89cd8bf59f6bca128f0848f18c39c890cecad970791c18503c0baef0195bea50182c0936edfe924f5a324d1971693950a88db06b2dd03adc90185000601ac01af1ff3210ca306001a01ac01a301000601ac01ab2c8d098607c183f5b0c903b4eac0fee702868cda98f10189a590e2af3eb3e4dba125b8d683c70cbdc7abed0acbe0a497099fc8b2d103c3f5b6dd038ac2e69b028f93a0eb01a98aabe75ab18af9298ad6b718d39aa10cf4dcff079694bd03c2df9701969fdd0183959b6fa881258dab24d19716a1cd0a8fa306b2dd03afe17f000601ac01d71ff3200cab06001a01ac0199010006038a01af2c91098607c3bbc4dbb503b5f893ccbb0286e1d8c7bd0189d1d2fae33ec882e6ad25c4e88a9b0cc1cdae890acf97f2ab09a2c8969d03c587fbb9038bc2dcdf028feb96ef01a9c195bb5aceb2a52997ffcb18db99ad0cf8f4f30798be9903c3f1ab0196d0b90183bfdf6fcc8d2599af24d19716a8e90a92c706b2dd03b0ed7f000501de013deb1ff3200caf07001a01de019501010000220114110c2901020101010123140503040612000000150502030102140105182b04102f02030501122e000a0ab5010cbd2c9f098607cbfe9ab1af03b9e7f4dca102898b92eac7018aedbad0993f8eec8d9725efa7a1c10ccfe2b5eb0adb9ac3f109ad87b2e703c988ebfb038f82bbcd02929ef3fd01ab8187a15bb4fbff29c6cfd118f796970d87c8c907a0d09b03c7f0f10197fafb0184d4cd70cab725c3bd24d19716c28b0a9e8506b2dd03b4d70180000601ac01b11ff3200cbd06001a01ac018501010000000cc12ca3098607ceb5e9dc9b03baf5c7a9f50289e0919993018b99fce8cd3fa38a98a325fbb9a8950cd3e8b8870aded2928509b08796b303ca9bb0d7039082b2910292f6ea8101abb7f0f55bd2a3ab29d3f8e518ff95a30d8be0bd07a2f9f703c983850198abd70184ff9170eec325cfc124d19716c9a70aa1a906b2dd03b5e30186000601a901c51ff3200cc106001901a9010d81010100000cfb02000cc72ca9098603bcca839eb3028adfcedf85018bdce08d9b3fc1b7a8f5268dd4b2930cd9f1bbb10ae3e5c7a309b4c6ebe503cbf797e10391c2a3f70293fadb8701ac8a8fb35bfe9ead29e7f6c3198b93f50d9284ab07a6b8c103cadea30198f4e10185bef771a4d525e1c724d19716d4910aa69f7e000501ad01b501000601ad01e31ff31f0cc706001a01ad01fa01020000010700810cf902000cc92cab098603bd90ecc59d028b8a8df6ab018bf38199b53fcbc6aebb2693ddb5bd0cdbf4bcbf0ae5c1aead09b686ddcb03ccc0ba8f0392829f990294a6d68901aca5c49d5c8cf28329eecb8d198f93bb0d9490a507a7cdaf03cba7ad01998d8f0185d49971b6db25e7c924d19716d7df0aa7f106b2dd03b7fb0187000501a9013eed1ff31f0cc907001a01a901f801000501a901f502000ccd2caf098603be9ebf92f1028bdf8ca4f7018c9fc3b1e93fdfe4b9c7269fefbc910cdffabedb0ae8f8fcc109b986c19703cdd2feeb03938295dd0294fecc8d01acdcadf15caa99af29fbf4a1199792c70d98a89907a9f78b03ccb9c10199bdeb0185fedd71dae725f3cd24d19716defb0aab9506b2dd03b9877d0006019f01811ff31f0ccd06001a019f01f4010005019f01ef02000cd32cb50986028cdec9eae9018ce2a6d6b73ffe91ca9926b28ac68f0ce683c2850aee8cb1df09bdc696c903cfaee5f50394c287c3029682bd933d0005019f0150f3cea72a8ff1ff1688a0ff0bc7afe10682a2c9140006019f0186f57290f92685d324d19716e9e50ab08b06b2dd03bad9170006019f019f1ff31d0cd306001a019f01ee010005019f01ed02000cd52cb70986028d8989828f018cf8c7e2d14088a0cfdf26b893c9b90ce886c3930aefe898e909bf8688af03cff888a303958282e50296aeb8953d000601990180b3e12a96c6c9168bdfc90bc999d706839caf1300060199019fa372a2ff268bd524d19716edb30ab1dd06b2dd03bb9f170006019901a91ff31d0cd506001a019901ec010200000ce702000cdb2cbd0986018dbbab879f40a6cde0b126caaed3b70cee8fc6bd0af4fbce8709c3c5dde103d1d3efad0396c1f4cb0297b2a99b01a6f89bc351a6e48f2aaac4a716969ba70bced7b9068689e10384c1d5019ae8ad72d991269ddb24d19716f89d0ab6d306b2dd03bcf101dfa574fb3fc71ff31c0cdb0c970ad10983038101e701a5694d372321150f0b07050301130ce60102019c002d0101000100
      (by decide) ⟨780, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1361component_01Block8 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1559,1,false⟩],1561,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1361component_01Block7 (.nil))
      25 119 0xda90200051f01a502050602024404020101a1070b0a010101011014000528019b010005060197020100000d870224151209180c0501010201010c0d1d070506010114050200000d832300050601fd0100050601f90100050601f50100050601ef0100050601ed020100000ce7020109002f0101000100
      (by decide) ⟨780, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_01Block9 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,false⟩,⟨1559,1,false⟩],1561,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1361component_01Block8 (.nil))
      25 141 0xda90200052401a50201020405010117010d0b1858190103020118181106021619000526019b010005060197020100000d87020404321801580f0b031b170a06020301020212050200000d832100050601fd0100051f01fb020e051f0d17010b140301182808010e050cf9020300000cf71a00050601ef0100050601ed020100000ce7020109002f0101000100
      (by decide) ⟨780, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_01Block10 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1553,1,true⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      26 2075 0x505ee01b902000c972bf309860a88f5b8928f07b19ab1da8b03add1e886850281e4a4ea83018783e2c3dd3db0a1939324e9e0d8a50ca3a09db70ab5b6e8950990c9c0d503bcbcf8870385c395c7028ad7e1d101a6f89bc358f2cb9b28b48af5189fa0930cd9c1cd078ac3f103bba9950193e3870181c0c76df3c524d19724bf9115fdc109feef06b2dd03aaa50189000501b5013cf31ff3210c9707001a01b501b801000501b501af02000c9f2bfb09860a8fc4858ed707b6879dacf303afec81da9d02838dcde9ab0187dcbb86b53dd8c9b1bb2581f8eabd0caba8a3bf0abca2d3ad0996c987ed03bee0f18f0387c382cf028c86f78901a7e5eeeb59acfd8328ced08d18af96bb0ce1eda5078f97a903bdccad0194c48f018295cf6ebbdd24e99f24bf91168bf90a85b706b2dd03acbd0189000601b5019b1ff3210c9f06001a01b501ae01000504b301ab02000ca32bff09860a92ebabccfb07b8bdd396a703b0f98ec4a90283e2a2a8ff018888e7a7e13decddc0cf258e84f3c90cafaca6c30abfd8c8f90999c8ebb903bff2edd30388c2f993028cdec1e501a89cd8bf59ca95f728dbf2d918b791cf0ce683910791c18503beddf90194f4d30182c0936edfe924f5a324bf911693950a88db06b2dd03adc90189000601cb01af1ff3210ca306001a01cb01aa01020000160114052d0f050202030c0309310e14000707a4010da102000cab2c8709860a99b9f8c9c307bdaabee98f03b393a898c102858bcba8a70188e1bfeab93e9585def725a69d85e10cb7b4accb0ac6c4b491099fc8b2d103c296e6db038ac2e69b028e8dd79d01a98aabe75a84c7df28f6b7f118c787f70ceeaee9079694bd03c181910195d5db0183959b6fa881258dab24bf9116a1cd0a8fa306b2dd03afe1018a000601b301d71ff3210cab06001a01b301a001020000010700810d9d02000caf2c8b098607bfe0f4d2c303b4a0b582cd0285e09fe7fb01898dec8be53ea999ee8b25b2a98eed0cbbb8afcf0ac9faa9dd09a2c8969d03c3a8e39f038bc2dcdf028ee5a1f901a9c195bb5aa1e0d32983dabd18cf838b0cf2c4d50798be9903c292dd0196869f0183bfdf6fcc8d2599af24bf9116a8e90a92c706b2dd03b0ed018d000501af013deb1ff3200caf07001a01af019c01000501af018d02000cbd2c99098607c89fb183b903b88ea1f5f7028888c7c6e1018aa98780bf3eefe0a39125dcd3aed70cc9c6ba9d0ad5f785a709ad87b2e703c7a7d78d038f82bbcd029197e7bb01ab8187a15b87f7e929b293c718eaf2910d81918f07a0d09b03c690a70197b08d0184d4cd70cab725c3bd24bf9116c28b0a9e8506b2dd03b4d70183000601af01b11ff3200cbd06001a01af018c010200000d8902000cc12c9d098607cad5e6eced03b99baee0830288dd9c86b5018ad5b3a1eb3f83f4b2a525e8dfb7e30ccdcabda10ad9acfaf309b08796b303c8b9d3d1039082b2910291efb29701abb7f0f55ba590dd29bfb69318f2eda50d85a6fb07a2f9f703c7a1f30197e0d10184ff9170eec325cfc124bf9116c9a70aa1a906b2dd03b5e30189000601a601c51ff3200cc106001a01a6018801000507f8010cc72ca3098603baef81ff950289dc9ae5f3018b97f5d3ed3fa292c98325faf1c5b50cd3d0c1e70adebdeba509b4c6ebe503ca94ceb70391c2a3f70292f2e2a101ac8a8fb35bd0f68b29d3aa8518fee6830d8bc7dd07a6b8c103c8fca50198a9b70185bef771a4d525e1c724bf9116d4910aa69f74000501e001b501000601e001e31ff31f0cc706001901e0010d81010100000b03010401010101182e01021305180f04050f041a00061a010d06031c0118090f150201171403020a0202020305011617000a069f010cc92ca5098603bbb5c8b49b028a86c585dd018bae8be4c33fac9cd0cd2680f7c9fb0cd5d2c3a90ae098e68b09b686ddcb03caddccd90392829f9902939ec7cf01aca5c49d5bdfc2c529d9fbab1982e3cd0d8dd2d307a7cdaf03c9c58b0198c1d90185d49971b6db25e7c924bf9116d7df0aa7f106b2dd03b7fb7a000501a2013eed1ff31f0cc907001a01a201ff01000601a201cd2ca9098603bcc2d59ea7028adb99c5b1018bdab885ef3fc0b0dfe1268d83d3870cd9d6c6ad0ae3cedbd709b986c19703cbefc99d03938295dd0293f692ab3f0006019c01cd9df929e79df715fde5a10bc1f1ff05fcbb91130005019c0198f29d71dae725f3cd24bf9116defb0aab9506b2dd03b987180006019c01811ff31e0ccd06001a019c01fb010005019c010cd32caf0986028bda98a4ef018c9cfab7f13fdecef6bf269f95e0d90cdfdccaf30ae8dfcc8909bdc696c903cdcac4830394c287c30294f9c2b53a0005019b0150f3cea729fb91e91688a0ff0bc7afe105ffa78f140006019b01bb837290f92685d324bf9116e9e50ab08b06b2dd03bad9170006019b019f1ff31d0cd306001a019b01f501010000000b2cb10986028c84c2c4d9018cb390c8c73fe8d8fe8926a59be59f0ce1deccb50aeabac6ef09bf8688af03ce93c2a503958282e50295a5a7e33f000601990180b3e12a81e38f168bdfc90bc999d70680a0b913000501990199d3a572a2ff268bd524bf9116edb30ab1dd06b2dd03bb9f180006019901a91ff31d0cd506001a019901f3010100000ced02000cdb2cb70986018cf5d2fac94086f794e726b7adf2f10ce7e4d0fb0aefcbb7a109c3c5dde103cfeebd8b0396c1f4cb0296a8d7ed01a6a5fd8551a6e48f2a95d78116969ba70bced7b906838cb7038382a3019a9c8b72d991269ddb24bf9116f89d0ab6d306b2dd03bcf101dfa574fb3fc71ff31c0cdb0c910ad10983038101e701a5694d372321150f0b07050301130cec0102019c00310101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_01Block11 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1553,1,false⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1361component_01Block10 (.nil))
      27 123 0xdb90200050601b10100050601ab0100051d01a3022111150c2802073a0c0101010c050da1020300000d9d18000506018d010005060189010005060183020100000d81020802010124050601186b090101011f151301010114050200000cfd2300050601f70100050601f5020100000ced02010900330101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_01Block12 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,false⟩,⟨1553,1,false⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1361component_01Block11 (.nil))
      27 144 0xdbb020e03302b020201171402030803020301070112050db91900052501b10100050601ab0100051f01a30208020707150316082a300f0108010e050da1020300000d9d1a000506018f010005060189010005060183020100000d81020205010138080701580c0d1f170a080810050200000cfd1f00050601f70100050601f5020100000cef02010900330101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_01Block13 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1549,1,true⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      26 2144 0xc972bef09860a85ccc0a99307aee2e2af9f03acc495b8b102818fa6bbb70186d7a0aba93d9c83888724ddced1d10c9f9a9b9b0ab1ff9a810990c9c0d503bbaab3ab0385c395c70289ffebcd01a6f89bc358d5a3ef28a6e1e11897a1870cd5a9d9078ac3f103ba97810193b2ab0181c0c76df3c524d19724b38d15fdc109feef06b2dd03aaa50187000501b2013cf31ff3210c9707001a01b201bd01000601b2019f2bf709860a8c98f697bb07b3ce81aae703aeddd287e90282b897d1bf0187afdbcfa13dc49e818f24f5dee7890ca79fcd830ab8e8e4b90996c987ed03bdcdcc930387c382cf028baec7a501a7e5eeeb598fc2b728c19e9918a7928f0cddd2d1078f97a903bcb9b901949393018295cf6ebbdd24e99f24b38d168bf90a85b706b2dd03acbd0185000601b2019b1ff3210c9f06001a01b201b301000601b201a32bfb09860a8fbf918ecf07b683d0e8cb03afeab0afc502838cd09cc30187dbf9a19d3dd8abbdd32581e6f1e50caba2a5f70abc9dc9d50999c8ebb903bedf98c70388c2f993028c85f59101a89cd8bf59acd1db28cebcb518af8ad30ce1e78d0791c18503bdcad50194c3c70182c0936edfe924f5a324b38d1693950a88db06b2dd03adc90185000601b201af1ff3210ca306001a01b201af010006039401ab2c8309860a968bc6fcf707baeeefe49303b283ecfefd0284b5c1b2cb0188b4b4c5953e80c6b6db2599f7879d0cb3a7d7df0ac387948d099fc8b2d103c182b1af038ac2e69b028db4d0e901a98aabe759e6f0a328e8f8ed18befbdb0cea9085079694bd03bfed8d0195a4af0183959b6fa881258dab24b38d16a1cd0a8fa306b2dd03afe10185000601e201d71ff3210cab06001a01e201a5010100000c0102010102191701186b0a0101013011041700061801090c01011918280201020201180313010d0902021415000b079701af2c87098607bda4bfa1f703b390cba6d9028589f9fdcf0188e0d297913e94d3f39f25a5ff91f90cb7aab0d30ac6bbf9a909a2c8969d03c293fde3038bc2dcdf028e8bfed501a9c195bb5a83ffc728f6978918c6f49f0ceea4c10798be9903c0fea90195d4e30183bfdf6fcc8d2599af24b38d16a8e90a92c706b2dd03b0ed7f000501ac013deb1ff3200caf07001a01ac01a101000608e301bd2c95098607c5e095ba9503b6fd95b1db0287b1c0849d0189fbb9f6833edb83878d25d09bb7bb0cc5b3e7e90ad2b4dbcb09ad87b2e703c691c999038f82bbcd0290bddf8f01ab8187a15ae9f58529a4c0eb18e2da8d0cfcec9307a0d09b03c4facb0196fe990184d4cd70cab725c3bd24b38d16c28b0a9e8506b2dd03b4d77f000601af01b11ff3200cbd06001a01af0191010100000d8d02000cc12c99098607c895e4f7f903b889f3d9b7028885f8cfa1018aa7d7c7ff3eef90c3d125dca3c2970cc9b6c0dd0ad5e9c0e709b08796b303c7a395cd039082b2910291958cfb01abb7f0f55b8784a929b1df8718ead2d10d8180cf07a2f9f703c68be70197aecd0184ff9170eec325cfc124b38d16c9a70aa1a906b2dd03b5e30189000601af01c51ff3200cc106001a01af018c010200000d8702000cc72c9f098607cbe69c94cf03b9dd819581028984cdbfe7018aea8482f93f8da4deb725eeafd2a10ccfbac68b0adaf8d8d109b4c6ebe503c8fdc89b0391c2a3f702929891dd01ac8a8fb35bb2db9f29c5ccb118f6c7b70d879fa907a6b8c103c7e5d10197f79b0185bef771a4d525e1c724b38d16d4910aa69f0183000501a901b501000601a901e31ff3200cc706001a01a9018601020000010700810d8502000cc92ca1098603baa3b0a8ef0289aee9e5a9018b8092ebf73f97abbcd925f4b3d7cf0cd1bbf2c50adcd38b9f09b686ddcb03c9c6aeb50392829f990292c3e8d34d000601da01b3d38529cc9bbf15f6e88d0bbe9e9305f8cd8913000601da018fb571b6db25e7c924b38d16d7df0aa7f106b2dd03b7fb17000501da013eed1ff31e0cc907001901da010d8401020000170b0101183e01041d0f0402030c010101020101011b000501c8011a0000000f060318030f01020219180a02010b13000d01d601cd2ca5098603bbb08ed0cb028a83a2b0ad018bacb0bdf33fabb8f99d2680bbe2ab0cd5becbb90ae087f0bb09b986c19703cad7fae903938295dd02939b96bf3f000601d601cd9df929d9b9db15fde5a10bc1f1ff05fabf8d13000501d60198bfe971dae725f3cd24b38d16defb0aab9506b2dd03b98718000601d601811ff31e0ccd06001a01d601ff010100001a010401010101014812010301011311091403010301160000000e0203030229132101012e02011602011030000a03e7010cd32cab098603bd839c8c95028b81f7a0f3018beedcf8ed3fc9cd94832692c7f2b50cdbc2d0e70ae59788a509bdc696c903ccb2adb70394c287c302949e9ba140000501a20150f3cea729eda7851688a0ff0bc7afe105fdaa9314000601a20188b77290f92685d324b38d16e9e50ab08b06b2dd03bad917000601a2019f1ff31e0cd306001a01a201f901000601a201d52cad098603bdc9cba083028bac93c6b5018c84ebe1eb3fd3d3f2a52698cbf7e30cddc3fda10ae6f1baf309bf8688af03ccfb93d103958282e50294c9f2973f0006019c0180b3e129f3f693168bdfc90bc999d705fea395130006019c01a0d172a2ff268bd524b38d16edb30ab1dd06b2dd03bb9f170006019c01a91ff31e0cd506001a019c01f7010005019c010cdb2cb30986028caae8b6fb018cc7989ce53ff1e88d8b26aad887ed0ce3c882cf0aec80d2dd09c3c5dde103ced5c69f0396c1f4cb0295ccf6f901a5ef93b151a6e48f2a87e3bd16969ba70bced7b906818e9b038282d70199e99f72d991269ddb24b38d16f89d0ab6d306b2dd03bcf101dfa574fb3fc71ff31d0cdb0c8d0ad10983038101e701a5694d372321150f0b07050301130cf10101019900310101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_01Block14 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1549,1,false⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1361component_01Block13 (.nil))
      29 381 0xdc7020611194201010101011201041801120810050dc5020300000dbf1d00050601b50100050601b10100050601a70100051e01a3021d07110402420202031728020103020210050200000d9319000506018f010005060187010005060185020100000d81021107181824060202010118060b0303010d080301141d00051601fb0201020118240c0b1e1e060c0202040e050200000cf9020100000cf302011f002e01010801d501060102010118306f0301030101192d0101021213000701ba010dc502000c912be909860a80d397f6b507ab92ab92c903aaf187fce7028090d1caf1018694f3f0af3cfdeeeda124cbc2c1c70c999695ed0aacf08297098c89eba303b9d080dd038483a3e10288fce6eb01a6a5fd8558a9ccf92892f4b7188baca10ccf8aff078785a703b8bd970192e9dd018180e16dbdb324bf9124b38d15f2d709f9f906b2dd03a8d301dfa574fb3cd51ff3210c910c8d0ad10983038101e701a5694d372321150f0b07050301130dc4010201b300070101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_01Block15 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,false⟩,⟨1549,1,false⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1361component_01Block14 (.nil))
      29 180 0xdc7020d010304010119101e0f09010118060f0315030114050dc5020300000dbf2100050601b50100050601b10100050601a70100052001a3020f0103040e0d3b020405022d130402010113000652010d9302000506018f010005060187010005060185020100000d810204040101191825020202021b11060a020203010202010102182100051a01fb020202010131116e01090402100801210b040112050200000cf9020100000cf302012300370101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1361component_01Block16 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1543,1,true⟩],1553,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      27 2319 0x10700810dcd02000c912be3098609fbd89e98ff07a7c0dab4bb03a99db4ddd501ff91d2ebb30185d2b1bead3cdfd0d6c324b9b0b3f50c939091a70aa7df91e5098c89eba303b7f585f7038483a3e10287f9b6e101a6a5fd8557fde7cb27ff80c517ffb3c30cc8ea9d078785a703b6e2e50192a0f7018180e16dbdb324bf9124a18715f2d709f9f906b2dd03a8d3018e000601e801d51ff3210c9106001a01e801cc010200007302010101180e0604131601030101011817010c09041600000018130d100c0303030101011419020d0902021232000b01de01972be909860a80cf8ccbd907ab8fabaefd03aaefd9c3f302808fe8f5c5018694bd86db3cfdd5f7b524cbb3c7d30c999197f10aacebe4e30990c9c0d503b9cecca10385c395c70288fbfac701a6f89bc358a9a8ed2892e483188ba2b50ccf85eb078ac3f103b8bbe30192e9a10181c0c76df3c524d19724a18715fdc109feef06b2dd03aaa50185000501de013cf31ff3210c9707001a01de01c50101000015041b2d1903012b050a0b010112000503a7011509010202270a0e0a460101150102011011000b0393019f2bf109860a87989fe4d107aff897a7d503ad888acc9b0281b886addd0186ecccbcc33da5dcf8cd24e3b7e1fb0ca192cba90ab3d1fe8b0996c987ed03bbf0d4d90387c382cf028aa9ffcf01a7e5eeeb58e3aac528ad93ab189b8bcd0cd7aad3078f97a903badd8b0193c9d9018295cf6ebbdd24e99f24a187168bf90a85b706b2dd03acbd0185000601b5019b1ff3210c9f06001a01b501bb010005039301b702000ca32bf509860a8abce9b18d07b2accda48103ae94a390af02828c9589e9018798d497b73db9e0b99924efb9ef8f0ca593a5850ab7858adf0999c8ebb903bd81d8f50388c2f993028b81829301a89cd8bf5980abb128baaaff18a380990cdbbd870791c18503bbeddf0193f9f50182c0936edfe924f5a324a1871693950a88db06b2dd03adc90189000601de01af1ff3210ca306001a01de01b6010200001703010101150439050104020318121f1000000010060322220101010118180c0b020e28000a0daf010cab2bfd09860a9185fcca8507b795b99cd903b0acd498d70283b4b2c2810187f0e3cd9f3de1e7bab12587be89b70cad94d8bd0abdeba487099fc8b2d103bfa3e1ad038ac2e69b028caf879b01a98aabe759baad8928d4daa718b2e9b10ce3e1ef079694bd03be8f870194daad0183959b6fa881258dab24a18716a1cd0a8fa306b2dd03afe10186000601b501d71ff3210cab06001a01b501ad01000506e001a902000caf2c8109860a94aac696c107b9c9ef998503b1b8ecdceb028488c19e8d01889ceba8933df5eafafd2593c096cb0cb195b2990ac19eb0db09a2c8969d03c0b4e5c9038bc2dcdf028d8689df01a9c195bb59d7adf528e1f1fb18baddfd0ce7f4a30798be9903bf9fdb01958ac90183bfdf6fcc8d2599af24a18716a8e90a92c706b2dd03b0ed0189000501af013deb1ff3210caf07001a01af01a801000506d0019902000cbd2c8f098607c281ac8c9f03b5a3c2cbb10286aef4e0b70189b786a6a93ebbf79d8725bdc7c4d10cbf97ec9b0acd919d8109ad87b2e703c4b0b4ab038f82bbcd028fb6d2cd01ab8187a15abcf0ef299084e118d6b6870cf6b4d907a0d09b03c39a810196b3ab0184d4cd70cab725c3bd24a18716c28b0a9e8506b2dd03b4d70183000601ac01b11ff3200cbd06001a01ac01980100050992010cc12c93098607c4b5e288cb03b6afdb8fc502878383bcc30189e38e819d3ecffaddd325c9c9d1e50cc398c5f70ad0c4a9d509b08796b303c5c1b8c7039082b29102908dd59101abb7f0f55ad9f1db299d9cb518deaad30cfac78d07a2f9f703c4aad50196e3c70184ff9170eec325cfc124a18716c9a70aa1a906b2dd03b5e30180000601a801c51ff3200cc106001a01a8019301000601a801c72c99098607c884b3838d03b881fff5e302888199c6d5018aa599c9cb3eedfffec525dbcce5c30cc999ccc10ad5d0fcd309b4c6ebe503c79afef10391c2a3f702919098f745000601a801a6edcb29b0fff315f3a9c30bbcb49d05f4dbb513000601a801abf171a4d525e1c724a18716d4910aa69f11000501a801b501000601a801e31ff31f0cc706001a01a8018d01010000000cc92c9b098607c99ece81a303b8c88c97ed0288aba0f4db018abb9db7853ef881deeb25e1cdec8d0ccb99f9af0ad7aac2fd09b686ddcb03c7e3c0ff0392829f990291bbda994c000601a501b3d38529b7cbdd15f6e88d0bbe9e9305f5d3fb13000601a501c3ff71b6db25e7c924a18716d7df0aa7f106b2dd03b7fb17000501a5013eed1ff31f0cc907001a01a5018b010100000d8702000ccd2c9f098603b9d4a4dc810288ffafd0e7018ae7a591f93f8c859fb725edcff9a10ccf9ad38b0adaddcfd109b986c19703c8f4c59b03938295dd029292dcdd49000601a501cd9df929c4e3b115fde5a10bc1f1ff05f7c58713000501a50197f49b71dae725f3cd24a18716defb0aab9506b2dd03b98718000601a501811ff31e0ccd06001a01a50186010200000d8102000cd32ca5098603bba6c9c29f0289fdc5daf9018ba9b0daa73faa8ac0a925ffd38cff0cd59bd9d50adfeaa2cf09bdc696c903cace8bc50394c287c3029395a0c349000501a90150f3cea729d8c6ef1688a0ff0bc7afe105faaed914000601a901bcc57290f92685d324a18716e9e50ab08b06b2dd03bad917000601a9019f1ff31e0cd306001901a9010d8002000901a901ff02000cd52ca7098603bbecd5e4a9028aa7cd88ff018bbfb4c7e13fb48ca0cf2685d493c90cd79c86c30ae1c3e8f909bf8688af03cb96cdd303958282e50293c0e1e543000601a30180b3e129df92d9168bdfc90bc999d705fba79f13000501a30198d4d372a2ff268bd524a18716edb30ab1dd06b2dd03bb9f18000601a301a91ff31e0cd506001a01a301fe01020000010700810cf902000cdb2cad0986028ba5e39391018c81c0908f3fd291c1c12697d7a7a70cdd9d8d8d0ae6d0bbf709c3c5dde103ccf093fd0396c1f4cb0294c3a5cb01a59cf4f351a6e48f29f2f69716969ba70bced7b905fe90f10380c3a501999cfd72d991269ddb24a18716f89d0ab6d306b2dd03bcf101dfa574fb3fc71ff31d0cdb0c870ad10983038101e701a5694d372321150f0b07050301130cf8010201a600330101000100
      (by decide) ⟨776, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_01Block17 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1543,1,false⟩],1545,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1361component_01Block16 (.nil))
      31 328 0xdd30200050601cd0100053601c7021d1c192b0601110711110404010201031200061801bd02100302060115032a17370e0602010101101300051801b70100051801af0204014301066e030746030a050200000da913000506019901000506019501000506018f01000506018d010005060189020100000d810700050601ff020100000cf9020109003101010a01b9010c8d2bdf098609f8b3d4ccc307a58ca4b88f03a8919c99c101febdc48fa70185a6a9e3b93ccbcd95f724adaea6e10c8f8fb7cb0aa4ac859109898a87d703b6e481db038383ad9d0287a2b49d01a5ef93b157e0e6df27f1e8f117f7bef70cc4d7e90784dbcb03b5d2910191f0db0180d69d6d99a724b38d24a18715ebbb09f6d506b2dd03a7c701dfa574fb3cc11ff3210c8d0c870ad10983038101e701a5694d372321150f0b07050301130dd1010101af00090101000100
      (by decide) ⟨772, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_01Block18 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,false⟩,⟨1543,1,false⟩],1545,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1361component_01Block17 (.nil))
      31 163 0xdd30200054d01cf02050b12050e040202020141080c050dcd020300000dc7020f04044b0a03040402010d1e0510082800071801bd0207010e2218060f031818050506050301101300051c01b90100051c01af0215030129370716170307060404040e050200000da917000506019901000506019501000506018f01000506018d010005060189020100000d830700050601ff020100000cf9020109003b0101000100
      (by decide) ⟨772, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_01Block19 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1531,1,true⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 2429 0xddd02000c912bd7098615e0d8aae8dd09f1e2aade9307a09db8f89f03a5f68e9fb101fd93d5acb70184cdacdaa93ca394a98724958c98d10c8784889b0a9dbdb181098c89eba303b4bf90ab038483a3e10285f2d6cd01a6a5fd8557a69cef27d798e117e7c2870cbca8d9078785a703b3ae8101918fab018180e16dbdb324bf9123fcfb15f2d709f9f906b2dd03a8d30190000601b501d51ff3220c9106001a01b501dc01000501b501d502000c972bdd098609f6d4a590e507a3e8bdaeb903a7c6e1daf701fe90ede9e101858ef6bdbf3cc0fbd69124a6fdb3d70c8cff919d0aa2c4faa70990c9c0d503b696fe8d0385c395c70286f498bb01a6f89bc357d1b2e927eae8c717f3a5910cc2be8f078ac3f103b585a70191d78d0181c0c76df3c524d19723fcfb15fdc109feef06b2dd03aaa50189000501b5013cf31ff3210c9707001a01b501d40100050ead01cb02000c9f2be5098609fd96f2fefd07a8ccc3a1b103a9dcfbd4ff01ffb7e3e6990185e6ae97873ce8dae7c924bee9d7df0c94f8c7f50aa9a4b1af0996c987ed03b8b6e5e50387c382cf0288a0f0a301a7e5eeeb588afae12884fdcf1882fec90ccadad7078f97a903b7a4af0192b6e5018295cf6ebbdd24e99f23fcfb168bf90a85b706b2dd03acbd0189000601e6019b1ff3210c9f06001a01e601ca01020000220701030201181817010e0a2d03020f0201010414000000021e00050101015404030102191004031506120d000b01ec01a32be909860a80b899f68907aafec69aed03aae888d28302808b9ee4b50186928a83eb3cfccab0a524cadfe9e30c98f5a3a10aacd48cf30999c8ebb903b9c6d9d10388c2f9930288f79c9701a89cd8bf58a7dedd28928893188aeba50ccee8fb0791c18503b8b3f30192e6d10182c0936edfe924f5a323fcfb1693950a88db06b2dd03adc90185000601ec01af1ff3210ca306001a01ec01c5010100000e04050301031818181503181304010c010101020201010418000000750201160e0c181701260a0c01040102010101021436000a0ec5010cab2bf109860a86fae7e4a107afe2cc8de503acfea2cc8b0281b294e0ed0186e9c1ddb33da4a9c1dd24e2cc8deb0ca0eed9f90ab3b3c3fb099fc8b2d103bbe6c1a9038ac2e69b028aa3f3ff01a98aabe758e1a6d528ac9d9b189ac4dd0cd785c3079694bd03bad2fb0193c6a90183959b6fa881258dab23fcfb16a1cd0a8fa306b2dd03afe10186000601b201d71ff3210cab06001a01b201bb01000601b201af2bf509860a8a9c8edbad07b294cf87a103ae89afc98f028285cfdf890187959dca973db8998ab924eec29fef0ca4ebb5a50ab6e39fbf09a2c8969d03bcf6b595038bc2dcdf028afa9ff301a9c195bb58fe8ad128b9a7df18a2b1b90cdb93e70798be9903bbe2bf0193f6950183bfdf6fcc8d2599af23fcfb16a8e90a92c706b2dd03b0ed0185000501a8013deb1ff3210caf07001a01a801b701000603ff01bd2c83098607bac3d9b0b303b1f09cfedd0284a9de98eb0188ae9f86f53dfddfc8fb25989fdefd0cb2dff4ff0ac2ca9fed09ad87b2e703c0ee8acf038f82bbcd028da8b9c945000501af014fe6f2a928e78ccd15e1f0d10bb3a2cf05ea948b14000601af019dcf70cab725c3bd23fcfb16c28b0a9e8506b2dd03b4d717000601af01b11ff31f0cbd06001a01af01a701010000010700810da302000cc12c87098607bcf5dca9ef03b2fba9fbe10284fd9997870188d9faf3d93e91cf91d725a495f1810cb6dcd0ab0ac5f9fbb109b08796b303c1fdfebb039082b291028dfee5bd53000601a80180bd9d28f4979115e8ede50bb6f6bb05ec83a713000501a80195cdbb70eec325cfc123fcfb16c9a70aa1a906b2dd03b5e318000601a801c51ff31f0cc106001a01a801a201000607e701c72c8d098607c0c0e0e08903b4cbfdb7a70285fab1d4b101899bc4d6ef3eafb6bee125b6878c870cbcd7d9ad0acb81c4d709b4c6ebe503c3d5ec9d0391c2a3f7028f80a7ab45000601a801a6edcb2987e6f715f3a9c30bbcb49d05eeea9113000601a801959d71a4d525e1c723fcfb16d4910aa69f11000501a801b501000601a801e31ff31f0cc706001a01a8019b01000601a801c92c8f098607c1d9e29ce703b591c3f5e90286a48f93bf0189b1b2cda13eb9aea38f25bc8295890cbed687830accd9b2b909b686ddcb03c49de6930392829f99028fabbda545000601a801b3d385298eac9915f6e88d0bbe9e9305efe1df13000601a801ad9371b6db25e7c923fcfb16d7df0aa7f106b2dd03b7fb17000501a8013eed1ff31f0cc907001a01a8019901000506b3010ccd2c93098607c48be596a303b69cd0f2ed0286f7ca91db0189dd8eba853ecd9debeb25c7f8a78d0cc2d2e2af0ad0898dfd09b986c19703c5add9ff03938295dd029081e99946000601a501cd9df9299bb6dd15fde5a10bc1f1ff05f1d0fb13000501a50196dcff71dae725f3cd23fcfb16defb0aab9506b2dd03b98718000601a501811ff31f0ccd06001a01a50195010100000d8f02000cd32c99098603b7eda4aeb30287f4e2cf85018a9ed89d9b3eeb8598f525d9e9c2930cc8cdebb10ad590d7a309bdc696c903c785c7e10394c287c3029183ab8749000501a50150f3cea729af86c31688a0ff0bc7afe105f4b7e514000601a501a4e17290f92685d323fcfb16e9e50ab08b06b2dd03bad917000601a5019f1ff31e0cd306001a01a5018e01000501a5018d02000cd52c9b098603b8b2eaecf502889ec08e93018ab4c693cd3ef4fcfda325dfe4cb950ccacc99870ad6e8c58509bf8688af03c7cdc1d703958282e50291aec18143000601a50180b3e129b5cbe5168bdfc90bc999d705f5afb313000501a50197bcd772a2ff268bd523fcfb16edb30ab1dd06b2dd03bb9f18000601a501a91ff31e0cd506001a01a5018c010200000d8702000cdb2ca1098603ba83bea8bb02899bd8cbbd018af68ff6e33f92e4aaad25f1d5e69b0cd0c7a2890adbf08eab09c3c5dde103c9a5afb90396c1f4cb0292b082ef490006019c01a6e48f29c99bcb16969ba70bced7b905f8969d130006019c0184b972d991269ddb23fcfb16f89d0ab6d306b2dd03bcf1170006019c01c71ff31e0cdb060019019c010d8601020000000ce52cab0986028aecac8783018be3b5c6dd3fc4bba093268fbd93a50cdabf86b70ae4a7b39509cb8596df03cc8d9187039981dcf5029487f0d101a3f8b7f751e6dfb129e9f5f516a7d4990bd7e98705fceca302fdc4c10198fc8773b3af26bbe523fcfb178aa30abeed06b2dd03bfcf01dfa574fb3ff91ff31d0ce50bfb0ad10983038101e701a5694d372321150f0b07050301130cfb010101a000390101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_01Block20 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1531,2,false⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      34 148 0xdeb0200050601e30100050601dd0100050601d50100050601cb0100053a01c70219035a03032906060406020102020102101300051c01bd0208030101011602160311030475023e020204030114050200000db91d00050601a90100050601a301000506019d01000506019b01000506019701000506018f01000506018d020100000d87020100000cfd02010f00410101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_01Block21 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,2,false⟩,⟨1531,1,false⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      34 169 0xdeb0200050601e30100050601dd0100050601d70100050601cd0100053e01c702110602030e0a30182e010109020202010104021500071c01bd020d0405013001071e04061915030907040101010214050200000db91d00050601a90100051f01a502023008100e0304030d0a180117020e050da3020300000d9d1a000506019b01000506019701000506019101000506018f020100000d87020100000cfd02010f00410101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_01Block22 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1523,1,true⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      31 2282 0xa010c01013018160208251801010101101100070bac010ddf02000c972bd5098609f082b5beed079ef99ed8e103a5abbcbfcf01fce6f18cc90184b5f28cd73c98bfbff9248ed9a6af0c84f38ce50a9bd5ddff0990c9c0d503b3f1f4d50385c395c70285c4acb301a6f89bc35796e49127d0969f17e3a6f90cba8ea7078ac3f103b2e0ff0190f5d50181c0c76df3c524d19723e4f315fdc109feef06b2dd03aaa5018a000501b5013cf31ff3210c9707001a01b501de0100050df401d502000c9f2bdd098609f6c0d590c507a3da8b9d9903a7c09cb09701fe8cf7b6c101858cefa8df3cc08486f124a6b5d0f70c8ce79afd0aa2b0d3c70996c987ed03b6909bed0387c382cf0286f090db01a7e5eeeb57d085c927ea99e717f2f5f10cc2a5af078f97a903b4fec70191d4ed018295cf6ebbdd24e99f23e4f3168bf90a85b706b2dd03acbd0189000601b2019b1ff3210c9f06001a01b201d401000602e701a32be1098609f9dfe4f9b107a68ac1bfb503a8cacca8bb01fedffacbbd0185b8adf6e33cd3e6aaad24b2a3e69b0c90e1a2890aa5de8eab0999c8ebb903b79fafb90388c2f9930287c682ef01a89cd8bf57ecd6a527f79bcb17faddad0cc6b0f30791c18503b68dab019284b90182c0936edfe924f5a323e4f31693950a88db06b2dd03adc90185000601b501af1ff3210ca306001a01b501cf01000509e201c702000cab2be909860a809e84cb8907aaebae83ed03aadfac998302808680f5b501868fab92eb3cfbaaf1a524ca8090e30c98d5b0a10aacb983f3099fc8b2d103b9bdd6d1038ac2e69b0288f1e79701a98aabe758a5f7dd28919f93188aaca50ccec7fb079694bd03b8aaf30192e3d10183959b6fa881258dab23e4f316a1cd0a8fa306b2dd03afe10189000601b201d71ff3210cab06001a01b201c6010006048901af2bed09860a83bd94b3f507ad9be4a68903abe9dc91a70280d9848ab10186bae9e0ef3d8f8d94e124d5eea6870c9ccfb7ad0aafe6bed709a2c8969d03baccea9d038bc2dcdf0289c7d9ab01a9c195bb58c2c8b9289ea0f7189293e10cd2d3bf0798be9903b9b9d70193939d0183bfdf6fcc8d2599af23e4f316a8e90a92c706b2dd03b0ed0185000501a8013deb1ff3210caf07001a01a801c101000605d301bd2bfb098607b5c5a29deb03afce83f6a50282fbcf93e30187d384f1fd3dd4a590f324ffaff0c50caabad0970abbc5ccb509ad87b2e703bec1eee7038f82bbcd028bf4a8f145000501af014fe6f2a928cbe79515e1f0d10bb3a2cf05e6a18314000601af01b9e770cab725c3bd23e4f316c28b0a9e8506b2dd03b4d717000601af01b11ff31f0cbd06001a01af01b101010000010700810dad02000cc12bff098607b7f5d8c08703b0d8b3eec90283ced2a8df0187fec3c0813de887b4af258b9e85e90caeb4d7a30abef3879909b08796b303bfd182b3039082b291028cca9b8553000601a80180bd9d28d8e8f915e8ede50bb6f6bb05e88eff13000501a80194e9b370eec325cfc123e4f316c9a70aa1a906b2dd03b5e318000601a801c51ff31f0cc106001a01a801ac01000606fa01c72c85098607bbbea9f3b103b2a7fbe2ff0284cb9788990188bfe1b5873e85dae9c9259d83a5df0cb4abe1f50ac3f79faf09b4c6ebe503c1a7dfe50391c2a3f7028dcb86a345000601d401a6edcb28ecabcf15f3a9c30bbcb49d05eaf3f913000601d401b0e571a4d525e1c723e4f316d4910aa69f11000501d401b501000601d401e31ff31f0cc706001a01d401a501010000110404430a0f0301030129030401160310000000091d1503481303020602080305010e28000b06fc01c92c87098607bcd6c584bf03b2ed93df910284f4d8d2d70188d5c0dc893e8fcbfba725a2fab0b10cb6a8e5bb0ac5cdfce109b686ddcb03c1efa9cb0392829f99028df5ffad45000601a801b3d38528f2ecc115f6e88d0bbe9e9305ebeaf713000601a801c8cb71b6db25e7c923e4f316d7df0aa7f106b2dd03b7fb17000501a8013eed1ff31f0cc907001a01a801a301000506f1010ccd2c8b098607bf86fba6db03b3f7c3d7b50285c7dbe7d3018980ffaa8d3ea3ae9ee325aee8c5d50cbaa2ecc70ac8fbb7c509b986c19703c2febd9703938295dd028ecbf1c146000601ab01cd9df928ffeea515fde5a10bc1f1ff05edd8f313000501ab0195f89771dae725f3cd23e4f316defb0aab9506b2dd03b98718000601ab01811ff31f0ccd06001a01ab019f010100000d9902000cd32c91098607c2cfccda8503b5c78bcbeb0286c4a0c78d0189c29d9f933ec181d3fd25c0cde5cb0cc099f7990acdffcfdb09bdc696c903c4d59ac90394c287c3028fccdcdf4f000501ab0150f3cea72993b0fb1688a0ff0bc7afe105f0bded14000601ab01bfc97290f92685d323e4f316e9e50ab08b06b2dd03bad917000601ab019f1ff31f0cd306001a01ab0198010200000d9702000cd52c93098607c3e7e7eb9303b68ca3c7fd0286ede291cb0189d7fcc6953ecaf2e5db25c6c4f09d0cc296fadf0acfd6ad8d09bf8688af03c59ce4af03958282e5028ff7d5e94f000601a20180b3e12999f1ed168bdfc90bc999d705f1b4eb13000501a20196d7af72a2ff268bd523e4f316edb30ab1dd06b2dd03bb9f18000601a201a91ff31f0cd506001a01a2019601020000000cdb2c99098603b7dbebbcb30287eaa6f185018a999abb9b3ee8c69af525d8aa90930cc88e85b10ad4dac5a309c3c5dde103c6f3c1e10396c1f4cb0290f8c18746000601d001a6e48f29adb4c316969ba70bced7b905f499e513000501d001979ee172d991269ddb23e4f316f89d0ab6d306b2dd03bcf101dfa574fb3fc71ff31e0cdb24001a01d1018f01010000130101010318300e01040e0c18031504100000000c0c0102010119301003041e100101010c09010101011630000a01a4010ce52ca309860289b9eee5bb018b85f6fea53f99fbf3cb25f5fdc5ad0cd1ff978f0add8c989d09cb8596df03c9d9b2df039981dcf50292cf9eb901a38ae4cf51e6dfb129cdf8fd16a7d4990bd7e98705f8ecdb02fbc5a9019895df73b3af26bbe523e4f3178aa30ddab507949703bfcf01f9ef0182f13ff91ff31d0ce50bf30ad10983038101e701a5694d372321150f0b07050301130d850101019a00350101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_01Block23 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1523,2,false⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 175 0xe850200050601f50100050601ed0100050601e70100052101e1020e070202011a09190d0143020201110810050ddf020300000dd71c00050601d10100050601c70100050601c30100050601b30100050601ad0100050601a70100051c01a50210010206120403172f01192d01030e050200000da1170005060199010005060197010005060191020100000d87021b0204021915220a0201010101190c0b0f01020402021605022100450101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1361component_01Block24 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,2,false⟩,⟨1523,1,false⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 194 0xe850200050601f50100050601ed0100050601e90100052701e102020206010e150d29050101181601110312000501010116050ddf0500053701d70100050601d10100050601c70100050601c30100050601b30100051f01af020101190a0e7615040117290503010e050dad020300000da71a00051e01a5021605110304115f19040231090c02010110050200000da1190005060199010005060197010005060191020100000d87021f0118071130180f0701060209090e05021900450101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_01Block25 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,false⟩],1525,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1361component_01Block18 (.cons rankEight1155Head1361component_01Block15 (.cons rankEight1155Head1361component_01Block12 (.cons rankEight1155Head1361component_01Block9 (.cons rankEight1155Head1361component_01Block6 (.cons rankEight1155Head1361component_01Block5 (.cons rankEight1155Head1361component_01Block21 (.cons rankEight1155Head1361component_01Block20 (.cons rankEight1155Head1361component_01Block19 (.nil))))))))))
      33 437 0xde902000c872bcd098615cee194d9db09e9cf89b4b5079aa0b1c8c903a39aade6e701fbc381f0f10183e0878aaf3bf1bdb3a123f7a4ebc70bfd8ca3ed0a95868c970984cab2a503b1d7aedd0381c3bbb702849ae8eb01a59cf4f356dea2f927b6beb717d3f2a10cb284ff07819d8103b0c797019097dd018096b76ce39524a18723fcfb15e0d109f1df06b2dd03a5f50190000601b801a31ff3220c8706001a01b801e801020000000c8d2bd3098615d9c2a1fca909eec183e787079debb5fee303a4eb81a2ad01fcc09aae9b0184a1d0edc53c8fa4e0ab24899686cd0c8387acef0a9a8dd5bd09898a87d703b3af9cbf038383ad9d02859caad901a5ef93b15789b8f327ca8e9d17dfd5ab0cb89ab50784dbcb03b29ebd0190dfbf0180d69d6d99a724b38d23fcfb15ebbb09f6d506b2dd03a7c701dfa574fb3cc11ff3220c8d0bfb0ad10983038101e701a5694d372321150f0b07050301130de10101ba000f58010d9b020005060193020100000d8d0700050601ff0100050601f90100050601f30100050601f10100050601ed020100000ce7021f0e0208110d0402023c060602020e050200000ce502011f003f0101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_01Block26 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1511,1,true⟩],1567,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 2157 0xde502000c9f2bd1098609ecbfa8aaf1079caeb796f503a4958db8fb01fc8cd4eefd018486d183a33c8381f5ed2481e7c6db0c80cd97c90a988386eb0996c987ed03b2d6acf90387c382cf0284e781af01a7e5eeeb56f7d5e527c2848b17dae8ed0cb5d5b3078f97a903b1c5eb0190c1f9018295cf6ebbdd24e99f23c0e7168bf90a85b706b2dd03acbd018a000601da019b1ff3210c9f06001a01da01e401020000100d040101310c0c0c080d270d0c0e0000003f041123023002070c0401010c24000b05fc01a32bd5098609efdb95bead079edcbab6a103a59eb1ea8f01fcdf84a6890184b1e3e3973c96d0a1b9248dc9e0ef0c84c3a0a50a9bad90bf0999c8ebb903b3e4b0950388c2f9930285bc9cf301a89cd8bf579489d127cef8df17e2c8b90cb9dce70791c18503b2d3bf0190f1950182c0936edfe924f5a323c0e71693950a88db06b2dd03adc90185000601b501af1ff3210ca306001a01b501df01000502e701d702000cab2bdd098609f692efe5a507a3b8c0f4f903a7b0faccb701fe83e394a101858889a2ff3cbdecf8d124a58e95970c8cafb1dd0aa281a3e7099fc8b2d103b680b6cd038ac2e69b0286e6d3fb01a98aabe757ccf1a927e8e28717f287d10cc1ebcf079694bd03b4eee70191cfcd0183959b6fa881258dab23c0e716a1cd0a8fa306b2dd03afe10189000601b201d71ff3210cab06001a01b201d601000608c501af2be1098609f9aedcf8e107a5e6c494a503a8ba9efdcb01fed692cbad0185b39c82f33cd1bba49d24b0f0afab0c90a5bab90aa5abadbb09a2c8969d03b78eb9e9038bc2dcdf0287bbefbf01a9c195bb57e9a59527f5d6db17f9e79d0cc5f3830798be9903b5fcbb0191fee90183bfdf6fcc8d2599af23c0e716a8e90a92c706b2dd03b0ed0185000501b1013deb1ff3210caf07001a01b101d1010005039101c102000cbd2bef09860a84d09afcf307ae87cfc1ff03ac9adea9d10280f6b8cc970186ca9dd2c93d968dbce724da888af10c9e82d8fb0ab0fecfa109ad87b2e703baffc58b038f82bbcd0289e68fed4f000501e0014fe6f2a928a2ef8115e1f0d10bb3a2cf05e0b4b714000601e001a48b70cab725c3bd23c0e716c28b0a9e8506b2dd03b4d717000601e001b11ff3200cbd06001a01e001c00102000011040310080c290c020203181f030207040212000000200101010d1d071b1301011818020a07030312002f000a0b8001c12bf309860a87ec8890af07b0b5d2e1ab03ada482dae50281c8e883a30186f5b0b2bd3da9dbe8b324e5eaa5850ca1f8e1d70ab4a8d8f509b08796b303bc8dc8a7039082b291028abbabb14b000601ab0180bd9d28afe3d515e8ede50bb6f6bb05e2a0c313000501ab0193d3a770eec325cfc123c0e716c9a70aa1a906b2dd03b5e318000601ab01c51ff3200cc106001a01ab01bb01000506d401b502000cc72bf9098607b3fad7d0ad03aef1f9a4c30282c4af95f50187b68cc2ab3dc791a9e524f7bdcca30ca7e9eee10ab9a7e7b309b4c6ebe503bde2cd910391c2a3f7028bbb94d749000601ab01a6edcb28c392d315f3a9c30bbcb49d05e582d513000601ab019a9171a4d525e1c723c0e716d4910e000801ab01b501000601ab01e31ff31f0cc706001a01ab01b401000501ab01b302000cc92bfb098607b591d9a08303afb6cbbd8d0282edc6f1bb0187cbd5f2a53dd0f8bfcb24fdaed9ad0ca9e4f38f0abafcec9d09b686ddcb03bea9cedf0392829f99028be5e2b949000601ab01b3d38528c9ccfd15f6e88d0bbe9e9305e5f8db13000601ab01b1df71b6db25e7c923c0e716d7df0e000701ab01b7fb01dfa574fb3eed1ff31f0cc90e001a01ac01b2010200000daf02000ccd2bff098607b7bfdcbfaf03b0bfefeea10283bff6a8c70187f6e8d2993de4c6eb97258990f3c10caddafbeb0abea6f5f109b986c19703bfb7d1fb03938295dd028cbafdfd4f000601a901cd9df928d6c1d115fde5a10bc1f1ff05e7e4e713000501a90194e0fb71dae725f3cd23c0e716defb0f000701a901b98702000701a901811ff31f0ccd06001a01a901ae01000603fe01d32c85098607bb84e1aeb103b28de6b7ff0284bbbdbb990188b7c4e2873e81fcacc9259ae49adf0cb3cc88f50ac3a684af09bdc696c903c18cd6e50394c287c3028dbae7a345000501a90150f3cea728e9f0cf1688a0ff0bc7afe105eac6f914000601a901a7e57290f92685d323c0e716e9e50e000701a901bad902000701a9019f1ff31f0cd306001a01a901a701010000000cd52c87098607bc9be2fe8703b2d2b8d0c90284e4d596df0188cd8e92813e8be3c2af25a0d5a7e90cb5c78da30ac4fb899909bf8688af03c1d3d8b303958282e5028de5b5854c000601ac0180b3e128f0aaf9168bdfc90bc999d705ebbcff13000501ac0195bfb372a2ff268bd523c0e716edb30f000701ac01bb9f02000701ac01a91ff31f0cd506001a01ac01a5010100000d9f02000cdb2c8d098607bfe0e7ed8903b4a0af9aa70285e09ca9b101898deaa1ef3ea99983e125b2a8cf870cbbb89aad0ac9fa97d709c3c5dde103c3a8dd9d0396c1f4cb028ee59eab4f000601a301a6e48f2983d9f716969ba70bced7b905ee9f9113000601a301869d72d991269ddb23c0e716f89d0e000701a301bcf102000701a301c71ff31f0cdb06001a01a3019e01020000000ce52c97098603b6f7ca95990287ae92f38f0189f9d991d13eda9cf0df25cfde90b90cc59fb0930ad2a3afe909cb8596df03c68be5a3039981dcf50290baa39501a1e6a7d351e6dfb129a3fdc916a7d4990bd7e98705f2edaf02f8c6c50196fca373b3af26bbe523c0e7178aa30ddab5078cfb03bfcf01f7f30181ed3ff91ff31e0ce50be70ad10983038101e701a5694d372321150f0b07050301130d93010100001f041e1912060903011d18050a0405011000000019050a0e0c0c120c0a031d18050b010203031201cf00090d010cff02010400330101000100
      (by decide) ⟨783, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_01Block27 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1511,2,true⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 177 0xe850200050601fd0100051c01f902010102032622090303020617250e1000064801f10100050601e70100051a01e102041a1f1805080202310d07050c0f00052801d70100050601d30100050601c10100051c01bd024503143e0401021f2302060203010e050200000db71700050601b30100050601af0100050601a90100050601a701000506019f010005060195020100000d81021b02061d0f05180f020630010f0206021005021b00450101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_01Block28 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,2,true⟩,⟨1511,1,true⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 206 0xe870200053701ff020d01010d24290501011019060e04070110050dfd020300000df90207040501080869170114020101012b00062201f10100050601e70100051c01e1020402040202020e211276123108080e1100052e01d70100050601d30100050601c30100052201bd020104010e0a29080b02040302012119020204070114050200000db71d00050601b50100050601af0100050601a90100050601a70100050601a1010005060195020100000d81020d03081007251a0119160106060204081005021b00450101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_01Block29 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1499,1,true⟩],1561,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 2333 0xc9f2bc5098615bf88a9b1f309e2bdfbc59d079582e390d103a0e9fec1df01fa8cb2a7b9018380b2dde73bc5ffe4e923dd99bcbf0bf4b394950a8dd5ba8f0996c987ed03af9cbe850387c382cf0282ddf28301a7e5eeeb569fa6812799eeaf17c2dbe90ca985b7078f97a903ae8d8f018faf85018295cf6ebbdd24e99f239cdb168bf90a85b706b2dd03acbd018d000601bf019b1ff3220c9f06001a01bf01f501000906ff01f102000ca32bc9098615c68b9a87a709e5d6c683a90797aeb3ad8d03a1f297abe301fade8e80d50183ab99cfcb3bd9ba98c523e8efdbc30bf8a59ec10a90fc92d30999c8ebb903b0a9b0f10388c2f9930283b2b6f701a89cd8bf56bbbcfd27a6d5f317cab3c50cad88db0791c18503af99d3018fddf10182c0936edfe924f5a3239cdb1693950a88db06b2dd03adc9018f000601b101af1ff3220ca306001a01b101f001000506f601e702000cab2bd1098609ec87daffc1079c85d3e68503a482c8ffeb01fc81c5b38d018480e7b3933c80aefffd24809c99cb0c8089b3990a97c9c3db099fc8b2d103b2c396c9038ac2e69b0284dbc0df4f000501ae014ef3e19f27c0a4fb15c2bdb70ba2e9a905d2a9ed14000601ae01bbc96fa881258dab239cdb16a1cd0a8fa306b2dd03afe117000601ae01d71ff3200cab06001a01ae01e601000602e001af2bd5098609efa0a5bdcd079eb1a482c103a58ae1e9ef01fcd3a18ca90184abcea4f73c93e9b3d9248bf2b8cf0c83fbbdc50a9af09c9f09a2c8969d03b3d089b5038bc2dcdf0285b085d34b000601b1018dac9327cd8cbf15c9bacb0ba6bd9505d4948913000501b10190eab56fcc8d2599af239cdb16a8e90a92c706b2dd03b0ed01dfa574fb3deb1ff3200caf24001a01b201e101000506f201d102000cbd2be3098609fab6aa96f707a6c9fce69303a8e7b8dcfd01fef1a284cb0185c1b6b3953cd7f5e8db24b4e0a59d0c91cae1df0aa6b7d28d09ad87b2e703b7bd9baf038f82bbcd0287d7f6e94f000501af014fe6f2a927f9f6ed15e1f0d10bb3a2cf05dac7eb14000601af018eaf70cab725c3bd239cdb16c28b0e000701af01b4d702000701af01b11ff3200cbd06001a01af01d0010006049701c12be7098609fdcef4d58307a8f5cd82cf03a9efd1c78101ffc2fddde70185ec9da4f93cebb09cb724c0b6c4a10c95bcec8b0aa9deaad109b08796b303b8ca8e9b039082b2910288acbbdd4b000601b60180bd9d2886deb115e8ede50bb6f6bb05dcb28713000501b60192bd9b70eec325cfc1239cdb16c9a70f000701b601b5e302000701b601c51ff3200cc106001a01b601cb01010000010700810dc502000cc72bed09860a82b3e4b29507acb785ada903abbbf6e6870280bdc7a3d10186acb7cfcf3d88c7ea8124d1f7f2e70c9ba7fbcd0aaed8afb709b4c6ebe503ba9dbabd0391c2a3f70289aba38b59000601b201a6edcb2899f9d715f3a9c30bbcb49d05df91b113000601b20183bd71a4d525e1c7239cdb16d4910e000801b201b501000701b201e31ff3200cc706001a01b201c4010005048701c302000cc92bef09860a848089d19b07adccedbbc703ac80839b890280e6b5909f0186c1eb88c13d92a583ef24d7e382a90c9da180e30ab0abdbd909b686ddcb03bae3f3f30392829f990289d5c5c54f000601a901b3d38528a0adb915f6e88d0bbe9e9305e086bf13000601a9019af371b6db25e7c9239cdb16d7df0e000701a901b7fb02000601a9013eed1ff3200cc907001a01a901c201020000000ccd2bf3098607aff8bdd88303ad889c858d0281b890e9bb0186ecd1faa53da5dfb7cb24e3b9a1ad0ca1938b8f0ab3d2b49d09b986c19703bbf0e6df03938295dd028aaa8ab94c000601ac01cd9df928ad94fd15fde5a10bc1f1ff05e1f0db13000501ac0193c9df71dae725f3cd239cdb16defb0f000701ac01b98702000701ac01811ff31f0ccd06001a01ac01bd010005068e01b702000cd32bf9098607b3b9f682dd03aed4c1a4930282b2daafa50187aceca4fb3dc2f7859524f4facff30ca6fe9ad10ab8ccb98309bdc696c903bdc493810394c287c3028ba8f1e749000501ac0150f3cea728c0b0a31688a0ff0bc7afe105e4d08514000601ac0190817290f92685d3239cdb16e9e50e000701ac01bad902000701ac019f1ff31f0cd306001a01ac01b6010005068201b502000cd52bfb098607b4cfde90fb03af98cdd9950282dbc89bf30187c29fdded3dccd49f8324fae5dfb50ca8f79fe70aba9fe5a509bf8688af03be8accb703958282e5028bd394a149000601d90180b3e128c6e485168bdfc90bc999d705e5c59313000601d901a7b772a2ff268bd5239cdb16edb30e000701d901bb9f02000701d901a91ff31f0cd506001a01d901b4010200001501011602010f09180e0104053d0714000701d901131b02117307040118200506020201011011000b01dd01db2c81098607b89196bbd503b0e4f2f89b0283d691e1dd018882ba88c33de9ebeccd258ca78dfb0caee2afa90abf99ea8b09c3c5dde103bfddf8d90396c1f4cb028cd1fbcf45000601dd01a6e48f28d9ffab16969ba70bced7b905e8a4bd13000501dd0194edd97cc2cb269ddb239cdb16f89d0f000701dd01bcf102000701dd01c71ff31f0cdb06001a01dd01ad01010000160125240905010402023109030701010301120000000f0902190b0d15130102010202180312021502031430000a0382010ce52c8b098607bdfe9f82eb03b3b9b181a50285a2b780e30188edbba4fd3e9abdedf325a9bedbc50cb8bfc9970ac7bac7b509cb8596df03c2be97e7039981dcf5028ea5a7f146000501a00151e6dfb128fa829516a7d4990bd7e98705ecee8314000501a00195e2e77cc2cb26bbe5239cdb178aa30f000701a001bfcf02000601a0013ff91ff31f0ce507001a01a001a3010100000d8f02000cf92c9f09860288bb81beef018ac3bdddf13efbe1f0bf25e3edf6d90ccbf9fcf30ad7fc828909da8488db03c7fed683039e81adc90291cc80b501a0c1ead752e6d5f529ba87e916cac5fd0bea8ca305f6818f02f5c7e10197cd837cc2cb26f7f9239cdb17aeaf0ddab50785df03c58b01f5f70180e940dd23911d0cf90bdb0ad10983038101e701a5694d372321150f0b07050301130d8e010200000d870215020110070d08040d130f010504070110050d850211031c040305120101010101110b02030d0412050d83020501d500390101000100
      (by decide) ⟨780, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_01Block30 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1499,2,true⟩],1545,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 153 0xe8f0200050601050188010e810200050601f70100050601f10100050601e70100050601e30100050601d10100050601cd0100050601c50100050601c30100050601bf0100050601b90100050601b50100053a01af0215020d190b1c0f020619250902010e1100051e01a5021d07180b0d14040906020202030e0a1105011402030116050200000d8f020100000d8902012700450101000100
      (by decide) ⟨772, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_01Block31 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,2,true⟩,⟨1499,1,true⟩],1545,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 212 0xe8f02000506010501c4010e810200050601f70100052501f302040101181f0f020b020405012a0501011302030114050df11a00053301e90100050601e30100050601d30100050601cd0100052101c702050802011701460114050c00054f010810050dc5020300000dc30b00050601bf0100050601b90100050601b70100054801af020f040718171d0904010303182001041100061a0101160200052401a5021504020203180c0c180b02030103020101180d0405010110010403011c050200000d8f020100000d8902012d00450101000100
      (by decide) ⟨772, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1361component_01Block32 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,false⟩],1501,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1361component_01Block25 (.cons rankEight1155Head1361component_01Block24 (.cons rankEight1155Head1361component_01Block23 (.cons rankEight1155Head1361component_01Block22 (.cons rankEight1155Head1361component_01Block26 (.cons rankEight1155Head1361component_01Block27 (.cons rankEight1155Head1361component_01Block28 (.nil))))))))
      19 1675 0xea302001514010100000e970206000b0998010ea102000bf32ba5098615879cbabab309c98cf7d4dd0782b493be910398aefd9c9f01f582cb90f90180ac82e4a73aaba496a92380afa6ff0bd5bab7d509f3b49ccf08f5cbc0a903a6bc89c502fcc3eae301fdbdd2c301a38ae4cf54bf9bc126b480ef1785cda90c8983f706f5ccb503a5afcf018cbac57ec1e36baed923e4f323c0e715bcc509e1ab06b2dd03a0b9018f000601ba01bf1ff3220bf306001a01ba01a001000501ba019502000bfb2bad09861595b0cdf6bb09cfc4d1fbd507879099fce9039ac1c5fec701f6a7a9ff91018182a8a48f3ad2c0edc12397f3dba70bdda6c98d09fa88aff741000607f101a8d88ffd04000507f10101fee889cb05000507f10154f8839926cdea9717958cc10c9192df10000507f101a7caf7018d98fd07000a07f101c0e702001807f1011a01bb0194010200000e8502000c870b000606b701ceeb90c709d99899b689078e9aa3daed039dddb3928301f89eb8a4b5018283e0c3eb3b8dabf0a523bb9aa9e30be988e3a10a8486ccf336000607ee01ac8299d104000607ee0180e7dc9704000507ee0155cd9edd26f4c89317acaba50c9da8fb10000507ee01aaf3f3018ea6d107000b07ee01c0e702001907ee01e701001806b6018401020000010700810dfd02000c8d2bbf098615b59df9ddcd09de81fd93a30791dfa8c9ef039faba9dbe101f999ffb7870182c4bcd3d93baae1b1d723ccedd1810beef9f0ab0a8985dbb14b000607e701add79ebb04000607e70181e7c5bd04000507e70155f7ecbf2787f79117b7fad70ca3b48910000507e701acc8b1018eedbb07000b07e701c0e702001807e7011a01ea01fc010200001f0219023a010402020202010802260c0a010101140000000303030101191701186a0d013c0b0101102e000a02f7010c912bc3098615bca883bbd109e19deaa6df07948dabe99b03a0b4ce8cf501f9ecaeee930182efcfb3cd3bbeafdda323d8cfeb950bf2eff9870a8cafe5853e000607b801aee5a1d704000607b80182bce18104000607b80194a0ab2794ebe517bfdaa30ca7bbbd0f000507b801add685018f9cd707000b07b801c0e702001807b8011a01b801f7010006038d01972bc9098615c6f79288d709e687ce83f90797d2b0d89d03a282c4d6d301fae7f680e50183b0abc3bb3bdbe59ed523eaa392b30bf8e186910a91aef3c30990c9c0d503b0baa6c10385c395c70283bccaa701a6f89bc356beee8d27a89ae317cba9d50cadc6cb078ac3f103afaac3018fe3c10181c0c76df3c524d19723c0e715fdc109feef06b2dd03aaa5018b0006038d01f31ff3220c970be7080018038d01ef01000501d5011e05fd010bfb2bb9098615aaf2e8bbd709d9a8c6e0f9078ea6a2e99d039de2ecf5d301f8a1daf9e5018285bbeabb3b8e8fc7d523bbd691b30be99cdb910a8497c2c308fbcb87c103ac87ebc102fec3d7eb0280eb8da701a3f8b7f755ceaf8d26f589e317acd2d50c9dbdcb06fa9fed03aaf9c3018ea8c17f96eb6bf6f123fcfb23e4f315cafd09e7f306b2dd03a2d1018b000501b8013be71ff3220bfb07001901b8010e8302000601b801872bc5098615c0a6d0efd309e385f69bbd0795b7c5cff103a181fcdebf01fa9ae4b8d9018387f7d4c73bc9b6b28923dfa0d19f0bf58af0b50a8e9ff2ef0984cab2a503afb5a6a50381c3bbb70282ece3e301a59cf4f356a4a1a1279c8f8f17c489890ca9e09707819d8103aea5ef018fb7a5018096b76ce39524a18723e4f315e0d109f1df06b2dd03a5f5018b000601b801a31ff3220c8706001a01b801f301010000000c8d2bcb098615cb80c589d109e7f4cdf8df07998097839b03a2d1c4d2f501fb97a998930183c995c9cd3be789e7a323f185f1950bfb81fb870a93a48b8509898a87d703b18c83d7038383ad9d0283edcf8101a5ef93b156cf9aab27afd1e517cfe4a30caff1bd0784dbcb03affc85018ffed70180d69d6d99a724b38d23e4f315ebbb09f6d506b2dd03a7c70192000601bb01c11ff3220c8d06001a01bb01eb010100000de702000c912bcf098615d291e7f0a509eb93dde1cb079bb0cda5b703a3dbf4cb9901fbeaacad8f0183f4d497d13bfaec8adf23fcf486b90bfefc82930a96d1c5e9098c89eba303b29b97a3038483a3e10284c3c19501a6a5fd8556ebeb8727bcd3c917d7cbdf0cb3fd81078785a703b18ae90190aea3018180e16dbdb324bf9123e4f315f2d709f9f906b2dd03a8d301dfa574fb3cd51ff3220c910bf30ad10983038101e701a5694d372321150f0b07050301130de6010201be001d0101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_01Block33 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1493,1,true⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 2282 0xdf902000ca32bc3098615bb868fb9c909e0d49ea5e70793d7afe8c303a09c8a8ccd01f9ddd2edfb0182e7f4c5e53bbaef948b23d6c2d8ed0bf2969dcf0a8be3d3dd0999c8ebb903aecbf19f0388c2f9930282adc3f901a89cd8bf568f96d32792c4bd17bea98b0ca6ded50791c18503adbcdd018f949f0182c0936edfe924f5a3238ad51693950a88db06b2dd03adc901dfa574fb3daf1ff3220ca3019c001a01b101f801000507b101ef02000cab2bcb098609e78290cccf0798ac9d9ecb03a2abb099c501fb80b6c2c30183bd96bb9d3be1d083d323ede39be50bf9f6b3f70a92add3d5099fc8b2d103b0e4c6c7038ac2e69b0283d5f7914f000501ae014ef3e19f27ac86b515c2bdb70ba2e9a905cfb7e314000501ae018ff1c76fa881258dab238ad516a1cd0f000701ae01afe101f4f974fb3dd71ff3200cab0e001a01af01ee0100060bef01af2bcf098609ea9989e083079ad6d3f9cf03a3b383a08101fbd1e8ace70183e7e7b5f93bf580bbb723f9b3bda10bfde6bf8b0a95d2d3d109a2c8969d03b1f0f19b038bc2dcdf0284aa90dd4b000601b6018dac9327b8e7b115c9bacb0ba6bd9505d1a18713000501b60190a09b6fcc8d2599af238ad516a8e90f000701b601b0ed02000601b6013deb1ff3200caf07001a01b601e9010009039b01d902000cbd2bdd098609f5a9b1e3f907a2eb93b89d03a78de5f6d301fdeed6e0e50184fd82e3bb3cb8e9fed524a28cb2b30c8baee6910aa19493c309ad87b2e703b5dc86c1038f82bbcd0286d0eaa74f000501e5014fe6f2a927e5bae315e1f0d10bb3a2cf05d7d1c514000601e501c3c170cab725c3bd238ad516c28b0e000701e501b4d702000701e501b11ff3200cbd06001a01e501d8010200000401010128062c0401012b1101120006030101010216000000060301010f0a130401185a17072d0514020119000c04cd01c12be1098609f8c0aaf7ad07a595ca93a103a895b8fd8f01fec088cb890185a7d3de973ccc9ab6b924addcd3ef0c8f9ef1a50aa4b993bf09b08796b303b6e8b195039082b2910287a583f34b000601b60180bd9d27f29bdf15e8ede50bb6f6bb05d9bae913000501b60191f29570eec325cfc1238ad516c9a70f000701b601b5e302000701b601c51ff3200cc106001a01b601d301010000010700810dcd02000cc72be7098609fda2e0d4bb07a8d59c9be703a9e0f5c6e901ffba93aabf0185e7cd96a13ce9a38a8f24bf9586890c958782830aa9b0d3b909b4c6ebe503b8baf1930391c2a3f70288a3aaa559000601b201a6edcb2885ad9915f3a9c30bbcb49d05dc98df13000601b201b89371a4d525e1c7238ad516d4910e000801b201b501000701b201e31ff3200cc706001a01b201cc01000504c301cb02000cc92be9098609feee9d9e9507a9eab7c9a903aaa4df8a8701ffe2ec9fd10185fcf5d3cf3cf2fba68124c4fd96e70c96ff87cd0aab8393b709b686ddcb03b98186bd0392829f990288cdb78b4f000601e501b3d385288bddd715f6e88d0bbe9e9305dd8db113000601e501cfbd71b6db25e7c9238ad516d7df0e000701e501b7fb02000601e5013eed1ff3200cc907001a01e501ca0102000018090101163315032b0301010705020102020101030116000000020402031d131602055a17020430011005041232000a09ab010ccd2bed09860a828596b1c907ac94eea4ad03abacb290c30280b49e89f50186a7c6ceab3d86abdde524d0cdb8a30c9aef92e10aaea893b309b986c19703ba8db19103938295dd0289a1d0d74c000601ac01cd9df92898bed315fde5a10bc1f1ff05def6d513000501ac0192fe9171dae725f3cd238ad516defb0f000701ac01b98702000701ac01811ff3200ccd06001a01ac01c5010005048101bf02000cd32bf3098607afd4c0acf303acf7eeda9d0281aea8e9ab0186e7c086b53da3b4b1bb24e285eabd0ca0d7a3bf0ab39fd3ad09bdc696c903bbdff18f0394c287c3028a9ff78949000501ac0150f3cea728abd08d1688a0ff0bc7afe105e1d4cb14000601ac01c48f7c82e52685d3238ad516e9e50e000701ac01bad902000701ac019f1ff31f0cd306001a01ac01be010200000dbd02000cd52bf5098607b0e9dbdab503adbbd89dbb0281d781debd0186fce8c3e33dad8ccdad24e7edfb9b0ca2cfa9890ab4f293ab09bf8688af03bca686b903958282e5028aca83ef4f000601a90180b3e128b280cb168bdfc90bc999d705e2c99d13000501a90193dbb97c82e5268bd5238ad516edb30f000701a901bb9f02000701a901a91ff31f0cd506001a01a901bc01000602d501db2bfb098607b4a9ade2fb03af8794e7950282d18cbdf30187bce1fbed3dca95a18324f9a6adb50ca8b7b9e70ab9e9d3a509c3c5dde103bdf8c6b70396c1f4cb028bc8aaa145000601ac01a6e48f28c5928516969ba70bced7b905e5a79313000501ac0194a1b77c82e5269ddb238ad516f89d0f000701ac01bcf102000701ac01c71ff31f0cdb06001a01ac01b501000503e001ab02000ce52c85098607ba93b6c6c503b1daa4b7ab02849cc987cd0188a7acaed33dfaceacbd2596af818b0cb28fd5d90ac286939b09cb8596df03c0d7b189039981dcf5028d9aea9f490005019d0151e6dfb128e584bb16a7d4990bd7e98705e9eead140005019d019596897c82e526bbe5238ad5178aa30f0007019d01bfcf020006019d013ff922ff1f0ce507001a019d01aa01020000000cf92c9909860287b3c29b810189fcc1949f3edbc0c3b125d0c0a8b70cc5c08dbd0ad2bf938709da8488db03c69586ad039e81adc90290bfea9b40000501970152e6d5f529a4e9a716cac5fd0bea8ca305f2fce114000501970196ffad7c82e526f7f9238ad517aeaf0f0007019701c58b020007019701dd22ff1d0cf906001a0197019501010000000cff2c9f0986018abcbacca93ef8c9978725e1f8dad10ccba89e9b0ad7b6d38109dec3de8d03c7e7c6ab039fc19faf0291be90cd019fefcc99538d86a329b7fae116d581db0befca8505f5dad702f488af0197c5ab7c82e52789ff238ad517b9990ddab507829103c6dd01f4f90180a740fb22ff1c0cff0bd50ad10983038101e701a5694d372321150f0b07050301130d8f010100000d8b020101413408030a37090402020c050201ae00390101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_01Block34 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1493,2,true⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 176 0xe93020100000e8b0245030c0b1c021f15031107010c050e891900054701ff0100050601fb0100050601f10100050601eb0100050601d90100052f01d50211034632060c04010e0c0a0d00053301cf021a022b2e02020316060d1c040c050dcd020300000dcb1800051c01c70208040c114602171d02010d0901020e050200000dc11700050601bd0100050601b70100050601ad010005060197010005060191020100000d8d02010900450101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_01Block35 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,2,true⟩,⟨1493,1,true⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 212 0xe93020100000e8b0212040211030f260d0405013115040e050e891b00053101ff0100050601fb0100050601f10100050601eb0100055401db0211061101271805020131060b06020e050dd91400053501d502080d050118013c07022c07090404010102041400063b01cf02120718180d0b11041b0f01010402190110050dcd020300000dcb1c00052001c702110601040a0220250405011921020605010212050200000dc11b00050601bf0100050601b70100050601ad010005060197010005060191020100000d8d02010900450101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_01Block36 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1493,1,false⟩],1495,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1361component_01Block33 (.cons rankEight1155Head1361component_01Block34 (.nil)))
      21 1590 0xee10200050601cf0100050601bd0100050601b101000506019f020103000507b9010101001801010605dc01000bdb2afb098614bd938585f109a7b799c8bf06e9dbd781fb038d92b3989501eea4d1f4f37ce8c3a4ed38de87a88322859dfeb50bacb4d4e709d0c9d4a508e3cceae1039aedf1b702f6c4a3cb01f6c1f7a101a0c1ead75295fd8b25acf38516b4c5830bdec8dd06e7d28d0399e5a50188ccb77cc2cb69d691239cdb238ad515919d09cdd306b2dd0399f1018b000501b6013ac71ff3220bdb07001a01b601df01000601b601e72b87098614d290f1b99509b0fc8582db06f0dafb93870390a9acabc901f098e7b3df7de8b69581399898cfaf22a88ee2e90bb884f6a309dab8d49908eccc95c5039e92f1b302f9c4879701f8bec48501a1e6a7d352ea96d725d395f916cbc0af0beaccb106eecfa1039d89990189d8b37dc2976ac2b523c0e7238ad515a6f109d7bf06b2dd039d950189000601b601831ff3220be706001a01b601cd01000601b601f32b93098614e78eddecb909bac0f0bcf706f7da9fa4930393c0a5befd01f28cfcf2cb7ee8a9859539d2a9f6db22caffc79d0bc3d597df09e4a7d48d08f5cbc0a903a1b7f1af02fcc3eae301fabb90e901a38ae4cf53beb0a325f9b8ed16e2bbdb0bf6d08506f5ccb503a0ad8d018ae4af7ec1e36baed923e4f3238ad515bcc509e1ab06b2dd03a0b90189000601b601bf1ff3220bf306001a01b601bb01010000000bfb2b9b098614f58da68ed109c0eee2e3df06fcaf8cda9b0395cfcbcbf501f3afe0c7937fbdcafacd39f98ae6a322e2a08a950bcbb5ae8709eaf1d48508fbcb87c103a3d0c6d702fec3d7eb01fbe3c48101a3f8b7f753f6c1ab2692fae516f1e3a30bfed2bd06fa9fed03a2c585018bc1d77f96eb6bf6f123fcfb238ad515cafd09e7f306b2dd03a2d10190000501bf013be71ff3220bfb07001a01bf01af01010000010700810e9f02000c872ba70986158a8b92c1f509cab3ce9dfb0783aeb0eba70398e6c4dfa901f5a3f685ff0180bdbdeae13ab39c8dcf238590eec90bd785cfc309f4e0d3f90984cab2a503a6f5c6d30381c3bbb701fde090e501a59cf4f354cadaf726b99dd91788decf0c8ad69107819d8103a5e8f9018ccdd3018096b76ce39524a187238ad515e0d109f1df06b2dd03a5f50199000601bb01a31ff3220c8706001a01bb019e01000501bb019702000c8d2bad09861594ca88dbc709cf9683fb890786ee82f3ed039ab281a98301f69e80e5b50180fdb7a2eb3ad0a4e1a52396c9a0e30bdcede0a109f9d893f309898a87d703a8c886d1038383ad9d01fedeb79701a5ef93b154f4e7dd26ccaf9317949ca50c90d7fb0784dbcb03a7baf3018d93d10180d69d6d99a724b38d238ad515ebbb09f6d506b2dd03a7c7018f000601bb01c11ff3220c8d06001a01bb0196010200000e9102000c912bb10986159bc9acecd309d2acfd8ebd078998b9cef1039bb9d4afbf01f6efb2cfd90181a8889dc73ae3d5998923a299c29f0be0ddebb509fcfd93ef098c89eba303a9d4b1a5038483a3e101ffb2d0e301a6a5fd855590f0a126d9908f179bf0890c94d997078785a703a8c6ef018dc2a5018180e16dbdb324bf91238ad515f2d709f9f906b2dd03a8d30195000601cf01d51ff3220c9106001a01cf0190010200000902121507031854540c0b020c12000702fb010e8902000c972bb7098615a688a386a509d78fb2ebcb078cd88bd7b7039d8590f99901f7e9bdaf8f0181e881d5d13b80ddecdf23b3d1f4b90be6c5fc930a81f4d3e90990c9c0d503aba6f1a30385c395c70280b0f79501a6f89bc355bafd8726eca1c917a7addf0c9adb81078ac3f103aa98e9018e88a30181c0c76df3c524d197238ad515fdc109feef06b2dd03aaa50190000501bb013cf31ff3220c9707001901bb010e88010200000dff02000c9f2bbf098615b486eba8bd09ddbda592b30791acf98dbf039f94b7869101f98ca183d70182bda3cb893ba7bedca723caf2b7b10beea692bb0a88bed3e10996c987ed03adbfc6cb0387c382cf0281d9aaad01a7e5eeeb55f38e8f2785e3c117b6d5a70ca2ddb9078f97a903acb0e1018ee5cb018295cf6ebbdd24e99f238ad5168bf90a85b706b2dd03acbd01dfa574fb3d9b1ff3220c9f0bd50ad10983038101e701a5694d372321150f0b07050301130dfe010201bf00270101000100
      (by decide) ⟨747, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_01Block37 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,false⟩],1495,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1361component_01Block32 (.cons rankEight1155Head1361component_01Block29 (.cons rankEight1155Head1361component_01Block30 (.cons rankEight1155Head1361component_01Block31 (.nil)))))
      20 1254 0xd3901a902154f041521090204010119010c050ea7020314001828010ec50203000501dc01050601a7020100000e97020109001001010602f301000be72b8d098614dce080869b09b5e5e8dff506f4a08082890391f7a2f5a701f194aec6b17ea992a4ef39b5ce90e122b9e28a870bbdf683ad09dfb7e2d708eccc95c5039fe7f69d02f9c4879701f9beadab01a1e6a7d35394e4b925e6c4f716d78fe10bf0d7bf06eecfa1039eddd7018a9f9d7dc2976ac2b523c0e7239cdb15a6f109d7bf06b2dd039d95018b000601b901831ff3220be706001a01b901c3010100000eb302000bf32b99098614f1e8d286b709bfafc89a9906fba2f0d7bd03958fedb3b301f389c1d2857fa9c6fa9b39effdabf522dce4e7930bc9cca2b109e9abeca308f5cbc0a903a38ecee102fcc3eae301fbbbfc8701a38ae4cf53e9a9ad268cfbc316ee96f50bfce1ab06f5ccb503a283a3018babe17ec1e36baed923e4f3239cdb15bcc509e1ab06b2dd03a0b90193000601bd01bf1ff3220bf306001a01bd01b2010203000704ad01a702000bfb2ba1098614ffeeb3b19f09c5e0dd96b106fffa9190b50397a09f87bb01f4acf984bd7fff94dde33a96f293ad22f491a59b0bd1b0b78909eff99dab08fbcb87c103a5a8b4b902fec3d7eb01fce585ef01a3f8b7f754a1d7a526a6cacb16fdc6ad0c84e7f306fa9fed03a49cab018c89b97f96eb6bf6f123fcfb239cdb15cafd09e7f306b2dd03a2d1018d000501b8013be71ff3220bfb07001a01b801a601000505ea010c872bad09861594f785b1bb09cfaabcd0d50786fd81e5e9039ab8e9c5c701f6a28c90910180ffc9b38f3ad1a1aec123979482a70bdd86d68d09f9eda6f70984cab2a503a8cf8cfd0381c3bbb701fee2d4cb01a59cf4f354f69c9926cd81971794cdc10c90f1df07819d8103a7c1f7018d95fd018096b76ce39524a187239cdb15e0d109f1df06b2dd03a5f5018c000601b801a31ff3220c8706001a01b8019501010000000c8d2bb30986159fbbaeb1c909d48facade7078abeba90c3039c858ee4cd01f79cd5d5fb0181bfe3dde53aeeb8fc8b23a8d5b0ed0be2f1e5cf09fee7abdd09898a87d703aaa2b99f038383ad9d01ffe1bbf901a5ef93b155a0bed326e09cbd17a0918b0c96f6d50784dbcb03a994dd018ddc9f0180d69d6d99a724b38d239cdb15ebbb09f6d506b2dd03a7c70192000601bf01c11ff3220c8d06001a01bf018d01010000010700810e8902000c912bb7098615a6be9f86fd09d7a7f6ebf3078cea8aacff039d8da7ced101f7eeb1af970181eacacfc93b81f3afe723b4abcff10be6e3effb0a828e84a1098c89eba303abafac8b038483a3e10280b680ed01a6a5fd8555bcd5cf26ed848117a7e8e70c9af9f9078785a703aaa1a1018e8b8b018180e16dbdb324bf91239cdb15f2d709f9f906b2dd03a8d30199000601bb01d51ff3220c9106001a01bb0188010200000e8102000c972bbd098615b182c8878b09dc8ce6c9850790abc2d7d9039ed9ccedd701f8e8faf5810182aae4fa9f3b9f8afdb123c5ecfeb70becceffbd0a878889870990c9c0d503ad82d8ad0385c395c70281b4e89b01a6f89bc355e6f88927809fa717b3acb10ca0feef078ac3f103abf487018ed1ad0181c0c76df3c524d197239cdb15fdc109feef06b2dd03aaa501dfa574fb3cf31ff3220c970bdb0ad10983038101e701a5694d372321150f0b07050301130e80010201be00250101000100
      (by decide) ⟨747, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_01Block38 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1489,1,true⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 2378 0xdff02000ca32bbf098615b3d888b0b509dda883e7bb07919dadbae7039f8dabf7e901f98880e1bf0182bb86bfa13ba6bd918f23caa4d7890bee8c9d830a88a8d4b90999c8ebb903adb89c930388c2f9930281d4f7a556000601b101c0cbb727858e9915b4c38f0b9bc1d105c9efdf13000501b1018ee3936edfe924f5a322fed11693950f000701b101adc901f4a574fb3daf1ff3210ca30e001a01b101fe0100050fdb01f502000cab2bc7098609e3d3df80830795f0ce99cf03a19bf5808101faaaaccce70183908b95f93bcd90dbb723e1bd9da10bf5e9df8b0a8ef0b3d1099fc8b2d103afd0919b038ac2e69b0282fcf0dd4f000501ae014ef3e19f279ec7b115c2bdb70ba2e9a905cdc18714000601ae01c09b6fa881258dab22fed116a1cd0e000701ae01afe102000601ae01d71ff3200cab06001a01ae01f401000605f801af2bcb098609e6e9cccca707989a9ec98303a2a399c48d01fafbc2c2bb0183bacdc1a53be0bac0cb23ed89c0ad0bf9d8c08f0a9294a39d09a2c8969d03b0dc8bdf038bc2dcdf0283d0edb94b000601b5018dac9327aba3fd15c9bacb0ba6bd9505cfa9db13000501b5018feedf6fcc8d2599af22fed116a8e90f000701b501b0ed02000501b5013deb1ff3200caf07001a01b501ef010009039501df02000cbd2bd9098609f1f68c97a507a0abf7eef903a5fcd9b2b701fd97cf9ea10184cfb5d8ff3ca48ce2d12495d4bb970c879c93dd0a9dd1e9e709ad87b2e703b4c5f8cd038f82bbcd0285f6e1fb4f000501e0014fe6f2a927d7e88715e1f0d10bb3a2cf05d5d88114000601e00191cd70cab725c3bd22fed116c28b0e000701e001b4d702000601e001b11ff3200cbd06001a01e001de01020000110301020101190b25150317011305110401020114000000025702060302012e130227000501010d08c201c12bdd098609f58bf9e3c907a2d5c89ead03a783fdf6c301fde8e593f50184f9f884ab3cb7b6c7e524a1a0dea30c8b8af4e10aa0f5d9b309b08796b303b5d1f391039082b2910286caded74b000601b50180bd9d27e4c4d315e8ede50bb6f6bb05d7c0d513000501b50191c09170eec325cfc122fed116c9a70f000701b501b5e302000601b501c51ff3200cc106001a01b501d9010009049101d302000cc72be3098609f9ecde95ff07a69480e5bb03a8cef4dcd501fee2c684b30185b9dbc5ad3cd4b59fc324b2d392f50c90f186a70aa5ebc0e509b4c6ebe503b7a3eaf70391c2a3f70287c8d9e14f000601ae01a6edcb27f7cfc515f3a9c30bbcb49d05da9dd313000601ae0185f771a4d525e1c722fed116d4910e000801ae01b501000601ae01e31ff3200cc706001a01ae01d2010006048b01c92be5098609fbb7d4fc9107a7a8e8fd9503a992c6fedb01ff8b90ff9d0185cefcdb833cde8a928d24b8b9a4bb0c92e8b6e90aa7bdb8cb09b686ddcb03b7e9e8990392829f990287f2d88f4b000601ae01b3d38527fdfdeb15f6e88d0bbe9e9305db91fd13000601ae019d9971b6db25e7c922fed116d7df0e000701ae01b7fb02000501ae013eed1ff3200cc907001a01ae01cf01010000000ccd2be9098609fecdc2c8b507a9d2b9acc903aa99ebc2e701ffdca6f4f10185f9bf86af3cf1b3f7a124c485c7c70c96d797ed0aaae1a89709b986c19703b8f5e2dd03938295dd0288c6d4eb52000601af01cd9df9288adab715fde5a10bc1f1ff05dcfad113000501af0192cbdd7bd8a125f3cd22fed116defb0f000701af01b98702000601af01811ff3200ccd06001a01af01cb01010000010700810dc502000cd32bef098607ad90f1f3d703abe4e2a8f90280d687e5af0186b9a2c7b13d8eb2ceff24d5b7fc990c9cbda9b30aafd78fc909bdc696c903bac7dac30394c287c30289c4cff553000501a80150f3cea7289de5a91688a0ff0bc7afe105dfd7cf14000601a80191c37bd8a12685d322fed116e9e50e000701a801bad902000601a8019f1ff31f0cd306001a01a801c401000507fe010cd52bf1098607aea5da8bb103aca8b4caff0280fed2e0990186cec3dd873d9887c1c924db9e8ddf0c9eb4d9f50ab1a987af09bf8688af03bb8dd7e503958282e50289eecea346000601d40180b3e128a493cf168bdfc90bc999d705e0cbf913000601d401a8e57bd8a1268bd522fed116edb30e000701d401bb9f02000601d401a91ff31f0cd506001a01d401c1010100001505300b0b02130301141a01011a0e00000011120d050e0a5f1602012b05140202011028000a06b1010cdb2bf7098607b1e492d2bf03adf3abb1910281f8b3d0d701878ea79e893db58699a724ecd0c2b10ca49aebbb0ab69eeee109c3c5dde103bcdfcfcb0396c1f4cb028aecc9ad46000601ab01a6e48f28b79ec116969ba70bced7b905e3a8f713000501ab0193eecb7bd8a1269ddb22fed116f89d0f000701ab01bcf102000601ab01c71ff31f0cdb06001a01ab01bb010100000db102000ce52c81098607b7cc9bc98103b0c5c6dbaf0283c3aab6e90187f8cd8ab73de5aed6992589cf9a8f0cadefde850abeb8c5df09cb8596df03bfbdc1f5039981dcf5028cbec1934f0005019f0151e6dfb128d785ff16a7d4990bd7e98705e7eec9140005019f0194e2f57bd8a126bbe522fed1178aa30f0007019f01bfcf020005019f013ff922f31f0ce507001a019f01b0010005019f019b02000cf92c9509860286d998838d0189cd98e3933ec5ffcffd25c3ccc9cb0cc199c3990aceebf3db09da8488db03c4f9a6c9039e81adc9028fe2b0df3d0005019f0152e6d5f52996d4fb16cac5fd0bea8ca305f0f9ed140005019f0196cbc97bd8a126f7f922fed117aeaf0f0007019f01c58b020006019f01dd22f31d0cf906001a019f019a010005019f019502000cff2c9b09860287d2f8f3cb018a8cfca4953ee2fea7db25d4fefe9d0cc6ffd4df0ad3e1db8d09dec3de8d03c6cb9eaf039fc19faf0290e0abe93d00060199018d86a329a9dfed16d581db0befca8505f3d6eb13000601990191af7bd8a12789ff22fed117b9990e0007019901c6dd02000501990140fb22f31d0cff07001a01990194010200000d9102000d832c9f0986018ab7becfc13ef6a88cef25e0cba1a90ccaeeb5e30ad785cad909e1c3c1d903c7d798f303a0c195f30291b4a8c5019fb8e2c553a6d19729b6bcb916dbfeef0bf39df105f5bfbf02f388e30197bff37bd8a127968322fed117c0b50ddab506ffdd03c7e901f4a57ffb418f22f31c0d830bd10ad10983038101e701a5694d372321150f0b07050301130d900102019c00390101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_01Block39 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1489,2,true⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 152 0xe99020005060191010005060185020100000e810700050601f50100050601f10100050601df0100052001db020b02050101203b020212071113080201011300073801d30100050601d10100050601cd0100050601c50100050601c30100052001bd021102010401191c140c03070101200d17040112050200000db11b000506019d010005060195020100000d9102010900450101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1361component_01Block40 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,2,true⟩,⟨1489,1,true⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 148 0xe99020005060191010005060185020100000e810700050601f70100050601f10100050601df0100051c01db0219010f09410501180711060112010e1100053601d30100050601d10100050601cd0100050601c50100050601c30100051e01bd021b0202190b0d2f01180e07050e06010210050200000db119000506019d010005060197020100000d9302010900450101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_01Block41 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1489,1,false⟩],1491,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1361component_01Block38 (.cons rankEight1155Head1361component_01Block39 (.nil)))
      23 1737 0xef10203000501fc01050601d50100050601c30100050601b70202000607c7010101000508fc01200edb010bd52af1098621f3b88797f514abd4eadb93099fbdead7fd06e3f1ce9eb1038abfa3c7ff01ecd995ab997bfdf8f28738adce9cc921e895aadf0ba2dcb8f509c8ad94af08df8d95af03988f86e502f584b1e501f4efb7a3019fefcc9951cfe7e1258d80cf16a1b3c90bd4c5d706e493c3039787af0187d7e57c82e5699fff238ad522fed11586b309c8dd06b2dd03989f0190000601b901a91ff3230bd506001a01b901ef01000505e301e702000bdb2af7098614b69094b0bd09a49ecf8ab306e7b086e5bf038c8a9aae9101edd2f69bd77cbddcb38938caccf4a721f9c7dfb10ba8c2cabb09cda2fbe108e3cceae10399e0fecb02f6c4a3cb01f5edb2ad01a0c1ead751f9e68f25a08bc116aceda70bdac5b906e7d28d0398d8e101889dcb7cc2cb69d691239cdb22fed115919d09cdd306b2dd0399f1018d000501ba013ac71ff3220bdb07001a01ba01e6010203000802f001e72b83098614cb86e7db9109ade097ef9f06eeacf7f3db038fa087fab501efc6b7fcd37dbda3b58d3984caa3e3229cacc8d50bb48eedc709d78ecac508eccc95c5039d84ee9702f9c4879701f7e9a8c101a1e6a7d352cde2eb25c6a1a516c3e0e30be6c4fd06eecfa1039bfbc50189a9977dc2976ac2b523c0e722fed115a6f109d7bf06b2dd039d950189000601b601831ff3220be706001a01b601d30100050a90010bf32b8f098614dffdbb85e509b7a1e0d48b06f5a9e981f70392b5f5c6d901f1b9f9ddcf7ebceab79139bec7d39f22bf91b1f90bbfdb90d309e0fa99a908f5cbc0a903a0a8dde302fcc3eae301f9e59ed501a38ae4cf53a1dfc725ecb78916dad49f0bf2c4c106f5ccb5039f9ea9018ab4e37ec1e36baed923e4f322fed115bcc509e1ab06b2dd03a0b9018a000601ba01bf1ff3220bf306001a01ba01c10101000001070081000bfb2b97098614edf79da29d09bdcdbbecd306f9fd89e0df0394c4becef101f2dca5c8f77f91ef8de939e59b9dc722d6a9f8910bc7b8d2db09e7c1f8c108fbcb87c103a2c0d2eb02fec3d7eb01fb8d988d01a3f8b7f753d9ddaf2685f0a116e9f6c70bfac49906fa9fed03a1b5c1018b91eb7f96eb6bf6f123fcfb22fed115cafd09e7f306b2dd03a2d10194000501bb013be71ff3220bfb07001a01bb01b5010100000ea502000c872ba309861582edf0ccf109c78f84d1bf0780f9faeefb0397daac9b9501f4cfe7a9f3018091b68fed3a9f98cd8322f98ee1b50bd384f5e709f1adc7a50984cab2a503a5e4c2b70381c3bbb701fd898ea101a59cf4f354adda8b26ac86851780ea830c86c3dd07819d8103a4d8a5018c9db7018096b76ce39524a18722fed115e0d109f1df06b2dd03a5f50195000601bb01a31ff3220c8706001a01bb01a401000501bb019d02000c8d2ba90986158da99aa29b09cbefe983f50784b8b3b6890399a5a381a701f5c9c89ab10180d199d0ef3abc97a4e1238ac196870bd8eb87ad09f6a3aed709898a87d703a7b6ba9d038383ad9d01fe8789ab01a5ef93b154d7d8b926bf90f7178ca3e10c8cc3bf0784dbcb03a6a9d7018ce39d0180d69d6d99a724b38d22fed115ebbb09f6d506b2dd03a7c7018f000601bb01c11ff3220c8d06001a01bb019c01000501bb019702000c912bad09861594a68bb0b709cf85d6d0990786e283e5bd039aacc7c5b301f69ade90850180fbdbfc9b3acfc189f523968db9930bdcd9e8b109f9c79ea3098c89eba303a8c2b4e1038483a3e101fedb868701a6a5fd8554f3d7ad26cbedc31793f4f50c90c3ab078785a703a7b5a3018d91e1018180e16dbdb324bf9122fed115f2d709f9f906b2dd03a8d3018f000601bb01d51ff3220c9106001a01bb0196010200000e8f02000c972bb30986159ee1b585e109d3e6bb82cf078aa0bcaccb039bf7beabc501f794bf80c30181bbbfbd9d3aecbfe1d323a7bfede50be2bff9f709febd85d50990c9c0d503aa94acc70385c395c701ffd9819101a6f89bc3559dd5db26def8b5179faed30c96c38d078ac3f103a986d5018dd7c70181c0c76df3c524d19722fed115fdc109feef06b2dd03aaa501dfa574fb3cf31ff3220c9701a1001a01b4018e01020000000c9f2bbb098615acdb97a29909da92969b97078ef3dd8bb3039e8687b3dd01f8b6eaebeb018290c493f53b9393abfb23bed8b3fd0bea9dbbff0a8584e4ed0996c987ed03acaca1cf0387c382cf028180fac9019fb8e2c54ea780c326f8b1cd15adc5fb0b97ede505c8878b02f388e3018eb4cf6ebbdd24e99f22fed1168bf90ddab506ffdd03acbd01f4a574fb3d9b1ff3210c9f0bd10ad10983038101e701a5694d372321150f0b07050301130e83010101b7002b0101000100
      (by decide) ⟨745, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_01Block42 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1487,1,true⟩],1579,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      27 2262 0xf040528082b021b13040b0203040402100000001f23043d012d020113060a1f000b08d501ab2bc5098615bdf8b485b309e1fcc699dd0794d2e6d79103a0d497b39f01f9ffa7d1f90182f9c5c3a73bc2f187a923dbaa9dff0bf3e3b4d50a8d91e3cf099fc8b2d103af85f6c5038ac2e69b0282d0adc351000501b1014ef3e19f2797e7ef15c2bdb70ba2e9a905ccc5d914000601b101a7c56fa881258dab22f8cf16a1cd0e000701b101afe102000601b101d71ff3210cab06001a01b101f701000508cf01f302000caf2bc9098609e591ee82b90796fc83f0dd03a1dba4d69301fad0afcda50183a480c6fb3bd697c39523e6f4c1f30bf7d1c0d10a90b58b8309a2c8969d03b091d981038bc2dcdf0283a49be74f000601b1018dac9327a4c2a315c9bacb0ba6bd9505ceae8513000501b1018fd6816fcc8d2599af22f8cf16a8e90f000701b101b0ed02000501b1013deb1ff3200caf07001a01b101f201000501b101e102000cbd2bd7098609f09cb9b0fb079f8caa8aa703a5b49390a901fcec8bbcff0184b8cf93e13c99de94cf248fb8bfc90c8592eac30a9bf0d4f909ad87b2e703b3faf1d3038f82bbcd0285c9dde54f000501b1014fe6f2a927d0fed915e1f0d10bb3a2cf05d4db9f14000501b10190f8d370cab725c3bd22f8cf16c28b0f000701b101b4d702000601b101b11ff3200cbd06001a01b101e001000501b101dd02000cc12bdb098609f3b1e199d707a1b5c7a3f303a6bba0b39d01fdbd93b8ab0184e38a97b53cad84d0bb249b82e3bd0c8980f6bf0a9f93fcad09b08796b303b586d48f039082b29102869dcc894f000601b10180bd9d27ddd98d15e8ede50bb6f6bb05d6c3cb13000601b101a78f70eec325cfc122f8cf16c9a70e000701b101b5e302000601b101c51ff3200cc106001a01b101dc010200000dd502000cc72be1098609f891dcf6e107a4f3b38aa503a885f4a7cb01feb6dfb1ad0185a2e2dcf33cc9feaa9d24acb299ab0c8ee688b90aa488f7bb09b4c6ebe503b6d8a7e90391c2a3f702879bb1bf55000601b501a6edcb27f0e0db15f3a9c30bbcb49d05d9a08d13000501b50191ece971a4d525e1c722f8cf16d4910f000801b501b501000601b501e31ff3200cc706001a01b501d401000904b601d302000cc92be3098609f9dcb0eb8f07a68881d78b03a8c9baf98501fedfa3af830185b8809edd3cd3d1c89324b297aba50c90dd8eb70aa5dacb9509b686ddcb03b79e99870392829f990287c5a8d14f000601d601b3d38527f78df515f6e88d0bbe9e9305da94a313000601d601848771b6db25e7c922f8cf16d7df0e000701d601b7fb02000501d6013eed1ff3200cc907001a01d601d201020000383b02030c120f01010e0b010c00000002011812270a1d0e0505030113020e24000b078b01cd2be7098609fcf1d8d3eb07a8b19ef0d703a9d0c89bf901ffb0abaaaf0185e2bba2b13ce6f883ff24bde1cf990c94cb9ab30aa8fdf2c909b986c19703b8a9fbc303938295dd02889996f54b000601ab01cd9df92883e8a915fde5a10bc1f1ff05dbfccf13000601ab01b2c37bc2ff25f3cd22f8cf16defb0e000701ab01b98702000601ab01811ff3200ccd06001a01ab01cd010005048201c702000cd32bed098607abef8ad78903ab9b9c90a70280a9f7a3b10186a293e7ef3d83f1dde124cf9185870c9ab0acad0aadf2edd709bdc696c903b9fbcf9d0394c287c3028996fcab49000501af0150f3cea72896eff71688a0ff0bc7afe105ded99114000501af0192f89d7bc2ff2685d322f8cf16e9e50f000701af01bad902000601af019f1ff31f0cd306001a01af01c601020000010700810dc502000cd52bef098607ad83d9a3ef03abdee2e1e10280d2bba1870186b7b1a9d93d8dc4fbd724d4f697810c9ca7b2ab0aafc4c1b109bf8688af03bac1c0bb03958282e50289c0f3bd53000601a80180b3e1289d9d91168bdfc90bc999d705dfcda713000601a8018fbb7bc2ff268bd522f8cf16edb30e000701a801bb9f02000601a801a91ff31f0cd506001a01a801c401020000000cdb2bf5098607b0c1c58aa103ada9b6d68f0281cc879a890186f789ef973daabed5b924e6a5ccef0ca28cc4a50ab4b9bcbf09c3c5dde103bc9394950396c1f4cb028abed8f34c000601ab01a6e48f28b0a4df16969ba70bced7b905e2a9e913000501ab0193d5957bc2ff269ddb22f8cf16f89d0f000701ab01bcf102000601ab01c722ed1f0cdb06001a01ab01bd010100000db302000ce52bff098607b6a8ce8a9f03affb97edb1028396db8eb70187e19db8a93ddadeeb8725839fa6d10cabdfe29b0abcd1df8109cb8596df03bef0caab039981dcf5028c90accd4f000501d20151e6dfb128d086e116a7d4990bd7e98705e6eed714000501d20194c9ab7bc2ff26bbe522f8cf178aa30f000701d201bfcf02000501d2013ff922ed1f0ce507001a01d201b2010200000e35110106110103010101082305180110000000150102021823190302030302170113110c01122c000a03db010cf92c93098603b59eda9bf50286ac82f7930189b5c4cacd3ebb9f96a325bd92da950cbf869e870acd82a48509da8488db03c4abb6d7039e81adc9028fb3d481400005019c0152e6d5f5298fcae516cac5fd0bea8ca305eff8b3140006019c01b1d77bc2ff26f7f922f8cf17aeaf0e0007019c01c58b020006019c01dd22ed1e0cf906001a019c019d010005019c010cff2c9909860287a5cef0950189f59d908b3ed898f08525cec290830cc4ebb0810ad1f79f9309dec3de8d03c5fd8ab1039fc19faf0290b1b9b73a00060196018d86a329a2d2b316d581db0befca8505f2d4f513000501960196f7b17bc2ff2789ff22f8cf17b9990f0007019601c6dd02000501960140fb22ed1d0cff07001a019601970100050196010d832c9d0986018a9fd893df3eebbfabf125da8cb3f70cc8d9bbfd0ad59ac6c709e1c3c1d903c788eced03a0c195f3029185a7db019f9daddb53a6d19729aface716dbfeef0bf39df105f4bda102f2c8fd0197a5ed7bc2ff27968322f8cf17c0b50ddab506fec303c7e901f3fb7fe5418f22ed1c0d830bcf0ad10983038101e701a5694d372321150f0b07050301130d930101019300330101000100
      (by decide) ⟨789, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_01Block43 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1487,1,true⟩],1491,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1361component_01Block42 (.nil))
      24 1997 0x110403090d021519140301013311050110000000090e19192c0218020e0802090f010e23000a07f1010bd52aef098621edcdfeb4ab14a89598d2cd099df2ae8ea306e2dcb2f0ef0389fbba84e101ecb0bcb6877be8d0b4d938a3f680d721e2ad9a810ba0e4b3ab09c6dad4b108df8d95af0397c8f1bb02f584b1e501f4c5aabd019fefcc9951c1e3bf2586d091169dc9d70bd2c58906e493c30396c1b10187c0bb7c82e5699fff238ad522f8cf1586b309c8dd06b2dd03989f0190000601b601a91ff3230bd506001a01b601f301000509d2010bdb2af5098614b2cedc85e309a2d2a9ebad06e69a9ed7a1038bc68df98f01edaa88af897ca8a8fa9738c0efdab921f3dccfef0ba6c9c5a509cbcfcfbf08e3cceae103999ac59502f6c4a3cb01f5c38ff301a0c1ead751ebdad12599d7df16a981b90bd8c3e706e7d28d039892bf018886957cc2cb69d691239cdb22f8cf15919d09cdd306b2dd0399f1018a000501d3013ac71ff3220bdb07001a01d301e90100050b88010e010130180c0901011924050202020f000a06c8010ed702000be72b81098614c7c1e2ec8f09ac92a1a5c106ed95f6a485038edbb5e1eb01ef9da0a18d7da7da859338fae38dfd2296bbbbcb0bb293e99909d5b9c5db08eccc95c5039cbdecc902f9c4879701f7bedadf01a1e6a7d352bfc8f525bfe6fb16bff0fd0be4c1a306eecfa1039bb4db018991c97dc2976ac2b523c0e722f8cf15a6f109d7bf06b2dd039d95018e000601bd01831ff3220be706001a01bd01d601020000010700810ec502000bf32b8d098614dcb4e9d2bb09b5d298dfd506f491cdf0e90391f0ddcac701f190b893917ea78b908f39b4d6c1c122b99aa7a70bbdde8d8d09dfa3bbf708f5cbc0a9039fe193fd02fcc3eae301f9baa5cb01a38ae4cf5393b79925e5f69716d6e0c10bf0bedf06f5ccb5039ed6f7018a9cfd7ec1e36baed923e4f322f8cf15bcc509e1ab06b2dd03a0b90197000601b901bf1ff3220bf306001a01b901c4010200000eb902000bfb2b95098614eaac98ec8309bbfce8b18d06f8e488a4810393fef890af01f2b2c889e97efc8197b739dba3b99922d0aeef8f0bc5baa58509e5ea8adf08fbcb87c103a1f8d8f502fec3d7eb01fae2829301a3f8b7f753cbabb125ffaaff16e680990bf8bd8706fa9fed03a0eddf018af9f57f96eb6bf6f123fcfb22f8cf15cafd09e7f306b2dd03a2d10193000501ed013be71ff3220bfb07001a01ed01b801020000220211070c0c0f090f04020330020a090101010114000000090b010101010103081f1e12030219180c0802031432000b01e501872ba1098614ff9f9fd2af09c5bcdfeba106ffdfdff0e50397949ff98b01f4a5dffbed7ffbb2a2b33a9596ecdd22f38ddaeb0bd184c8f909efd480fb0984cab2a503a59c80a90381c3bbb701fcddccff01a59cf4f3549f99d526a5ba9b16fcefdd0c84bac307819d8103a48ffb018c85a9018096b76ce39524a18722f8cf15e0d109f1df06b2dd03a5f5018a000601e601a31ff3220c8706001a01e601a701010000050c02021b0c0c0b0117160f18190e000000061515152b030202310a0204030102010101122a000a0796010c8d2ba709861589d8e385c509ca9cdbc8ab07839dcbd7970398def3edb901f59fabf4ef0180bb8ae7f13ab290c6bf2384bd90d90bd6e9daf309f4c8fc8909898a87d703a6edd483038383ad9d01fddbb2b501a5ef93b154c990e726b8c1e91788a7bf0c8ab9a10784dbcb03a5e189018ccb830180d69d6d99a724b38d22f8cf15ebbb09f6d506b2dd03a7c7018c000601b801c11ff3220c8d06001a01b8019f01000601b801912bab09861590d4bad2a909cdb283b1870785c6e8f0e30399e68190ad01f5f0b3f09b0180e5c5ebc53ac5b782ab239087b4cd0bdad7e6ef09f7eca3bd098c89eba303a7f9b6bf038483a3e101feafa0d901a6a5fd8554e58af326c59c9d178ff7ab0c8eb8b5078785a703a6ecbd018cf9bf018180e16dbdb324bf9122f8cf15f2d709f9f906b2dd03a8d301dfa574fb3cd51ff3220c910197001a01b40199010005049f010c972bb10986159b8dfe85bf09d291ff8e91078984d4d795039bb0d584db01f6e9ffe99d0181a59eb1833ae2b0dc8d23a1b6eabb0be0bcf8e909fce19ecb0990c9c0d503a9cb8a990385c395c701ffad868f52000501b7014df3eadb26d8a3eb159fcbd30b90c68d05c3bbfd14000501b7018dbf996df3c524d19722f8cf15fdc10f000701b701aaa502000501b7013cf31ff3210c9707001a01b70191010100000e8702000c9f2bb9098615a985ad9f8709d8bccedfc9078dd78f8aad039dbeefcac301f88c8fdff50181fa94b8ab3b88fdd3e523b8cbb2a30be89990e10a83a7edb30996c987ed03abe2cf910387c382cf0280d4e2d75b000601b401a780c326f1d8d315adc5fb0b97ede505c78cd513000601b4019c916ebbdd24e99f22f8cf168bf90e000701b401acbd02000601b4019b1ff3210c9f06001a01b4018601020000000ca32bbd098615b08184ebeb09dbd1f6c8a5079080aca3f9039ec5fcedb701f8dd97dba10182a4cfbbff3b9ca48fd123c495d6970bec879cdd0a86cb94e70999c8ebb903aceeb1cd0388c2f9930281a8d0fb019f9daddb4ec0cbb726feb38715b4c38f0b9bc1d105c8f58102f2c8fd018ecacd6edfe924f5a322f8cf1693950ddab506fec303adc901f3fb74fb3daf1ff3210ca30bcf0ad10983038101e701a5694d372321150f0b07050301130e81010101b7002f0101000100
      (by decide) ⟨745, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_01Block44 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1487,2,true⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 187 0xe9b020005060193010005060189020100000e830700051e01f9021a010205011801131b0217121f071101101300053a01f30100050601e30100050601dd0100050601d70100050601d30100052201cf02090401010116020f092f012d030c010401010204141700053f01c90100051d01c7021502012b151d030f08121f010c050dc5020300000dbf1800050601b50100051c019f020602030418600b0105060a0503080e050200000d99020100000d9502011f00450101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_01Block45 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,2,true⟩,⟨1487,1,true⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 200 0xe9b020005060193010005060189020100000e830700051c01f9021a180412022603060d0c1d080309100006018801f30100050601e30100050601dd0100050601d70100053701d50212261e0410050725071203040c050dd31200053701cf02040601180411011a14020101390409010101121500053f01c90100051d01c7021202133802170b25010c09040c050dc5020300000dbf1800050601b50100051c019f0202020118101010180b1e100707020e050200000d99020100000d9502011f00450101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_01Block46 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1487,1,false⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1361component_01Block43 (.cons rankEight1155Head1361component_01Block44 (.nil)))
      18 399 0xefb02070218010e10270101011812030f010a0101121600051401f5023a3a02031815010202090b030c0f00055401eb0100053801d9022812180b2302170a080502010c050ed71200051b01c70219030b061f2b0202011701170d05010710050ec5020300000ebb020100000ea902010e020811076c211a1905090a010e050200000ea1020702060d1538073c070203010c050248001601010a31011a0a1808102d011703160f0105060e00000006060703051817042703021603090a040414010114000000002b000601bf010bd12aeb098621e1ffecb4af14a199c185e9099add86a5c706e0b395d7a30388f4ace1ed01ebdfb4badb7bbe95b1853890cfc4eb21d6e2f68d0b9cf6a7af09c3b7acfd08dc8db1e30396bd8eff02f484bba101f3f1bc99019fb8e2c551a5e9b324f9f5dd1695f9eb0bcec5f506e1e9e70395b5fd018791ff7bd8a168fbf322fed122f8cf14ff9709c5b906b2dd03979301dfa574fb3a951ff3230bd10bcf0ad10983038101e701a5694d372321150f0b07050301130ef9010101b900050101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_01Block47 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,false⟩],1489,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1361component_01Block37 (.cons rankEight1155Head1361component_01Block36 (.cons rankEight1155Head1361component_01Block35 (.cons rankEight1155Head1361component_01Block41 (.cons rankEight1155Head1361component_01Block40 (.nil))))))
      18 106 0xef10200050601e90100050601d50100050601c30100050601b70100050601a70100052a019d01002257010ee10200050601cf0100050601bd0100050601b1020100000ea1023d081b0810100817011807110f06030110050e9f020300000e9702012400210101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1361component_01Block48 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1483,1,true⟩],1579,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      27 2287 0x13043b080e0407041918130b000501ee014402020a0a4007031a2b0a00050101011002000b01da01ab2bc1098615b6c5c6f6bf09dece94cd9107929797d295039fc4dc99db01f9a99ddc9d0182ccba9e833baeb1df8d23cf849fbb0befd6dfe90a89d4c3cb099fc8b2d103adf1c199038ac2e69b0281f7a78f51000501d4014ef3e19f278aa8eb15c2bdb70ba2e9a905cacefd14000501d4018ef6996fa881258dab22eccb16a1cd0f000701d401afe102000601d401d71ff3210cab06001a01d401fd01010000150801053117190f200e0b010c0000000c02570a1503090f070903060c22000b07a901af2bc5098609e1e2b0eedd0794bfcec09103a0cbbafa9f01f9fa89e2f90182f6e6d2a73bc1d1c8a923dacac4ff0bf3c3c1d50a8cf6dacf09a2c8969d03aefcf3c5038bc2dcdf0282caf8c34b000601b1018dac932796feef15c9bacb0ba6bd9505ccb6d913000501b1018fa4c56fcc8d2599af22eccb16a8e90f000701b101b0ed02000501b1013deb1ff3200caf07001a01b101f701000502df01e702000cbd2bd3098609ece993e4a7079ccd8ec18303a4a386cc8d01fc9583fabb01848b8289a53c8580f8cb248380c8ad0c8180988f0a98aeab9d09ad87b2e703b2e4e3df038f82bbcd0284efd5b94f000501ae014fe6f2a927c3abfd15e1f0d10bb3a2cf05d2e1db14000601ae01c6df70cab725c3bd22eccb16c28b0e000701ae01b4d702000601ae01b11ff3200cbd06001a01ae01e601000608d801c12bd7098609effdb085f3079ef5c5aeff03a5a9e5acd101fce5f081970184b5aebdc93c98a0e1e7248ec6edf10c84ecf9fb0a9bd0c2a109b08796b303b3f0968b039082b2910285c3a6ed4b000601b10180bd9d27d0828115e8ede50bb6f6bb05d4c9b713000501b10190f58b70eec325cfc122eccb16c9a70f000701b101b5e302000601b101c51ff3200cc106001a01b101e1010100000ddb02000cc72bdd098609f4dbdab8a507a2b297d3f903a6f3f3bdb701fddf928ba10184f4f18bff3cb590bfd1249ff0a6970c8ad08cdd0aa0c3e4e709b4c6ebe503b5c1a1cd0391c2a3f70286c0e0fb55000601b501a6edcb27e3838715f3a9c30bbcb49d05d7a58113000601b501bacd7b98bb25e1c722eccb16d4910e000801b501b501000601b501e31ff3200cc706001a01b501da01000908d001d902000cc92bdf098609f6a5e8c98b07a3c6b38af703a7b7a2edd901fe87c88ecf01858a87a6913cbee0b49f24a5d3b8f90c8cc6bdd30aa294f0a909b686ddcb03b686fae30392829f990286eac9d54f000601e401b3d38527e9ae8915f6e88d0bbe9e9305d898ef13000501e40191d1e37b98bb25e7c922eccb16d7df0f000701e401b7fb02000501e4013eed1ff3200cc907001a01e401d801020000150402030b0d080424130301013e010301030102140000001f0316040c0c180808030301010315180c0507011432000a0ad7010ccd2be3098609f9ba84ead707a5eee9f8f303a8be81ce9d01fed8b495ab0185b4b3dab53cd2809dbb24b199debd0c90b39fbf0aa5b787ad09b986c19703b792ad8f03938295dd0287be9b894c000601b501cd9df927f6848d15fde5a10bc1f1ff05da80cb13000601b501808f7b98bb25f3cd22eccb16defb0e000701b501b98702000601b501811ff3200ccd06001a01b501d3010009048801cd02000cd32be9098609fe98af9d8907a9abbc9ded03aa888fdf8301ffd1d69fb50185f3f6a8eb3ceeeffba524c2c396e30c9696b2a10aaaaaa9f309bdc696c903b8e3b8d10394c287c30288bbd5974f000501ab0150f3cea7288985931688a0ff0bc7afe105dcdc9514000601ab01c5d17b98bb2685d322eccb16e9e50e000701ab01bad902000601ab019f22e1200cd306001a01ab01cc01000506ce01cb02000cd52beb098607aabfd7d4eb03aacbbf8fa501fffa8ca2e30186898cc2fd3cf8bfeff324c8a6a9c50c988ce3970aabfbb5b509bf8688af03b9a991e703958282e50288e5bdf149000601a80180b3e1288fb095168bdfc90bc999d705ddd08313000501a80192dce77b98bb268bd522eccb16edb30f000701a801bb9f02000601a801a922e11f0cd506001a01a801ca01000506c2010cdb2bf1098607adfca9f9e503ac95cda08b0280f3aeaced0186c8cf91b33d95afcddd24d9cfe1eb0c9deff5f90ab0eed7fb09c3c5dde103bafa9da90396c1f4cb0289e2f7ff46000601af01a6e48f28a2b19b16969ba70bced7b905e0abcd13000501af0193a2a97b98bb269ddb22eccb16f89d0f000701af01bcf102000601af01c722e11f0cdb06001a01af01c3010103000701af01b902000ce52bfb098607b3e1b38cdb03aee6ba91b50282bdbcbdd30187b2be948d3dc5bf94e324f6bfbfd50ca7bfeac70ab98491c509cb8596df03bdd6db97039981dcf5028bb483c149000501a90151e6dfb128c288a516a7d4990bd7e98705e4eef314000501a9019496977b98bb26bbe522eccb178aa30f000701a901bfcf02000501a9013ff922e11f0ce507001a01a901b801000901a901a302000cf92c8f098603b48893f4890285d1d8df9f0189869c99c13ea5dea2ef25b09efba90cbadfd3e30ac9af84d909da8488db03c38fd6f3039e81adc9028ed69ac543000501a30152e6d5f52981b6b916cac5fd0bea8ca305edf5bf14000501a30195fdf37b98bb26f7f922eccb17aeaf0f000701a301c58b02000601a301dd22e11e0cf906001a01a301a201020000010700810d9d02000cff2c9509860286cafae9a90189c5dee7f73ec2ce80d925c1c8b3cf0cc0c2e6c50acea2a79f09dec3de8d03c4e0e2b5039fc19faf028fd3d4d3470006019f018d86a32994b7bf16d581db0befca8505f0d189130006019f01c3b57b98bb2789ff22eccb17b9990e0007019f01c6dd020005019f0140fb22e11d0cff07001a019f019c010200000d9902000d832c99098602879be6f0850189f08b9c9b3ed5ede9f525cd8ed9930cc4afc8b10ad1c4bea309e1c3c1d903c5ec94e103a0c195f30290a7a687019ee6c48753a6d19729a18dc316dbfeef0bf39df105f2b8e502f1c9b10196f1e17b98bb27968322eccb17c0b50ddab506fc8f03c7e901f3a77fb9418f22e11d0d830bcb0ad10983038101e701a5694d372321150f0b07050301130d98010201a200330101000100
      (by decide) ⟨789, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_01Block49 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1483,2,true⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 184 0xea102011911731d020141010305030f000574010e9902000506018f020100000e890700053c01ff020c04020301010119300c0c180f0202020c0602050201161900051801f902090736180902030201010c2101010e0c101300052c01e70100050601e30100050601db0100050601d90100051a01d5020f1f020c0c0b0c01320d02080c050200000dcd1500050601cb0100050601c50100050601b90100050601a301000506019d020100000d9902010900450101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_01Block50 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1483,1,true⟩],1485,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1361component_01Block48 (.nil))
      27 2266 0xbcf2ae5098621d0cad1b4b51496dffdd2d30995fd8ac8bd06dcf5a9f0f10387a9d8edbf01eae5e8c1d97afebcebc737f3d5eb8921c5b3c09f0b979195b509bec2b1ef08dacdbffd0394ebbba502f3c4bfff01f2f3d6e3019f9daddb50fbf2a124e6ee8f168ac2890bc8c79706e0d4f90393e4ef0186cca57bc2ff68e9ed22f8cf22eccb14fbc909c3e706b2dd0396cd0191000601bf018b1ff3230bcf06001a01bf0183010100000f8102000bd12ae7098621d6afdac7ab149a9ccff7cd0997c798d9a306de89c5a7ef0387ed889de101eb8e9ec5877b93d385d937fda5dfd721cb96d3810b9987c6ab09c093bdb108dc8db1e30395b194bb02f484bba101f39dbfbd019fb8e2c55189eabf24ed9991168ea8d70bcac68906e1e9e70394aab10186e3bb7bd8a168fbf322fed122eccb14ff9709c5b906b2dd0397930199000601e601951ff3230bd106001901e6010f8001020000333101180a05090d090101010c0000006018181701100503160101020d08010126000b0aca010bd52aeb098621e1f9eced9714a195f4c1c1099adbb4faef06e0b1fc95eb0388f3e6fea501ebdf8acbe37bbdffb9fd3890c5c8f321d6dcf8c50b9cf4a89709c3b5d4b508df8d95af0396bcc6e702f584b1e501f3f190f1019fefcc9951a5dafb24f9ef951695f5f30bcec3ed06e493c30395b5b5018791e77c82e5699fff238ad522eccb1586b309c8dd06b2dd03989f0190000601b901a91ff3230bd506001a01b901f90100050bf601f102000bdb2af1098614abcbebb0af099fb9dfada106e3eecebae5038abdf58f8b01ecd8acd5ed7bfdc288b338adb5a6dd21e886b0eb0ba2d7baf909c8a8f6fb08e3cceae103988dd2a902f6c4a3cb01f4eecaff01a0c1ead751cfc3d5258cf09b16a1a9dd0bd4c0c306e7d28d039785fb0187d7a97cc2cb69d691239cdb22eccb15919d09cdd306b2dd0399f1018d000501b6013ac71ff3220bdb07001a01b601f001000504be010be72afd098614c0b7d98e8b09a8f6b4928506eae7f384d9038dd291b0d701eecaf0ea817cfcc7a59f38e794e2b1228ad9a1b70bae9de0bd09d28fbc8708eccc95c5039bafe9ad02f9c4879701f6e9bf9b01a1e6a7d352a3958925b2f2a716b891b10be0b9ef06eecfa1039aa7870188e2ad7dc2976ac2b523c0e722eccb15a6f109d7bf06b2dd039d95018a000601cf01831ff3220be706001a01cf01dd010100000529021e1c0704020113031a18010e1400070687010ecb02000bf32b89098614d5a3c6ebe709b2b388f6e906f1e197cecd0390e6add2a301f0bdb4fe957dfbccc28b39a0f49e8522adac92830bb9e4868109dbf6819308f5cbc0a9039ed280b102fcc3eae301f8e4b3b701a38ae4cf52f6e6bd25d8f4b316cef9850becb39b06f5ccb5039dc8930189edb17ec1e36baed923e4f322eccb15bcc509e1ab06b2dd03a0b9018e000601b901bf1ff3220bf306001a01b901ca010200000ebf02000bfb2b91098614e3968fffcf09b8dbc1ba8106f6b285aac50392f3eb93ab01f1df8d8bcd7ed0a5aad339c7b3f0bd22c4b8dd8b0bc1bdc9d909e2baaf9b08fbcb87c103a0e8e58902fec3d7eb01fa8bd69f01a3f8b7f753aec7b525f2a0bb16de93bd0bf4aee306fa9fed039fde9b018aca897f96eb6bf6f123fcfb22eccb15cafd09e7f306b2dd03a2d101dfa574fb3be71ff3220bfb019f001a01b701be01000607b601872b9d098614f881fdddab09c298969ee506fdaba9f4b903968887b4f701f3d1d19fe17fcfaac7bf3a8193ac9122e78bcdd70bcd83ef9d09eca0f4a70984cab2a503a48afc8d0381c3bbb701fc86cabb01a59cf4f3548298e92698a2c716f4fb910c80a88f07819d8103a2ffa7018bd58d018096b76ce39524a18722eccb15e0d10181000701b401a5f502000601b401a31ff3220c8706001a01b401ad0100060394018d2ba309861582b7f4cc9909c6f6c0d1970780e7fc99b30397d295c5dd01f4caf3a9eb01808eed95f53a9e8389fb22f8b585fd0bd2e781ff09f19496ed09898a87d703a5dc87cf038383ad9d01fd8484c951000601e001b3efb926aba3cd158e92e10b87b4bf05bd858b13000601e0019acf6d99a724b38d22eccb15ebbb0e000701e001a7c702000601e001c11ff3210c8d06001a01e001a501010000150418053d04011f1002070507060e0000001002010202190a250c01071d1b1102031028000a05da010c912ba709861589b199968d09ca8adcf2e3078390b387af0398d8f4a6a101f59bdfb0c70180b999ca993ab1a2f3972383fbabc10bd6d3e3eb09f4b6adf1098c89eba303a6e7b9fb038483a3e101fdd7d5fd52000601b401cdbaad26b7f9d115958ff50b8b88ab05beece713000501b4018cc8fb6dbdb324bf9122eccb15f2d70f000701b401a8d302000601b401d51ff3210c9106001a01b4019f010005049f010c972bad09861593e79084fb09cee987a5950786cd85aca9039aa382b78701f69581bad10180f8dc98cf3ace92d1812395a4e3e70bdcb6f6cd09f9a9d0b70990c9c0d503a8b8c5bd0385c395c701fed5908b52000501b7014df3eadb26cafad7159fcbd30b90c68d05c1c8b114000601b7018ebd6df3c524d19722eccb15fdc10e000701b701aaa501f3a774fb3cf31ff3210c970e001a01b70197010100000e8d02000c9f2bb5098615a1d9d998e309d591bfe8ad078b9df388a1039cb0bff88f01f7b6d9c8890181cdb581973af4d2a3b923acb1aeef0be490baa509ffedfebf0996c987ed03aacfaa950387c382cf01fffcb2f35b000601b401a780c326e4a6df15adc5fb0b97ede505c597e913000501b4018deb956ebbdd24e99f22eccb168bf90f000701b401acbd02000601b4019b1ff3210c9f06001a01b4018c01020000000ca32bb9098615a8d2fde2d709d8a5dc89f9078dc6a9f69d039db79ed8d301f887c5cee50181f7e1b5bb3b87f28cd523b7f7d4b30be7fd9c910a839095c30999c8ebb903abdadcc10388c2f9930280d084a7019ee6c4874ec0cbb726f0fce315b4c38f0b9bc1d105c6ffc502f1c9b1018e99c16edfe924f5a322eccb1693950ddab506fc8f03adc901f3a77fb93daf1ff3210ca30bcb0ad10983038101e701a5694d372321150f0b07050301130e87010101b700350101000100
      (by decide) ⟨742, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_01Block51 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,2,true⟩,⟨1483,1,true⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 238 0xea1021207122b0b110202013002090509010113000574010e9902000506018f020100000e890700053801ff02011f3b04021b1202010302170c0f00051e01f9021504040201061218180d0103041704170a0802020301161900053001e90100050601e30100050601dd0100050601d90100053d01d502030301013029070d070411010501091010050200000dcf022018120608100b080101010101181601010d040814050dcd3200053101cb0100050601c50100050601b90100052501a50202130815032302040302010118180b020301060214050da3020300000d9d020100000d9902012800450101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_01Block52 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,false⟩,⟨1483,1,false⟩],1485,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1361component_01Block50 (.cons rankEight1155Head1361component_01Block49 (.cons rankEight1155Head1361component_01Block51 (.nil))))
      21 156 0xf018301040103020118220c18022009040c0709100006018301f301000d0183010f040412090a0e18130202012e01010e020302041415003b7d010f85020100000f830800051e01fb0215061603061e2101011917010d06020410050200000ef11900050601df0100051f01cd021101040131260603010e150d17020e050ecb020300000ec11a00050601af020100000ea702010900270101000100
      (by decide) ⟨742, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_01Block53 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1481,1,true⟩],1561,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      32 2522 0xc9f2bb30986159e83ef95d109d3bbf8acdf078a81a5879b039be9a88ef501f78bfebc930181b785a5cd3aeabccba323a6a4ad950be28c8f8709fe9187850996c987ed03aa85d7d70387c382cf01ffd09b8153000601b701a780c326ddcde515adc5fb0b97ede505c49db313000501b7018dd2d76ebbdd24e99f22e6c9168bf90f000701b701acbd02000601b7019b1ff3210c9f06001a01b7018f010100000e8b02000ca32bb7098615a4fbfa9e8d09d6cfceeae3078ca9a8dfaf039cefefcea101f7dcdcc8c70181e1aab2993afdd98b9723b1e8d3c10be5f89beb0a81b2d5f10999c8ebb903ab90f1fb0388c2f9930280a3ddfd5b000601b401c0cbb726eaa1d115b4c38f0b9bc1d105c684e713000601b40180fb6edfe924f5a322e6c91693950e000701b401adc902000601b401af1ff3210ca306001901b4010e8a02000602f901ab2bbf098615b2ec90af8509dcf6fbe6eb0790f9b08fd7039efcfeccf901f8fe98e1af0182b5f4cbb13ba4928aff23c8f1a0990bedd0b5b30a87f5f3c9099fc8b2d103ada7a6c3038ac2e69b0281cae3f551000501c5014ef3e19f2783c9a915c2bdb70ba2e9a905c9d3cf14000501c5018eddc36fa881258dab22e6c916a1cd0f000701c501afe102000601c501d71ff3210cab06001a01c501ff01010000110403223401040318021e130c12000809e601fb02000caf2bc3098609e08ad2a4ef0793a1b3e7eb03a083c68ca501f9cef6ede30182e099d7fd3bb7aecaf323d4b5c6c50bf1bcc2970a8b97c2b509a2c8969d03aeb2c0e7038bc2dcdf02829ea6f14f000601ae018dac9327909d9515c9bacb0ba6bd9505cbbb8313000501ae018f8be76fcc8d2599af22e6c916a8e90f000701ae01b0ed02000501ae013deb1ff3200caf07001a01ae01fa01000602df01bd2bd1098609eb8fc0fdfd079badc0dcb103a3dac0a9ff01fbe9c099990183f49bc4873bfad2aac923fce4ccdf0bfef6eef50a96cd96af09ad87b2e703b299dce5038f82bbcd0284c2d1a34b000501b1014fe6f2a927bcc2cf15e1f0d10bb3a2cf05d1e4f914000601b101ade570cab725c3bd22e6c916c28b0e000701b101b4d702000601b101b11ff3200cbd06001a01b101e901000502df01e502000cc12bd5098609eea397bc81079dd5c4b4c503a4e187e9ab01fcba9ea5cd01849ec0d0d33c8deeeabd2488a8f38b0c82e2fbd90a99eee59b09b08796b303b3a4f789039082b291028596949f4f000601ae0180bd9d27c996bb15e8ede50bb6f6bb05d3ccad13000501ae0190dc8970eec325cfc122e6c916c9a70f000701ae01b5e302000601ae01c51ff3200cc106001a01ae01e4010006049001c72bdb098609f380d9998707a191c9f8e303a6aaf388ad01fdb3abb89b0184ddf8a3c53caad9caab2499cfaccd0c88c58eef0a9ee19bbd09b4c6ebe503b4f5debf0391c2a3f7028693b8d94b000601b101a6edcb27dc949d15f3a9c30bbcb49d05d6a7bb13000601b101a1bf7b839925e1c722e6c916d4910e000801b101b501000601b101e31ff3200cc706001a01b101dd01000509cf01db02000cc92bdd098609f4cac4b88907a2a5cbe4ed03a6ee96e88301fddbdabeb50184f38ae9eb3cb4a7eaa5249fb1bfe30c8abb95a10aa0b282f309b686ddcb03b5bbabd10392829f990286bd9a974f000601b101b3d38527e2be9315f6e88d0bbe9e9305d79b9513000601b101b8d17b839925e7c922e6c916d7df0e000701b101b7fb02000501b1013eed1ff3200cc907001a01b101da01000504a201d702000ccd2be1098609f7de9af68d07a4cdcfbd8103a7f4dea7af01feacb8cae901859daff6b73cc7c4aa9924aaf5e68f0c8ea7a2850aa3d3d1df09b986c19703b6c6c5f503938295dd028790dd934f000601ae01cd9df927ef91ff15fde5a10bc1f1ff05d982c913000501ae0191e6f57b839925f3cd22e6c916defb0f000701ae01b98702000601ae018122db200ccd06001a01ae01d601000605cb01d32be7098609fcbbdcd39307a889d5819f03a9bec9c6b101ffa5c5ddb70185dce7c9a93ce4af8a8724bc9c9fd10c9489b59b0aa8c6888109bdc696c903b897adab0394c287c302888e81cd4b000501c30150f3cea728828fe11688a0ff0bc7afe105dbddd714000601c301acab7b83992685d322e6c916e9e50e000701c301bad902000601c3019f22db200cd306001a01c301cf0101000015010324241103012a0402090d0202021016000707ea010dcd02000cd52be9098607a99dd6eda903aa81eda68701ffcdf4e3d10185f1fa8fcf3cedfdaa8124c1feb2e70c95ffbbcd0aaa96efb709bf8688af03b8dcfabd03958282e50288b7e38b4a000601ab0180b3e12888b9d7168bdfc90bc999d705dcd1b113000501ab0192c3bd7b8399268bd522e6c916edb30f000701ab01bb9f02000601ab01a922db1f0cd506001a01ab01cc010005059b01c702000cdb2bef098607acd9dcb1c703abcbd8c5890280c781f69f0186b1b1e2c13d8ae889ef24d3a4eca90c9be1cee30aaf89a5d909c3c5dde103baade1f30396c1f4cb0289b587c549000601af01a6e48f289bb7b916969ba70bced7b905dfacbf13000601af0188f37b8399269ddb22e6c916f89d0e000701af01bcf102000601af01c722db1f0cdb06001a01af01c601020000010700810dbb02000ce52bf9098607b2bde5cdf903ae9c8ba3b7028290ed95a101879b8ec1ff3dbaefa9d124f08fcc970ca5afeedd0ab79daae709cb8596df03bd89e3cd039981dcf5028b85eefb53000501a20151e6dfb128bb898716a7d4990bd7e98705e3ef8114000501a20193fccd7b839926bbe522e6c9178aa30f000701a201bfcf02000501a2013ff922db1f0ce507001a01a201ba01000503e0010cf92c8d098603b3bcf0e0930285a4c3d3a50188eec880fb3e9afde99525a9e58bf30cb8ccaed10ac7c5b58309da8488db03c2c1e781039e81adc9028ea7bde7400005019f0152e6d5f528faaca316cac5fd0bea8ca305ecf485140005019f0195e4817b839926f7f922e6c917aeaf0f0007019f01c58b020006019f01dd22db1e0cf906001a019f01a5010100000d9f02000cff2c93098602869dd0e5f30189adffd3ed3eb7e8c98325bb8bc5b50cbeaec1e70accb7eba509dec3de8d03c492ceb7039fc19faf028fa4e2a1430006019f018d86a3298daa85070009019f01efcf93030006019f01a9b77b83992789ff22e6c917b9990e0007019f01c6dd020005019f0140fb22db1d0cff07001a019f019e010200000d9b02000d832c9709860286eeaef2a70189d8a4e0b93ecb8588f725c6cfebe10cc29acecb0acfd9ba9109e1c3c1d903c59de8db03a0c195f3028ff8a59d019ecb8f9d53a6d1972999fdf11497c38d0ac9a39305f1b6c702f189cb0196d7db7b839927968322e6c917c0b50ddab506faf503c7e901f2fd7fa3418f22db1d0d830bc90ad10983038101e701a5694d372321150f0b07050301130d9a010201a2003d0101000100
      (by decide) ⟨780, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_01Block54 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1481,2,true⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 169 0xea502000506019b01000506019101000506018b020100000e810700051d01fd021d1a111b140602022c0718010c050dfb1200053d01eb0100050601e50100050601df0100050601dd0100050601d70100050601d10100051f01cf020b0a02031602182f011c0d1307060e050dcd1400051f01c70100051f01bd0209460509060204240803040c0c010e050dbb020300000da71a00050601a1020100000d9d02010900450101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_01Block55 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1481,1,true⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1361component_01Block53 (.nil))
      24 2111 0x19042709010b1808051820040106050f000506b2011e2e0203090c0a080302300102010e0302031213000b069c01cb2adf098621bf9bb5fbd3148caa86e3e509919ee0968b06d9b8d7cbf70385dfcadcd901e9ecc6b7cf7abefa9d9137d6e68d9f21b48a87f90b91ae82d309b9cf8fa908d7cddcb103939aafe302f2c4c9bb01f1f69cd5019ee6c48750d289c724d3ed8915ff8e9f0bc2cac106deab9d039294a9018686e37b98bb68c5e122eccb22e6c914f4ad09c0c306b2dd0395c1018f000501bc0139f71ff3230bcb07001a01bc018d01000601bc01cf2ae3098621cae3c8b4b71493a291eca10994b2b6d48f06dbe0dba48b0386e6929c8501eabda4c4837ae99fa9dd37ea82cd9321bfceaea50b959a8fb709bcf0de9508dacdbffd0394a5ca8702f3c4bfff01f2c9dfd1019f9daddb50edf59b24e0c0f51686da930bc6c7cd06e0d4f903939f950186b5877bc2ff68e9ed22f8cf22e6c914fbc909c3e706b2dd0396cd018f000601bc018b1ff3230bcf06001a01bc018701000601bc01d12ae5098621d0c7d1d0e91496de97b0bf0995fca1f39106dcf4dd90950387a9b5fbdb01eae5d3ca9d7afeb1f08337f3d0ed8d21c5b0c1bb0b979095e909bec1c5cb08dc8db1e30394eb979902f484bba101f2f3c18f019fb8e2c550fbeb8524e6eaeb168ac08d0bc8c69306e1e9e70393e4cb0186cc997bd8a168fbf322fed122e6c914ff9709c5b906b2dd039793018f000601bc01951ff3230bd106001901bc010f8301010000000bd52ae9098621dc8fe489cd149dd6a2b8fb09998ff8b19506df9ce0e8a90388affdbb8701ebb6b1d6d17ba8d6fccf3886edad8121d0f4e7e70b9afca2cd09c1e394b708df8d95af0395f6b1bd02f584b1e501f3c7848b019fefcc995197d6d924f3bed716928c810bccc39f06e493c30394efb70186fabd7c82e5699fff238ad522e6c91586b309c8dd06b2dd03989f0197000601e201a91ff3230bd506001a01e201fd0101000012040131260104010207131208170e000000190401032b010923031a180c080202011028000a0bcb010bdb2aef098614a88ab385d5099dedba8e9b06e2d8e6acc70389f9e8da8901ecafbee99f7be88ecfc138a3d88cef21e29ba1a90ba0deb5e309c6d5cad908e3cceae10397c798f302f6c4a3cb01f4c4a8c501a0c1ead751c1b8972586bcb9169dbdef0bd2bef106e7d28d0396bfd90187bff37cc2cb69d691239cdb22e6c915919d09cdd306b2dd0399f1018a000501bd013ac71ff3220bdb07001a01bd01f3010103000601bd010ee102000be72afb098614bcf2d49f8909a7a8bdc8a706e9d0f1b583038d8dbf988d01eea1d98ebb7ce6fdf5a538ddadcccb2284e894ad0baca2dc8f09d0bab79d08eccc95c5039ae8e7df02f9c4879701f6bef1b901a1e6a7d35294fb9325acb7fd16b4a1cb0bdeb69506eecfa10399e09d0188cadf7dc2976ac2b523c0e722e6c915a6f109d7bf06b2dd039d95018e000601ba01831ff3220be706001a01ba01e00102000001070081000bf32b87098614d1daf5b8bd09b0e3c182b306f0c8fcbdbf0390a195d69101f093f3b3d77de5ed9b893997838ca722a7b587b10bb7e782bb09da9fa3e108f5cbc0a9039e8ab6cb02fcc3eae301f8b9baad01a38ae4cf52e8be8f25d2b3c116cb85a70beaadb906f5ccb5039d80e10189d5cb7ec1e36baed923e4f322e6c915bcc509e1ab06b2dd03a0b90194000601b901bf1ff3220bf306001a01b901cd010100000ec302000bfb2b8f098614dfcb8bc9b509b78aedfebb06f59983ede70392aea4d4e901f1b5afccbf7ebab7b4a139bdbc8c8f22bebdd4890bbfbf9c8309e0e2c1b908fbcb87c103a0a0eb9302fec3d7eb01f9e0c0a501a3f8b7f753a095b725ebdb9916da9d8f0bf2a7d106fa9fed039f96b9018ab2937f96eb6bf6f123fcfb22e6c915cafd09e7f306b2dd03a2d101dfa574fb3be71ff3220bfb019f001a01ba01c201000501ba01b102000c872b9b098614f4b3ace2e909c0c5f1b8c706fc918ef6a30395c1fb92ed01f3a7c9f1db7fb9a6da8539f791cbeb22e18ac78d0bcb83c2af09eac7adfd0984cab2a503a3c2b9ff0381c3bbb701fbdb899901a59cf4f353f3d8b32691d6dd16f180eb0bfe9ef507819d8103a2b6fd018bbcff018096b76ce39524a18722e6c915e0d10185000701b601a5f502000601b601a31ff3220c8706001a01b601b001000501b601a902000c8d2ba1098614fee7bdafc309c5a3b395cd06ffcd94bac103978be6b1ef01f4a0d784a97ff8deacf73a93fcabd922f2b180cf0bd0e5d5c509efb9e49f09898a87d703a593a1b5038383ad9d01fcd8add354000601b701b3efb926a4d4bf158e92e10b87b4bf05bc8c8913000601b70182b56d99a724b38d22e6c915ebbb0e000701b701a7c702000601b701c11ff3210c8d06001a01b701a801000501b701a302000c912ba509861585dfc8b7ff09c8b789d3d10781f59892d5039892adf19b01f4f1b590dd0180a383b9c33aa798ebcd22fdf5a6fb0bd4d1e2a909f2dbb38b098c89eba303a69ebbd9038483a3e101fdabf0cf55000601b701cdbaad26b1a8ab15958ff50b8b88ab05bdf3bd13000601b701b0d96dbdb324bf9122e6c915f2d70e000701b701a8d302000601b701d51ff3210c9106001a01b701a2010200000e9b02000c972bab0986159093d984d909cd94cbb0d70785b19dd6f30399dc99909d01f5eac2a3ab0180e2bb8cb53ac483cbbb238f9be0bd0bdab3f5bf09f7cde9ad0990c9c0d503a7efa38f0385c395c701fea99589019ecb8f9d4df3eadb26c4a68d159fcbd30b90c68d05c0cecb02f189cb018cf68f6df3c524d19722e6c915fdc10ddab506faf503aaa501f2fd74fb3cf31ff3210c970bc90ad10983038101e701a5694d372321150f0b07050301130e9a010201ba002d0101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1361component_01Block56 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,2,true⟩,⟨1481,1,true⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 187 0xea502000506019d01000506019101000506018d020100000e810700052301fd0201030402010810300a0a020101171801150412050dfb1800054101eb0100050601e70100050601df0100050601dd0100050601d70100050601d10100052301cf020b071b1c0d1d01020101012603041306010212050dcd1800052701c70100052701bd02071304010a33040101020318180d010201030201010116050dbb020300000da72200050601a1020100000d9d02010900450101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_01Block57 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1481,1,false⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1361component_01Block55 (.cons rankEight1155Head1361component_01Block54 (.nil)))
      21 110 0xf8f021101030201260818021105010c060715030c010c1700052e010f89020100000f850800050601ff0100052201f502210201170f15160204020402013207030302060214050200000ee11d00050601cf0100050601c30100050601b3020100000ea902010900270101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_01Block58 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,false⟩,⟨1481,1,false⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1361component_01Block57 (.cons rankEight1155Head1361component_01Block56 (.nil)))
      21 121 0xf8f020401301e110502181106010801040301040412050200000f89020100000f852200050601ff0100053501f5022012040224050e060404190218090f0110050200000ee3020b01011601210f1901291d030c050ee1020300000ecf3000050601c30100050601b3020100000eab02010900270101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_01Block59 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1471,1,true⟩],1581,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      27 2280 0xc0c2907041201012d060b0b0c0000000a0301010101011818280201020201200c01031701011627000b01e401af2bb9098615a79f8b8b8709d7d3f9b3c9078d8aaeaead039d9bfde6c301f7f798a3f50181ef98f4ab3b83ffd7e523b5cccea30be799c4e10a82bbc9b309a2c8969d03abbec391038bc2dcdf0280bf8ed751000601de018dac9326eeb4d315c9bacb0ba6bd9505c6d0d513000501de018e90916fcc8d2599af22c8bf16a8e90f000701de01b0ed02000501de013deb1ff3210caf07001901de010e890101000016021611092b051814010c030102040316000609fb017501010a17281301023101020a0703031011000b09fd01bd2bc7098609e2cfa2feab07958fbbe59703a0efe0ffb901fa8fedb2ef0183829ae9f13bc6e9a4bf23ddd8e2d90bf4c8a0f30a8de7ae8909ad87b2e703afa2ba83038f82bbcd0282e1bcb54b000501b1014fe6f2a9279ab3e915e1f0d10bb3a2cf05ccf58f14000601b101b1837a98ef25c3bd22c8bf16c28b0e000701b101b4d702000601b101b122bd200cbd06001a01b101f7010005048d01f302000cc12bcb098609e5e09ccac70797b5bfd0a303a1f5b498ed01fae085dbdb0183ac9bb0853bd9f595eb23e9938d8d0bf8b184af0a918693fd09b08796b303b0acdbff039082b2910283b4b7994f000601ae0180bd9d27a6fcdd15e8ede50bb6f6bb05cedafb13000501ae018fdeff7a98ef25cfc122c8bf16c9a70f000701ae01b5e302000601ae01c522bd200cc106001a01ae01f2010006048d01c72bd1098609eab9d2fcf1079aeec5b0f503a3bdf0fefb01fbd8aa98fd0183eb9c99a33bf6c6ffed23faaaccdb0bfe8e99c90a95f4aceb09b4c6ebe503b1fc8ef90391c2a3f70284b0efaf4b000601ae01a6edcb27b9ea8b15f3a9c30bbcb49d05d1b3dd13000601ae01a3f97a98ef25e1c722c8bf16d4910e000801ae01b501000601ae01e322bd200cc706001a01ae01eb0100050dd6010cc92bd3098609ec828fe2ff079c81c7a6bb03a480dacbd501fc80b6adb30184809cbcad3c808cf8c3248087e1f50c8082cba70a97c3dfe509b686ddcb03b2c19ff70392829f990284daace14c000601b101b3d38527c08ec515f6e88d0bbe9e9305d2a6d313000601b101baf77a98ef25e7c922c8bf16d7df0e000701b101b7fb02000501b1013eed22bd200cc907001a01b101e901000502df01e502000ccd2bd7098609ef9389af9b079ea7cb91c703a586ade58901fcd0ced69f0184aa9d82c13c9398e9ef248bc28ca90c83ebaee30a9ae2c5d909b986c19703b3cbc1f303938295dd0285ada7c54f000601ae01cd9df927ccd7b915fde5a10bc1f1ff05d48cbf13000501ae0190e8f37a98ef25f3cd22c8bf16defb0f000701ae01b98702000601ae018122bd200ccd06001a01ae01e401000509dc010cd32bdd098609f3ecbfe1c507a1e0d0f29903a6ceeacb9701fdc8f393c10184e99debdf3cafead3f1249cd9cbf70c89c8c3fd0a9fd0dec709bdc696c903b59af4ed0394c287c30286a9dfdb4c000501b10150f3cea727dfc4e71688a0ff0bc7afe105d6e5a114000601b101aded7a98ef2685d322c8bf16e9e50e000701b101bad902000601b1019f22bd200cd306001a01b101dd010005039101db02000cd52bdf098609f5b4fcc7d307a2f3d2e7df03a791d497f101fdf0ffa7f70184fe9e8ee93cb9b0ccc724a2b6e1910c8bbcf5db0aa1a091c109bf8688af03b5e085eb03958282e50286d39d8d4f000601e00180b3e127e5e9a1168bdfc90bc999d705d7d89713000501e00191c4eb7a98ef268bd522c8bf16edb30f000701e001bb9f02000601e001a922bd200cd506001a01e001da01020000021e02100612130203181601010d05040102120000007602113a1001021a1701040d020102010101122e000a07ed010cdb2be5098609fa8eb2f9fd07a6acd8c8b103a8da90fdff01fee9a3e5990185bd9ef8873cd682b6c924b3cea0df0c919a8af50aa68eaaaf09c3c5dde103b7afb8e50396c1f4cb0287cfd5a34c000601ab01a6e48f27f8d6cf16969ba70bced7b905dab0f913000601ab0189e57a98ef269ddb22c8bf16f89d0e000701ab01bcf102000601ab01c722bd200cdb06001a01ab01d3010100000dc902000ce52bef098607ac8be2948f03aba8a0fdc10280b1e0cba70186a6a0a7b93d85e091f724d0a08ae10c9ae083cb0aae9ba99109cb8596df03ba898ddb039981dcf502899f889d4f000501a50151e6dfb128988cf108000901a501deefc703000501a50192fcdb7a98ef26bbe522c8bf178aa30f000701a501bfcf02000501a5013ff922bd1f0ce507001a01a501c801000502ce01b302000cf92c83098603b0c4c0fcc50283c2da97c30187f8a3869d3de59bc8d32589c3dee50cadebf4f70abeb5a6d509da8488db03bfbcb7c7039e81adc9028cbdee9143000501a90152e6d5f528d6f9b508000901a901e7ece303000501a90194e2c77a98ef26f7f922c8bf17aeaf0f000701a901c58b02000601a901dd22bd1e0cf906001a01a901b201020000010700810dad02000cff2c89098603b28cfde2d30284bafed4e50188b7a3efbb3e81edb2d5259adb9eb30cb3c98a910ac3a3bfc309dec3de8d03c18beac1039fc19faf028dbaa6a7019dc2878b538d86a328e9e6e35a000901a401eac5c503000601a401a7c17a98ef2789ff22c8bf17b9990e000701a401c6dd02000501a40140fb22bd1e0cff07001a01a401ac010200000da902000d832c8d098603b392d0fc8702858b96fdd10188e1a4b5cf3e94f9a48125a695c8e70cb7b1edcd0ac6c2a5b709e1c3c1d903c2968cbd03a0c195f3028e8da18b7ae38f854d0005019b01f6afd7030009019b01ecabb1030006019b01d5bd7a98ef27968322c8bf17c0b50e0007019b01c7e9020006019b018f22bd1e0d8306001a019b01a801020000000d852c8f09860285b3a392870188f6a4d8d93e9ebf9cd725abf2de810cb9a69fab0ac891d8b109e383b3bf03c2db9dbb03a1819195028eb6debd7af5fcb349c0fae328fcd49114868a9b0ac091c505ed9ea702eecacd0195ecbb7a98ef279c8522c8bf17c4830ddab506f4f303c8af01f1ab7eb5419922bd1d0d850bbf0ad10983038101e701a5694d372321150f0b07050301130da50101019e00330101000100
      (by decide) ⟨790, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_01Block60 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1471,1,true⟩],1485,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1361component_01Block59 (.nil))
      29 2446 0xf9902000bcf2ad9098621ade09bb4c11481ecf6eca7098cbd938ea906d5f9d2a48d038494b184e301e8f2d0cfd579ff8be0cb37b9e2b7c521a2d4d4c30b8bc6f1c109b4d8bbd308dacdbffd0391c893f102f3c4bfff01f0f88bf7019f9daddb50a883fd24c0def315f3d2c50bbcc9db06e0d4f90390c2d30185c0f17bc2ff68e9ed22f8cf22c8bf14fbc909c3e706b2dd0396cd0194000601bf018b1ff3230bcf06001a01bf019801000501bf019502000bd12adb098621b3bfa5809f1485a5fcccf9098e85cff4b706d78cd499d30384d79ad1bd01e99adce48b7a948c83d537c3a8b09b21a8b1e9dd0b8dbba39f09b6a7eecd08dc8db1e303928da4ef02f484bba101f1a1c9a9019fb8e2c550b5ede324c783ad15f7b59b0bbec6c506e1e9e7039187cd0185d7ef7bd8a168fbf322fed122c8bf14ff9709c5b906b2dd0397930193000601bf01951ff3230bd106001a01bf019401000501bf018f02000bd52adf098621befdb897db148c98888e9d099196c9c0d306d9b2d884df0385dcedeaf101e9eaf58cf77abe8cc9e937d6b4a1c721b3ec94910b91a486db09b9c6d4c108df8d95af039397c6eb02f584b1e501f1f4c48d019fefcc9950d1c1af24d3cca115fefac70bc2c09906e493c3039291c1018685eb7c82e5699fff238ad522c8bf1586b309c8dd06b2dd03989f0193000601bf01a91ff3230bd506001a01bf010510cd010f8502000bdb2ae5098621d09ad4faf51496c399b0930995effff2fd06dcebdde5b10387a5aad0ff01eae399ca997afd8db38737f3868bc921c583d3df0b97819bf509beb4edaf08e3cceae10394e6f9e502f6c4a3cb01f2f0fca301a0c1ead750fafee124e6b9cf168aa2c90bc8b6d706e7d28d0393e0af0186cae57cc2cb69d691239cdb22c8bf15919d09cdd306b2dd0399f101dfa574fb3ac71ff3230bdb01a0001901b9010f8402000501b901f102000be72af1098614ab99bbf3ff099fa2ecd7d106e3dde9a6d5038ab6a49d9b01ecd3e2c4dd7bfb8f85c338aca9dfcd21e7b2d2fb0ba2bbc6a909c8919f8b08eccc95c5039885dfd902f9c4879701f4e9eccf01a1e6a7d351cdf9c5258c94ab16a0f2cd0bd4a3d306eecfa10396fe8b0187d4d97dc2976ac2b523c0e722c8bf15a6f10184000701b9019d9502000601b901831ff3220be706001a01b901f0010200000edf02000bf32afd098614bfefdeb7eb09a8d5d9bca506eacff4e7f9038dc79de9b701eec4abbfa17cf990d7ff38e5cdb3d12289e1d2970badf5f0dd09d1edd0e708f5cbc0a9039ba4c5cd02fcc3eae301f6e2dcfb01a38ae4cf52a0f4a925b1ef8716b7c2d10be090cf06f5ccb5039a9be70188decd7ec1e36baed923e4f322c8bf15bcc5018a000701e801a0b902000601e801bf1ff3220bf306001a01e801de010200002b0518182209040118050e04010b0204040101021400000063540914020129060101020a06030202102e000a0392010bfb2b85098614cdd3f5bab309aef7ccd4dd06ef9bfcbe91038fd2c49c9f01efe4dc90f97dcd91e4a7398be596a922a0d6a6ff0bb5c7b7d509d8ab9ccf08fbcb87c1039db989c502fec3d7eb01f888d2c301a3f8b7f752d89bc125cb80ef16c6cda90be883f706fa9fed039cafcf0189bac57f96eb6bf6f123fcfb22c8bf15cafd0181000701b601a2d102000501b6013be71ff3220bfb07001a01b601d1010005038f01c102000c872b91098614e2aa97fe9f09b8aab9b9b106f68e87ffb50392e3bde8bb01f1d5a58bbd7ecb93b6e339c588eaad22c385a69b0bc181e28909e287ceab0984cab2a503a0d7efb90381c3bbb701fa81c2ef54000601d9018dbf8b25f0dbcb1583d7830b81f6dd05b4d69d13000501d9018ac4b96ce39524a18722c8bf15e0d10f000701d901a5f501f1ab74fb3ca31ff3210c870e001a01d901c001020000171f49030111080e051209030c000000030a0303560c180e050509100c22000a08df010c8d2b97098614ecd5a9a09509bd83efebdb06f9c78de0870394abfacec901f2cdc9c8df7f8a94a08139e1dad4af22d49ce5e90bc6def7a309e6f5e79909898a87d703a2a7a2b3038383ad9d01fafdfb8551000601b601b3efb92683c8f9158e92e10b87b4bf05b7aeff13000601b60189b36d99a724b38d22c8bf15ebbb0e000701b601a7c702000601b601c11ff3210c8d06001a01b601b701000505ee01b302000c912b9b098614f3c7b4e1b909c094e9b7f706fbed91cb930395b1cde7fd01f39de1f1cb7fb494e69539f4e6c5db22dfd7909d0bcac7dadf09ea94cd8d098c89eba303a3b1c4af038483a3e101fbd0f5e954000601b301cdbaad269091ed15958ff50b8b88ab05b994eb13000601b301b7af6dbdb324bf9122c8bf15f2d70e000701b301a8d302000601b301d51ff3210c9106001a01b301b2010006038401972ba1098614fdf2c683af09c4ee9feaa106ffa697abe50396fa8ace8b01f49686aeed7ff395cfb33a91b8afdd22f0eecfeb0bd0a4eff909ef82e5fb0990c9c0d503a580f7a90385c395c701fccdadff50000501d1014df3eadb26a2ff9b159fcbd30b90c68d05bbedcd14000501d1018bfca96df3c524d19722c8bf15fdc10f000701d101aaa502000501d1013cf31ff3210c9707001a01d101a90101000006041b05130621040301012d01010d0304061218000704a7010e9f02000c9f2ba90986158bd6dd85f709cb909382d90783f29f81fd039985b180f301f5b6b780c50180c796dbdb3ab7d092b52387e3a4d30bd7f6b6f109f5c0b1e30996c987ed03a795bba10387c382cf01fdf3a3c756000601b401a780c326bc918315adc5fb0b97ede505bfb9a513000501b4018cd8a16ebbdd24e99f22c8bf168bf90f000701b401acbd02000601b4019b1ff3210c9f06001a01b4019e01000502eb010ca32bad09861592c8e8c79b09cea18ccef5078698a2ed89039a8b849aa701f686cfa9b10180f197a1ef3acadc83e123939dcf870bdbdf9aad09f8df97d70999c8ebb903a89fdd9d0388c2f99301fec69eab52000601b701c0cbb726c8d9f715b4c38f0b9bc1d105c19f9113000601b701869d6edfe924f5a322c8bf1693950e000701b701adc902000601b701af1ff3210ca306001a01b70199010100000e8f02000cab2bb5098615a0acffc9e309d4c2ffe7ad078ae4aac3a1039c96aacd8f01f7a6fffb890181c598ae973af0f3e6b923aa92a3ef0be3b0e1a509ff9ce3bf099fc8b2d103aab4a195038ac2e69b01ffec93f3019dc2878b4ef3e19f26e1ebdf15c2bdb70ba2e9a905c4eae902eecacd018de2956fa881258dab22c8bf16a1cd0ddab506f4f303afe101f1ab7eb53dd71ff3210cab0bbf0ad10983038101e701a5694d372321150f0b07050301130e8e010201ba00370101000100
      (by decide) ⟨742, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_01Block61 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1471,2,true⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 193 0xeab0200052301a1021d040231180e05020101130519090602050312050e9f020300000e9b1e0005060191020100000e8b0248180b0303020202140416030d090201101900051a01f90202021b16021f0c0203220e0904020205021300073e01f50100050601ed0100050601eb0100050601e50100050601df0100050601dd0100052001d50213041a09060a0c1d0101021b180d0404030112050200000dc91b00050601b30100050601ad0100050601a9020100000da702010900430101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_01Block62 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,2,true⟩,⟨1471,1,true⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 186 0xeab0200051d01a10211040501172e0c0d0318062b0c050e9f020300000e9b180005060191020100000e8b0202030218180f07020d0b0a23020109101800061801f9021504061306142f0203181107090d0102101300053e01f50100050601ed0100050601eb0100050601e70100050601df0100050601dd0100052001d50211040601161a220b0318150705040404030112050200000dcb1b00050601b50100050601ad0100050601a9020100000da702010900430101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_01Block63 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1471,1,false⟩],1473,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1361component_01Block60 (.cons rankEight1155Head1361component_01Block61 (.nil)))
      25 546 0xfa50200052001a10223010a1f060118111f18020c03030201010112050200000f9b1b000506019701000506018f020100000f850700050601f30100050601df0100052201d30215071804350303020102010101111e0e01010902141700051c01c1020100000eb90208040b02431c022702070c0104080e050200000eb302011f002401010a01ee010fa302000bc92ad30986219cc2fed1a713f7c1e5cab10987e3dcdbff06d2c0ccc3bb0382cbf49ed501e7faac92b379c08af7ad379d90cdc32191bd94f50b85e9dca709afeaa2e508d68deacb038ff8e0f702f284ce9901effbd3e1019ecb8f9d4ffec6cb24adf1c515e8aac30bb6d39d06dd96af038ef3e50184fbf77b839968b3db22e6c922c8bf14f0df09bef106b2dd0394fb0194000601ea01ed1ff3230bc906001a01ea01a2010200000b011a1816150401180f040104021601100000000b02010202170130542301132c060202102a000a01c3010bcb2ad5098621a2a2889d8513fafaebab830989ac99c28d06d3d3ceb98103838eddebaf01e8a2b8a6e979d58b9ab737a6d6c69921979aaa8f0b87de8e8509b1b9d5df08d7cddcb10390bdf1f502f2c4c9bb01f0a59193019ee6c487508cb0b124b495ff15ec8d990bb8d08706deab9d038fb8df018592f57b98bb68c5e122eccb22c8bf14f4ad09c0c306b2dd0395c101dfa574fb39f71ff3230bcb0bbf0ad10983038101e701a5694d372321150f0b07050301130f9f010101b900090101000100
      (by decide) ⟨736, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1361component_01Block64 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,false⟩,⟨1471,1,false⟩],1473,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1361component_01Block63 (.cons rankEight1155Head1361component_01Block62 (.nil)))
      25 136 0xfa50200051a01a1021e1a0a0501082d0307320f010c050200000f9b150005060197010005060191020100000f870700050601f30100050601e10100052001d3021504050117020a041e11040501013009040c121500052401c3020100000eb9021504032d01020a0e0b0204050101170111070907050416050200000eb3020127002f0101000100
      (by decide) ⟨736, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_01Block65 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1459,1,true⟩],1585,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      25 2131 0x1104010101180a02290c0103010101300d05010201010101180000002202180315121a0103181a090b030e2b000b038501bd2bbb098609d8b5b298af078dd1e989ab039dbcbbb2e501f88ad6eba30181f9b3cabd3b88d1d0b323b8b0fd850be890a9d70a83a0b0f509ad87b2e703abe090a7038f82bbcd0280d3a3b14b000501b1014fe6f2a926f1bbd515e1f0d10bb3a2cf05c788c314000601b1019ba77999a325c3bd22a4b316c28b0e000701b101b4d702000601b101b12299200cbd06001a01b10189010100000e8502000cc12bbf098609dbc3898f9b078ff5b9f1c7039ec183858901f8da9bb69f0182a388a2c13b9bc9c9ef23c3dfaca90bebf58ee30a86bbe5d909b08796b303ace9a1f3039082b2910281a5c7c555000601d40180bd9d26fdf7b915e8ede50b000501d401c8ecbf03000501d4018ec8f37999a325cfc122a4b316c9a70f000701d401b5e302000601d401c52299200cc106001901d4010e84010200001405020148020a0b2e0416040c0000000848160213050c07010414050c23000b08e901c72bc5098609e097cbc1bd0793aaf38df103a087eec0bf01f9d1c2a6d90182e1c7a6c73bb7fdc08923d4e4f39f0bf1cca6b50a8ba4f4ef09b4c6ebe503aeb6fca50391c2a3f70282a0fde34b000601c501a6edcb2790d18f07000901c501cbc2b903000601c5018da57999a325e1c722a4b316d4910e000801c501b501000601c501e32299200cc706001a01c501fd010100001602065901010a1a091605010c12000707a5010dfb02000cc92bc7098609e1deb6fcf30794bcdbc1ff03a0ca92a9d101f9f9a4cc970182f6b1d2c93bc1b9bce723dabc8af10bf3bed8fb0a8cf2cfa109b686ddcb03aefbc58b0392829f990282ca8fed50000601b201b3d3852796ef8107000901b201ccb4b703000601b201a48b7999a325e7c922a4b316d7df0e000701b201b7fb02000501b2013eed2299200cc907001a01b201fa01000809ee01000ccd2bcb098609e4ec8df3df0796e0acaa9b03a1ced9fbf501fac8e997930183a086aacd3bd4b1b6a323e5eaba950bf7a3be870a908e848509b986c19703b084d6d703938295dd02839cb4814d000601b101cd9df927a3aae507000901b101ce98b303000501b1018fd1d77999a325f3cd22a4b316defb0f000701b101b98702000601b101812299200ccd06001a01b101f5010005079201ef02000cd32bd1098609e9c0d0a681079a95e5c6c503a395c5b7ab01fbc09087cd0183dec5aed33bf0e5acbd23f6f0818b0bfcfad5d90a94f7939b09bdc696c903b1d2b1890394c287c3028497ea9f4f000501b10150f3cea727b684bb08000901b101d0eead03000601b10196897999a32685d322a4b316e9e50e000701b101bad902000601b1019f2299200cd306001a01b101ee01000508b301ed02000cd52bd3098609eb87bbe1b7079ba7cdfad303a3d7e9a0bd01fbe7f2ad8b0183f3afdad53bfaa1a99b23fcc798dd0bfeed889f0a96c4edcd09bf8688af03b296f9ef03958282e50284c0fca94f000601ae0180b3e127bca2ad07000901ae01d1e0ab03000601ae01acef7999a3268bd522a4b316edb30e000701ae01bb9f02000601ae01a92299200cd506001a01ae01ec01000508a6010cdb2bd9098609efdbfe93d9079edd8796fd03a59ed4dbf301fcdf999dc50184b1eededb3c96d59fb5248dccdfd30c84c49ff10a9badfce309c3c5dde103b3e4d4a10396c1f4cb0285bcb2c7019c9dca8f51a6e48f27cefc8359000901db01d4b6a503000501db0190f1a17999a3269ddb22a4b316f89d0f000701db01bcf102000601db01c72299200cdb06001a01db01e5010100001104021b130203260104010103181205010a0e01140000000102030218060822120302191502011701011230000a06cb010ce52be3098607a4b6919bc303a7ea87e9cd01fea684d8fb01859a82bae53cc6818f8b24aa80d5ed0c8e809ccf0aa3b2c0dd09cb8596df03b6bbc09f039981dcf502878a8cf977cab4b748f49a8727ee91bd52000901a701d8f09b03000501a70191e39f7999a326bbe522a4b3178aa30f000701a701bfcf02000501a7013ff922991f0ce507001a01a701d901010000000cf92bf7098607afe8a5a4cf03ad80ee85810281b3dbcfe70186eaa9f2f93da4d8eeb724e2e8c2a10ca0f8968b0ab3bbc8d109da8488db03bbe9989b039e81adc9028aa5c1dd7985b59350000501aa01acbcb103000901aa01e1e48703000501aa0193c79b7999a326f7f922a4b317aeaf0f000701aa01c58b02000601aa01dd22991f0cf906001a01aa01c3010100000dbd02000cff2bfd098607b39ddec0f903aec7d9c0b70282ab82c0a10187a8e8f6ff3dc18ce4d124f3ee89970ca6cfaddd0ab8a4d7e709dec3de8d03bdb6f2cd039fc19faf028ba0f7fb79bdc29553000501a801bf968703000901a801e4ba8103000601a8018bcd7999a32789ff22a4b317b9990e000701a801c6dd02000501a80140fb22991f0cff07001a01a801bc01020000010700810db902000d832c81098603afcca192db0282fac78b9d0187d2bdcf833dd484de8d24ff9cb8bb0caab492e90abbc08ccb09e1c3c1d903bec0849903a0c195f3028bf39c8f79e2f5c151000501a401cbd1eb03000901a401e69dfd03000601a401b9997999a327968322a4b317c0b50e000701a401c7e902000601a4018f22991e0d8306001a01a401b8010200000db702000d852c83098603b08ec4fbed0283a2a9b0db0187e7a7fb853dddc0daeb2584f3d08d0caca6c5af0abd8de6fd09e383b3bf03bf84ccff03a1819195028c9cae9979f5cf9748f49a8728d1efdd13f192df0ab5968105e78ffb02ebcbe90194cfff7999a3279c8522a4b317c4830ddab506edd703c8af01efaf7db1419922991e0d850bb30ad10983038101e701a5694d372321150f0b07050301130db6010201a7002f0101000100
      (by decide) ⟨792, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_01Block66 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1459,1,true⟩],1485,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1361component_01Block65 (.nil))
      31 2562 0xbcf2acd0986218af5e5b4cd13ecf9f085fb0982fd9bd49506cefdfad7a90380ff899c8701e6ffb8ddd178ffdad5cf36ffef848120fff5e8e70afffccdcd09aaeec5b708dacdbffd038ea4ecbd02f3c4bfff01eefcc18b019f9daddb4fd495d9249acfd715dce3810bb0cc9f06e0d4f9038da0b70184b5bd7bc2ff68e9ed22f8cf22a4b314fbc90188000701bf0196cd02000601bf018b1ff3230bcf06001a01bf01ad010100000fab02000bd12acf09862190ceefb99313f0afa9a2a50984c4878fcb06d08fe38bb70381c1ad859901e7a79b838f7994c581d13789ab80df2185cd80b90b81ef809309acbc9fe908dc8db1e3038ee9b5a302f484bba101efa5d395019fb8e2c54fe1f18724a0edc915e0c1df0bb2c78106e1e9e7038de4e90184cca37bd8a168fbf322fed122a4b314ff970190000701bc01979302000601bc01951ff3230bd106001a01bc01aa01000605f101d52ad30986219c8183c29f13f79a9bdaf90987d1de86b706d2b3b3f3d30382c5f4d7bd01e7f6dfce8b79be99d9d5379ca2fa9b2190fbafdd0b85d3e59f09afd7d4cd08df8d95af038ff2c6ef02f584b1e501eff7f7a9019fefcc994ffda7e324ada9ad15e7ff9b0bb6bcc506e493c3038eedcd0184f9ef7c82e5699fff238ad522a4b31586b30186000701bc01989f02000601bc01a91ff3230bd506001a01bc01a301000601bc01db2ad9098621ad8ca1cff11481bac7aff7098ca6a0b8d906d5e8ed8ffd03848ce092f301e8ee86bec579fcd8dddb37b8d6f0b521a280f6d30b8baafcf109b4c0e3e308e3cceae10391c0a1a102f6c4a3cb01f0f3adc701a0c1ead750a6b9ed24c0838315f39bb50bbcaceb06e7d28d0390bae30185bea17cc2cb69d691239cdb22a4b315919d0186000701bc0199f102000501bc013ac71ff3230bdb07001a01bc01990100050eef010be72ae5098621cfa2ddeb951495fb9ed9f30995cfa59d9d06dcd3dfc8d103879ab789df01eadcd49fb97af9d6e5e737f1bedce921c48c84bf0b96d9ac9509be93828f08eccc95c50394dbd68502f9c4879701f2ea9a8301a1e6a7d350f8de8124e5b6af1689d3e90bc88db706eecfa10393d58f0186c7857dc2976ac2b523c0e722a4b315a6f10187000701bd019d9502000601bd01831ff3230be706001901bd010f8502000802f0010ef302000bf32af1098614aabbf683ef099ef8aa81e106e3bed281a5038aa88e80cb01eccba280ad7bf6d4edf338aaa6c99d21e69792ab0ba287dbb909c7e5a0bb08f5cbc0a90397f78ae902fcc3eae301f4e186bf01a38ae4cf51cb8295258ae9db16a08c9d0bd3ee8306f5ccb50396efbb0187cfe97ec1e36baed923e4f322a4b315bcc50185000701b301a0b901efaf74fb3bbf1ff3220bf30e001a01b301f201000507d9010bfb2af9098614b891daf59709a593d7efb906e885f3d1dd038cb19da59301edeaab96a57cc9fe9dfb38d096bc9521fcf3f0f30ba9d1a5d109ce9c8a8308fbcb87c1039a89ae8102fec3d7eb01f685cee751000501b7014cc0deaf25a3e1a314eedfc70af6fb9905a9d78514000501b70188ab816bf6f123fcfb22a4b315cafd0f000701b701a2d102000501b7013be71ff3210bfb07001a01b701e50101000001070081000c872b85098614ccd2b29f9309aebcdcd3fd06eef0e68ab1038fbef49bff01efd8f8f7997dc6fca6873988fea8c9229efefedf0bb4ffd4f509d7eea8af0984cab2a5039da4e2e50381c3bbb701f7fcbba35b000601d6018dbf8b25c994cf1583d7830b81f6dd05af82f913000601d601b3e56ce39524a18722a4b315e0d10e000701d601a5f502000601d601a31ff3210c8706001a01d601d30101000005010465153f09031854030a0c000000121f240a0101181818010a20000a01e2010b2b8b098614d6f2ddf49109b3919f869f06f2a69fa6db039185dfd7b501f0d09fe7d37e85bbaa8d39a5b29ee322b084c5d50bbad6ecc709dcd7b7c509898a87d7039ef2bd97038383ad9d01f8f7f1c150000601e301b3efb925dbeea5158e92e10b87b4bf05b1d8f313000501e30189f8976d99a724b38d22a4b315ebbb0f000701e301a7c702000601e301c11ff3210c8d06001a01e301cb010100001b04350b1503080202010c0c16011901100000000e04030101011701440230020c0601020202122c000a08c1010c912b8f098614ddddd0ace509b69ef5fd8b06f4c9f08ef703928aa7a9d901f19fe4b2cf7eaf90829139b8aa989f22bbb2f4f90bbebbd1d309dff2eca9098c89eba3039ffbcee3038483a3e101f9ca95d551000601b601cdbaad25e8aa8915958ff50b8b88ab05b3bcef13000601b601a5e36dbdb324bf9122a4b315f2d70e000701b601a8d302000601b601d51ff3210c9106001a01b601c501000502e901bd02000c972b95098614e7fdfc81e309baf3b8afad06f7ffa9aba10393d192e58f01f2978ba3897eedcf869739d4de8eb922ccb8bbef0bc492e9a509e4dbfbbf0990c9c0d503a1c9a9950385c395c701fac5cbf354000501b3014df3eadb25fb83df159fcbd30b90c68d05b692e914000501b3018aea956df3c524d19722a4b315fdc10f000701b301aaa502000501b3013cf31ff3210c9707001a01b301bc01000602e9019f2b9d098614f5d3e0f38b09c18ee69d8506fcc6cafbd90395daa289d701f3b694b9817fc0f8b69f39face81b122e3959ab70bcbdcb3bd09eb92e5870996c987ed03a3dbccad0387c382cf01fbea949b50000601b601a780c32693fba715adc5fb0b97ede505b9dae113000601b601c5ad6ebbdd24e99f22a4b3168bf90e000701b601acbd02000601b6019b1ff3210c9f06001a01b601b1010100000ead02000ca32ba1098614fcbed3abdf09c49cbd93f106feea9be3f50396dee9dbfb01f485d983fd7feacd8ea33a8dc5faed22eec3c9db0bcfc198c909eeae99eb0999c8ebb903a4e4ddf90388c2f99301fcbcb8af5a000601b401c0cbb726a0b78b15b4c38f0ab5968105bbbedd13000501b4018bf2f96edfe924f5a322a4b31693950f000701b401adc902000601b401af2299210ca306001a01b401ac01020000000cab2ba90986158a94b89d8709cab7eb81c90783b1bdb4ad0398e7f980c301f5a4e299f50180bdf6beab3ab3b5ede52385a0a8a30bd78ae2e109f4e583b3099fc8b2d103a6f78191038ac2e69b01fde180d758000501b4014ef3e19f26b9aed315c2bdb70ba2e9a905bf86d514000601b401ce917999a3258dab22a4b316a1cd0e000701b401afe102000601b401d72299210cab06001a01b401a101000501b4010caf2bad09861590ffaad5db09cdc5c1f8b50785d58e9cc90399ecc0d2e701f5f4a6e4f10180e7cb96af3ac6ade7a12390ced7c70bdaefc7ed09f880b89709a2c8969d03a88092dd038bc2dcdf01feb3a4eb019c9dca8f4f8dac9326c5eab715c9bacb0ba6bd9505c0ead102ebcbe9018cfbdd7999a32599af22a4b316a8e90ddab506edd703b0ed01efaf7db13deb2299210caf0bb30ad10983038101e701a5694d372321150f0b07050301130e9b010101b1003b0101000100
      (by decide) ⟨742, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_01Block67 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1459,2,true⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 186 0xebf0200050601b30100050601ad0100050601a301000506019d020100000e8b070006360110012018480c010b010e050200000e871000053d01ff020208041b18081b0a0311071106010c0b0101121500054901fd021d0201010201041430080d032f011105010212050dfb020300000df71e00050601f10100050601ed0100050601e70100051a01db02010101163b0e3604060204040c050200000dc51500050601bf0100050601b9020100000db702010900430101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_01Block68 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,2,true⟩,⟨1459,1,true⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 189 0xebf0200050601b30100050601ad0100050601a301000506019d020100000e8b020706091018180f040201010129060109040301030101010218050200000e872700053301ff0217201d21031701150201050804050201101300054301fd020c0707130419080824450a050dfb020300000df71600050601f10100050601ed0100050601e70100051c01db020c040d02010b3a031602300907090e050200000dc51700050601bf0100050601b9020100000db702010900430101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_01Block69 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1459,1,false⟩],1461,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1361component_01Block66 (.cons rankEight1155Head1361component_01Block67 (.nil)))
      27 706 0xfcd0200050601bb0100052301b702040101020203182e026f02071816020b060812050fb5020300000faf1e00050601ab0100050601a501000506019b020100000f870700050601f30100050601e70100050601d5020100000ecd0202020203302902020122091303020302010212050200000ec70219014a0e060103060f1b020a0a01010110050235002b010108039401cb02000bbf2abd098620ddad95909d13d1cea6a3ab08f6c6bff8e506c5efb7b6b902fcecead2f701e4c1a6b1e177d987f5bf36b48f9e9120d2bcabd70af0e9b99d099e80f2a708ceceb1cd038a80a68d02efc4e5ef01ecb3b0bb019dc2878b4ee6bae923e8e0c715beed910ba0f68f06d7ae890388fda70182ff8d7a98ef67d9bd22c8bf22a4b314ded9018a000701bf01929d02000601bf01bb1ff3230bbf06001a01bf01ca010200000fb902000bc92ac7098620f9eac7a6fb13e2d9c4b0fd08fea8d9a1f306cbc8c1baff02ffb89de0d101e68891ed9778c19bd1c936e3bb8de720eef0a1f10afaa5b5fb09a685b6a108d68deacb038cd7928b02f284ce9901ee818aed019ecb8f9d4fab83cf2487f68115d1c6e70baadbf906dd96af038bd3a10183f18b7b839968b3db22e6c922a4b314f0df0190000701d50194fb02000601d501ed1ff3230bc906001a01d501b801020000020201012434041320010d0903010e14000701c4010fb502000bcb2ac9098620ffc3d1abc113e68efdcda708ffefc4dda906ccdaa9ef8d02fffac1c9e301e6aff492d578d685fdcb36ecf78ac520f4c7b9c30afc97e8c109a7d390d308d7cddcb1038d9bdaf102f2c4c9bb01eeaa9cf7019ee6c4874fb8defd248e93f315d5a5c50bacd6db06deab9d038c97d3018487f17b98bb68c5e122eccb22a4b314f4ad0ddab506edd70395c101efaf74fb39f71ff3230bcb0bb30ad10983038101e701a5694d372321150f0b07050301130fb4010201bd000d0101000100
      (by decide) ⟨730, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_01Block70 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,false⟩,⟨1459,1,false⟩],1461,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1361component_01Block69 (.cons rankEight1155Head1361component_01Block68 (.nil)))
      27 162 0xfcd0200050601bb0100052101b702110301041506360b0403141b1004020410050fb5020300000faf1c00050601ad0100050601a501000506019b020100000f870700051f01f502382a060d040104012a060b0601080e050ef3020300000ee71a00050601d5020100000ecd021d02010e09013011040329090f040101010112050200000ec702260a14041104011a0b0d05030b0203011005023500330101000100
      (by decide) ⟨730, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_01Block71 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1453,1,true⟩],1585,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      27 2135 0x20203240301082e010118180c07020410000000151b050a372f021105041e000c0eaa01bd2bb50986159dd8ff929f09d3a8b9e5b10789f2ffdbb5039be2e8ccbb01f7888bc7bd0181b4fffae33ae9c5e6ad23a5dd8a9b0be1f4ae8909fdfcf2ab09ad87b2e703a9fefbb9038f82bbcd01ffcc96ef51000501ae014fe6f2a926dcffcb08000901ae01c4929d03000601ae01d0b978d9bd25c3bd2292ad16c28b0e000701ae01b4d702000601ae01b12287210cbd06001a01ae019301000607a101c12bb9098609d6b4bfb1c5078c95b78299039ce6eabb9701f7d7a6a3c10181debedbdf3afcb3e3f123b185bbf70be5d793fd0a8196cec709b08796b303ab87c4ed039082b29102809e8fdb4b000601b10180bd9d26e9b4e707000901b101c5f5a103000501b1018dfded78d9bd25cfc12292ad16c9a70f000701b101b5e302000601b101c52287200cc106001a01b1018d010100000e8702000cc72bbf098609db86c7e3e3078fc989fcaf039eaceda1a101f8ce8eadc701829cdced993b98d8e09723c28286c10bebabaceb0a85fd98f109b4c6ebe503acd4b2fb0391c2a3f702819984fd55000601ae01a6edcb26fc84d107000901ae01c8c9e703000601ae01c1fb78d9bd25e1c72292ad16d4910e000801ae01b501000601ae01e32287200cc706001a01ae018601000608cc01c92bc1098609dccccac9ed0790daa5cfe1039eeeee98cf01f8f5dbdbc90182b1bc9dd73ba28fdef923c7d69faf0bed9cdfe50a87ca86ff09b686ddcb03ad98d7d50392829f990281c281b34b000601b101b3d38527829f9f07000901b101c9bba903000501b1018ed8d578d9bd25e7c92292ad16d7df0f000701b101b7fb02000501b1013eed2287200cc907001901b1010e8302000505ee01ff02000ccd2bc5098609dfd8d096810792fcdcf6c5039ff2f087ab01f9c4f6b7cd0182dafafed33bb4fddcbd23d2fed18b0bf0ffc5d90a8ae3e39b09b986c19703aea1a18903938295dd028293fa9f019bcbabd150cd9df9278ed4bb5c000901e301cb9ead03000601e301868978d9bd25f3cd2292ad16defb0e000701e301b98702000601e301812287200ccd06001a01e301fe01020000040119041412030374010101012f010211020301140000001c03020101311813030121010a0201010d0902021432000b078201d32bcb098609e4aad8c89f0796b0aff0db03a1b8f2edb501fabbdec1d301839999908d3bd1a2d8e323e3fb9bd50bf6d3dec70a8fcaadc509bdc696c903afee8f970394c287c302838eefc175e3ecef4f000501ad01a1a4a503000901ad01cdf2f303000601ad01ca9778d9bd2685d32292ad16e9e50e000701ad01bad902000601ad019f2287200cd306001a01ad01f701000601ad01d52bcd098609e5f0dbaea90797c1cbc48d03a1faf3e4e301fae3abefd50183adf8c0cb3bdad9d7c523e9cfb4c30bf8c591c10a91979bd309bf8688af03b0b2b3f103958282e50283b7ebf775f6bcd94f000501ad01a7bef303000901ad01cee4b503000501ad018fe0f178d9bd268bd52292ad16edb30f000701ad01bb9f02000601ad01a92287200cd506001a01ad01f501010000000cdb2bd3098609eac2e3e0c7079af59ebea303a3c0f6caed01fbda93f9db0183ec96d2853bf6fed3eb23facbff8d0bfe99aaaf0a95fde5fd09c3c5dde103b1ffa1ff0396c1f4cb0284b2e19976aeac9756000501b001ba8edd03000901b001d1b8fb03000501b00190a4ff78d9bd269ddb2292ad16f89d0f000701b001bcf102000601b001c72287200cdb06001a01b001ed01000504a201e302000ce52bdd098609f2a0f1def907a0cba8df9d03a68afb9fd301fda096dfe50184d3f3c4bb3ca691cdd52496f0fbb30c87d0a9910a9dfe8cc309cb8596df03b4d4d9c1039981dcf50285ffcfa7778bbba948cde9d927d993e35b000901a701d5f0c503000501a7019196c178d9bd26bbe52292ad178aa30f000701a701bfcf02000501a7013ff92287200ce507001a01a701e201020000000cf92bf1098607abf7bda19103ab9f84c99f0280ac9cabf90186a3ada9a73d84b7c1a924cfbaf3ff0c9abea6d50aadfed9cf09da8488db03b9ffc8c5039e81adc9028999abc378c5d9cd50000501cb01979def03000901cb01dedfd903000501cb0192f9c578d9bd26f7f92292ad17aeaf0f000701cb01c58b02000601cb01dd22871f0cf906001a01cb01cb0101000027072a3513040808010101020c0000002c05112f0348020101020a20000a04a0010cff2bf7098607afab909ba703ace587afa90281a384b5ff0186e1cbbae13da0dcbdcf24e0b7bec90ca092bfc30ab2e5a3f909dec3de8d03bbccb6d3039fc19faf028a94a0e578fdc98b4a000501aa01a9edd903000901aa01e1b49f03000601aa01bdd378d9bd2789ff2292ad17b9990e000701aa01c6dd02000501aa0140fb22871f0cff07001a01aa01c5010100000dc102000d832bfb098607b1cdc7c28b03ade9899e850281f29f928301878b8a9bdd3db3cabb9324ebdff0a50ca3f5a5b70ab5ff809509e1c3c1d903bcd5808703a0c195f3028ae699d179a2e8df53000501a401b6a2f503000901a401e397a303000501a40193eb8778d9bd2796832292ad17c0b50f000701a401c7e902000601a4018f22871f0d8306001a01a401c001000501a401bf02000d852bfd098603aeab8a95b3028299ecc08501879fe9cc9b3dbd81b9f524f1b489930ca5e6d8b10ab7cbeea309e383b3bf03bd99a4e103a1819195028b8f968779b5b8c948cde9d928bcbdc313e6d7810aafd89f05e488e502ea8cb7019481e178d9bd279c852292ad17c4830ddab506ea8903c8af01eeb17cef419922871e0d850bad0ad10983038101e701a5694d372321150f0b07050301130dbe010200000da502210304591313060808050da30209081009073e0f20030903050c050da1020501c500330101000100
      (by decide) ⟨792, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1361component_01Block72 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1453,1,true⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1361component_01Block71 (.nil))
      29 2431 0x4020118080e250c1916040a0902010110000000151206090a7d150102033b0b0c21000a0c94010bd12ac9098620ff96d4d5cd13e5f3ffccfb08ffe3a2dd9506ccd1aac4a902fff6b69f8701e6adba92d178d4e1c0cf36ecaca98120f49acbe70afc88eecd09a7c6b8b708dc8db1e3038d97bdbd02f484bba101eea7d88b019fb8e2c54fb7f2d9248de2d715d588810bacc79f06e1e9e7038c93b7018486bd7bd8a168fbf322fed12292ad14ff970187000701bf01979302000601bf01951ff3230bd106001a01bf010510ab010faf02000bd52acd0986218ac2e997c113ecdba5c1a70982efa8a9a906cef3e1eb8d0380fab88de301e6fcd4eed578fea0a1cb36ff9aa6c520ffc2fdc30affebd4c109aae094d308df8d95af038ea086f102f584b1e501eef9d0f7019fefcc994fd39afd249a97f315dcc1c50bb0badb06e493c3038d9bd30184b3f17c82e5699fff238ad52292ad1586b3018b000701bc01989f02000601bc01a91ff3230bd506001a01bc01ae01000604b101db2ad30986219bc587faaf13f6f69eafe90987c1b0dbc706d2a7b4e5a30382c0baf3ed01e7f3bcf8db79bcbeb385379bbfa2eb2190bfc88d0b85bfedaf09afc6defd08e3cceae1038fecf4ff02f6c4a3cb01eff4c69901a0c1ead74ffc97b324ace7dd15e7d7eb0bb6a7f506e7d28d038ee7fd0184f7ff7cc2cb69d691239cdb2292ad15919d0186000701bc0199f102000501bc013ac71ff3230bdb07001a01bc01a301000504a8010be72adf098621bdc9c5c08b148bac908ced0990e5c1c08306d98edad9cf0385ccc0c08101e9e18d8ce77ab8fad5f937d4899bb721b2b8dda10b90e89f8b09b993f3d108eccc95c5039386d19b02f9c4879701f1eab0dd01a1e6a7d350ce909f24d287b115fe84b70bc282a906eecfa1039280d10186809b7dc2976ac2b523c0e72292ad15a6f10187000702ec019d9501eeb174fb3b831ff3230be70e001901b9010f8f02000507d401fd02000bf32aeb0986149fe281e9f1099a89d2a4bf06dff680cdfb0388d8c68c9501ebcedda0f37bb5b6f8ed388cd3948321d4b1f2b50b9c90d0e709c2e188a508f5cbc0a90396a0adb702fcc3eae301f3e09ba101a38ae4cf51a0898b24f7a7851694b1830bcddcdd06f5ccb5039599a5018788b77ec1e36baed923e4f32292ad15bcc50ddab507949703a0b901f9ef7cef3bbf1ff3220bf30199001a01b301fc01000507d1010bfb2af3098614adb0cdd2c909a0a1ddbce706e4baef9bc3038ae0c9e9cd01eced92d8fb7c88b4bae538b2af8f8b21eb82d5ed0ba3d69ccf09c994c0dd08fbcb87c10398b1c09f02fec3d7eb01f5848cf951000501b3014cc0deaf259091bd14eedfc70af6fb9905a6f09b14000501b30187e39f6bf6f123fcfb2292ad15cafd0f000701b301a2d102000501b3013be71ff3210bfb07001a01b301ef0100050bf2010c872aff098614c1e6bfafcd09a9c5eea1a306eba2958fef038deccfb5e101eedae2ed877d84f0ddd938eaf987d7228cfbeb810baefeceab09d2e1d5b10984cab2a5039bcb9cbb0381c3bbb701f6f9f7bd51000601d2018dbf8b25b5b1911583d7830b81f6dd05ac99a713000501d20188ebbb6ce39524a1872292ad15e0d10f000701d201a5f502000601d201a31ff3210c8706001a01d201dd01010000360d1d181202040c060103010127040202011306141a000701e4010ed502000c8d2b85098614cc81b89e8f09ae97f6d3c106eed5e88a85038fb2d29beb01efd1caf78d7dc38eef9339879e83fd229df8b5cb0bb4d2e79909d7c89fdb09898a87d7039d988ac9038383ad9d01f7f4ecdf55000601e301b3efb925c880fb158e92e10b87b4bf05aeeded13000601e301afc96d99a724b38d2292ad15ebbb0e000701e301a7c702000601e301c11ff3210c8d06001a01e301d4010200006e030203021818240c180a0e1204010210000000242d1b1102010201010c0c050e03020f0901122c000a08c4010c912b89098614d2e8de92bb09b1a3fc9fd506f0f89fb0e90390b6d48ac701f0a0e5d3917deccdd08f399a8c81c122a9a0e7a70bb8b5cd8d09dae1fbf7098c89eba3039ea0d3fd038483a3e101f8c6e5cb51000601b601cdbaad25d4b69715958ff50b000501b601b0d0f103000501b60189dcfd6dbdb324bf912292ad15f2d70f000701b601a8d302000601b601d51ff3210c9106001a01b601cf01000504a001c702000c972b8f098614dd83d780fd09b5f684d1f306f4abf2aaff0391fcd6f0d101f197cddd977eaaebe1c939b6b0fde722ba9db1f10bbe89e5fb09dfc8c6a10990c9c0d5039fedc28b0385c395c701f9c1daed54000501b3014df3eadb25e78681159fcbd30aafd89f05b3a5b714000601b301a18b6df3c524d1972292ad15fdc10e000701b301aaa502000501b3013cf32287210c9707001a01b301c601000604a0019f2b97098614ead2a2e9d509bc8e8fea9b06f8f0e0f8c7039484dace8901f2b683959f7efde9a3c139dc8cf8ef22d0ee95a90bc5cfb1e309e5fbfed90996c987ed03a1fed4f30387c382cf01fae5ccc550000601b701a780c325fff0b915adc5fb0b97ede505b6ebbf13000501b7018afbf378d9bd24e99f2292ad168bf90f000701b701acbd02000601b7019b2287210c9f06001a01b701bb0101000001070081000ca32b9b098614f1b9c8de8109bf9a95b6af06fb93989fab039588dcbce501f3859df1a37fa7a884bd39eefaf6b322dc96c7850bc9b297d709e995daf50999c8ebb903a3879ea70388c2f99301fbb7c5b15b000601b601c0cbb7268ca5d515b4c38f0b9bc1d105b8cec313000501b6018ba9a778d9bd24f5a32292ad1693950f000701b601adc902000601b601af2287210ca306001a01b601b5010100000eab02000cab2ba3098614ff8894c6d909c5b2a0ced706ffd886ecf3039790e09a9d01f4a3d3a9ab7ffaa5c6b53a94d6f1bb22f2e7aabd0bd0f7e3bf09efc993ad099fc8b2d103a598b18f038ac2e69b01fcdbb7895a000501b4014ef3e19f26a5908d15c2bdb70ba2e9a905bc94cb14000601b401848f78d9bd258dab2292ad16a1cd0e000701b401afe102000601b401d72287210cab06001a01b401aa01020000000caf2ba709861585efbabb8509c8bea69aeb0781fabe93d7039894e288f901f4f2ee85af0180a3e4a7b13aa7c4eeff22fe8fdc990bd4dac9b309f2e2efc909a2c8969d03a6a0fac3038bc2dcdf01fdadaff5019bcbabd14f8dac9326b1c5a915c9bacb0ba6bd9505bdf7cf02ea8cb7018cb1c378d9bd2599af2292ad16a8e90ddab506ea8903b0ed01eeb17cef3deb2287210caf0bad0ad10983038101e701a5694d372321150f0b07050301130ea5010101b700370101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_01Block73 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1453,2,true⟩],1561,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 174 0xebd0200050601b70100050601ad0100050601a701000520019502390803011b300e050203180b09030111070112050200000e8f1b0005060187010005060185020100000e810700052201f9022004182b04011102020321080402010904040701141700053001f70100050601ef0100050601e30100050601cd0100051e01c7020a08040b100c0c0f09090f181810070210050200000dc31900050601c1020100000da702010900430101000100
      (by decide) ⟨780, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_01Block74 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1453,2,false⟩],1455,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1361component_01Block73 (.nil))
      30 186 0xfef02120a0c0c060d32023f0901010c050fed020300000fd71900051e01c5021b063509020119160706010502020202101300052601c10100050601bb0100052001b7020303480e031f06110102060408010101010112050200000faf1b00050601a5020100000f910700050601ff0100050601f10100050601df020100000ed70201040506011824430109061a0c050ed5020300000ed102150855030803020119080f0a0602070110050200000ec902013800390101000100
      (by decide) ⟨727, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_01Block75 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,2,true⟩,⟨1453,1,true⟩],1561,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 170 0xebd0200050601b70100050601ad0100050601a70100051c0195023020180f0402020e0b11040516010e050200000e8f170005060189010005060185020100000e810700051e01f9020f03054b1503062302020201090d0102101300053401f70100050601ef0100050601e30100050601cd0100052201c7026a03040f200818120a0005010101062a1403010114050200000dc30e00050601c1020100000da702010900430101000100
      (by decide) ⟨780, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_01Block76 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,2,false⟩,⟨1453,1,false⟩],1455,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1361component_01Block75 (.nil))
      30 204 0xfef02190103020117010a0e111402020601181813020414050fed020300000fd72100051c01c502010401013b08050172033c0d01020e1100052e01c10100050601bb0100052801b70276011306160212061102010101010118160205050304030201021a050200000fb12300050601a5020100000f910700050601ff0100050601f10100050601df020100000ed702150405010130180b020414051704011b10050ed5020300000ed1022018040410250403011b1a060504070110050200000ec902013c00390101000100
      (by decide) ⟨727, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_01Block77 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,false⟩],1455,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1361component_01Block70 (.cons rankEight1155Head1361component_01Block64 (.cons rankEight1155Head1361component_01Block58 (.cons rankEight1155Head1361component_01Block52 (.cons rankEight1155Head1361component_01Block47 (.cons rankEight1155Head1361component_01Block46 (.cons rankEight1155Head1361component_01Block45 (.nil))))))))
      27 170 0xefb021207070d1a082c01010101191602090604020301141800051801f5021b0107110e082f3c0107030101010101101300055601eb0100053c01d90212070103020b0805192e0119180d03010501010114050ed71a00051701c702053208250118020d040d0b080c050ec5020300000ebb020100000ea90209020b1902180f21220710100c050200000ea10216011913012904040101011c0d07021402011205024800330101000100
      (by decide) ⟨727, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_01Block78 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1451,1,true⟩],1581,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      31 2370 0xea902000caf2ba50986158294eab29309c6e6c7d0fd0780dca3bbb10397cced9aff01f4c7db909901808d97ad873a9da1f1c922f7fadddf0bd2d3c9f509f183d7af09a2c8969d03a5d6c7e5038bc2dcdf01fd80dea356000601b7018dac9326aae3cf15c9bacb0b000501b701bcfbf903000501b7018c98e578c49b2599af228cab16a8e90f000701b701b0ed02000501b7013deb2281210caf07001a01b7010513a9010e9702000cbd2bb309861599fa95e4a909d1cee6ff870788d3b1f6e3039b9aa2aaad01f6dcc7e69b01819e99b5c53adf9798ab239fc18ecd0bdfeb84ef09fc9bddbd09ad87b2e703a9b3f4bf038f82bbcd01ff9f92d956000501b4014fe6f2a926d6969d08000901b401c395bb03000601b401b7bf78c49b25c3bd228cab16c28b0e000701b401b4d702000601b401b12281210cbd06001a01b4019601000604c101c12bb7098615a0e0a2979d09d4daa6e7d3078af5b687df039c9e8cf7f101f7abd4c7f70181c7d0eee93af281ecc723aae7c1910be3cd95db09ffb4f1c109b08796b303aabca5eb039082b29101fff0fd8d51000601dc0180bd9d26e2c9a107000901dc01c4f89703000501dc018de4eb78c49b25cfc1228cab16c9a70f000701dc01b5e302000601dc01c52281210cc106001a01dc019101010000040b12300906030103010d140f01150410000000110802020130031d0803042b04180201102a000a10ad010cc72bbd098609d9abc6c4c5078ea8bca199039de3ecec9701f8a2a7dac1018285e484df3b8ea1eaf123bbe18cf70be9a0aefd0a849acfc709b4c6ebe503ac88efed0391c2a3f70280ebdcdb4c000601b101a6edcb26f595e707000901b101c7cca103000601b101a8ed78c49b25e1c7228cab16d4910e000801b101b501000601b101e32281200cc706001a01b10189010100000e8702000cc92bbf098609daf1a6b8eb078fb9bea9d7039ea5e292f901f8c9ee8baf01829abfe1b13b97d794ff23c1b4a6990beb91b7b30a85e799c909b686ddcb03accd88c30392829f99028194d1f555000601ae01b3d38526fbafa907000901ae01c8bdcf03000601ae01bfc378c49b25e7c9228cab16d7df0e000701ae01b7fb02000501ae013eed2281200cc907001a01ae018601000605d801cd2bc3098609ddfce6a1b70791dbc2bad3039fa9cce0bd01f998faed8b0182c3f79ad53baac1e99b23ccdad8dd0beef3c89f0a8980adcd09b986c19703add5b9ef03938295dd0281e6bca94b00050c830150cd9df92787e2ad08000901b401caa0ab03000501b4018eecef78c49b25f3cd228cab16defb0f000701b401b98702000601b401812281200ccd06001901b4010e8101010000010700810dfb02000cd32bc9098609e2ce85fea907958ec8d48d03a0efacd4e301fa8fcdffd50183828ab0cb3bc6e1e7c523ddd4a4c30bf4c6e1c10a8de68bd309bdc696c903afa283f10394c287c30282e19bf775cf8cd95e000501b0019aaef303000901b001ccf4b503000601b001b0f178c49b2685d3228cab16e9e50e000701b001bad902000601b0019f2281200cd306001a01b001fa0100050acf01f902000cd52bcb098609e493e5f2cf07969fcadccb03a1b1a1fbc501fab794b0c3018396e68d9d3bd09791d323e3a7bde50bf6b7e9f70a8fb2d5d509bf8688af03afe69cc703958282e502838a919175e1d99f53000501c601a0c8b503000901c601cde5e303000501c6018fc7c778c49b268bd5228cab16edb30f000701c601bb9f02000601c601a92281200cd506001a01c601f801020000012d240604020101090a191a03010e14000709a4010df102000cdb2bd1098609e8e585cfc10799d2d0f68503a2f781efeb01fbade7c38d0183d4f9a3933becb78ffd23f4a189cb0bfc8b83990a9498b3db09c3c5dde103b1b2e6c90396c1f4cb028484f0df7699bef154000501ad01b394fb03000901ad01d0b9ed03000601ad018bc978c49b269ddb228cab16f89d0e000701ad01bcf102000601ad01c72281200cdb06001a01ad01f001000602d701e52bdb098609f0c1e594ff079fa7dba0bb03a5c0ccb1d501fcf3c7b7b30184bcc3f2ad3c9bc1e2c32490c187f50c85c0ada70a9c97a5e509cb8596df03b487e1f7039981dcf50285d1bae176f6bdcf48c1849f27d294c557000901aa01d4f0d303000501aa0190fcf778c49b26bbe5228cab178aa30f000701aa01bfcf02000501aa013ff92281200ce507001a01aa01e5010005059901cf02000cf92bef098607aad1eff5a703aad3e1b5a901ffff879fff01868bd990e13cf9d787cf24c98184c90c98ab81c30aac9589f909da8488db03b9b1d8d3039e81adc90288eacee578b0bb8b4d000501a7019093d903000901a701ddde9f03000501a70192dfd378c49b26f7f9228cab17aeaf0f000701a701c58b02000601a701dd22811f0cf906001a01a701ce01020000000cff2bf5098607ae84f68ee103ac99c1a9cf0280f5dab2c90186c9eca6d73d95f785f924d9fad0af0c9dfe9ae50ab0fae7ff09dec3de8d03bafea2d5039fc19faf0289e5aeb378e8a0dd50000501a701a2e09f03000901a701e0b2a903000601a701a3d578c49b2789ff228cab17b9990e000701a701c6dd02000501a70140fb22811f0cff07001a01a701c701000601a701832bf9098607b0a6fa9fdd03ad9dabf7930281c4e794a50186f3a3dffb3da8e1da9524e5a182f30ca1e0abd10ab493fc8309e1c3c1d903bc86d48103a0c195f3028ab798e7798db9e949000501a101af93a303000901a101e2958503000601a101d18178c49b279683228cab17c0b50e000701a101c7e902000601a1018f22811f0d8306001a01a101c301010000000d852bfb098603addfa19df50281ecadc593018787ffbccd3db29784a324eaf49c950ca3d1b4870ab5e0c68509e383b3bf03bccaecd703a1819195028ae08e8179a086af4a0005019301b5ace5030009019301e386b303000501930193e7d778c49b279c85228cab17c4830f0007019301c8af020005019301419922811e0d8507001a019301c1010100000da902000d9d2c9309863ea396fdcb25aedacbad0cba9e998f0ac8f7be9d09f582898703c2fd94df03a780d8ad028ecb8cb9019baff6e748c1849f28ffdefd13e398b70aadeea905edd6db02e9ccd10195f7df78c49b27e49d228cab17efab0ddab506e8ef03cef701ee877cd9429122811b0d9d0bab0ad10983038101e701a5694d372321150f0b07050301130da8010200000da5020706121110101d070801010101010e050201ac003b0101000100
      (by decide) ⟨790, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_01Block79 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1451,1,true⟩],1485,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1361component_01Block78 (.nil))
      29 2411 0xfbd02000bcf2ac5098620f3d9c1b4d513df82c0ecb308fcd2cc82dd06caabc0a49102fef0eed69f01e5dda8e6f978aae4cea736d9a28ca920e8e1a0ff0af8a0b5d509a4a7f6cf08dacdbffd038c8da7c502f3c4bfff01edd4e4c3019f9daddb4f9ca1c124819aef15cdc3a90ba8cdf706e0d4f9038b89cf0183d8c57bc2ff68e9ed22f8cf228cab14fbc9018b000701bf0196cd02000601bf018b1ff3230bcf06001a01bf01bc010200000fb902000bd12ac7098620f9aecbdf8b13e2b5c785ed08fe98abf78306cbbcc2accf02ffb2e3fd8101e684ef97e778bfc0aaf936e2d7b6b720eeb4baa10afa91be8b09a5f4c0d108dc8db1e3038cd1c09b02f484bba101edfdd9dd019fb8e2c54fa9f39f2487b4b115d19fb70baac7a906e1e9e7038bcdd10183ef9b7bd8a168fbf322fed1228cab14ff970190000701bc01979302000601bc01951ff3230bd106001a01bc010610b6010bd52acb09862184d8e0b3f713e99bd3b8e10981a3ebdfcf06cddec6bdcb0380b6cecac501e6d3fbf9c378e8f7e49d36f5c28ad320f9daece50afdf3cef709a98dd4d508df8d95af038dd9f1c702f584b1e501eecfc491019fefcc994fc596db2493e7b515d8d7d30baeba8d06e493c3038cd5d501849cc77c82e5699fff238ad5228cab1586b30187000701bc01989f02000601bc01a91ff3230bd506001a01bc01b101000601bc01db2ad109862195d7ffb39913f3b4e6858f0985f58bbcc106d191ccd7850381fcaebeeb01e7cacf8c8d79a78afa933791e288fd218ad4b8cb0b83c6e89909adf3b2db08e3cceae1038fa6bbc902f6c4a3cb01efcaa3df01a0c1ead74fee8bf524a6b3fb15e3ebfd0bb4a6a306e7d28d038ea1db0184e0c97cc2cb69d691239cdb228cab15919d0186000701bc0199f102000501bc013ac71ff3230bdb07001a01bc01a701000601bc01e72add098621b7d6bdb1dd1487e78b9deb098f97caf6a506d7f7d989f9038587eea7b701e9b7f5b1a17aa3b1a5ff37caa285d121acc7d0970b8eed9add09b7beeee708eccc95c50392bfcfcd02f9c4879701f1bfe2fb01a1e6a7d350bff6a924cbcd8715fa94d10bbffecf06eecfa10391b9e70185e8cd7dc2976ac2b523c0e7228cab15a6f1018600070394019d9501ee8774fb3b831ff3230be70e001901b3010f930200050db5010bf32ae90986149c99b0b6c70998ba8ab08906dedde5bced038893ae908301eba59bd6b57b9fd7d1eb3882e282a521cebae7e30b9a93cda109c18aaaf308f5cbc0a90395d8e3d102fcc3eae301f3b5a29751000601e1018dc8c724f0e69314e0e59f0aefd3c105a2b39513000501e10186f0d16baed923e4f3228cab15bcc50ddab507949703a0b901f9ef7cd93bbf1ff3210bf324001a01e101ff01000503c00101161901720c0f021918020a070d000601e1010301020119080f016c1f032b071701011011000a01df010bfb2af1098614a9e5c99caf099ed18a81a106e3a1eddee5038a9b83ab8b01ecc3b599ed7bf2c6c4b338a8b7aadd21e587cceb0ba1d7eef909c7bcd2fb08fbcb87c10397e9c6a902fec3d7eb01f4d8f6ff51000501df014cc0deaf2589cc9b14eedfc70af6fb9905a5f8cd14000501df0187cba96bf6f123fcfb228cab15cafd0f000701df01a2d102000501df013be71ff3210bfb07001a01df01f3010100000202021b4304012b0201020b06020204100000001e170b0e2803050f091b090705010e28000a09fc010c872afd098614be97eeb58b09a7f3c9bb8506ea87fa91d9038da6c393d701eeb0dbbf817ceeecf09f38e0f7a7b12286fae4b70bacfea1bd09d1888f870984cab2a5039b82daad0381c3bbb701f6ceb69b51000601b6018dbf8b25aee5a71583d7830b81f6dd05aba0e113000501b60188d3ad6ce39524a187228cab15e0d10f000701b601a5f502000601b601a31ff3210c8706001a01b601e101000504a301d902000c8d2b83098614c8b18181b909acc4e997f706edbb80ab93038eeca387fd01efa7aed1cb7dad80869538fd97a5db2297f4b09d0bb2d1badf09d5eded8d09898a87d7039ccfa4af038383ad9d01f7c995e954000601b601b3efb925c1b1ed158e92e10b000501b601adf4eb03000601b60197af6d99a724b38d228cab15ebbb0e000701b601a7c702000601b601c11ff3210c8d06001a01b601d801000504a301d302000c912b87098614cf978db4ad09afd0a980c306efdd84bc8f038ff08dd5c101eff6bbb3a77dd6b7bfb9399081f9f722a39ae2e10bb6b3cbcb09d9878191098c89eba3039dd7d5db038483a3e101f89b809d54000601b701cdbaad25cde4f115958ff50b000501b701afd7c703000501b70189c4db6dbdb324bf91228cab15f2d70f000701b701a8d302000601b701d52281210c9106001a01b701d20102000001070081000c972b8d098614d9b0a080db09b4a1c8ddb506f3908ad5c90391b5edc9e701f0ed8ec5f17e94cad5af39aca1f8a122b494aec70bbc86e4ed09ddecdf970990c9c0d5039fa49fdd0385c395c701f995dfeb5b000501b6014df3eadb25e0b1b7159fcbd30c0005049f01b2abd103000601b60188dd6df3c524d197228cab15fdc10e000701b601aaa502000501b6013cf32281210c9707001a01b601c9010100000ebf02000c9f2b95098614e6fcb8e6c309bab8c8aecd06f7d492f7c10393bdc2e4ef01f28ba889a97ee7b9c7f739d1f7a0d922cae193cf0bc3cb86c509e49f879f0996c987ed03a1b582b50387c382cf01fab9b4d35a000601b601a780c325f997bf15adc5fb0b97ede505b5f18913000501b6018ae3b578c49b24e99f228cab168bf90f000701b601acbd02000601b6019b2281210c9f06001a01b601be010200000eb902000ca32b99098614ede2c599b709bdc488979906f9f69788bd0394c1adb2b301f2dab4eb857f90f1819b39e4e1f4f522d687c6930bc7ad97b109e7b89ba30999c8ebb903a2bdb3e10388c2f99301fb8b9f875a000601b301c0cbb72685cac315b4c38f0b9bc1d105b7d3e513000601b30190e178c49b24f5a3228cab1693950e000701b301adc902000601b301af2281210ca306001a01b301b801020000000cab2ba1098614fbaeddff9f09c3db87e8b106feba9faab50396c982cdbb01f3f8ceaebd7fe3dff3e33a8ab79dad22ecd4ab9b0bcef1b98909edeac3ab099fc8b2d103a4ce96b9038ac2e69b01fcaef3ef019baff6e74ef3e19f269eb0cb15c2bdb70aadeea905bb999d02e9ccd1018bebb978c49b258dab228cab16a1cd0ddab506e8ef03afe101ee877cd93dd72281210cab0bab0ad10983038101e701a5694d372321150f0b07050301130ead010101b600370101000100
      (by decide) ⟨742, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1361component_01Block80 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1451,2,true⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 182 0xebb0200050601af0100050601ab01000506019701000506019301000524018b020602020101170111060107651d03020119110a090c0116050200000e89020100000e832500052501fd022d03130518210804031806120b0810000501010114050dfb0500051f01f90100051f01f30208060205420d39080401021602010e050df1020300000de71a00050601cf0100050601c90100050601c50100050601c30100050601a9020100000da502010900430101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_01Block81 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1451,2,false⟩],1453,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1361component_01Block80 (.nil))
      33 152 0xffd0200050601f30100050601db0100050601c90100051801c502031b07167307370603090a050200000fbf1300050601bb0100050601b30100050601a9010005060195020100000f810700053201f5020101010101184818300b0a01025905020c010b01141700051001e3020802244c02050a0808050200000ed91100050601d50100050601cb020100000ec1020109003f0101000100
      (by decide) ⟨726, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_01Block82 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,2,true⟩,⟨1451,1,true⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 176 0xebb0200050601af0100050601ab0100050601970100050601930100051e018b020804021b1814640c08010b102108070110050200000e89020100000e831f00052101fd020206190612171908101501010111070110050dfb1600052301f90100052301f30204020402021b170117016f02060c3108030212050df1020300000de71e00050601d10100050601c90100050601c50100050601c30100050601ab020100000da702010900430101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_01Block83 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,2,false⟩,⟨1451,1,false⟩],1453,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1361component_01Block82 (.nil))
      33 160 0xfff0200050601f30100050601db0100050601c90100051901c5020703020117151c01862c100a050200000fbf1400050601bb0100050601b30100050601a9010005060195020100000f810700053a01f5021206030419181818120501110403090404081400061a01e3023928040201011f0a050101050e010101010212050200000edb1b00050601d50100050601cb020100000ec1020109003f0101000100
      (by decide) ⟨726, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_01Block84 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1447,1,true⟩],1581,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      31 2387 0xeaf02000caf2ba1098614fadfcaa0af09c3b78abda106fe9fee8ae50396bd83bf8b01f3f1b5a5ed7fdffdb8b33a88dbf6dd22ebd0e0eb0bcec5caf909edc5a6fb09a2c8969d03a4c1e2a9038bc2dcdf01fca7baff55000601b7018dac93269da09b15c9bacb0b000501b701bb84cd03000501b7018be7a97899d72599af2280a716a8e90f000701b701b0ed02000501b7013deb21f5210caf07001a01b701ae01000506f9019d02000cbd2baf09861592bcc388bd09ce9bc1b2b307869496adbf039a8995e69101f685c0a3d70180f0ccab893acab9fca723938997b10bdbd8b2bb09f8d9b3e109ad87b2e703a89de6cb038f82bbcd01fec58aad55000501b4014fe6f2a926c8c3c108000901b401c19bf703000601b40185cb7899d725c3bd2280a716c28b0e000701b401b4d702000601b401b121f5210cbd06001a01b4019c01000609ea01c12bb309861599a09cb8c109d1a5f5d3ef0788b5b492eb039b8cd1f1a501f6d4b190e3018199f594fd3add9dfdf3239eabcbc50bdfb9999709fbf1b7b509b08796b303a9a5e7e7039082b29101ff96d7f151000510cf015080bd9d26d4f29508000901ad01c2fe8303000601ad01b2e77899d725cfc12280a716c9a70e000701ad01b5e302000601ad01c521f5210cc106001a01ad019701000601ad01c72bb9098609d5f5c48689078be7a0eaed039cd1ec828301f7cadab4b50181d7f2b3eb3af9b480a523af9f99e30be58ab3a10a80d5bcf309b4c6ebe503aaf1e9d10391c2a3f70280918c9774b6a8b94f000501ad01e7b89303000901ad01c5d19503000501ad018df6d17899d725e1c72280a716d4910f000801ad01b501000601ad01e321f5200cc706001a01ad018f0100050bbb010cc92bbb098609d7bade96e7078cf7efddc3039d93ca87cd01f7f292eafb0181ecc6e8e53b82e6818b23b4f0b3ed0be6fae6cf0a82a1bedd09b686ddcb03abb5ea9f0392829f990280b9f2f974c8eeb750000501b401edcfbd03000901b401c6c29b03000601b4018d9f7899d725e7c92280a716d7df0e000701b401b7fb02000501b4013eed21f5200cc907001a01b4018d01010000010700810e8902000ccd2bbf098609dac592b8a3078f998dc2ef039e978692e101f8c183d887018295efd2d93b95ca82d723c092e8810beadbcdab0a85b9c2b109b986c19703acbdebbb03938295dd02818bc0bd74edfab348a7b9ab26f9fe9165000901b001c8a4a703000601b001babb7899d725f3cd2280a716defb0e000701b001b98702000601b0018121f5200ccd06001a01b00188010200000e8102000cd32bc5098609df94e0eabd0792cafa9af1039fdca0a3bf01f9b7acfbd90182d3ecf1c73bb1e0858923d186b69f0bf0ace7b50a8a9dc7ef09bdc696c903ae89eda50394c287c3028285f4e375a5ccad59000501b0018cc48f03000901b001caf7b903000501b0018efea57899d72685d32280a716e9e50f000701b001bad902000601b0019f21f5200cd306001901b0010e800200050b9101ff02000cd52bc7098609e0d9fafb9b0793dbc98dc703a09dfea98901f9dee5b29f0182e8c1a6c13bbb9285ef23d6d7d0a90bf29d9ae30a8be9c9d909bf8688af03aecdedf303958282e50282aedbc575b892ab53000501c80192dbb903000901c801cbe8bf03000601c80194f37899d7268bd52280a716edb30e000701c801bb9f02000601c801a921f5200cd506001a01c801fe01020000021216230f16010118100302031601021016000704b9010df702000cdb2bcd098609e5a9c9adb507978db5e5c903a1e398b9e701fad58ed5f10183a6bec5af3bd7a888a123e7cb9ec70bf7eeb4ed0a90cdcf9709c3c5dde103b099efdd0396c1f4cb0283a98feb75efe4a554000501ad01a5a1b703000901ad01cebbd103000501ad018fd8dd7899d7269ddb2280a716f89d0f000701ad01bcf102000601ad01c721f5200cdb06001a01ad01f601020000000ce52bd7098609ed83cc818b079ce0c0a2f703a4abeed5d901fc9aa8e6cf01848de4ce913c86a28c9f2483e1a0f90c81a0b5d30a98c9d8a909cb8596df03b2edf2e3039981dcf50284f591d576ccc29b48a7b9ab27c496895e000901aa01d2f0ef03000501aa0190c9e37899d726bbe52280a7178aa30f000701aa01bfcf02000501aa013ff921f5200ce507001a01aa01eb01000505d301d502000cf92beb098607a886d59dd303a9bd9b8dbd01ffa4dd888b0185dcb0dfd53ce496949b24bc8da5dd0c9484b79f0aa8c1eacd09da8488db03b895f8ef039e81adc902888d95a97885fe874d000501db0181ffad03000901db01dbdbab03000601db01abef7899d726f7f92280a717aeaf0e000701db01c58b02000601db01dd21f51f0cf906001a01db01d4010200000102211018120302010c1d0403031501100000001a02030401180810180c06030212071601090d0201011630000a05a7010cff2bf1098607abb8c1f5d503ab82b59e9b02809b86abdd01869aadfec33d80ac96cd24cd80f3fb0c99d5d1a90aada5f08b09dec3de8d03b9e1fad9039fc19faf028987c9cf78bdd0814a000501a70194c5ab03000901a701deaebd03000501a70192efd97899d72789ff2280a717b9990f000701a701c6dd02000501a70140fb21f51f0cff07001a01a701cd01000601a701832bf5098607add9dfdb8103ac85f1a9af0280e9f798e90186c3d6e8b73d9390989924d8a3a88f0c9db6b8850ab0bdf3df09e1c3c1d903bae9fbf503a0c195f30289d9979378e2dbfd49000501a701a0f3ff03000901a701e090c903000601a7019cf57899d72796832280a717c0b50e000701a701c7e902000601a7018f21f51f0d8306001a01a701c901010000000d852bf7098607aeeaaecdd703acc7cfaef9028191afcfaf0186d8ab9db13d9cc298ff24ddf4c2990c9fa6ebb30ab289f5c909e383b3bf03bbadfcc303a1819195028a81fdf578f5a1fb500005019901a78ba9030009019901e181cf03000501990193b3c37899d7279c852280a717c4830f0007019901c8af020005019901419921f51f0d8507001a019901c7010100000daf02000d9d2c8f09860188d0a098e93e8d9aa2c725a1c2fb910cb5ebd3db0ac59a8bc109f582898703c1de83eb03a780d8ad028debcf8d019af98d9348a7b9ab28f1a3a113dc9ba30aaa9abd05ebce9702e8cd850195c2eb7899d727e49d2280a717efab0ddab506e6bb03cef701edb37cad429121f51c0d9d0ba70ad10983038101e701a5694d372321150f0b07050301130dae010200000da90248082b1206050810030e0a050201ae003b0101000100
      (by decide) ⟨790, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_01Block85 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1447,1,true⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1361component_01Block84 (.nil))
      30 2567 0xbcb2abd098620dce59ab9fd13d1a38fefcb08f6b2eff8c506c5e185a59902fce6a5a89701e4bdaffec177d780e0df36b397cef120d1f4c8f70af0d1c2fd099deccbc708d7cddcb10389f9c3ed02f2c4c9bb01ecafa8db019ee6c4874ee58dc923e891e715bebdf10ba0ddaf06deab9d0388f6c70182fced7b98bb68c5e122eccb2280a714f4ad09c0c306e6bb0395c10191000501ec0139f71ff3230bcb07001a01ec01cb01010000060105080006010101485f16031617030d0a02140000000c0103051b2d0f0602161a0f08030e1e000a14ab010bcf2ac1098620e88bafb4d913d886e99fcf08f9bda49a8106c882a38ac502fde9e1b3ab01e58ca0ebcd7880a9cad336c5fbd0bd20dd96fd8b0af4b2a9d909a184cf9b08dacdbffd038b81c58902f3c4bfff01ed80f69f019f9daddb4f80a7b523f4c0bb15c5f3bd0ba4cee306e0d4f90389fe9b0183aa897bc2ff68e9ed22f8cf2280a714fbc90187000701bf0196cd02000601bf018b1ff3230bcf06001a01bf01c301000502fb01c102000bd12ac3098620eddeb9f28713dbb8d5f7d108fb82beaadf06c992f1fd9b02feabbfb8f501e5b3d9a2937894fdffcd36cfadd1a320e2e897950af6a2dd8709a2d0d18508dc8db1e3038bc5c5d702f484bba101eda9dd81019fb8e2c54f8df4ab23fad7e515c9cea30ba6c7bd06e1e9e7038ac2850183c0d77bd8a168fbf322fed12280a714ff97018a000701bc01979302000601bc01951ff3230bd106001a01bc01c001000604ba01d52ac7098620f984ceece313e29cafa7d508fe8cf2cc9b06cbb48fe2c702ffaefbc48901e682ca8f9f78bea6e9c136e291d2ef20ee8acba90afa83c3e309a5e8d4d908df8d95af038ccdc6f302f584b1e501edfbaac5019fefcc994fa98e97248786b915d183ef0baab8f106e493c3038bc9d90183edf37c82e5699fff238ad52280a71586b30186000701bf01989f02000601bf01a91ff3230bd506001a01bf01b9010100000faf02000bdb2acd09862189fdeea4ed13ecb1f5afdb0982dcc0feb506cee5fcbac90380f495d4e701e6f8f3b2f178fca488af36fea7d5a120fefe99c70affd4dded09aaccda9708e3cceae1038e99c8dd02f6c4a3cb01eef5deeb01a0c1ead74fd1f4f92499ccb715dc94a10bb0a2ff06e7d28d038d95970184b1dd7cc2cb69d691239cdb2280a715919d0190000702f20199f101edb374fb3ac71ff3230bdb0e001a01bf01ae010200000f9b02000be72ad9098621abf0ad95811480dd81bfe7098bfbdde2e906d5c9d5eacd0383fec9f6a301e8e5c5fa9579f89ec68b37b6d3da8521a0e5b6830b8af7928109b494e59308eccc95c50391b1ccb102f9c4879701f0eac7b701a1e6a7d350a3c2bd24bed8b315f2b5850bbbf79b06eecfa10390ac930185b9b17dc2976ac2b523c0e72280a715a6f10ddab5078cfb039d9501f7f37cad3b831ff3230be701a5001a01b3019a01000502e9010bf32ae509861495888dcff309959afac79d06dcadaf9ad1038788fe97df01ead298c1b97af49983e737eeffdee921c2ccd2bf0b9699c69509bddcf08f08f5cbc0a90394c9d08502fcc3eae301f2dfb08351000601b6018dc8c724e3e4af14e0e59f0aefd3c105a0c59913000501b60186c1856baed923e4f32280a715bcc50f000701b601a0b902000601b601bf1ff3210bf306001901b6010f870200050a8601fb02000bfb2aed098614a2cfc0affb099bafe38a9506e0efeae5a903898ff6ae8701ebeffa9bd17bc6ead7cf3894c7e28121d991bae70b9ddb93cd09c48cf7b708fbcb87c10396d9d2bd02fec3d7eb01f482cb8b54000501b3014cc0deaf24fcc1d714eedfc70af6fb9905a489b114000501b301879bbd6bf6f123fcfb2280a715cafd0f000701b301a2d102000501b3013be71ff3210bfb07001a01b301fa010006079d01872af9098614b6faccc08709a4ceffeec906e7d3c495ad038c9aaacfc301eddccce2f57cc2e595ab38ccf3e6e521faf8d7a30ba8fdc7e109cdd582b30984cab2a50399f1d6910381c3bbb701f5f7b3d750000601b3018dbf8b25a1cdd31583d7830b000501b301a9afd503000601b301a3916ce39524a1872280a715e0d10e000701b301a5f502000601b301a31ff3210c8706001a01b301e701000601b3018d2aff098614c19092c88d09a99ecea0e306eb85b0edaf038ddfc4e0a101eed2f686c77d80e2b49938e989e997228beca5c10baecee1eb09d2b987f109898a87d7039bbdd7fb038383ad9d01f6f1e7fd50000601b301b3efb925b493d1158e92e10b000501b301ac82e703000501b30188e6fb6d99a724b38d2280a715ebbb0f000701b301a7c702000601b301c121f5210c8d06001a01b301df01010000000c912b83098614c7f3ebf89109aca982c29f06eda6ced2db038ee380ebb501efa1e6f3d37daa8b9e8d38fbedeae322978ed9d50bb2afc8c709d5d18bc5098c89eba3039cc5d997038483a3e101f7c3b5c157000601ba01cdbaad25c0c2a515958ff50b0005038401ade4f303000601ba0194976dbdb324bf912280a715f2d70e000701ba01a8d302000601ba01d521f5210c9106001a01ba01d901010000010700810ed102000c972b89098614d289b2809709b0f8d0f4b906f0d8bbaadd0390a89afc9301f0989097a57de888bcfb399883ed9522a882a7f30bb880e2d109dab591830990c9c0d5039e91db810385c395c701f8bde9e75e000501ca014df3eadb25d388a3159fcbd30b90c68d05b0b88514000501ca0189d8817899d724d1972280a715fdc10f000701ca01aaa502000501ca013cf321f5210c9707001a01ca01d0010200000201301f05091c01180c07060c12000704a4010ec502000c9f2b91098614dfd0e4e09f09b78db9b7b106f59af6f5b50392af9392bb01f1b5f1f1bd7ebada90e339bdcbf0ad22bec7909b0bbfc2b08909e0e598ab0996c987ed03a0a1ddb90387c382cf01f9e184ef55000601b301a780c325ebe5cb15adc5fb0b000501b301b3fc9d03000601b301b2b97899d724e99f2280a7168bf90e000701b301acbd02000601b3019b21f5210c9f06001a01b301c401000502e9010ca32b95098614e6b4be90a309ba97edd8ed06f7bc94dae10393b2cf9dcf01f284e2dec97ee482fad739d0aff1f922c9e9c4af0bc3a396e509e3fd9bff0999c8ebb903a1a9ded50388c2f99301fab2d2b351000601b601c0cbb725f8949f15b4c38f0b000501b601b5dea903000501b6018adfd57899d724f5a32280a71693950f000701b601adc902000601b601af21f5210ca306001a01b601bf010100000eb502000cab2b9d098614f3fbf0f0ab09c0acd69be506fbfed0a5b90395b9c7b3f701f3a2c4b8e17fb6d4cebf39f5f7f59122e0aeacd70bcae4e49d09eaada3a7099fc8b2d103a3b9e18d038ac2e69b01fbd5edbb019af98d934ef3e19f2690f1c715c2bdb70aaa9abd05b9a2c102e8cd85018bba8d7899d7258dab2280a716a1cd0ddab506e6bb03afe101edb37cad3dd721f5210cab0ba70ad10983038101e701a5694d372321150f0b07050301130eb4010201b900390101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_01Block86 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1447,2,true⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 155 0xec10200050601b50100050601b101000506019f01000506019901000506019101000506018f010005060189020100000e830700050601ff0100052501f9020101060130181402012f010a060202020101010114050df7020300000ded2000050601d50100051c01cf020a111819181402010111111a010c0e050200000dcb1700050601c90100050601af020100000dab02010900430101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_01Block87 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1447,2,false⟩],1449,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1361component_01Block86 (.nil))
      35 210 0x100100057d0110850200050601fb0100053901e3021930090602010c23010501020a0802011200083901d102120b010303302e02220d011106020e050fcf020300000fcd1a00052001c502110737110f020401012a01040e010505010112050200000fc31b00050601bb0100050601b101000506019d020100000f890700050601fd0100050601e90100050601e10100050601db020100000ed302020201084011040102161a090305040410050ed1020300000ec7020d08070b25181104220a190401020e050ec502033700430101000100
      (by decide) ⟨724, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1361component_01Block88 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,2,true⟩,⟨1447,1,true⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 161 0xec10200050601b70100050601b101000506019f01000506019901000506019101000506018f010005060189020100000e830700050601ff0100052501f902150404020114340607040402101e03100105010214050df7020300000ded2000050601d50100052201cf021306013024010403020101160f04060a0a02030114050200000dcb1d00050601c90100050601af020100000dab02010900430101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_01Block89 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,2,false⟩,⟨1447,1,false⟩],1449,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1361component_01Block88 (.nil))
      35 235 0x108b02010000108702061119100818130202011812030316010101120510851f00053901fb0100053901e302540c0501181501020906010104041000063901d10215040402190d0b181104010101181518030112050fcf020300000fcd1e00051c01c5020415140d2d010101300a080402020e050200000fc31700050601bb0100050601b101000506019d020100000f890700050601fd0100050601e90100050601e10100050601db020100000ed3020b0b01191404180f0502010106121815020212050ed1020300000ec70211064b0710012e02020b03010202030110050ec502033b00430101000100
      (by decide) ⟨724, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_01Block90 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,false⟩],1449,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1361component_01Block77 (.cons rankEight1155Head1361component_01Block76 (.cons rankEight1155Head1361component_01Block74 (.cons rankEight1155Head1361component_01Block72 (.cons rankEight1155Head1361component_01Block83 (.cons rankEight1155Head1361component_01Block81 (.cons rankEight1155Head1361component_01Block79 (.nil))))))))
      17 1800 0xbad2aa309862093b391e3bf13a59ed7bbd908e2b0edc9d706b78a9d93f302f690a4c39d01e0bcfca8ab75cacda7b535b997c0bb2088daf3bd0ad89ea6bf0989928cad08c18fb1b7038386848f02eb8590bd01e89d9c89019bcbabd14db4b4832397e98d158ea5bb0b87bea506ccf2ab038285ad0180d78f78d9bd66b7872292ad228cab14be9b09a7f506ea89038da701910006088f01e11ff3230bad06001a01bf01fb0100050cf401f101000506d001a9098620a4b2b0e2e113afb7ea888708e7828da6c906babda3adad02f7d684b7c301e1b3cfbaf57688e0bdab35d5b7bee52099d4bfa30addf1bfe1098df7eab340000606d00184d2ce9104000706d00197fbd703000606d001dda99d23aab5d31599b9e50b8daabb0f000506d00183d1b301819b9107000a06d0018cab02000706d001e8ef02000506d0018701000906d0011a01c001f00102000001070081000bbf2ab5098620c6b0eee1a513c3ea8fa0e308f0a4cce0ad06c1a3afe0a102fae1c4a08f01e3a0f5e089778586e997368df7bbb920bbc7d6ef0ae997f2a50997c3a6bf4d000606cc0187ebe29504000706cc018dbaf303000606cc01af93d123cfcedf15afe2b90b9982e70f000506cc0186e9bf0182a39507000a06cc018cab02000706cc01e8ef02000506cc018701000906cc011a01bc01d9010103000606fd01bf098620e2daa2b5b313d4e9aea08508f881aca5eb06c6f8ba8ad702fdab8ee1f901e4e6d5d4af77ecd1b8b136bd828dff20d7e7d5990af2cd9cb3099fc298c940000606fd018ac0ddc304000606fd01ecda84f504000506fd014ef3aca723eecea915c2aeff0ba2e1e110000506fd0189bdc9018394c307000a06fd018cab14f0df05000601e6010506fd018701000906fd011a01e601c701010000460b3f1614100b030d0105060c0000000703020201181008186c070533090b021026000701010506d30106059701afacdfe913d89cb4b9bf08f9c78c9a9106c889bc939502fded8488db01e58e9c859d7881ad958336c6b7b88d20ddbaeebb0af4bea4e909a18ee2cb3b000706d30184f69903000706d30182fa8f03000606d30180fe8523f4e7eb15c68b8d0ba4db930f000606d30181cb0183ab9906000a06d3018cab02000706d301e8ef02000506d3018701000a06d301ab01001b05970116089201020102010102010127018c0d01240c421b030113000803aa010fed02000bb32aab098620aa8bbae7a713b2eda3a4b108e8c8f8e1ff06bbcf8be1bb02f898a8a0d501e1dbb1e0b3769dcae9ad35def3bbc3209fabd6f50adfe3f2a7098fc5c4e508c5cf86e903859796f702ecc582a301e9c18de1019c9dca8f4deb84cb23b0d3c5159d98c30b8fa59d06d0b0f5038495e50181b1f77999a366ed9922a4b32292ad14c98509aceb06ea89038ef90194000501bc0138ff1ff3230bb307001a01bc01ec01000506a4010bbf2ab7098620cc8ff8ad8313c7a39581b508f1ed89c6bb06c2b6b1d5e702fba4adece901e3c981f4bf779a878ca13697bdb48f20c1a4ec890aeb8ca483099992d9b908ceceb1cd0388b0f39302efc4e5ef01ebb6f8a5019dc2878b4ebcfdb723d5f39915b3c58f0b9affd106d7ae890387aeb90182ba937a98ef67d9bd22c8bf2292ad14ded909b6d706ea8903929d0190000601ed01bb1ff3230bbf06001a01ed01d501010000020101020f061a018d040130021301020110000000660d02021917012a0302010c0c0e0a130303122d000a04be010bc92ac1098620e8beabd1e513d8a5b3e4a308f9cb97c4ed06c88cbbf6e102fdeeb2c1cf01e58f84dac97881e3fed736c6d0adf920ddc9e8af0af4c3a2e509a192ffff08d68deacb038b86aad502f284ce9901ed83e6b3019ecb8f9d4f81a29123f4f89f15c694f90ba4e0a706dd96af038a82ff0183abd57b839968b3db22e6c92292ad14f0df0187000701bc0194fb02000601bc01ed1ff3230bc906001a01bc01c301010000000bcb2ac3098620ee94b5f2df13dbd986deb908fb919aaaf706c99dd7ca9302feb0b3b8fd01e5b6d288cb7896c3af9536d087acdb20e39e819d0af6b4d5df09a2dfee8d08d7cddcb1038bcacfaf02f2c4c9bb01edace2e9019ee6c4874f8ef6a323fb92ed15c9f1db0ba6da8506deab9d038ac78d0183c2af7b98bb68c5e122eccb2292ad14f4ad018d000701bf0195c102000501bf0139f71ff3230bcb07001a01bf01bf010100000fb902000bcf2ac7098620f9c0cab4d313e2c0acd2e508fe9d9ff78b06cbc08ef0f702ffb4b5a7d901e685ece4cf78c082909136e2f5aa9f20eec6b2f90afa97bbd309a5f9caa908dacdbffd038cd398e302f3c4bfff01edfedbd5019f9daddb4faa9ec72487c88915d1ab9f0baacdc106e0d4f9038bcfa90183efe37bc2ff68e9ed22f8cf2292ad14fbc90ddab506ea890396cd01eeb174fb3a8b1ff3230bcf0bad0ad10983038101e701a5694d372321150f0b07050301130fb8010201c2001d0101000100
      (by decide) ⟨724, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_01Block91 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1439,1,true⟩],1603,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      26 2195 0xe9d02000cc72bb109861594aebdfabf09cf89bf89910786e4e9fe95039aadeaaddb01f69bbfe89d0180fc8f92833acfd8ab8d23969bb3bb0bdcdebbe909f9cb97cb09b4c6ebe503a8c3dd990391c2a3f701fedbeb8f73e3f6c15a000501b301cbfceb03000901b301c1dafd03000601b301929977c4cf25e1c721e89f16d4910e000801b301b501000601b301e321dd210cc706001a01b3019c01000602e301c92bb309861597ddf7cfd109d0cdcdd2df0787f4d2c59b039aef99f0f501f6c2dcaa93018190d4f7cd3ad983d9a3239be8cf950bdecdc58709fb96898509b686ddcb03a987add70392829f9901ff84b58173f6afaf55000501b001d28fe503000901b001c2cbb303000601b001a8d777c4cf25e7c921e89f16d7df0e000701b001b7fb02000501b0013eed21dd210cc907001a01b0019901000502dd019502000ccd2bb7098609d3d5eae5fb078a94a3d3a7039bf1f8f7a901f79195adff0181b9e0c2e13aebdab5cf23a78386c90be2abd7c309feabebf909b986c19703aa8eced303938295dd01ffd5c8e5749ba18b53000501ad01deb5d903000901ad01c4ac9f03000501ad018dd5d377c4cf25f3cd21e89f16defb0f000701ad01b98702000601ad018121dd200ccd06001a01ad019401000602dd01d32bbd098609d8a296c2e5078dc3dda8b9039db687c0f701f886eaf3e10181f7b1f3bf3b87dcc09123b7ead9d70be7f8f39d0a838cc0a709bdc696c903abd9c08d0394c287c30280cfa6bb74d2cbd54f000501b001f0eec703000901b001c6fdc103000601b001998d77c4cf2685d321e89f16e9e50e000701b001bad902000601b0019f21dd200cd306001a01b0018d010100000e8b02000cd52bbf098609d9e6a58cb3078ed3c5efbf039df7b7849101f8ae87b5d701828bf7d9893b9187eea723bdb7f5b10be9e7fcbb0a84d7b1e109bf8688af03ac9d90cb03958282e50280f7f0ad74e584c347f4a3c326f781c161000901ad01c7edf703000601ad01afcb77c4cf268bd521e89f16edb30e000701ad01bb9f02000601ad01a921dd200cd506001a01ad018a01020000000cdb2bc5098609deb2d0e99d079282ffc4d1039fbbc5cddf01f9a3dcfbb90182c9c989e73bad89f8e923ce9fc8bf0befb598950a89b8868f09c3c5dde103ade882850396c1f4cb0281f1ce83759caf8d56000501d70189baaf03000901d701cabf9903000501d7018ef38577c4cf269ddb21e89f16f89d0f000701d701bcf102000601d701c721dd200cdb06001901d7010e83010100000f02032832040101042a010117020e00000004021a0e0a18140201012a0c10030e27000b038701e52bcf098609e68799d9a30797d28aa7ef03a282b39de101fae7ebc5870183b0a685d93bdbe2dfd723eaa1d3810bf8e0c6ab0a91aebdb109cb8596df03b0ba94bb039981dcf50283bcbfbd75f8cbb34f000501aa01a8999103000901aa01cef1a703000501aa018fe3bb77c4cf26bbe521e89f178aa30f000701aa01bfcf02000501aa013ff921dd200ce507001a01aa01f7010100000de102000cf92be3098607a2f09feeab03a7908ebde501fdf088d8a30184fddffdbd3cb994adb324a2a5e8850c8bb7a2d70aa19babf509da8488db03b5deb9a7039e81adc90286d2a2b177b183ff53000501d701e5d6d503000901d701d7d5c303000501d70191c4a777c4cf26f7f921e89f17aeaf0f000701d701c58b02000601d701dd21dd1f0cf906001a01d701e0010200001504020310082e1302010112091304010613120000000a04020101310c071a02011e0f021901102c000a04a4010cff2be9098607a69fd9c3bd03a8d49d87b301fee5de9e850185bbb1ae9b3cd596b7f524b38dbb930c9184beb10aa5fc80a309dec3de8d03b7a9aae1039fc19faf0287cc808777e8aec947f4a3c327f88fc352000901a701daa6e503000601a70187e177c4cf2789ff21e89f17b9990e000701a701c6dd02000501a70140fb21dd1f0cff07001a01a701d9010006049901832bed098607a8bfaad1c903a9d6fc8de701ffb497a1f10185e4bcf9af3ce7ed94a124bea7f2c70c94e2d0ed0aa991e39709e1c3c1d903b8b0cbdd03a0c195f302889d93eb788da0a549000501ae0184b5b703000a01ae0187d102000601ae01b4dd77c4cf27968321e89f17c0b50e000701ae01c7e902000601ae018f21dd1f0d8306001a01ae01d501010000010700810dd302000d852bef098607a9cf9398cf03aa98abd18101ffdbb3e3e70185f982def93cf198c2b724c3f58ea10c96d1da8b0aaadcd4d109e383b3bf03b8f49c9b03a18191950288c5dddd789fd99357000501c4018ac8b103000901c401dcf88703000501c40192cb9b77c4cf279c8521e89f17c4830f000701c401c8af02000501c401419921dd1f0d8507001a01c401d2010200000d052433040422080403160101010e0000001f040105271b1404012f19010c24000a03d5010d9d2c8709860283b289faef0187efc8a1f13de1a0ecbf258793dad90cad86c8f30abddfa68909f582898703bf9fe28303a780d8ad028cacd4b53a000a019c01d4abe9030009019c01e7bd8f030005019c0194d98377c4cf27e49d21e89f17efab0f0007019c01cef7020006019c019121dd1d0d9d06001a019c01b9010006019c01a12c8b0986028480c2fedb018898d3ed853df3f7c8eb2592ae928d0cb0e4dbaf0ac0f588fd09f881ecd303c0a782ff03a880cef1028cfde89939000a019601e0d1dd030009019601e99dfb03000601960185ff77d0e327f0a121e89f17f6c70e000801960183010006019601a521dd1d0da106001a019601b50100050196010da32c8d09860188ad99d2cf3dfda2f7812597fbade70cb2d3e4cd0ac2bffab709f9c1deb903c0ead3bd03a8c0ca93028da6b28b019a8bb9eb47f4a3c328e6e4d713cea0fb0aa2f2e505ea8eb102e6cded01959cbd77e2e927f6a321e89f17fa950ddab506e1d303d0c901ec8b7bd542af21dd1c0da30b9f0ad10983038101e701a5694d372321150f0b07050301130db30101019300310101000100
      (by decide) ⟨801, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_01Block92 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1439,1,true⟩],1491,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1361component_01Block91 (.nil))
      32 2508 0xc54020f040301010528031501030e0f000708e9010fc902000bd52abf098620e1dcabdebb13d49de785bd08f7df80a5b306c6dfa2acbf02fd9fd5b79101e4dfe6bad777e984f48936bbb0e3a720d6ea88b10af2a3adbb099f9ed4e108df8d95af038ab4f1cb02f584b1e501ecd2f7ad019fefcc994ef0fd8f23edc4c115c1dca70ba2b6b906e493c30389b1e1018390cb7c82e5699fff238ad521e89f1586b30ddab507829103989f01f4f97bd53aa91ff3230bd501a0001a01bc01c801000505e7010bdb2ac5098620f2c9cc889513deac9484f308fcabac829d06ca8edc81d102fee3e480df01e5d5bc80b978a6d6a4e736d7b2ede920e7d1dbbf0af7f0c99509a3ffa98f08e3cceae1038bffe38502f6c4a3cb01edccd58301a0c1ead74f99c78123fffdaf15cce4e90ba89cb706e7d28d038afc8f0183d4857cc2cb69d691239cdb21e89f15919d0ddab50785df0399f101f5f77bd53ac71ff3230bdb019c001a01bc01bd01000601bc01e72ad109862194a48cdbc913f2c8ee83df0985c483bbf106d0edcfabf50381ec8193fb01e7c0e78bfd79a1f986a3378fb782ed2189a181db0b838b80c909adc0d1eb08eccc95c5038f95c5f902f9c4879701efc090af01a1e6a7d34feadae524a4ef8b15e2f5ed0bb3e8b306eecfa1038e90eb0184daf97dc2976ac2b523c0e721e89f15a6f10ddab5078cfb039d9501f7f37bd53b831ff3230be7019b001a01b901060fd8010bf32add098621b5fecdaefd1486e5c882cb098edcdaf5c506d7ccc2d6990384f49ea79701e9ac9297c17a9d9be7df37c7bb97f121aaf0a7f70b8ea5b7fd09b781fac708f5cbc0a90392aba8ed02fcc3eae301f1b3cbdb57000601b6018dc8c724c9e0e714e0e59f0b000501b6019ce9a103000501b60185e1ed6baed923e4f321e89f15bcc50f000701b601a0b902000601b601bf1ff3220bf306001a01b60195010100000f8902000bfb2ae509861494a3aed7930994ed959bfd06dc8be4f2b10386f9dcb3ff01eac9849f997aefb2fe8737ece8d0c921c1a596df0b95e1dcf509bdadc0af08fbcb87c10394b9eae502fec3d7eb01f2d5f3a35a000501b3014cc0deaf24e2accf14eedfc70c000501b301a0aaf903000501b30186bbe56bf6f123fcfb21e89f15cafd0f000701b301a2d102000501b3013be721dd210bfb07001901b3010f8802000604af01872af1098614a8c088d5ff099e85ecd5d106e2ead89cd5038a81f9c79b01ecb4afaadd7bead5dfc338a4ece5cd21e2f4bcfb0ba0fc94a909c6eee98b0984cab2a50397cfcdd90381c3bbb701f4c9aecf50000601c6018dbf8b25879eab1583d7830b000501c601a5cdbd03000501c60187c2d96ce39524a18721e89f15e0d10f000701c601a5f502000601c601a321dd210c8706001a01c601f501010000070601105c182d04080e00070cde010eed02000c8d2af7098614b2ceb5d5b509a2d298b2bb06e69a91f1e7038bc68890e901edaa84f0bf7ca8a790a138c0eef08f21f3dc90890ba6c9b08309cbcfbdb909898a87d703999abf93038383ad9d01f5c38ca555000601b601b3efb92599d799158e92e10b000501b601a89edf03000601b601869377c4cf24b38d21e89f15ebbb0e000701b601a7c702000601b601c121dd210c8d06001a01b601ec010005049f01e702000c912afb098614b9ada8ffd909a5dab5c5d706e8b9e2fff3038cc8e7979d01edf8bdf4ab7cd1b2dbb538d3c5ccbb21fef6c7bd0baaa7c2bf09cee5a0ad098c89eba3039aa1e08f038483a3e101f694a08954000601b301cdbaad25a5fd8d15958ff50b000501b301a9ffcb03000601b301b38f77c4cf24bf9121e89f15f2d70e000701b301a8d302000601b301d521dd210c9106001a01b301e6010006049f01972b81098614c3bbd5ff8f09aaa6e1a2c106ebe99cd585038e8cf5e0eb01eeee93ba8d7d8f848c9338efc7d6fd228fde9acb0baff4de9909d3c5f4db0990c9c0d5039becd1c90385c395c701f78dfddf50000501b6014df3eadb25b8b5fb159fcbd30c000501b601acd0ed03000501b60188f6c977c4cf24d19721e89f15fdc10f000701b601aaa502000501b6013cf321dd210c9707001a01b601dd010005049f01d302000c9f2b89098614d0f9bcd3d709b0b79bc8f906f0a8bef19d039092b3edd301f08b85c1e57de19ba2bb3994f58fd522a69389b30bb7b1839109d9f1bac30996c987ed039dfb93c10387c382cf01f8b0a5a754000601b601a780c325d181e315adc50a000602e901b092c503000601b601d0c177c4cf24e99f21e89f168bf90e000701b601acbd02000601b6019b21dd210c9f06001a01b601d2010200000ecd02000ca32b8d098614d7d8affdfb09b3bfb8dc9506f2c88fffa903919592f48701f0d9bec5d17e8aa6edcf39a7cbec8122b1adc0e70bbb8f95cd09dd879db70999c8ebb9039f82b4bd0388c2f99301f981b98b5a000601b301c0cbb725dda7d715b4c38f0b000501b301b1f3b103000501b30189fdbd77c4cf24f5a321e89f1693950f000701b301adc902000601b301af21dd210ca306001a01b301cc01000602e801ab2b95098614e59696d2c309b9cff382cd06f787b29bc103939ad180ef01f1f6b0cda97edcbe83f739ccf9a4d922c7e2afcf0bc2cbbac509e3b2e39f099fc8b2d103a190f6b5038ac2e69b01faa3e0d3019a8bb9eb4ef3e19f25f5f3bf5d000901b501b5b58903000501b5018ad7b577c4cf258dab21e89f16a1cd0f000701b501afe102000601b501d721dd210cab06001a01b501c1010100000ebd02000caf2b99098614ebf589fce709bcd89095e906f9a783a9cd03949db087a301f2c4e9d1957f85c9cf8b39dfd0818522d2fce7830bc6a9cd8109e6c8c69309a2c8969d03a29897b1038bc2dcdf01faf4f4b77286cc995e000501b3018299b303000901b301b795f503000501b3018b84b177c4cf2599af21e89f16a8e90f000701b301b0ed02000501b3013deb21dd210caf07001a01b301bc01020000000cbd2ba709861583c19dd0e509c7b4f6998b078195df9af70397e6fcddd901f4d7b19ecf018095b296913aa0ffc49f22fa99a8f90bd3b38dd309f1d4e0a909ad87b2e703a5f1cae3038f82bbcd01fd90f9d57387da9b5c000501b301ad9e8903000901b301bda8ef03000601b301a1e377c4cf25c3bd21e89f16c28b0e000701b301b4d702000601b301b121dd210cbd06001a01b301a901000501b3010cc12bab0986158aa090fb8909cabd93aca70783b5b0a9830398e9dbe48d01f5a5eaa2bb0180bebde1a53ab3d6a0cb2385b3e0ad0bd791a08f09f4eac39d09b08796b303a6f8ebdf039082b29101fde28db973accbf747f4a3c326b9c3fd13cea0fb0aa2f2e505bf89db02e6cded018ccedf77c4cf25cfc121e89f16c9a70ddab506e1d303b5e301ec8b7bd53ec521dd210cc10b9f0ad10983038101e701a5694d372321150f0b07050301130ea3010101b0003d0101000100
      (by decide) ⟨745, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_01Block93 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1439,2,true⟩],1571,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 183 0xecf0200050601c30100050601bd0100050601ab0100050601a501000506019d01000506019b01000506019701000506018f01000506018d020100000e850700051801f9020c01203d0318011307170a0d00051e01e10100051e01db02150c271809010704022d040310020301101300053301d70100053301d502090904024504061a101818010c050dd3020300000dbb020b020c27091402011918021501010e050200000db7020100000db502013600430101000100
      (by decide) ⟨785, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_01Block94 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1439,2,true⟩],1449,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1361component_01Block93 (.nil))
      35 238 0x109b020100001097020f0a18110401190115021909090617021005109502030000108b2300050601f30100050601e10100057201dd020d060401021e1002580514030201010110050fdb1600055101d502242a06120f06020601160218020c0306011300071a01d10223190e040616110202020318040719010b0112050200000fcb020e08111b0618130201021812060c0208010212050fc9020300000fbf3800050601ab010005060197020100000f8b0700050601f70100052101ef024105010f30130105020401011702300110050eed020300000ee91c00050601df020100000ed502010900450101000100
      (by decide) ⟨724, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_01Block95 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,2,true⟩,⟨1439,1,true⟩],1571,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 190 0xecf0200050601c30100050601bd0100050601ab0100050601a501000506019f01000506019b01000506019701000506018f01000506018d020100000e850700051e01f9021602122314080c0201110816010105141200065301e10100051c01db020f3a0c19040501011012070709100e1100053701d70100053701d502080d0711061009171501010119310e050dd3020300000dbb021706031107460115041502060705070110050200000db7020100000db502013a00430101000100
      (by decide) ⟨785, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1361component_01Block96 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,2,true⟩,⟨1439,1,true⟩],1449,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1361component_01Block95 (.nil))
      35 240 0x109b0201000010970213050c0806181502010d040402013a0d01011205109502030000108b2500050601f30100050601e10100056c01dd020a0b051a161a12060f0910011107070110050fdb1600054b01d50201020318041119025e192b0501090c04101300051601d102050113103b011a0a0a03010908080e050200000fcb0213072a04020a08060d04041b14040a040a0112050fc9020300000fbf3400050601ab010005060197020100000f8b0700050601f70100052501ef020d040202033018110403160c070202020d04080114050eed020300000ee92000050601df020100000ed502010900450101000100
      (by decide) ⟨724, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_01Block97 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,false⟩,⟨1439,1,false⟩],1441,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1361component_01Block92 (.cons rankEight1155Head1361component_01Block94 (.cons rankEight1155Head1361component_01Block96 (.nil))))
      22 1783 0x10a30201032f080a0e111f110110040a010e1200052301074101a3021d05020a020c39060a0005190126031602050201140510a102030d00061d010402020202010e1f01020e07036e0504171a0c09020216170008039601a102000ba72a9109861fe0c1b3f4891386dab8df9f08d4c0b188b106acf3bdcab502f1c090adbb01ddd9d6cebd7490bfd3e334e4cbbdad1fd5fa8b9b0ac7a8d98908fae4a3ab08bccfdc8502fea1b6b902e9c59ed701e5add3ef019af98d934cb9f1a522e090cb14ecf0ad0af5fdf306c9b3e102fda2ab7f8bb97899d76680f52280a721e89f14b3b109a2ff06e6bb038bd501edb374fb38c31ff3230ba7019e001a01be01a00100050396019902000bab2a9509861febdfc9bac5138db9ac89c308d7c8ce9bcd06af938ed8c102f2c2efb3ef01dea88fd2a974b9cb9ef734f7a299d91fe194c2cf0acb86ebc508fdfa869f08bfcfbfd102ffa8d7b502eac5959b01e5fee7d3019baff6e74cd4f7f122ecb6bf14f4a0d90af9ecc706cbddbd02fea99f7fb8b578c49b66a581228cab21e89f14bacd09a6a306e8ef038ce101ee8774fb38d71ff3230bab019e001a01d8019801020000140304010101082503151802012e01011816000909e601109502000bad2a9709861ff1aed49de31390e8e5ded508d98cdce59b06b0a2f79fc702f3849ef78901decfac949f74ce9184c13580cdc7ef1fe6e1dea90accf5f4e308ffc4f7d908c18fb1b702ffeca7f302eb8590bd01e6a7b1c5019bcbabd14ce2bb9722f2c9b914f7f8ef0afbe3f106ccf2ab02feecd97fcef378d9bd66b7872292ad21e89f14be9b09a7f506ea89038da701eeb174fb38e11ff3230bad019f001a01bf019401020000108902000bb32a9d098620829bf4c7bd139af792de8b08ddd988c28506b3d2b0f4d902f4c8adc0d701dfc581da81758be2b59f359ccfd2b11ff7c9b1b70ad2c390bd0984a5cc8708c5cf86e90381b799ad02ecc582a301e7a18f9b019c9dca8f4d8b8589238582a7158381b10b81c9ef75000501bf0180b787018092ad7999a366ed9922a4b321e89f14c98509aceb06e1d3038ef91f000501bf0138ff1ff3230bb307001901bf01108802000501bf01f102000bbf2aa9098620a3f6b59af113af93ecdcf708e6f1dffbd906bab1a49efd02f7d0cad3f301e1b0ace5c576878596db35d4d3e7b5209998d7d30addddc7f1098de6f4e308ceceb1cd0384ccfca102efc4e5ef01e994cac7019dc2878b4ddc98ed23a9f483159992b50b8d95eb6f000501bf0183cbe3018199a17a98ef67d9bd22c8bf21e89f14ded909b6d706e1d303929d1f000601bf01bb1ff3230bbf06001a01bf01f0010200000fdf02000bc92ab3098620c081eb8b8713c0818d86d108eec6a8ebdf06c080af829b02fa97b8a3f501e2f4bbaf9376ede292cd3683accea320b59ae2950ae788f6870995ddac8508d68deacb03879f8ed702f284ce9901eadfbc81019ecb8f9d4e9fe9ab23c8d2e515abcba30b96eabd75000601d7019d85018289d77b839968b3db22e6c921e89f14f0df09bef106e1d30394fb1e000601d701ed1ff3230bc906001a01d701de01020000090201011917780f090c0d05110e0c011016000701e9010fdb02000bcb2ab5098620c5d0f5eea513c3b0c6dbe308f08ab7b5ad06c19097c9a102fad8e7e78f01e39bd7f1897782a7f897368cd7fcb920bae7fdef0ae8f7ffa50997a89dbf08d7cddcb10387e2df9502f2c4c9bb01eb8885f3019ee6c4874eadacd123cee5df15afa3b90b98e1e770000501e80186e0bf0182a0957b98bb68c5e122eccb21e89f14f4ad09c0c306e1d30395c11f000501e80139f71ff3230bcb07001a01e801da0102000001010116021404140411020202220f020a0d120000001d1f18150d090203111f15040c28000b01ea01cf2ab9098620d0ef8bb4e113ca8fba868708f392d4c8c906c3afe8d7ad02fbdbc6edc301e3ea90f4f577abb3c3ab369faed8e520c682b5a30aecd691e1099abe80b308dacdbffd0388ea809102f3c4bfff01ebd999d7019f9daddb4ec8b39d23db8bd315b6d3e50b9cd0bb6b000501ea0187e7b30182cd917bc2ff68e9ed22f8cf21e89f14fbc909c3e706e1d30396cd1f000601ea018b1ff3230bcf06001a01ea01d3010100004b07181304031e0f030d060302010e0000000610020201182d3313020101011301020201122a000a01c3010bd12abb098620d6be9697ff13cdbef3db9908f4d6e3929706c4bfd19eb302fc9cf6b0dd01e491adb6eb77bff9a8f536a8da86fb20cbcfd0fd0aeec59aff099c88f1ed08dc8db1e30389add0cf02f484bba101ec81e3c9019fb8e2c54ed5f6c323e19ecd15baabfb0b9ec7e506c4e0a90388aaed0182e3cf7bd8a168fbf322fed121e89f14ff9709c5b906e1d303979301ec8b74fb3a951ff3230bd10b9f0ad10983038101e701a5694d372321150f0b07050301130fcf010101b900230101000100
      (by decide) ⟨720, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_01Block98 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1433,1,true⟩],1581,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 2622 0xec702000caf2b93098614e0e599e29109b7d0f4b89f06f5ccb3a0db0392c5d1bdb501f1c3b0f1d37ec1e2e08d39c0e788e322c0bdebd50bc094cec709e1aafdc509a2c8969d03a0b8ff97038bc2dcdf01f9eeffc171c9dcef47cdf39525edf4a561000901b201b4a2f303000501b2018aba977784e92599af21d69916a8e90f000701b201b0ed02000501b2013deb21cb210caf07001a01b201c60100060cc801bd2ba1098614f8a4e1c78309c2a7fde68d06fdb6f5ed8103968da9f7af01f3d4e5fae97fd0fec6b73a81f3da9922e7c5b68f0bcd97928509ecb1a1df09ad87b2e703a490b5f5038f82bbcd01fc89ed9372caa5fd54000501b20198e1ff03000901b201bab2c903000501b2018bd6f57784e925c3bd21d69916c28b0f000701b201b4d702000601b201b121cb210cbd06001a01b201b301000602e901c12ba5098614ff8088acff09c5aec9ced106ffd5adb9d503978fc39a9b01f4a2f58fdd7ff9f49ac33a94c0bacd22f2d9effb0bd0f3a5a909efc5ac8b09b08796b303a5978ed9039082b29101fcdad5cf72ef848154000501b701a581ab03000901b701bc92bd03000601b70183d97784e925cfc121d69916c9a70e000701b701b5e302000601b701c521cb210cc106001a01b701ad01010300070cb5010cc72bab098615898982c5f909c9f8bbabb707838380ecd30398d2e98ebd01f5988bef8b0180b7a4d8d53ab0b3cb9b2383b8c6dd0bd6bdc29f09f4a3bbcd09b4c6ebe503a6e193ef0391c2a3f701fdd3f2a973a6918756000501b301b7b0ad03000901b301bee2ab03000601b301c6ef7784e925e1c721d69916d4910e000801b301b501000601b301e321cb210cc706001a01b301a50100050ca9010cc92bad0986158cb6d5f8f709cbbbe19fd90784929cd2fd039993f5dff301f5bf93b9c50180cbdfc2db3ab9d9fbb5238982e3d30bd8abcbf109f5edc0e309b686ddcb03a7a4c0a10392829f9901fdfca6c773b8c08956000501ba01bdc08303000901ba01bfd2a503000501ba018cdda17784e925e7c921d69916d7df0f000701ba01b7fb02000501ba013eed21cb210cc907001a01ba01a3010103000609cb010e9f02000ccd2bb10986159391fcdef309cec2ad889d0786b0d49fd1039a968f82df01f68da2ceb90180f4d596e73acca6dbe92394979dbf0bdc87df9509f981cb8f09b986c19703a8ab998503938295dd01fecd8f8373dd9e8d5a000501b001c9dfaf03000901b001c1b29903000601b0018a857784e925f3cd21d69916defb0e000701b001b98702000601b0018121cb210ccd06001a01b0019e01000501b0019702000cd32bb7098609d38c9ee5830789dea7d2cf039bd9b4f78101f782b9ade70181b285d4f93ae899ecb723a4f5f4a10be1d1fc8b09fddfdad109bdc696c903a9f59e9b0394c287c301ffc6abdd7494ab9353000501b001dc8eb103000a01b001828702000601b001cd9b7784e92685d321d69916e9e50e000701b001bad902000601b0019f21cb200cd306001a01b0019601000501b0019502000cd52bb9098609d4cfc4d9a5078aedc3b8f9039c9ac1c8b701f7a9c0f8a10181c6c0beff3af1c09cd123aac091970be3c085dd09ffa9dfe709bf8688af03aab8cacd03958282e501ffeedffb74a6da9553000501b001e29e8703000901b001c4f28103000501b0018de3cd7784e9268bd521d69916edb30f000701b001bb9f02000601b001a921cb200cd506001a01b0019401000501b0018d02000cdb2bbf098609d999b6b68b078e9b96ebf7039ddde7bcd901f89ed7d7cf018283f0fd913b8db3ad9f23bb9ee7f90be98aa2d30a8487efa909c3c5dde103ac82cfe30396c1f4cb0280e7fcd574dde79b47cdf39526f4cd895b000901b001c7c1ef03000501b0018ea6e37784e9269ddb21d69916f89d0f000701b001bcf102000601b001c721cb200cdb06001a01b0018c010200000e8102000ce52bc9098609e0e9f3fbb50793e7a1ebc903a0a3a6d3e701f9e1fdcbf10182ea978faf3bbbf39ea123d791f8c70bf2b0d2ed0a8bfa899709cb8596df03aed3addd039981dcf50282b281eb75b9d2a559000501a701939bb703000901a701cbf1d103000501a7018f96dd7784e926bbe521d699178aa30f000701a701bfcf02000501a7013ff921cb200ce507001901a7010e8001020000000cf92bdd0986079effb7eaed03a5aea5828301fce8c9b4b50184b6e3b3eb3c98f380a5248ef899e30c84fdb3a10a9bdebcf309da8488db03b3f4e9d1039e81adc90285c68c9776f1a8b951000501aa01d0b89303000901aa01d4d19503000501aa0190f6d17784e926f7f921d69917aeaf0f000701aa01c58b02000601aa01dd21cb1f0cf906001a01aa01e9010100000de302000cff2be3098607a2ad8b9deb03a6f1caf6a501fddde093e30184f493f1fd3cb4e690f3249fd6f0c50c8ac7d0970aa0bcccb509dec3de8d03b5beeee7039fc19faf0286bfa8f177a8b5bf53000501ab01e2e79503000901ab01d7a18303000601ab01b9e77784e92789ff21d69917b9990e000701ab01c6dd02000501ab0140fb21cb1f0cff07001a01ab01e20102000001070081000d832be7098607a4cbc2eabf03a7f3e4999101feabefa8d701859d89c6893cc7b2f1a724aaebaab10c8ea3e3bb0aa3d0d6e109e1c3c1d903b6c5c7cb03a0c195f302879091ad77cd93c354000501a701ef86c103000a01a70180f702000601a701e6cb7784e927968321d69917c0b50e000701a701c7e902000601a7018f21cb1f0d8306001a01a701dd01000601a701852be9098607a5daded0e903a8b4f0eac701fed2f6f3910185b1c4b08f3cd0d9a1c124b0b5c7a70c9091ed8d0aa59adbf709e383b3bf03b788f3fd03a18191950287b8c5cb77dfc2c547cdf39527f5969751000901a201d9f0f103000501a20191fcfd7784e9279c8521d69917c4830f000701a201c8af02000501a201419921cb1f0d8507001a01a201db01000601a2019d2c81098603aec288bbcf0282a7d1f0c90187a786a8d73dc0a5e3f924f3b0a2af0ca6bae0e50ab89399ff09f582898703bdb188d503a780d8ad028b9db8b33f000a019c01bed29f030009019c01e4b0a9030006019c0189d577acd727e49d21d69917efab0e0007019c01cef7020006019c019121cb1e0d9d06001a019c01c101000502e8010da12c8509860282f5e185bd0187cffbfce33dd2f2c4ad24fec4dc9b0caa96f4890abba7a4ab09f881ecd303beb7e1b903a880cef1028beea0ef3a000a01cc01caf1cb03000901cc01e6909d03000601cc01b6b977d0e327f0a121d69917f6c70e000801cc018301000601cc01a521cb1d0da106001a01cc01bd010100001c0101180e33010201021306110406120301120000003912180c0a010c0d1c0a020302020101102c000a01a3010da32c87098602839ce8cff70187e4b6e6e93ddc98f4c725848ef9910cac84fddb0abcf1a9c109f9c1deb903befb8deb03a8c0ca93028c96d58d0199b99bad47cdf39528d181a113c3e59d0a9db58305e7809702e58ebb0194cceb77e2e927f6a321d69917fa950ddab506de8503d0c901eb8d7b9342af21cb1d0da30b990ad10983038101e701a5694d372321150f0b07050301130dbb01010199003d0101000100
      (by decide) ⟨790, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_01Block99 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1433,1,true⟩],1495,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1361component_01Block98 (.nil))
      27 1957 0x1502012606042702020202190c04070311061200000011060202050a1e1b30180b0a02020e25000a0f89010bdb2abf098620e182b2b2d313d3e7eb84e508f7c6bca58b06c6cda3d6f702fd97bee1d901e4daf2bacf77e6bbfa9136ba9ba09f20d690acf90af285b9d3099f85a4a908e3cceae1038aacb6e302f6c4a3cb01eccdedd501a0c1ead74eefa4c723ece28915c1a19f0ba297c106e7d28d0389a9a901838de37cc2cb69d691239cdb21d69915919d0ddab50785df0399f101f5f77b933ac71ff3230bdb019c001a01d701c9010100001d04230e1a0f04030107110115031801101600070bca010fb502000be72acb09862182caf4b0bf13e7f9dfb6d90980da9fded706cda8cabcf303809e8aca9d01e6c59ff9ab78e19cf6b536f281c1bb20f7cddabd0afd99f3bf09a8c1c3ad08eccc95c5038dc0c18f02f9c4879701eec0a78901a1e6a7d34fc08d832491c08d15d7a6bb0baddda506c1a1df038cbcad0184948f7dc2976ac2b523c0e721d69915a6f1018b000702ef019d9502000602ef01831ff3230be706001a01bc01b4010200000fa102000bf32ad7098621a493b6aeab13fc8bd3e8cd0989ee8398a306d483f1a2ef0383a4d6b2e101e8afcdb88779dbfdf2d937a9e7e2d721998b88810b88aeadab09b1fde2b108f5cbc0a90390d4cbbb02fcc3eae301f0b2e0bd60000601b3018dc8c724b69e9114e0e59f0b000501b3019a84a703000601b3019abb6baed923e4f321d69915bcc50ddab507949703a0b901f9ef7b933bbf21cb220bf323001a01b301a001000502e9010bfb2adf09861489c2a1b4c5098ffb9ae9ab06d8c0e0bc970385a988f8b901e9cbebe1ef7aade99af137cf81a3bf21afb3fbd90b8fe6d3f309b8a5f78908fbcb87c10392e1fd8302fec3d7eb01f1d4b1b551000501b6014cc0deaf24cedce914eedfc70c000501b6019dc48f03000501b60185f4836bf6f123fcfb21d69915cafd0f000701b601a2d102000501b6013be721cb210bfb07001a01b60193010100000f8102000c872aeb0986149dd495e6b909998efea2f706df9c87a2930388afd4e0fd01ebb699a0cb7ba8ca97953886e7c4db21d0f1a99d0b9afb8ddf09c1e2968d0984cab2a50395f687af0381c3bbb701f3c6eae95a000601b3018dbf8b24f3baed1583d7830b000501b301a2e3eb03000501b30186faaf7784e924a18721d69915e0d10f000701b301a5f502000601b301a321cb210c8706001901b3010f8001020000000c8d2af1098614a7dd8fffb3099dd8efffdd06e2c9dad5910389f2fad59f01ecabaffff97be5fad5a738a2dad5a921e1cfffff0ba0c5aad509c6c0a5cf09898a87d70397c08cc5038383ad9d01f4c087c358000601b301b3efb92585e9ef158e92e10b000501b301a5b3d903000601b301bdc57784e924b38d21d69915ebbb0e000701b301a7c702000601b301c121cb210c8d06001a01b301f701000507d0010c912af5098614aeb8b6e5af09a0dfbbe8a106e4e892a1e5038af593f88b01ecf9bf94ed7c8ef0a9b338b5a7b5dd21ece4b9eb0ba4a1bdf909c9d4affb098c89eba30398c6e5a9038483a3e101f590efff51000601b601cdbaad2592899b15958ff50b000501b601a793cd03000501b60187eaa97784e924bf9121d69915f2d70f000701b601a8d302000601b601d521cb210c9106001a01b601f1010100000ee902000c972afb098614b8c1b0fea909a5a9adc58706e895e5d4e3038cb8b9ecad01edeed5f49b7ccca0e7c538d19ac6ab21fdc390cd0ba9ebdaef09ceb2bfbd0990c9c0d5039a90eabf0385c395c701f68a8cd95a000501b6014df3eadb25a4b89d159fcbd30c000501b601a9e3bb03000501b60188adbf7784e924d19721d69915fdc10f000701b601aaa502000501b6013cf321cb210c9707001a01b601e8010200000edd02000c9f2b83098614c5f7fecaa109abb6c5968f06ecd2d4ee8b038ebcecb28501ef8af49e837d9e8c8fdd38f6b487932293ec84a50bb1a481b709d4dad4950996c987ed039c9e9c870387c382cf01f7abddd10199b99bad4ea780c325bcf6f567000901c901ada3a303000601c90187877784e924e99f21d699168bf90e000701c901acbd02000601c9019b21cb210c9f06001a01c901dc010200000c070a134503062703040e070c12000701e9010ed702000ca32b87098614ccd3a5b09d09aebd90fed306eef18cbadf038fbf85d4f101efd983b2f77dc781e3e9398980e7c7229f80be910bb58094db09d7eedec10999c8ebb9039da4f4eb0388c2f99301f7fcc68d70dbc2e359000501e801c996a103000901e801af839703000501e80189b3eb7784e924f5a321d6991693950f000701e801adc902000601e801af21cb210ca306001a01e801d6010200000603011b0c0705483a0b020118051303030f02021400000001030202010608160c18120302011818100303031432000a01b9010cab2b8f098614da89f2fc9509b4caa8cfdb06f3adfbd4870391c3b89ac901f0f5a1dcdf7e98ed8c8139ae9aa8af22b5a9b1e90bbcb8bba309de96f399099fc8b2d1039fb2a6b3038ac2e69b01f99e978571a4feeb47cdf39525e1d4f913c3e59d0a9db58305b2c2ff02e58ebb018a8db37784e9258dab21d69916a1cd0ddab506de8503afe101eb8d7b933dd721cb210cab0b990ad10983038101e701a5694d372321150f0b07050301130ecb010101af002d0101000100
      (by decide) ⟨747, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_01Block100 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1433,2,true⟩],1571,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 181 0xed9020a0802010102081b3e1718011401030110050ed7020300000ecd021203021141060206011602090e010d0a01013000057a010ec70200050601b50100050601af0100050601a70100050601a501000506019f01000506019901000506019501000506018f020100000e830700050601eb0100050601e30100050601df0100050601dd0100050601c30100050601bf020100000dbd020601302c0101010118040f03010d010404041205021d00430101000100
      (by decide) ⟨785, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_01Block101 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1433,2,true⟩],1449,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1361component_01Block100 (.nil))
      35 230 0x10a70201000010a3020f021d13061306110619180c020102010502120510a1020300001097020e030501191134022b060c0205020202100510953a00057901ff0100050601eb0100050601e90100050601e10100056701dd020901290106150118011f11030a0d1000061601d5020e03020201141a16140a3d0a01010e1100051c01cb022a030312061602180e0801011816050c0201060114050200000fb70203040318161465160317080e03190e050fb5020300000fa3360005060195020100000f830700050601f90100050601f30100050601eb020100000edf02010900450101000100
      (by decide) ⟨724, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_01Block102 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,true⟩,⟨1433,1,true⟩],1435,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1361component_01Block99 (.nil))
      24 2058 0x103171502031502552418090f15030110000904cf01bf02000b9f2a8309861fb997e8bdb712ef8ea58ba108c9e3cb858f06a584e1d98b02edf6c3d78501dbc78f81837380d78cdd34a39bfa931faeddc9a50aba9f98b708efd8899508b6d094ed02fac8838702e7c5b1cf01e391ced1019a8bb9eb4bdb9a9b22b58bf514d387930ae8bacd6f000501bb01f9ca957dee8777c4cf65b8dd21e89f21d69914a4f9099cb706e1d30389bd01ec8b74fb389b1ff3230b9f2a001a01bb01be01020000000ba72a8b09861fcfc894bbff12fcc4f2d79908cff0e2d69706a9c1d0f2b302effaf69cdd01dce3adaaeb73d2c2b4f534c8b5bafb1fc586bcfd0ac1d7beff08f6809ded08bccfdc8502fcd5b4cf02e9c59ed701e4b39fc9019af98d934c918ac322cdcacd14e1dffb0af093e572000501be01fbd6ed7ec7cf7899d76680f52280a721d69914b3b109a2ff06e6bb038bd501edb374fb38c31ff3230ba72a001a01be01ad0101000010a502000bab2a8f09861fdae0aabba31383a099bd9508d2f7aebedb06abe088bf8702f0fd8fbfc901ddb1bcbfdf73fbb8898134db829baf1fd09af6e90ac5b3d2a308f994a89908bfcfbfd102fddc8db302eac5959b01e5848885019baff6e74cac82d722d9e9f914e98caf0af480b175000501d601fcdd997ef4b378c49b66a581228cab21d69914bacd09a6a306e8ef038ce101ee8774fb38d71ff3230bab2a001a01d601a40102000005010202021924622102010e0a1404191016000801d401a102000bad2a9109861fe0acb5baf51386cdecf09308d4bad4b2fd06acefa4a5b102f1be9c90ff01ddd8c48a99748ff2f38734e4a8cbc91fd5e593df0ac7a1dbf508fadeadaf08c18fb1b702fe9fb9e502eb8590bd01e5acbca3019bcbabd14cb9bee122dff9cf14ece2c90af5f6d76f000501d401fda0af7f8ae578d9bd66b7872292ad21d69914be9b09a7f506ea89038da701eeb174fb38e11ff3230bad2a001a01d401a00102000013011a3b060103111a05050e05060e14000707e901109502000bb32a9709861ff190d6b9eb1390d6e7898d08d984c68fe306b09cf7d8af02f381c285a101decddae9c774cda3b19935809bdc971fe6c3eac10accebf8eb08ffbcbcf108c5cf86e902ffe9befb02ecc582a301e6a5d8fd019c9dca8f4ce1f2ff22f2a8d114f7e5970afbd9c906c1a1df02fee9f17fcdfb7999a366ed9922a4b321d69914c98509aceb06de85038ef90193000501bf0138ff1ff3230bb307001901bf01109402000504be01fd02000bbf2aa309862092d998b7d713a4e8dbbb8108e298a9c9af06b6f89ebeab02f6888dede501e0b888a8a375c884adbd35b881fdb320888198850ad880b2d70988f8dbf508ceceb1cd0382fdc9a702efc4e5ef01e89892b1019dc2878b4db2dbbb239786d5158deab30b879fad6f000501c00181fcf50180d4a77a98ef67d9bd22c8bf21d69914ded909b6d706de8503929d1f000601c001bb1ff3230bbf06001a01c001fc0102000001070081000bc92aad098620aed5cfb5f113b5ccfcb9f708e9e8e78ed906bcc4a9bdfd02f8cdcd84f301e1fbae9cc576aeaabfdb35e6c1eeb520a3f4a8d30ae1a6e2f10990eaf5e308d68deacb0385cea7a102f284ce9901e9e297c7019ecb8f9d4df687ed23b5d58315a099b50b90eeeb06c1a1df0384cce30181c4a17b839968b3db22e6c921d69914f0df09bef106de850394fb01eb8d74fb39ed1ff3230bc901a6001a01bf01e9010100000fe702000bcb2aaf098620b4a1dab5c313b8facfecf508ebac8d82fb06bdd3c5a4a702f98ed9d6a901e2a2b5e6ff76c2e5a9e135efe89ecf20a9bec5c90ae394ecc30992b4faf908d7cddcb1038691d3d302f2c4c9bb01ea8acbe5019ee6c4874e83c3f723bbe4d915a3efcf0b92e59106deab9d03858ff90181dad37b98bb68c5e122eccb21d69914f4ad0ddab506fc8f0395c101f3a77b9339f71ff3230bcb01a5001a01bf01e6010200000fdf02000bcf2ab3098620bfb9f0b4e713bfd5f6d2f108eeb2d8ebbf06bff1fcf0fb02fa90f2f99501e2f0c4fbf376ebdafded3682b4ff8320b4d2ffb50ae6f0ffe70995c985a508dacdbffd038798acb702f3c4bfff01eadbb4a1019f9daddb4e9ebc8b23c8848515ab9c830b96d1dd06e0d4f9038696a5018287b77bc2ff68e9ed22f8cf21d69914fbc90ddab506fec30396cd01f3fb7b933a8b1ff3230bcf01a5001a01ec01de010200000304032e02760d0a0321030c02090d14000501ec010c0702180e06030103151701180b0d0c0b021213000b01ea01d12ab5098620c585fbb4b913c383ca85ef08eff5fedfe106c18198d7a502fad1ffcacb01e397ccc6ad778095e7f3368bdbaf9d20ba9d9cab0ae8df89b90997938abb08dc8db1e30387dbd8e902f484bba101eb83e8bf019fb8e2c54eabf89523ce93db15aef29d0b98c88306e1e9e70386d9bb01829de97bd8a168fbf322fed121d69914ff970ddab506ffdd03979301f4a57b933a951ff3230bd1019b001a01ea01db010100001305180a0e180f0402020117091d0b01100000002d0f0401021a14030102010905020402102a000a01c3010bd52ab9098620d09e91b3dd13c9def0ebeb08f2fccac8a506c39fd0a3f902fbd498edb701e3e5dbdba177a98bbbff369ea88fd120c5b1d6970aecbb9cdd099aa794e708df8d95af0388e2b1cd02f584b1e501ebd4d0fb019fefcc994ec6f0a923dab38715b69ed10b9cb4cf06e493c30387dfe70182cacd7c82e5699fff238ad521d6991586b30ddab507829103989f01f4f97b933aa91ff3230bd50b990ad10983038101e701a5694d372321150f0b07050301130fd3010101b900270101000100
      (by decide) ⟨717, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_01Block103 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,2,true⟩,⟨1433,1,true⟩],1571,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 194 0xed902041f3008030204040101012f0b0b030110050ed71700054901cd020a093509110a1e1b05090a060c050200000ec71500050601b50100050601af0100050601a70100050601a50100051d01a1021e16011b41290605010101010c050e9f020300000e9918000506019501000506018f020100000e830700050601eb0100050601e50100050601df0100050601dd0100050601c30100050601bf020100000dbd024136170d02040202021913020c020101040403011405021f00430101000100
      (by decide) ⟨785, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1361component_01Block104 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,2,true⟩,⟨1433,1,true⟩],1449,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1361component_01Block103 (.nil))
      35 249 0x10a70201000010a3027723180805010d020204023102080609100510a10203000010970218111f4a0208030301080a0510953200052101ff0100052101ed02031b0a0b0311070d0405022a0414060110050feb1600057301e90100050601e10100056d01dd020d24010111070809040101012e0b0a0203011400061a01d702040403301114040103330903040401010102121500051801cb020603182901060d04072d010a0107070210050200000fb7020304071817010f690c0903061002181910050fb5020300000fa3340005060195020100000f830700050601f90100050601f30100050601eb020100000edf02010900450101000100
      (by decide) ⟨724, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1361component_01Block105 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,false⟩],1431,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1361component_01Block97 (.cons rankEight1155Head1361component_01Block90 (.cons rankEight1155Head1361component_01Block89 (.cons rankEight1155Head1361component_01Block87 (.cons rankEight1155Head1361component_01Block85 (.cons rankEight1155Head1361component_01Block102 (.cons rankEight1155Head1361component_01Block101 (.cons rankEight1155Head1361component_01Block104 (.nil)))))))))
      21 1005 0x10c102291e081106010d0b1203010119010e120015250110c102100414041d300c19020901190c0510bf0203000010af02011b000501010b04e701ab2a9d09862082b3f2e49d139b85c4efab08dddfcdece506b3d796fab902f4cac4cef701dfc6a995e1758cba91bf359cf7c2911ff7e1a7d70ad2cb8d9d0984acaea708bfcfbfd10381b9ba8d02eac5959b01e7a2bcbb019baff6e74d8bbee923859cc7158391910b81d28f06cbddbd0380b9a70180938d78c49b66a581228cab2280a714bacd09a6a306e8ef038ce101ee8774fb38d71ff3230bab019b001a01c001870101000001070081000bad2a9f0986208886fda1cb139eb7b1c7ad08dfa4e7fdc306b4e7e5ed8f02f58ca2d4c101dfede1cca775a18ec6b935a6a9c2f71ffdb2c1e10ad4bbc0cb0985f8b09108c18fb1b70381fdbadb02eb8590bd01e7cba39d019bcbabd14d998bdf238bb3f11586ebf70b83cae906ccf2ab0380fd910180a9db78d9bd66b7872292ad2280a714be9b09a7f506ea89038da701eeb174fb38e11ff3230bad01a6001901bf011083010100000ff902000bb32aa509862099809cd9d513a8ccf7cfb308e3f4b6afdd06b899d2c59102f6d1bce59f01e0e48aeff975df8be5a735c2bfc5a9208ea68fff0ada8cdad5098adcb5cf08c5cf86e90383c9bcc502ecc582a301e8c5d7c3019c9dca8f4dc1f2c1239df9ef1591fca90b89b4f706d0b0f50382c8cf0180edc57999a366ed9922a4b32280a714c98509aceb06e6bb038ef9019a000501e80138ff1ff3230bb307001a01e801f80102000002040301010130185a0c06090201082a0a0b0101140000000d2a090b671b29160c010a28000a039c010bbf2ab1098620baf2dbc9e913bcf883dfbf08ed93d3949106befdabf59502f9dbf186db01e2d0ddb79d76db86a38335faebca8d20b08dacbb0ae5af8ee90994a4c0cb08ceceb1cd0386e1c09902efc4e5ef01eabac08f019dc2878b4e93c08523c385eb15a89d8d0b95899306d7ae890385dfcb0181f5997a98ef67d9bd22c8bf2280a714ded909b6d706e6bb03929d0190000601d901bb1ff3230bbf06001a01d901e101010000031a300f020202022a0202011005030101011218000701c4010fcf02000bc92abb098620d7928ffccf13cdf1a397c908f4edd5e7e706c4d0b6b2c302fca4c7a2cd01e495f7c7fb77c2acabe536a9e5ce8b20cca3aeed0aeee18fcf099ca0c9dd08d68deacb0389b5c39f02f284ce9901ec86c1f9019ecb8f9d4ed7c0d323e1fabd15bae38b0b9ee4d506dd96af0388b2dd0182e69f7b839968b3db22e6c92280a714f0df09bef106e6bb0394fb01edb374fb39ed1ff3230bc90ba70ad10983038101e701a5694d372321150f0b07050301130fce010201bd00230101000100
      (by decide) ⟨715, rfl⟩ (by decide +kernel)
end

theorem rankEight1155Head1361component_01_closed : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1361,1,false⟩],1431,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  rankEight1155Head1361component_01Block105

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H3_R1_H1_R1_H3_R2.H2 := by
  change rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1361,1,false)] 1431 3 (10^21)
  exact box_closedBelow_iff_raw.mp rankEight1155Head1361component_01_closed
