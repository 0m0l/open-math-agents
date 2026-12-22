import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H3_R1_H1_R1_H2_R1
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
  private theorem fangEightIntervalAt1327component_03Block0 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1399,1,true⟩],1665,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      26 1886 0x1070081000d832ba3098609bac394e58306f7dbf5d2cf0393c186f78101f28db7ade77ee8c7d4f939d2b7ecb722cb87f4a10bc3d7fc8b0a84b590af09c2a7fba703ac91dae503968da98d0280f183a350000a01d901f5fccf03000901d901c7daf903000601d901abe575c28927968320eff717c0b50e000701d901c7e902000601d9018f20e5200d8306001a01d901d301010000140b0203181007581507010102120005078d0110122618110103022b05010c040602011011000b078b01852ba5098609bbfd87f58506f8e49fb3d90393ff82d1d701f2b2ceb1817efc84be9f39dba4f9b122d0afe2b70bc5bacbbd0a85faaff909c3e387c103acd3bad30396cbd7eb028198bce54a000a09d701fbf9d903000901ae01c8c89f03000501ae018ec1d375d48f279c8520eff717c4830f000701ae01c8af02000501ae01419920e5200d8507001a01ae01d101000601ae019d2bbd098609cdb3edb59d0785c894c0d10399e6cf91df01f5f0e2d7b90180e5deade73ac5c294e923908e8cbf0bdada84950a98b9aaf109d5a899f903b2e8b8fb039cb888d30284f1eefd4b000a01ae01c3d6d103000901ae01d2e7e703000601ae01c7fb77acd727e49d20eff717efab0e000701ae01cef702000601ae019120e5200d9d06001a01ae01b301000605d701a12bc1098609d0a7d3d5a10787d8e882e5039ae2c6c78b01f6bb90dded01818cd880b33ad79caedd239adde8eb0bde9fa2f90a9bc3ea8509d89eb2ad03b3ebf8d7039db4e68f0285c0e2814b000a01b101cfd002000a0bac01d4c20200060bac0190f3d777d0e327f0a120eff717f6c70f000801b1018301000601b101a520e5200da106001a01b101af01000505d001ad02000da32bc3098609d1e1c6e5a30788e191e3ef039ba0c2a1e101f6e0a7e1870181a094e9d93ae089bbd723a085d7810be081f2ab0a9d8989cf09d9d9bec703b4add8c5039df394ed0285e89bc34f000905ca0127d5cdef04000901a701d5afd903000601a70189c577e2e927f6a320eff717fa950e000701a701d0c902000601a701af20e5200da306001a01a701ac01020000000dad2bcd0986078e8ae2c9a1039dd6ace78f01f89a9af189018281c4f8973b8caafcb923baccfdef0be8eeffa50aa4e3a7c109e180fbc903b6f6b7eb03a0aafec30287adbb8d77dabde34494f0c525ecd1a958000901d101d9d29703000501d10191f6eb78bd872894ad20eff7188c9b0f000701d101d3a702000501d10142e120e51f0dad07001a01d101a10101000001013411035a0c0c033307050b020e0000000f261003111a04011818040e0624000d078e01b92bd909860794bcdd8fdd03a0ca93879301f9f9a584a50182f6b1effb3bc1b9ca9523dabc92f30bf3bedbd10aae82e4fd09e9e3c4e503ba80f6ff03a3a196f702899a949978c6899749000501a7018ed3c503000901a701b8f9d303000501a70192f9ff79a9ab28b8b920eff718a1ef0f000701a701d6cb02000601a7019d20e51f0db906001a01a701930100050783010dbb2bdb09860795c586f0e703a1888ee1e901fa9ebc87bf018389eed9a13bcaa6d78f23dfe481890bf5a1ab830aafc884c709eb9ed0ff03bac2d6ed03a3dfc5d50289c1cddb78d880b54a000501ab0194a99f03000901ab01b9e1a903000601ab018fed79bbb128bebb20eff718a5bd0e000701ab01d79102000501ab0143a720e51f0dbb07001a01ab0191010100000e8702000dc52be50986079aeed7d69903a3bdf9a79701fbd8af97c10183eb9ee7df3bf6c897f123faaba7f70bfe8eb7fd0ab7a2a2b909f2c68e8103bd8bb69303a697afab028b86eda54f000a01a501b0d5e103000901a501bde7d703000501a50193fd937a95cf28dcc520eff718b7c30f000701a501bee502000901a5011f0dc503001901a5010e86010200000dff02000dcd2bed098603a5b5e891ef01fced8ba4a90184b9928cf73c99fccbd9248fcae0cf0c8598f5c50abdb7a0e109f8b2bee903bf92b5cb03a890eaa3028ca4d3ad4a000a01c201c7acc903000901c201c186af03000501c20194d4cb7adde728f4cd20eff718c5fb0f000701c201c0ed02000b01c201cd01001a01c201fe010200001115030638050706080000002f07121e220d200d02030a1c000b01d001d32bf3098603a6efdba1f101fddcd0adf70184f3c8c8e93cb4c3f2c7249fc2ab910c8ac0e3db0ac286ffbf09fce3e3b703c0d7d59503a9cbf6bd028d9afff33f000a01ca01d8add703000901ca01c3bdb103000601ca0196957b93f92986d320eff718d0e50e000701ca01c2b302000901ca011e0dd303001a01ca01f7010100002d0b12180c0a0101052b03030c0301010101120000001e3018110105191606020a0305010e2a000a01a3010dd92bf9098601fecc95b7c50185adff84db3ccf8b99b524afb9f5d30c8fe8d1f10ac6d6de9d0a8195888503c29cf4df03ab8782d7028e91acb901928895dd4494f0c526e9aee512cbc1cd09deb4d305c5f4b302d3f78b0195d7df7bca8b2998d920eff718dbcf0daecb06c9cb03c3f901e5c3789d36d320e51d0dd90af70aaf0983038101e701a5694d372321150f0b07050301130df101010199002b0101000100
      (by decide) ⟨832, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_03Block1 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1399,1,true⟩],1561,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_03Block0 (.nil))
      30 2479 0xfe502000c9f2abf098620ccaa84cfc713c7b2e9969108f1f498c49f06c2bbcddcdb02fba6ddc1b501e3cab88dd3779ae6c48d3697e8e4e320c1beefd50aeb94fac709b7aee5bb08f99d99930392baa1e902fddf88b101f1bcc7bf6de1ac915f000501bb01cb8edb03000901bb019d828d03000501bb0185e6e971a7d924e99f20eff7168bf90f000701bb01acbd02000601bb019b20e5220c9f06001a01bb01e4010200000fdf02000ca32ac3098620d6fda69aab13cde4e3dccd08f4e7fee4a306c4cca19eef02fca2d4f6e101e494e6948777c1e096d936a9c2fed720cc8ecc810aeeda99ab09bab9a4cf08fc93b1c70393bde1c502fedbe5ed01f28bbac36e859acd64000501b201d788ef03000901b2019edcd903000601b20192c571a7d924f5a320eff71693950e000701b201adc902000601b201af20e5220ca306001a01b201de01000605fa01ab2acb098613dac8d8e9c508facfcba4ab06c8edc8a39702fe9ac3e1b901e5a9c2a0ef788fd3bbf136ccf7b2bf20e1ae84d90af5e4d6f309c0cea2f70981ffe2af0395c4e0fd0380d5a0e501f3a9a0cb6eccf7c554000501b501eefd9703000901b501a291f103000501b50186e9fd71a7d9258dab20eff716a1cd0f000701b501afe102000601b501d720e5210cab06001a01b501d1010005039301cb02000caf2acf098613e0fad3b08108fdc3b1c4af06cafe9be5ab02ff96bb96e501e5f3f0a7a378b6cd8ebd36ded1ccb320ebfde1850af9a9f5d709c3d8e28b0984f5fae30396c8a0d90381d1fea101f3f893cf6ef0e6814494f0c524faf7ab60000901de01a3ecbd03000501de018795d971a7d92599af20eff716a8e90f000701de01b0ed02000501de013deb20e5210caf07001a01de01ca01020000110203010118101a0f06040301012f010f02020203011600000017301601480407130828000b05f701bd2add098613f7a9c0a6d30987d8d7b4bd06d2b8c08cf10382c89d91bf01e7f891bdd979bef6efc7379ccda789219194e49f0b85dca1b509cebdbf91098f93d099039a94bfdb038586c5b301f68ca69d6feea8d354000501b501a4e2f103000901b501a9e9c703000601b501aedb71a7d925c3bd20eff716c28b0e000701b501b4d702000601b501b120e5210cbd06001a01b501b501000505f701af02000cc12ae1098613fddbbaed8f098accbdd4c106d4c993cf850383c494c6eb01e8c2bfc48d79e5f0c29337aea7c0fd219be4c0cb0b89a1c09909d1c7fea5099289e8cd039b97ffb7038683a2ef01f6db99a17092978f58000501b201b0dd8503000901b201abc49303000501b20188dab771a7d925cfc120eff716c9a70f000701b201b5e302000601b201c520e5210cc106001a01b201ae01000605f701c72ae709861487a6b2d6e9098efa9784c706d7e290f2a30384fe87d6ed01e9b284cddb7aa0a6fe8537c8eee7eb21abdc8b8d0b8ec9aeaf09d697dd830996bb8d9b039cdd9f810387beaf8901f7d1c5e770c7fce954000501b201c2d4a303000a01b2018c8502000601b2019c8171a7d925e1c720eff716d4910e000801b201b501000601b201e320e5210cc706001a01b201a501000605f701c92ae90986148abfaffa870990b48a94c906d8eabad3ad0385bc83b1c301e9d79bd0f57ab3e3e7ab37d1dbf4e521b183f9a30b90abfde109d7dcfccd0997f699b5039d9efeef0387fcdde701f7f8ffa970d9f48754000501de01c8d1ad03000901de01aef9ab03000601de01b1ef71b6db25e7c920eff716d7df0e000701de01b7fb02000501de013eed20e5210cc907001a01de01a30101000010051d04120211180403161a18010e00000001100818180f010305210905011008011028000a09f4010ccd2aed09861490f1aac0c30993a7f0b4cd06dafb8e95c10386b7fae6ef01eaa1c9d7a97adaddb9f737e3b68ed921bbd3d5cf0b93f19cc509dae7bbe1099aecb1e9039ea2becb0388f9bba301f8c7f2ad70fde2c355000501b501d4cbc103000901b501b0d3f703000501b50189ddcb71dae725f3cd20eff716defb0f000701b501b98702000601b5018120e5210ccd06001a01b5019d010100000f9502000cd32af30986149abca2aa9d0997d5c9e4d306de948bb8df0387f1edf6f101eb918ee0f77b9593f5e937fdfdb5c721cbcba0910b99998adb09dfb79abf099f9dd6b7039fe7de95038ab4c7bd01f9be9ef371b3c89d5e000501b201e6c2df03000901b201b39be903000601b2019f957290f92685d320eff716e9e50e000701b201bad902000601b2019f20e5210cd306001a01b201940100050786010cd52af50986149dd59fcdbb09998fbcf4d506df9cb599e90388afe9d1c701ebb6a5e4917ba8d0df8f3886eac2c121d0f38ea70b9afbda8d09e0fcba8909a0d8e2d103a0a9be83038af2f69b01f9e5d8b571c5bfbb55000501b201ecbfe903000901b201b4898f03000601b201b58372a2ff268bd520eff716edb30e000701b201bb9f02000601b201a920e5210cd506001a01b2019101000601b201db2afb098614a7a097b795099dbd96a4db06e2b5b2bd870389e9dce1c901eca5eaeddf7be3879b8138a1b1e9af21e0ead8e90ba0a3c8a309e5cc98e709a58a879f03a1eeddcd038cae82b501fadc84fb71fba5954494f0c525feb7875c000901b201b6d18103000501b2018af6cd72d991269ddb20eff716f89d0f000701b201bcf102000601b201c720e5210cdb06001901b2010f8901010000000ce52b85098614b79d89e7ab09a4ded5f4e506e7df83a2b9038c9fc7a6f701eddfddfde17cc4b7a9bf38cdd3aa9121fbb1ffd70ba990d59d09eda6b6d909acb1c4a103a4b7bcf3038ee5ec8b01fca1a4c572d4f9ab5c000501ba019ca8b903000901ba01baf3bf03000501ba018be3f373b3af26bbe520eff7178aa30f000701ba01bfcf02000501ba013ff920e5210ce507001a01ba01fb01010000010700810ee102000cf92b99098614d796eec7d709b3a1d594f906f2b2a4ed9d03918b9cb1d301f0d3c49de57e8797c6bb39a696abd522b0c0cdb30bbaeaef9109fcdaf2bd09bb80bea503a9c8fbbf0393d5bfb701ffabe3d95e000a01b601d88b9d03000901b601c3b8bb03000501b6018dbebf74e7eb26f7f920eff717aeaf0f000701b601c58b02000601b601dd20e5210cf906001a01b601e0010200000ed902000cff2b9f098614e0e1e6b1b109b7cfaec4ff06f5cba290bb0392c58fc1d501f1c389a7b37ec1ce82ad39c0ddd2c322c0b897f50bc092dda70a81aad19b09bfb1e2f303ab8e9b89039590cbd10280a2909f01928895dd4494f0c526ea82bb12cbc1cd09deb4d305c680ad02d3f78b018e8089759dfd2789ff20eff717b9990daecb06c9cb03c6dd01e5c3789d40fb20e5210cff0af70aaf0983038101e701a5694d372321150f0b07050301130ed8010201b900390101000100
      (by decide) ⟨780, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_03Block2 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1399,1,true⟩],1473,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_03Block1 (.nil))
      26 2300 0x118902000bc929e909861ee7abf2c7e112be80deab8708b3bac293c90694d5ca8ead02e6be9686c301d78bda83f570d5af94ab339b95b7e51edd8ceea30a9f84a4e108f58d97cd08bab08cb502fcaf87ef02e8e5aee701e49c9ea95b000601e60194a2fb22ca8cad13d6fdf30aa7bbed04f8a6ab13000501e601baef71a7d922e6c920eff714f0df0e0007039e0194fb020005039e0139ed1f8d220bc907001a01e60188010005098b01033002136411050318180c0108030e00050adb01140505181719060d0202290502040c0a1011000b0ad901cb29eb09861eecd5c3ad9312c199dbcea508b4f4b5a3cb0695ddf3efb702e6fc91e19901d7b0f1878f70e8ebfdd133a482c4df1ee2b4dcb90aa0e6f49308f6d2b79708bbeb98cf02fcf0e7dd02e9a3ddc501e4c3d7eb56000601b801a0dfc122d089b713dab1a90aa99ff704f993d113000501b801d0dd71a7d922eccb20eff714f4ad0daecb06fc8f0395c101f3a7789d39f720e5220bcb23001901b801110100050dd501000bcf29ef09861ef7a8e4f7f712c7cbd694e108b7e89bc3cf0697eec7b1cb02e7f88996c501d7fb9f8dc3718fe5d09d33b5dcded31eed84b8e50aa4ac92f708f9dcf6ab08bee1b18302fdf4a7b902eaa0bb8101e592caef58000601bb01b9d8cd22dc83cb13e198950aace88b04faee9d02d3f78b7efcb971a7d922f8cf20eff714fbc926000701bb0196cd02000601bb018b20e5220bcf06001a01bb01fb0101000010f702000bd129f109861efcd2b5dda912cae4d3b7ff08b9a28ed3d10698f6f192d502e8b684f19b01d8a0b690dd71a3a2b9c333bec9ebcd1ef2aca6fb0aa68ee2a908fba295f508c09cbd9d02feb687a702eadee9df01e5ba84b160000601bb01c6959322e280d513e4cbcb0aaecc9504fbdbc313000501bb0192a771a7d922fed120eff714ff970e000701bb01979302000601bb019520e5220bd106001a01bb01f601000501bb01ef02000bd529f509861f87a5d7a88d12d196cdfebb08bc95f4f3d5069b87c4d4e902e9b1fca6c701d8eae4979171ca9c8c8f33d0a485c11efcfc83a70aa9d4818d08feacd58908c392d5d102ffb9c78302ebdbc79b01e688f7b55a000501bb0148df8e9f22edfae913ebb2b70ab294a904fdb68f14000501bb01be8371a7d9238ad520eff71586b30e000701bb01989f02000601bb01a920e5220bd506001a01bb01ee01000501bb01e302000bdb29fb09861f97a2c9d8a312dae1c5e89508c0c3cea3db069ea0c1f88702eaebefb6c901d9daa9a0df7284d2c88133eaebacaf1f8cf3cde90aaefbefa30982fcb3e708c7c3fa9f0380fee6cd02ed96d3b501e6ffa3fb5a000601bb0184c3f122fff28713f5ccd90ab7c0c704fffe8102d3f78b7fffcd71a7d9239cdb20eff715919d26000701bc0199f102000501bc013ac720e5220bdb07001a01bc01e20102000010cb02000be72a8709861fb79caeb8cf12edf7b5bbc908c99f8183e706a4d2bcbec302eddfd5d6cd01dbb9b3b3fb72f9bfbfe5349ff9fa8b1face2e2ed0ab9cbcbcf098c9bf1a308d0a6c3bb038489a5e102f08cebe901e8ebfd8760000501d00149cfaf9523a3e0c3148a819d0c000501d001858de503000501d0018182e171a7d923c0e720eff715a6f10f000701d0019d9502000601d0018320e5220be706001a01d001ca01000507eb0104151e102001310c0804010c0c000701e60110b302000bf32a9309861fd7969398fb13818da58efd08d1fab3e3f306ab84b784ff02f0d3bbf6d101dd98bdc79773eeacb7c934d588c7e71fccd1f7f10ac49ba7fb0995bbaedf08d9898cd7038793e4f502f383849d01ead8d6935b000601e5019a9ab923c7ceff149eb5e10b000501e5018a9dc903000601e50185f571a7d923e4f320eff715bcc50e000701e501a0b902000601e501bf20e5220bf306001a01e501b2010200000713141c2a061823010102060101010110000000100303200a3201030101440103010e28000a07b1010bfb2a9b09861fecbcd6aec3138df19a9bf508d7e280a3fb06afa5de89a702f2cbaae1a901dead99d3ff74bc9fdce134f8bcfbcf1fe1f1b0c90acba5e5c3099bd0ad8708def5bdbf03899ae4ad02f4fcbf9501ebf6bc9b01928895dd4acc8cd123dfc3a764000901bf018dd2e103000501bf0182ddad71a7d923fcfb20eff715cafd0f000701bf01a2d102000501bf013be720e5220bfb07001a01bf01a3010103000601bf01108f02000c872aa70986208cb6bb8eef13a18789efa908e0bdb3848706b5d7d8cfe302f5bf9181ad01e08ca3e79b75b18cd4c535adcbc9ab2081e0c5cd0ad5f5c1ef09a4efeac308e7d886db038ca5a3c102f7f2d7c901ede395a76c8a95a95f000501bc0183b1e303000901bc0192e2c503000501bc0183e0c171a7d924a18720eff715e0d10f000701bc01a5f502000601bc01a320e5220c8706001a01bc018e0102000001070081000c8d2aad0986209cb3adbf8513aad281d98308e4eb8cb48d06b8f0d5f38102f6f98491af01e0fbe8f0e975ebc390b735c892f0992091d8908f0adb9db08509a9bfc9a108ec89aba9038deac38b02f9ade3e301eed9c1ed6cbffb8365000501bb0195a98103000901bb0195aab703000601bb01a28b71a7d924b38d20eff715ebbb0e000701bb01a7c702000601bb01c120e5220c8d06001901bb011083010100000ffd02000c912ab1098620a786cf89e913b183fc9fbf08e7def2d49106bb81a9b59502f7f4fbc6db01e1c696f79d7692bce38335d9ed8a8d209ca7ecbb0adee2cee909acca88b508eeffc3dd038eee82e702faaac19f01efa8b4f16ce3e9bf65000501bb01a1a39503000901bb0197858303000501bb0184cde771a7d924bf9120eff715f2d70f000701bb01a8d302000601bb01d520e5220c9106001a01bb01fc010200000ff302000c972ab7098620b783c1b9ff13bacef4899908ec8ccc849706be9aa6d8b302f9aeeed6dd01e2b5dc80eb76ccf39ef535f4b4b0fb20ac9fb6fd0ae48abcff09b199e79308f3b0e8ab0390b3a2b102fbe5cdb901f09ee1b76d99cf994494f0c524b39ab312cbc1cd09deb4d30599ccf502d3f78b01858fb171a7d924d19720eff715fdc10daecb06c9cb03aaa501e5c3789d3cf320e5220c970af70aaf0983038101e701a5694d372321150f0b07050301130ff2010201be00310101000100
      (by decide) ⟨736, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_03Block3 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1399,2,true⟩],1613,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 236 0xf9f02171b142d01020101010b0a040e0d090d13000501b7010f970200050601050187010f8b0200050601fd0100052501e3021d0205181629010103020110092301070201010214050ee1020300000edb2000050601d50100052201d3027601190a070718090806012f0103040a04020101141700052e01b50100050601b10100050601af0100050601a30100051c0195020b062d181702020106121302100c0e050200000e93020100000e891d00050601ff020100000df90215080b13190429030c0c130909060517000618010df3021001070f0922051a06011817010d0b011005021600430101000100
      (by decide) ⟨806, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_03Block4 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1399,2,true⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_03Block3 (.nil))
      36 201 0x10f90200050601f10100050601e501000506010501800110b5022428070118060308040101012f01020a02040502140510b31b00053701a7020f03070612141c0b0802151e0c010406010114000561011091020418270401160214020101181804080903011205108f0203000010851f00050601ff0100050601f50100050601e70100050601e10100050601d30100050601cd0100052001b70218171603180908071811070207030203040412050200000fb11b00050601a7020100000fa502010900470101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_03Block5 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1399,1,true⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_03Block2 (.nil))
      24 1974 0xb8129a109861da7d19685d911cafdc0b6cf0cc7ebf794dd07ff9691d38105eea9eae7c502d587b0c6ab01ccd19d90cd6b98a1c5d330dcbde5bd1d9df1f08b09dfa5fad908bdd0a6e50885e0d58d02e9f08cf702d7a09caf01d99087e101938de7cb48b082cb20f2f5c513dec6c30aabb79d069eebc902e8f7e578a7f7728faf63aa83218e8120eff713eee70983e906cfcd0381a301e795728537851f8d240b8101a2001a01c101b901000601c1018f29af09861dccf4cbcbb711e1acadada10cd7e8e9c4f30889abb7c38f05f5e48f8f8b02d8b992c18501ced5bea7836ca0cba6dd319ab9c0931dc388f3a509ebd8a6b708c8b583eb088ffeaac302edbcabf902dad4e3c101dba49aaf0194c8f3e5498c88e5219ce18b13f7d3ed0ab8cab306a6e3c702ecc2eb79c0f973a0c164a8ad21b88f20eff7148889098fa706c9cb03858d0194000601c101cb1f8d240b8f06001a01c101930100060ae8019329b309861dd7c7ed969b11e7dea7f3dd0cdcb18a9be7088c9f9de39305f7f4e2d19f02d9b589f6b101cf9fecadb76cc7c4f9a931ac93da871dcdd8cfd109ef9dc59b08cbbfc2ff0892f4c2f702eebfebd502dbd1c0fd01dbf38db30194feae9149a6af9121a8db9f13fee9f90abcaba706a985eb02edc5ff79ecd573c9fd64ccb921c49320eff7148fa50992cb018e000501d1019901000601d101df1f8d240b9306001a01d10189010100000b310e0d16021826050302010c12000b01e7019529b509861ddcf1bdfbcd11eaf7a596fb088dd990f39505f8fd8cb2a902d9f385d18701cfc583b0d16cdb81e2cf31b580e7811dd380bde709f18094cd08cd84e2c90894afcf9102ef81cbc302dc8fefdb01dc9ac6f50195998ba749b3c2a721aed8a91482b4ff0abe9be106aa96fd02ee87c97a82c373dedb64debf21ca9520eff71492f309949d06c9cb0386df018e000601e701e91f8d230b9506001901e701128301010000140a130518101f190e07030c010c0e0000001f081401180e0a2c03190309090201011029000a0ab9010b9929b909861de7c4dfc6b111f1a99fddb70890ccf7939905fb8ddff4bd02daeefd86b301d08fb1b7856d81fbb59b31c6db80f51dddd09a9309f4c5b3b108d08fa1dd0897a5e7c502f0858b9f02dd8ccd9701dce9b9f90195cec5d349cde8d321bad2bd1489cb8b0ac1fcd506acb9a102ef8add7aae9f7488976582cb21d69920eff7149a8f0997c106c9cb0387eb018f000501be0137fd1f8d230b9907001a01be01f90101000011eb02000b9f29bf09861df7c1d1f6c711faf497c7910894fad0c39f05fea6dd97db02dca8f096b501d0fef6c0d36dbcb1f18d31e1a2a7e31dedc7e4d509f9eda1c708d4df80bb089bd78c9302f1caaae902dec7d9b101dddfe6bf01969edd9549f5a29521ccc9db1494ac9d0ac7ce8306afecd702f0cfbb7aefe974c6b165b8dd21e89f20eff714a4f9099cb706c9cb0389bd0198000601be019b1f8d230b9f06001a01be01ea01000501be01d702000ba729c709861e8ce8958c8f1287d88cd489089ae29d83a70682c8849c8302dea0df818d01d293d2cdbb6e8aa596a53284d6dbcb1e82e79dad0a80f7df8f08daf3fee308a1c3bcfb02f3d1aaa102e0c194a901defdccc7019789d1ed4aa9eeed21e4be8314a2d8b50acf8feb06b4b19f02f2d5e37bc7a17599a96680f52280a720eff714b3b109a2ff06c9cb038bd501e5c3728538c31f8d230ba7019e001a01bb01d60102000011cd02000bab29cb09861e97bbb6d6f3128e8a879ac5089dd683a3ab0684d8d7de9702df9cd6b6b901d2de80d3ef6eb19ee8f13296b0f5bf1e8db6f9d90a84bcfdf308ddfebdf708a4b9d5af02f4d4e9fd02e1bdf1e501dfccbfcb60000601b801c4959921f0b89714a9eec10a8cded704ebbef102d3f78b7bf2fd71a7d9228cab20eff714bacd0daecb06e8ef038ce101ee87789d38d71f8d220bab3b001a01b801cc01000504c0010bad29cd09861e9ce587bca51291a384bde3089f8ff6b3ad0685e181bfa102dfdad2918f01d38397d7896ec4dbd297329f9e82b91e92dee7ef0a869fcda508dfc3ddc108a5f4e1c902f596c9eb02e1fca0c301dff3f98d5700050388014ad1a8af21f6b5a114adb9c70a8ec2e104ecac9714000501b70188eb71a7d92292ad20eff714be9b0daecb06ea89038da701eeb1789d38e11f8d220bad23001a01b701c701010000000bb329d309861eace1f9ecbb129aedfca7bd08a3bdcfe3b30688f9fee2bf02e194c5a19101d3f2dce0d76eff928e8932b9e5a9a71ea2d6b2b10a8bc7bbbb08e493bc9f08aaa6869702f6dbe9b502e3b7acdd01e0eaa5d3669985bd478b88f92288acbf13b1c8a10a93eeff04eef48902d3f78b7ccab571a7d922a4b320eff714c9850daecb06edd7038ef901efaf789d38ff1f8d220bb3019d001a01d101b9010100001f03020e202f030b0805151902010e14000701c001119f02000bbf29df09861eccdbdecce712ae83ebfaf108ac9982c3bf068fabf9a8fb02e488abc19501d5d1e6f3f36ff3ff85ed32eef3f7831ec2c5c7b50a969797e708edb2f9db08b388cfb302f9e6a8c902e6adc59101e2d6fedf01928895dd47d5f49d22ac9afb13c5fce50a9ec7bb04f483ed02d3f78b7dcdc971a7d922c8bf20eff714ded90daecb06f4f303929d01f1ab789d39bb1f8d220bbf0af70aaf0983038101e701a5694d372321150f0b0705030113119e010201b900290101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_03Block6 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,2,true⟩,⟨1399,1,true⟩],1613,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 240 0xf9f022a2b0308041418090502050201010e050200000f97180005060105018b010f8b0200050601fd0100052501e3023b0402041b16021804141503180c04040201010114050ee1020300000edb2000050601d50100052001d3021f1504130525040402010b2e0b0101010101121500053401b50100050601b10100050601af0100050601a3010005220195020429260c0503010101011319030104050701070114050200000e931d0005060189020100000e81020100000df9020301020203530204070f021f090e010110050200000df3020b060601041423200102010d2001020a0e021205023b00430101000100
      (by decide) ⟨806, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_03Block7 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,2,true⟩,⟨1399,1,true⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_03Block6 (.nil))
      36 180 0x10f90200050601f10100050601e5010005060105700110b5021206300e201a1508050f0a0510b31100053101a702180e0a45010101180a07060307010b04100502000010910211041b150329041b13050d0406020e05108f0203000010853200050601ff0100050601f50100050601e70100050601e10100050601d30100050601cd0100051c01b7021701042c18180e200205080308010e050200000fb11700050601a9020100000fa502010900470101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1327component_03Block8 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1399,1,false⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_03Block5 (.cons fangEightIntervalAt1327component_03Block4 (.nil)))
      28 158 0x12bd0200050601970100050601056c011287021f111d0215021907101603010c0512851300054f01fd0203010401300115017405011106260b01100502000011ed1900050601d90100050601cf0100050601cb0100050601bd0100051f01a102060b120d1824070202010f3306010e05119f02030000118b02010000118702060d02020d0e141c1719180d04080e0502000010fd02013800350101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_03Block9 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1381,1,true⟩],1639,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      32 2296 0xf8302000cf92b87098614b58fa0818509a3e482f4eb06e7858ad5d7038bf6d6a6f901edc79a97af7cb7cad5b138c7e7e0ff21f7f1ba990ba7fb93b309eca4a5b709bb80bea503a48c8cbd0393d5bfb701fc87a18b55000a01b60198af02000a10df01baab02000610df018bd5bd74e7eb26f7f920b9e517aeaf0f000813d5018b01000601b601dd20af210cf906001901b6010f8202000508da01fb02000cff2b8d098614becab39a9309a88ac5e8fd06ea98e6b3b1038dae97a2ff01eeb5a7c8997cf1a0f58738e283a9c92287cee5df0bad9aa1f509f0ecb5d109bfb1e2f303a5cee79b039590cbd101fcfc8add54000a01b301aa89b103000901b301bcef8703000601b301969b759dfd2789ff20b9e517b9990e000701b301c6dd02000501b30140fb20af210cff07001a01b301fa0100060bab01832b91098614c4f1ead5c709aaf9c7e18906eca5f8f1ed038ea8c2cb8301eefedb93b57d97dab4eb38f3c0afa522928d82e30bb0d9d6a109f3f1eb8d09c2a7fba703a6d0ceaf03968da98d01fdc9fbe950000a01ba01b5efed03000901ba01bec6eb03000601ba01c1af75c28927968320b9e517c0b50e000701ba01c7e902000601ba018f20af210d8306001a01ba01f5010103000701ba01f302000d852b93098614c885c6b3a109acb188dd8f06edacc2918b038ee5d89f8501efa3b4f9837daaf794dd38fc9ef2932297ac91a50bb2b9b0b709f5b4c5eb09c3e387c103a791c1f90396cbd7eb01fdf0f4af54000a079301bbe38b03000901b401bfb2dd03000501b4018cd6f975d48f279c8520b9e517c4830f000701b401c8af02000501b401419920af210d8507001a01b401f201020300060fb2010ed502000d9d2bab098609bdcb94add706f9fbb187f30394c3dc8f9d01f2dbeabcab7f91d093b539e58d94bb22d6a1bfbd0bc7b5eabf0a87d586d309d5a899f903ad9cacf1039cb888d30281c49af74f000a01d30182c902000a0dfe01c9c10200060dfe018ed9f177acd727e49d20b9e517efab0f000701d301cef702000601d3019120af200d9d06001a01d301d401020000100f053006030f1602121b1c0c0000000119032669041028220201010c22000b0cb601a12baf098609c0ba96a5e306fc88c3c6af0395be87b7a101f3a59e87c77fb889d39939f6ca9a9722e0dfdcc10bcaf59eeb0a8adabc8f09d89eb2ad03ae9e9485039db4e68f0282928c834a000a01b0018eb0af03000901b001cb999903000601b001858577d0e327f0a120b9e517f6c70e000801b0018301000601b001a520af200da106001a01b001cf01000506df01cd02000da32bb1098609c1f1d7a1e906fd8f8ce5cd0395fb9d8ba301f3c9f7ed957fcba6b38b39ffa8dd8522e5feeb830bccd4f9810a8c9d96ed09d9d9bec703aedf87cf039df394ed0282b984c94e000901b1012794a3cd04000901b101cc858b03000501b1018f9acf77e2e927f6a320b9e517fa950f000701b101d0c902000601b101af20af200da306001a01b101cc01000501b101c102000dad2bbb098609c9879c8e870782affb81e30398ad89afad01f581b8e99b0180abb692c53aab81abab23809ab3cd0bd5b3bbef0a93eadcc309e180fbc903b1a3c9c103a0aafec30283fbdfa74f000901ab0125ecd1a904000901ab01d0a0c503000501ab019086c178bd872894ad20b9e5188c9b0f000701ab01d3a702000501ab0142e120af200dad07001a01ab01c001000501ab01b302000db92bc709860788d7b2bd97039b9c8ba7b901f6ddd3caef01819ee2d1f13adfb8bcbf239fd58ad90bdff1d8f30a9cfafcf709e9e3c4e503b4a8fefd03a3a196f70285e5b2cb49000a01ab018ed3c503000901ab01d5a7f103000601ab0187fd79a9ab28b8b920b9e518a1ef0e000701ab01bbd902000b01ab01b901001a01ab01b201000503fe01b102000dbb2bc909860789ddfbdcb5039bd9a0fbbb01f782adb0bd0181b1ffb1e33ae896ffad23a4f4999b0be1d1b3890a9ebdd7d509eb9ed0ff03b4e9f2c703a3dfc5d502868cab9149000a01a80194a99f03000901a801d693e303000501a801919dc779bbb128bebb20b9e518a5bd0f000701a801bc9b02000b01a801bb01001a01a801b001000603fe01c52bd30986078efee9f8cb039e8b8d9fc501f8b9eeacc30182928f919d3b93efcdd323bf8fe1e50beaaff5f70aa68b9dab09f2c68e8103b7aeb4b903a697afab0287cf85ef45000a01ab01b0d5e103000901ab01bde7d703000601ab0189b97a95cf28dcc520b9e518b7c30e000701ab01bee502000b01ab01c501001a01ab01a5010100000e9d02000dcd2bdb09860793998ef5c3039fffe3efcd01f9ccd5c2fb0182df8290e53bb6e9d98b23d48c9bed0bf1aedecf0aac9688a309f8b2bee903b9b282e103a890eaa30288eae8874f000a01ab01c7acc903000901ab01c186af03000501ab0192dfe17adde728f4cd20b9e518c5fb0f000701ab01c0ed02000b01ab01cd01001a01ab019c010200000e9702000dd32be109860796acead39d03a1b7a4ebd301fabae2f3e5018398d8b0bb3bd185a1d523e3e9c7b30bf6cded910ab0de98bd09fce3e3b703baf4ddbf03a9cbf6bd0289dfd1d94f000a01a201d8add703000901a201c3bdb103000601a201a0bf7b93f92986d320b9e518d0e50e000701a201c2b302000901a2011f0dd303001a01a2019601020000000dd92be7098603a2eee5e7d901fba8f0a4cf0183d2aed0913beba0ea9f23f3c6f2f90bfbecfbd30ab5a6a8d70a8195888503bcb7b89d03ab8782d7028ad4bbab46000a01d401e9aee503000901d401c5f4b303000501d40193e19d7bca8b2998d920b9e518dbcf0f000701d401c3f902000b01d401d901001a01d4018f01000501d401010318110c130f0301040118121205071000051601131d1818060d02010101062405070a0206011213000a01af010ddf2bed098603a4a6a6e3df01fc96fdd5b901848c84efe73c85bcb2e92483a49ebf0c818c8a950ab9eeb8f10a85c6acd303bdfa92fb03acc28ef1028bc9a4fd019097cf9743a4cfcf26faaff312acf2e709ceaff905c8abb502cfc7a10194a1fb7c809d29aadf20b9e518e6b90daecb06bee103c5bf01e2c976d735f920af1e0ddf0ae50aaf0983038101e701a5694d372321150f0b07050301130e89010100000107008101a500350101000100
      (by decide) ⟨819, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_03Block10 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1381,1,true⟩],1561,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_03Block9 (.nil))
      26 2246 0xc9f2aad09862096d2d5b8d513a7988088b308e3a297a6dd06b7ddaad89102f6b687e29f01e0d3d1baf975d6bcfaa735becaa0a9208bf9acff0ad9a8b9d509a7eab2b108f99d9993038da3bbbb02fddf88b101eeaef0bd6caccab35c000501cd018eee9103000901cd0194b4a703000601cd018abb6fed8b24e99f20b9e5168bf90e000701cd01acbd02000601cd019b20af220c9f06001a01cd018b0101000015090204431d1810140d0a10000701e901108502000ca32ab1098620a194b1f18113adbfb7c3e708e691999ee906b9eabd96cd02f7b0b38aa301e19d85869575fcf6ba8b35d087a6852096b7ca830adce7ee8109aaefe7ed08fc93b1c7038ea5a2cf02fedbe5ed01eefce1c96ccffde75f000501e8019ad4cd03000901e801968c8b03000501e80184b5cf6fed8b24f5a320b9e51693950f000701e801adc902000601e801af20af220ca306001901e80110840102000004060403012707031678021e10021306100000000b0d131d1301020101180e071105010301012c000c04db01ab2ab9098620b697eae1d913ba8ea6bacf08ebef9d8f8106be84e293c502f9a589daab01e2afec9ccd76c9e9b9d335f381b1bd20abb4848b0ae3e6d6d909b0fad2e50981ffe2af0390a8f0f70380d5a0e501f098c3e16d96e4cf5a000501bb01b2a1c503000901bb0199bbd303000601bb018bf76fed8b258dab20b9e516a1cd0e000701bb01afe102000601bb01d720af220cab06001a01bb01f701000504d501f102000caf2abd098620c0d9c79a8513c0b5ddf68308eede9f878d06c091f4d28102fa9fb582af01e2f99fe7e976f0a2f9b73684beb79920b5f2a18f0ae7a68b8509b48088a10984f5fae30391aad88b0381d1fea101f0e6b4ed6dba98835e000501b601be888103000901b6019b93b703000501b60185b78b6fed8b2599af20b9e516a8e90f000701b601b0ed02000501b6013deb20af220caf07001a01b601f00100080bfa01000cbd2acb098613d6bfe085f908f8e2e5ebb706c7bff5acd302fdcbcccebd01e4fa94af8b77f6ec98d536c1d48b9b20dacc86dd0af3c4829f09bed383b3098f93d0990394f18191038586c5b301f2f780d76eb68bf956000501e401e7aed303000901e401a186d503000601e401ce9170cab725c3bd20b9e516c28b0e000701e401b4d702000601e401b120af210cbd06001a01e401d9010100001001070920011813030101180c0f1002030112000000080503310118120302010f09050d04021207122e000b07ab01c12acf098613dce797c1ad08fbd1e7e3c306c9cd87eb8f02fec5f7f6c101e5c3c7faa7789da5d8b936d39190f720e58aa3e10af783b6cb09c1d8b8ef099289e8cd0395f2e8a5038683a2ef01f3c4f1e36ed9bfad43a4cfcf24f3958f5c000901b501a2deb903000501b50186f9a570eec325cfc120b9e516c9a70f000701b501b5e302000601b501c520af210cc106001a01b501d3010005049901cb02000cc72ad5098613e6a2aadabb08fff8aad7d506cce0e3c8e902fffdb8f2c701e6b1d5ab9178d6fbf88f36edacd9c120f4e7cfa70afca2c58d09c6a0c9890996bb8d9b0397b5c3830387beaf8901f4b9dbb56f8eccbb58000501b20184eee903000901b201a5a28f03000601b201ba8371a4d525e1c720b9e516d4910e000801b201b501000601b201e320af210cc706001a01b201ca01000508e4010cc92ad7098613e9b686b8950981afebd3db06cde7ace8870380bacec6c901e6d6af90df78ea98d88136f68b9caf20fa86dde90afe829fa309c7e3a3e70997f699b50397f6b6cd0387fcdde701f4e0d3fb6fa0a69555000501b2018ae28703000901b201a68e8103000601b201cfcd71b6db25e7c920b9e516d7df0e000701b201b7fb02000501b2013eed20af210cc907001a01b201c701010000000ccd2adb098613efddbdf3c909849eedcbe706cff4bfa6c30381b4f9eecd01e79fe2dbfb7990d297e53787c8a28b2184c4faed0b81c1d3cf09cae8d9a3099aecb1e90398f89de10388f9bba301f5aec5876fc3d9c95b000501b50196c8c303000901b501a7e5e503000501b50187fae171dae725f3cd20b9e516defb0f000701b501b98702000601b5018120af210ccd06001a01b501c1010005039201b902000cd32ae1098613f998d18cd70988c5b0bff906d3889b849d0382ecbaead301e88df08ce579caa8b7bb37a1e3ead52194a2a6b30b86e0e29109cfb0e9bd099f9dd6b7039abaf8bf038ab4c7bd01f6a3aed96ff8e6d758000501dd01a8a29d03000901dd01aaa9bb03000601dd01bbbf7290f92685d320b9e516e9e50e000701dd01bad902000601dd019f20af210cd306001a01dd01b80102000006030102030c1f02070d075a190233191000000002041a1107018e0215111d01050c27000a04a7010cd52ae3098613fcacaceab10989fcf1bbff06d48ee4a3bb0383a9d0bed501e8b2c9f2b379ddc597ad37aac2adc32199c1b4f50b88c0bca709d0f3c49b09a0d8e2d1039afbec89038af2f69b01f6caa79f708ac0b155000501b501ae95bb03000901b501ab95ad03000501b50188d18972a2ff268bd520b9e516edb30f000701b501bb9f02000601b501a920af210cd506001a01b501b5010100000fad02000cdb2ae909861485e7c083bf098ea3b4b09106d7a2c081950384e191badb01e9a0d7a39d7a979bb78337c4ddf68d21a99ee0bb0b8ddfcae909d5bbd4b509a58a879f039cbec6e7038cae82b501f7bf90f170bfcdbf5e000501b901bfef9503000901b901add98303000601b90191e772d991269ddb20b9e516f89d0e000701b901bcf102000601b901c720af210cdb06001a01b901ac01020000010700810f9f02000ce52af309861495ca8ad8810995b8f99caf06dcc3ae9dab038792fddee501ead8989fa37af7ab96bd37f0b6c4b321c3baa9850b96be8dd709dd899a8b09acb1c4a1039f8388d9038ee5ec8b01f981ebcf71988e8143a4cfcf25ddafab12acf2e709ceaff905b1f4bd02cfc7a10189fdd973b3af26bbe520b9e5178aa30daecb06bee103bfcf01e2c976d73ff920af210ce50ae50aaf0983038101e701a5694d372321150f0b07050301130f9e010201bc00310101000100
      (by decide) ⟨780, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_03Block11 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1381,1,true⟩],1455,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_03Block10 (.nil))
      30 2593 0x2090c022e0211081b0902090c00060985011b091813021812040518180c020802011011000a1694010bb329c109861dfae495c7b111fcefa6c4b70895ece2fc9905fefab7c1bd02dccef6a9b301d195e0cc856dc8acc09b31e6da85f51df0e99d9309faf8b4b108d5d88edd08aaa6869702f1f2da9f02e3b7acdd01ddf882f964f0deb7478b88f921d09fbd13b1c8a167000501bb01e6f29b02cfc7a17afd9f6fed8b22a4b320b9e514c9850daecb06edd7038ef901efaf76d738ff20af220bb32b001a01bb01e901000502f301cd02000bbf29cd09861e9aa9aaf0b5128fe5ccf6d3089eb9e8e4bd0685a1eefcf102dfbdf8a1bf01d2f1fbadd96ebbd8ffc7329b9197891e90a3f49f0a85b6d1b508dee8af9108b388cfb302f4f88fdb02e6adc59101dfe1d69d5a000501b80147d5f49d21f3d2f113c5fce50c000501b801ebf9c702cfc7a17bfedb67d9bd22c8bf20b9e514ded909b6d706bee103929d1f000601b801bb20af220bbf06001a01b801cc01000602f301c929d709861eb4cdd1fda3129fc897cb9508a5cfadd0db068ac2dd998702e1efe4c5c901d4a9bca9df6f9be8df8132c6e9e5af1eaabfbce90a8e9594a308e6b5f4e708bab08cb502f7bcd1cd02e8e5aee701e1a4b0fb56000601bb0194a2fb2291938713d6fdf30b000501bb01f0958102cfc7a17ceacd68b3db22e6c920b9e514f0df09bef106bee10394fb1f000601bb01ed20af220bc906001a01bb01b50101000011b102000bcb29d909861eb9eec099b912a2dbf3a8ef08a786eecce1068bc9a6b8a502e2acfa99cb01d4ce968fad6faf85bef332cfc8a89d1eafdecbab0a8ff4eeb908e7f8cfc508bbeb98cf02f7fdc59702e9a3ddc501e1cba9c160000601b801a0dfc1229786a513dab1a90b000501b801f180f303000501b801809768c5e122eccb20b9e514f4ad09c0c306bee10395c117000501b80139f720af220bcb07001a01b801b001000604c401cf29dd09861ec4b09cd1e512a983aae4a308a9f5f0c4ed068dd6b8f6e102e3a7a5c1cf01d597c9dac96fd5befed732e185adf91eba9ce8af0a93b4a2e508eafe858108bee1b18302f8ffacab02eaa0bb8101e2999acd56000601bc01b9d8cd22a2ece113e198950b000501bc01f2d8d703000501bc01abab68e9ed22f8cf20b9e514fbc909c3e706bee10396cd17000601bc018b20af220bcf06001a01bc01a70101000001070081000bd129df09861ec9d18aedfb12ac9786c1fd08abadb1c0f3068edd8295ff02e3e4bb95d101d5bca3c0976fe8dbdec932e9e3f0e71ebfbbf6f10a9593fcfb08ecc0dfdf08c09cbd9d02f9c09ff502eadee9df01e2c09393019097cf9748c6959322a8dfff13e4cbcb72000501d001f3c4c903000501d001c0f568fbf322fed120b9e514ff9709c5b906bee103979317000601d0019520af220bd106001a01d001a301010000660f1635171916040a08010201010e14000704c501119b02000bd529e309861ed492e7a6a712b2bebdfdb108ae9cb3b8ff0690ea94d4bb02e4dee6bdd501d685d78bb3708f959ead32fba0f6c31ec9fa93f50a98d3b1a708efc6959b08c392d5d102fac2878902ebdbc79b01e38e849f679dd3b15f000501b701b4c6bb03000901b701f59cad02cfc7a17dec89699fff238ad520b9e51586b309c8dd06bee103989f1f000601b701a920af220bd506001a01b7019a01000604c601db29e909861ee3f5b1fae912bbf9d196bf08b2c2f6ad910693fdf0b29502e696a7b9db01d6f3e4bc9d70c8ebbe833395bcbf8d1ed9d7bfbb0a9df2bfe908f48ea5b508c7c3fa9f02fc84e1e702ed96d3b501e482edf167d2e0bf5a000501ba01c6a09503000901ba01f7e08302cfc7a17eace769d691239cdb20b9e515919d09cdd306bee10399f11f000501ba013ac720af220bdb07001901ba01118d02000504c701f502000be729f509861f83bac7a3ed12ceeff7c8db08bb8ffc95b5069aa5a7edc902e985a9b1e701d8cfff9df171bc97fdaf33c9f3d0a11ef99296c70aa8b0dced08fd9ec5e908d0a6c3bb02ff8a97a302f08cebe901e5ecc19568bcfadb43a4cfcf22e9d3c966000801d40104fce7af02cfc7a17faea36fed8b23c0e720b9e515a6f117000701d5019d9502000601d5018320af220be706001a01d501f4010200000d0805480906041d150101010b010a0101011218000708de0110dd02000bf32a8109861fa2ffdcccf112e1e69dfaf708c3dd81fdd906a0ccdfa8fd02ebf4aba9f301daac99ffc572afc4bcdb33feaae1b51f98ccedd30ab2eef9f10986aee69d08d9898cd703828fccdf02f383849d01e7d694b969a794f75f000501b8018d86fd03000901b80181eedb03000501b80180afdf6fed8b23e4f320b9e515bcc50f000701b801a0b902000601b801bf20af220bf306001a01b801dc01000502f3010bfb2a8909861fb88395bdc912eeb58cf1df08c9bb85edf106a4e784a5f502ede981f9fb01dbbf8195fd72fcb7bca334a1a4eced1fadc9a7db0ab9ede2c9098cb9d19508def5bdbf0384939b8702f4fcbf9501e8f1f6d169edfbdf5b000501bb01a4d3f503000901bb01859ea303000501bb018186876fed8b23fcfb20b9e515cafd0f000701bb01a2d102000501bb013be720af220bfb07001a01bb01cd01000502f301b702000c872a9509861fd7c8aae6cd1381abb3a3fb08d2888bd69506ab8ebbe1a902f0d883f28701dd9b9bf7d173efe3fbcf34d5dbfe811fcd83fee70ac4abffcd0995c9f1c908e7d886db038798d0c302f7f2d7c901eadbc9f56ad895fb5e000501b801c887a903000901b8018aa5cf03000601b80187c36fed8b24a18720b9e515e0d10e000701b801a5f502000601b801a320af220c8706001a01b801b601000602f3018d2a9b09861fe7aaf5bb8f138ae6c6bd8908d6aececaa706aea297bf8302f28fc4ee8d01de89a9a8bb74a9ba9ba534eff7c6cb1fdce1aaad0ac9cb8e8f099a9281e308ec89aba90388dbaba102f9ade3e301ebd0b3c76b8da3895a000501bb01d9e18303000901bb018ce9a503000601bb01c8a16fed8b24b38d20b9e515ebbb0e000701bb01a7c702000601bb01c120af220c8d06001a01bb01ab0101000010a502000c912a9f09861ff1ecd1f3bb13918dfdf8bd08d99dd0c2b306b0afa9fdbf02f389f0969101ded2dcf3d774cff3db893581b4cca71fe79fc7b10acd8ac2bb099d97b79f08eeffc3dd0389dd92b502faaac19f01ec9ea4d36bb0d6bd64000501b801e5c7bf03000901b8018ec18903000501b80182f3b56fed8b24bf9120b9e515f2d70f000701b801a8d302000601b801d520af220c9106001a01b801a401020000000c972aa509862081cf9cc7fd139ac99191cb08ddc493b6c506b3c385db9902f4c1b1929701dfc0eaa4c17589c9fadf359bd094f11ff6fcf2f70ad2a9d0fd09a1dfc7b908f3b0e8ab038b9fed9302fbe5cdb901ed938ea56be5e3cb43a4cfcf23f7a19912acf2e709ceaff9059184df02cfc7a10183b4936fed8b24d19720b9e515fdc10daecb06bee103aaa501e2c976d73cf320af220c970ae50aaf0983038101e701a5694d372321150f0b07050301131099010101bb00390101000100
      (by decide) ⟨727, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_03Block12 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1381,2,true⟩],1623,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 232 0xfaf020100000fa1021501021702182d18030f06031402010210050f9f020300000f852300050601fd0100050601f70100054e01f5021d232c11030101010b23010e0203070110050ef31600051501d70203042d730818180a040b0a050ed5020300000ed1021f1418150101012f060704010501010110050200000ecf2e00050601c30100050601b50100050601b30100050601a701000506019f010005060197010005060191020100000e8b024006120818090f0414170118050d0102030112050200000df9021102020202012709240b011503150f05070112050df702033a00430101000100
      (by decide) ⟨811, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_03Block13 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1381,2,true⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_03Block12 (.nil))
      36 233 0x10f70200052501df0207080201021206160213611c16020e0a02150101140510dd0203000010cf2000050601b90100050601ad0100050601a701000506019b01000506018d020100001087020d08041b1204021811020202310908040202120510851e00053701f902240217010e0a160124060705070802010101121500053501f30100053501dd021c0231151b0c0206020101010c050fdb020300000fd5020a0904020d4a0801011812130404030110050200000fcd3000050601c90100050601c30100050601bb020100000fb7020e0b191a181816020f0905060a040e05021900450101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_03Block14 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1381,2,false⟩],1383,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_03Block13 (.nil))
      34 293 0x13910216021836050d161a0e0404030c05138f1300051901f3020b011917190e160903170f0307010e0512f11400054d01c90100050601bf010005060105019a0112af02100d010303170117012d0201131a030d020205031405020000129f020801020201131706010e0701025f1305182709021405129d020300001289021506171d0d0202031808100c010403020102125100053901ff0100053901fb021d07180927090802021b15030a020b02100511f91600054901eb020c0a032c03010b06100806013d090201100502000011cf1900050601b90100050601b30100050601ab0201000011a70205181404011206040d05013d0c010e0511a51a000519019d02030b3317011701290603070802060e05119b02030000119102011c00410101000100
      (by decide) ⟨691, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_03Block15 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,2,true⟩,⟨1381,1,true⟩],1623,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 238 0xfaf020100000fa102140803011104031825041f160101100910050f9f020300000f852300050601fd0100050601f70100055401f5023a071f14040e0a13020201160218100910050ef31600051b01d702161e0b170e0d0406011519010110070210050ed5020300000ed10202011410201104040101010b0d210c042d000548010ecf0200050601c30100050601b50100050601b30100050601a701000506019f010005060197010005060191020100000e8b020102010101017603450517290c1d080810050200000df90214010407181818040804010619180d030106010114050df702033a00430101000100
      (by decide) ⟨811, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1327component_03Block16 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,2,true⟩,⟨1381,1,true⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_03Block15 (.nil))
      36 233 0x10f70200052101df020a0e1812040c0415080202012c040217100510dd0203000010cf1c00050601b90100050601ad0100050601a701000506019b01000506018d02010000108702161e04091f1802050801010302010101100510851c00053501f90218290403181001050101111f09070801101300053901f30100053901dd02080b011847012e01011008010c050fdb020300000fd5020402040202020118485b03011305012812170e0214050200000fcd3400050601c90100050601c30100050601bb020100000fb7021b022c05021701110501010f1e0c040407011205021d00450101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_03Block17 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,2,false⟩,⟨1381,1,false⟩],1383,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_03Block16 (.nil))
      34 304 0x1391020c0b01021817012a06111514070601011005138f1700051901f302120e1817052407011102051818010e0512f11400051901cb02022d02011f0a07171614040101020e0512c91400053d01bf010005060105018a0112af02160217012e0114040115030202050e021005020000129f02120701360c120a050318150310090e05129d02030000128b023a201d111308021505012108074100073701ff0100053701fb020d060727082e02010711170115020101100511f91600054b01ed0204080c0e170129170503041d0f010e0502000011cf1700050601b90100050601b30100050601ab0201000011a7020a0d191105011618020118060f1304020102120511a51e00051b019d0217010c23011c141817010505070501021005119b02030000119102011e00410101000100
      (by decide) ⟨691, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_03Block18 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,false⟩,⟨1381,1,false⟩],1383,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_03Block17 (.cons fangEightIntervalAt1327component_03Block14 (.cons fangEightIntervalAt1327component_03Block11 (.nil))))
      25 1858 0x1070081138d02000af7298509861cdd8aaafa9d119e9fe6c9ab0ca7f292b4b107eaebc5f2e505dfb5a298b902cea3ecd0f701c8c8dae3e16987ce83bf2fe0c6b0911cd3c3e9d709c6c1a39d08a886ecd907feb9988b02e2d7cef302d4e8b2d901d4e7e2c565000501c50146f7f697209f9eb913acabef0a9190f110000501c501e1e1d975f5f371a7d962cfe520eff720b9e513dce108fbcf06c9cb02fec501e5c3728536d31f8d240af72a001901c501138c010204000801c50181298f09861cf7aed2878b11ae82b19ded0cb393fecc9707f2818adf8305e4d690b4cf02d0d5d8f58101ca809bdfe769e7dde2f9308c9efeb71ceddfb2a109cf9fe68b08afd4b2af0885e0d58d02e59c90e502d7a09caf01d6aabda35c000501c40147b8e9e120bcdecf13be85c90a9ab3d7068efbcd02e4a5af76e1e5728faf63aa83218e8120b9e513eee70983e906cfcd0381a301e795728537851f8d240b813f001a01c101ef0101000001070081000b299d09861d9c94d5cca511c48cb3ade30cc2f6c9a0d907fc85d1c3ad05ec84918fa102d481f0c18f01cc8190a7896aeea7829730c9b4d2b91d92b997ef09dbbddda508baa7adc1088ffeaac302e8e2b9eb02dad4e3c101d8bb898d66000601be0193d8af20e685a113d6e9c709f3e5cb04d7dc9702cfc7a177f8eb6fed8b21b88f20b9e51488890daecb06d88303858d01e9bb76d737cb1f8d230b8f3b001a01be01c70100050bac010b9329a109861da6d6b284d111cab3eae9970cc7b7a7ddb507fef4d3bbb905ee91a3cddd02d4fc9be99301cccac3f2a56b94e0c1fb30daf1d8951d9cf7b4f309defd91d108bdace2fd0892f4c2f702e9e4a0ff02dbd1c0fd01d988fa995d000601c101add3b320f1ebdd13ddf3eb09f7addf04d9b3fb13000501c101a3ff6fed8b21c49320b9e5148fa50daecb06dab703869901ea8f76d737df1f8d230b9323001a01c101bb0101000012b702000b9529a309861dabf7a0a0e711cdc7c6c6f10cc9d7d6fbe30880ac94b7bf05ef97ececfb02d5b9b1bd9501ccef9dd7f36ba7fda1ed30e3d09b831da296c3b509e0dcebe708beefbddb0894afcf9102eaa594c902dc8fefdb01d9aff2df66000601e801bad0f520f7defb13e1b8fd09f991e904da9fed13000501e801b9c96fed8b21ca9520b9e51492f30daecb06dbd10386df01eab976d737e91f8d230b9523001a01e801b601020000080301280732300d0402020102010e000000090c040503111b010905520c020b25000c03bc019929a709861db6b8fcd99311d3eefe82a50cce98b5b8bf08839b96afcb05f1a4ffabb702d6b3dce59901cdb8d1a38f6bceb6e1d130f58da0df1dacd4e0b909e49ca09308c1f4f3970897a5e7c502eba6fbdd02dd8ccd9701d9fde3eb5c000601d401d4cbf92183c5b713e8c3a109fcd9fd04dbf7d102cfc7a178e4dd6fed8b21d69920b9e5149a8f0daecb06de850387eb01eb8d76d737fd1f8d230b993b001a01d401ab010100000201024873010a06020a2b060c12000b01e8019f29ad09861dc69bc7add511ddaa919bb30cd4f9c393c90887c1d9a3dd05f4b8db899102d7eb9de19f01cea6ded3f96c888d81a7318fa8e9a91dbcb28bff09e9bbaed508c6bd83b1089bd78c9302ece9d6bb02dec7d9b101daf2cdbd5c000501e20148fbc4bf21959f9113f392d70a82869b04debba714000501e201a5bb6fed8b21e89f20b9e514a4f90daecb06e1d30389bd01ec8b76d7389b1f8d230b9f23001a01e2019b010100000d0a0102131c4816060c040101040e0000001b2f0103210404031926010701020e26000b038f01a729b509861ddb9f809ead11e9f980929b088d9fdd93f505f8d380868902d9dff4b1a701cfb9c5eab16cd58080ef31b2a2f4e11dd1aec68709f0ba97ad08ccc7eea908a1c3bcfb02eeeda4e302e0c194a901dc8eafd556000601bb01afbac721acec891481a79f0a8996c304e1eaef02cfc7a179fbe36fed8b2280a720b9e514b3b10daecb06e6bb038bd501edb376d738c320af220ba73b001901bb0112870101000011fd02000bab29b909861de5e0dcd6d911f0a0b7cdcf08908edf8c8105fae092c4c502dada9fd9ab01d082f9b5cd6cfbb9c0d331c3dffabd1ddbece38b09f3f9cbd908cfcda3e508a4b9d5af02efef8bf702e1bdf1e501dcdca0e161000601d401c9b5cb21b8d2c51488b1c30a8cded704e3c2d313000501d401a6f76fed8b228cab20b9e514bacd0daecb06e8ef038ce101ee8776d738d720af220bab23001a01d401fc010200001e03170129040101140418010e05020102011218000a01bf010bad29bb09861deb81caf2ef11f3b493aba90891c6a0888705fbe6dbe3e302db97b5adad01d0a7d39b9b6d8ed6a0c531ccbebdab1de18bf1cd09f5d9a5ef08d18ffec308a5f4e1c902f0afffc102e1fca0c301dd8399a7019097cf9749d6b38d21bec5e3148bf6d50a8ec2e104e4aec502cfc7a17abcc16fed8b2292ad20b9e514be9b0daecb06ea89038da701eeb176d738e120af220bad0ae50aaf0983038101e701a5694d372321150f0b070503011311f7010101b500290101000100
      (by decide) ⟨691, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_03Block19 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1373,1,true⟩],1639,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 2411 0xf9302000cf92aff098614a5fdd2b6fd099cf3a5bbf306e1ff9bbcff0389d18cbed101ec9787bf977bdba8bfc9389defbfe721dedcbff10b9fc9bffb09e4fde6df09bb80bea503a1d4ccf50393d5bfb701faccae9355000a0a8701fc86ff03000901b701b6a5c903000501b7018aedf574e7eb26f7f920a1dd17aeaf0f000813ab018b01000601b701dd2097210cf906001a01b701920102000001070081000cff2b85098614afb1e3c8db09a196d095b506e590cbedc9038b87c5b1e701ed84c39df17c94d3fdaf38b7f7d0a121eeae96c70ba4e4dced09e9c2c5e909bfb1e2f303a39697a3039590cbd101fbc0c1955b000a01b6018dd302000a0dff01b8e7af03000601b601aea3759dfd2789ff20a1dd17b9990e000701b601c6dd02000501b60140fb2097210cff07001a01b60189010100000f8502000d832b89098614b5d4c4a9ef09a483c1fbe106e79c96e3a5038c8195fecb01edcdc0b2ad7cbaf0fbf338c9a7db9d21f8e4d0ab0ba8a1c5b909ecc5dac509c2a7fba703a4979e9703968da98d01fc8df8c15a000a01b30199b1a503000901b301babdf303000601b301d99775c28927968320a1dd17c0b50e000701b301c7e902000601b3018f2097210d8306001a01b30184010006049001852b8b098614b8e5f4dab909a5b9faeef706e8a1fc9e93038cbdfea4fd01edf1fefccb7ccdffbb9538d1ffe0db21fdffed9d0ba9fff9df09ee87a4f309c3e387c103a4d7e1d10396cbd7eb01fcb4d49750000a01ad019fa09303000901ad01bba99503000501ad018beed175d48f279c8520a1dd17c4830f000701ad01c8af02000501ad0141992097210d8507001901ad010f8102000605e7019d2ba3098609b6c7a5d4ff06f4e7bde0bb039297e1f1d501f1a7edf7b37eb3adb2ad39baa0a2c322bcc6c7f50bbeeceda70a809aa19b09d5a899f903aade8b89039cb888d3028085a09f4a000a01b001e5d2bb03000a0cbc01b0ad02000501b0018df08977acd727e49d20a1dd17efab0f000701b001cef702000601b001912097200d9d06001a01b001e301000508be01df02000da12ba7098609b9b497bbab06f6f388d697039391b2beb901f1f0eb8bef7ed9cab0f139cbd0adbf22c6fd81d90bc2a9d5f30a839db5f709d89eb2ad03abdf91fd039db4e68f0280d2d7cb4e000a01ad01f1b09703000a01ad0186f102000601ad019afd77d0e327f0a120a1dd17f6c70e000801ad018301000601ad01a52097200da106001a01ad01de01000609e401a32ba9098609baead0aec106f7f8ee91850393ce9ae4eb01f295a9d68d7eecd8f09339d4a8b2fd22cc989ecb0bc4888a990a84df80a509d9d9bec703ac9fd5b7039df394ed0280f9b3a14a000a038b01f79f8503000901dd01c7f29303000501dd018eb0b777e2e927f6a320a1dd17fa950f000701dd01d0c902000501dd0142af2097200da307001a01dd01db010100000209040301312e1307130509030304061000000010090401122e1a02010101012c0410050202122c000a0c93010dad2bb3098609c1faeceeaf06fd95e9b7ab0395fea4a4e501f3cbe2c9a37fcca1acbd39ffe0ceb322e6a0af850bcce08fd70a8ca6f48b09e180fbc903aee2a6d903a0aafec30282bafdcf4b000501ae01050abc01ecd1a903000901ae01cc8abd03000501ae018f9bd978bd872894ad20a1dd188c9b0f000701ae01b8cd02000b01ae01ad01001a01ae01cf01000601ae01b92bbf098609cac1c2a1b30783b8ca98bf0398eb968b9101f5a6da86d70180bef8a8893ab3f0efa72385c3dcb10bd796c9bb0a95b0b29f09e9e3c4e503b1e5bbb503a3a196f70284a3a3d34b000a01ae018ed3c503000a01ae018e8902000601ae019cb579a9ab28b8b920a1dd18a1ef0e000701ae01bbd902000b01ae01b901001a01ae01c101000601ae01bb2bc1098609cbf7fb94c90784beafd3ad0399a7feb1c301f5cb98d0f50180d286e7ab3abcc8f4e5238adef9a30bd8f4fde10a96f1fccd09eb9ed0ff03b2a5feef03a3dfc5d50284c9ffa94b000a01a80194a99f03000901a801d1f9ab03000501a80190b1ef79bbb128bebb20a1dd18a5bd0f000701a801bc9b02000901a801200dbb03001a01a801bf01000605a601c52bcb09860789dbaaf9d3039bd887f1bd01f781d1c48b0181b1cfa3d53ae881909b23a4e789dd0be1cd839f0a9eb9f0b309f2c68e8103b4e8d09103a697afab02868bc9d745000a01ab01b0d5e103000901ab01bde7d703000601ab019d917a95cf28dcc520a1dd18b7c30e000701ab01bee502000b01ab01c501001a01ab01b301000505a001ab02000dcd2bd30986078df2c0e58b039dcba98b8501f893cbed830181fe89a0dd3b8ae1a69323b9d3fda50be8c6d4b70aa4c099eb09f8b2bee903b6eaddf903a890eaa30287a6b8af49000a01ab01c7acc903000901ab01c186af03000501ab0191f2f97adde728f4cd20a1dd18c5fb0f000701ab01c0ed02000b01ab01cd01001a01ab01aa010200000ea502000dd32bd90986079183f195d5039f81e1fe9b01f98187cbdd0182b7b4dec33ba4e9b6cd23c9a5d3fb0bede1f1a90aa984f8f509fce3e3b703b8aca8a703a9cbf6bd02889acbb14f000a01a801d8add703000901a801c3bdb103000601a801b3a77b93f92986d320a1dd18d0e50e000701a801c2b302000b01a801d301001a01a801a401020000000dd92bdf0986079495a1c69f03a0b89af1b101f9eec3aab70182f0e09ca93bbef1c78723d8f7aad10bf2fd8e9b0aadc9d7ff0a8195888503b9edf2d503ab8782d702898edeb34c000a01a201e9aee503000901a201c5f4b303000501a20192f3d57bca8b2998d920a1dd18dbcf0f000701a201c3f902000901a2011f0dd903001a01a2019d01010000000ddf2be5098603a1eed3e4c701fadbff89910183aa8bda8f3bd8f9d7c123e8c981a70bf898ab8d0ab28eb7890a85c6acd303bbafbd8303acc28ef1028a82f1b5018facdabf42f2ddb726faaff353000801980105c8abb504000501980193b4837c809d29aadf20a1dd18e6b90f0007019501c5bf0200090195011e0ddf03001a01950197010100000e8502000df12bf709860184d68e93c13ca79288ef2497be85a90c87ea81e30abfdcd4a70a92da9abd03bff49c8d03b0f3b3bf0283deebd97a9487d542f2ddb7258dc69f129fa58f09c79fd104ac82df02cdceb90194f58d5dc68d29e0f11986f70daecb06b9f903ca9101e1a175ff35d120971b0df10add0aaf0983038101e701a5694d372321150f0b07050301130e84010200000dff021503300c041c080a01020a050dfd02130918041f0d0414010301080c050dfb020501be003f0101000100
      (by decide) ⟨819, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_03Block20 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1373,1,true⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_03Block19 (.nil))
      28 2368 0xc972a9d09861fe9f0efdcb5138caa8fead308d787c1b0bd06aee3aff8f102f2ad95e5bf01de9b8d89d974b2e2a3c734f495b3891fdfa6b89f0acab7bdb5099af0ab9108f3b0e8ab0388fae3db02fbe5cdb901ebe3a29d6b95ecd35c000501b801dccef103000901b8018d9dc703000501b80182d2db6f9a9324d19720a1dd15fdc10f000701b801aaa502000501b8013cf32097220c9707001a01b801ab01010000000c9f2aa509861ffee4dcf5cd1398efd1acfb08dce1a4fd9506b2fac5e4a902f4a0b6ff8701dfad87b2d174ff9ca0cf3596f5c9811ff493abe70ad1b18ecd09a0f6d4c908f99d9993038afcf1c302fddf88b101ecfe90f56bdc9efb61000501bb01f48aa903000901bb0190cacf03000601bb01a8c36f9a9324e99f20a1dd168bf90e000701bb01acbd02000601bb019b2097220c9f06001a01bb019d01010000109702000ca32aa9098620899ed3c299139f92b28e8f08dfce96e3c106b58690da8502f59a87cbeb01dff684c78d75a5b99f9335a8a5d3fd1ffec9e5cb0ad4edf79909a3f9e9a508fc93b1c7038bfdf8b702fedbe5ed01edcbc8a16bffb88f42f2ddb723ffe8856c000901bb0192a19303000501bb0183d3b76f9a9324f5a320a1dd1693950f000701bb01adc902000601bb01af2097220ca306001a01bb019601000501bb018902000cab2ab10986209e92c0dbb113abd7f3d0b708e5a7fab09906b99da6c5bd02f78da8e5b301e187fef08575f1f39c9b35cb85e9f52093b6d9930adbe7c8b109aa8092dd0981ffe2af038e80869f0380d5a0e501eee6b6f96cc5eab75e000501bb0197a3bd03000901bb0195ce9b03000601bb01a99f6fa881258dab20a1dd16a1cd0e000701bb01afe102000601bb01d72097220cab06001a01bb018801020000108302000caf2ab5098620a8ccb7a7fd13b1fad4b1cb08e894ec96c506bba8f1bb9902f886f9b29701e1d0fc84c17698909adf35dcb5f4f1209ded92f70adfa4b0fd09ad83a7b90984f5fae3038f818d930381d1fea101efb3eea56ce983cb64000501e001a3819903000901e00197a4df03000501e00184d4936fcc8d2599af20a1dd16a8e90f000701e001b0ed02000501e0013deb2097220caf07001901e00110820200050c8a0107030419182f1906020e01010c0b02100000003c0b07061813020201280b09090201011024000b038f01bd2ac3098613c7f4a785d108f291fabcdf06c2d1b7d79b02fbb0d3bef501e3d0b28c93779df5d5cd36999e9ba320c2abdd950aebb99f8709b7ceaffb098f93d0990392c4e5a9038586c5b301f1c2efff6de49bd154000501b501cc899b03000901b5019d93cd03000501b50185eaa970cab725c3bd20a1dd16c28b0f000701b501b4d702000601b501b12097210cbd06001a01b501eb010005038f01e502000cc12ac7098613ce9787e6e508f4feeca38b06c4dd82ccf702fcaaa48bd901e499afa0cf77c492d49136aacea69f20cce296f90aeef687d309bad1c4d7099289e8cd0393c5ec9d038683a2ef01f290a7ab6e87b4e558000501da01d7e6f703000901da019eea9103000601da01959d70eec325cfc120a1dd16c9a70e000701da01b5e302000601da01c52097210cc106001a01da01e4010005038f0103050853041702150212080c000000080d0630181402250304061305010e1e000a0a89010cc72acd098613d7cb98f8c308f9a296fccd06c7eeb2fdc102fde0dcfeef01e586eaffa977fdbe91f736c4d6b6d920dcb3edcf0af491a4c509bf96a3e10996bb8d9b039587b6cb0387beaf8901f384baad6ebc9ac355000501b501e9b3c103000901b501a1abf703000601b501d5cb71a4d525e1c720a1dd16d4910e000801b501b501000601b501e32097210cc706001a01b501db01000505e601d902000cc92acf098613dadcc9a98d08fad8cfefe306c8f498b8af02fe9dc5a5a101e5aba9c9c77890ccd19936cdaebc9720e1cf8ac10af5efd8eb09c0d7ee8f0997f699b50395c7fa850387fcdde701f3ab96836ecde78d58000501b601efa2af03000901b601a2979903000501b60186eb8571b6db25e7c920a1dd16d7df0f000701b601b7fb02000501b6013eed2097210cc907001a01b601d80102000001070081000ccd2ad3098613e0ffaa8aa108fdc5c1d68f06caffe3ae8b02ff9795f28501e5f4a6de8378b6e9cfdd36dedec79320ec85c4a50af9acc1b709c3db82eb099aecb1e90396c980f90388f9bba301f3f8cdaf6ef180a142f2ddb724fb808b67000901c901a3eddd03000601c90195f971dae725f3cd20a1dd16defb0e000701c901b98702000601c901812097210ccd06001a01c901d1010100001113301617072702030b0a040c12000705d6010fc902000cd32ad9098613eab3bb9bff0981e8ecafd106ce9193ded50380cdcee59b01e6e1e2bcdd78f0958dc336f8e6d7cd20fbd79afb0afec7dea909c89fe1f5099f9dd6b703988acba7038ab4c7bd01f4ece0b16fa5e5ff59000501b2018cccd503000901b201a6afc303000601b201d6a77290f92685d320a1dd16e9e50e000701b201bad902000601b2019f2097210cd306001a01b201c8010005049c010cd52adb098613edc4ebccc909839fa5a2e706cf96f999c303818ab78bcd01e786a186fb7983a3cce53781bedd8b2180f2b7ed0b80a692cf09c9e1aca309a0d8e2d10398cb8ee1038af2f69b01f593bc876fb7b2c955000501b50192bbc303000901b501a79ae503000501b50187ebe172a2ff268bd520a1dd16edb30f000701b501bb9f02000601b501a92097210cd506001a01b501c5010100000fbd02000cdb2ae1098613f6f8fcdea70987c2cffca906d2a8a9ca8d0382c0effee301e7f3dce5d579bccf8acb379bc6edc52190c48ec30b85c1afc109cea68bad09a58a879f039a8cd98f038cae82b501f687cf896fec98a75e000501b501a4888d03000901b501a9dccb03000501b50188ac8f72d991269ddb20a1dd16f89d0f000701b501bcf102000601b501c72097210cdb06001a01b501bc010200000faf02000ce52aeb09861486cfeed199098ed2ecbc9706d7c5a4f0b30384f0f9bedd01e9aa95d8eb7a9c97c6f537c6ff88fb21aacc9efd0b8e99b4ff09d5edff9309acb1c4a1039ccfaab1038ee5ec8b01f7c999b770c4979942f2ddb725c1b2b3129fa58f09c79fd105adf4f502cdceb9018997b173b3af26bbe520a1dd178aa30daecb06b9f903bfcf01e1a175ff3ff92097210ce50add0aaf0983038101e701a5694d372321150f0b07050301130fae010201b800350101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_03Block21 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1373,1,true⟩],1451,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_03Block20 (.nil))
      30 2736 0xbab29b109861dcfd4edc8b111e2ffdbabb7088a8bc0e59905f6aac98ebd02d8d995ccb301cee8d9e1856caad3cb9b319f838af51dc5e8a09309eccdb5b108c99afbdd08a4b9d5af02eddea99f02e1bdf1e501dbb8cbf963dfc5b746d996e1219fecbd13a3fac968000501ba01dffd9b03000501ba01cc9f6f9a93228cab20a1dd14bacd0daecb06e8ef038ce101ee8775ff38d72097220bab23001a01ba019301010000128f02000bad29b309861dd4f1e8eed711e6918bdc81088bc1f9d8af05f7b0aec9ab02d995fdf2e501cf8d98aba36cbde28abd31a7db90b31dcb83bd8509eeabe9d708cadcc68b08a5f4e1c902ee9eecd902e1fca0c301dbdfa7cf63f1928146e5d3a721a5dbab13a7adff70000501b801e0e8bd02cdceb979e1d96f9a932292ad20a1dd14be9b0daecb06ea89038da701eeb175ff38e12097220bad2b001901b801128e02000604c301b329b909861de4c8dae1c911efc59ceddf088fe5a4b1f105fac1def9f502daccb6e5fb01cffad489fd6cf78dc8a331c1e3a0ed1ddad593db09f3c786c908cfa1a59508aaa6869702efe0b78702e3b7acdd01dcd3bad156000601bb018b88f921b7a7f513b1c8a10b000501bb01e3aaa302cdceb97aa2876f9a9322a4b320a1dd14c9850daecb06edd7038ef901efaf75ff38ff2097220bb32b001a01bb01ff010005098901e302000bbf29c509861e83f6bec7ad1282adbf919b0898abf9e4f50680e4bfdb8902ddb9a8cca701d1d5cbc7b16de9e4c3ef31f5f3c1e11df9f8c18709fdfdc0ad08d8aae3a908b388cfb302f2e3cbe302e6adc59101debbe0d5018facdabf47d5f49d21dac18913c5fce56b000501d001e8adef02cdceb97ba2e367d9bd22c8bf20a1dd14ded909b6d706b9f903929d1f000601d001bb2097220bbf06001a01d001e2010200000401031719180115022d170401010e1400070ac00111cb02000bc929cf09861e9e87a786eb129284b1848d089fbc96a4e3068681bb81af02dfe9b28ca101d38c84bac76ec9ad809932a1abdd971e9480d1c10a86d5c5eb08dff2d78f08bab08cb502f5a69d8502e8e5aee701dffdab8365e7c28d5f000501b701f7ebaf03000901b701ecc69903000501b7018e8568b3db22e6c920a1dd14f0df09bef106b9f90394fb17000601b701ed2097220bc906001a01b701ca01000604c701cb29d109861ea3a4a2ad91129595e1b4d708a0f2cf97f9068787a0bc9d02e0a69ab2d301d3b0c384e56edcbbbfbb32aa83e2d51e999beeb30a88b3fa9108e1b4a1bd08bbeb98cf02f5e6e0bf02e9a3ddc501e0a486d965f98ed742f2ddb721fdda9d62000901d601edb1bb03000501d601a3bf68c5e122eccb20a1dd14f4ad09c0c306b9f90395c117000501d60139f72097220bcb07001a01d601c50100050bfc01032e0128040202111e02020d040402100000001300070be6010011bd02000bcf29d509861eadde98f9dd129bb8c295eb08a3dfc0fea5068992ebb1f902e19feaffb701d3f9c099a16f82d8bdff32bbb3edd11ea3d2a8970a8bf0e2dd08e4b7b69908bee1b18302f6e7e7b302eaa0bb8101e0f1be85669ca7eb60000501ba0189b7f903000a01ba0187ff02000501ba01ceb368e9ed22f8cf20a1dd14fbc909c3e706b9f90396cd17000601ba018b2097220bcf06001a01ba01bc01000504ab01b902000bd129d709861eb2fb94a083129ec9f2c6b508a595f9f1bb068a98d0ece702e1dcd3a5e901d49dfee3bf6f95e6fda132c48bf38f1ea8edc5890a8dcf978308e5f980c708c09cbd9d02f7a8aaed02eadee9df01e19899db66adf4b55e000501b7018fa6e703000901b701eff3a102cdceb97ce3ed68fbf322fed120a1dd14ff9709c5b906b9f90397931f000601b701952097220bd106001a01b701b801000507b4010bd529db09861ebdb58aeccf12a4ecd3a7c908a882ebd7e7068ca49be2c302e2d6a3f2cd01d4e6fbf7fb6fbc83fbe532d5bbfe8b1eb3a3feed0a918bffcf08e8fc95a308c392d5d102f8a9b1e102ebdbc79b01e1e5d18766d18dc95b000501ba019b84c303000901ba01f1c9e503000501ba018ee16f9a93238ad520a1dd1586b309c8dd06b9f903989f17000601ba01a92097220bd506001a01ba01af0101000011a302000bdb29e109861ecd8bfcdfc112aea0e4b9a708aca696b1a9068fb5cc938d02e48cdce5e301d5d4b7d6d56ff5afb9cb32efc48ec51ec2f5d5c30a96a79cc108edc0f4ad08c7c3fa9f02f9eafc8f02ed96d3b501e2d9e4896785f3a764000501ba01acd18d03000901ba01f48bcb02cdceb97dcf8f6f9a93239cdb20a1dd15919d09cdd306b9f90399f11f000501ba013ac72097220bdb07001a01ba01a201020000118902000be729ed09861eecb9e0c5a512c18986dce308b4ecebe4ad0695d8acf4a102e6f9cecc8f01d7afaf948970e886b59733a3d4afb91ee29982ef0aa0ddd6a508f6cab2c108d0a6c3bb02fcee90eb02f08cebe901e4c28a8d67efbee364000501ce01cfeaa103000901ce01f98f9702cdceb97ecfeb6f9a9323c0e720a1dd15a6f109d7bf06b9f9039d951f000601ce01832097220be706001901ce011188010200000501161a0127041d051217030c13000707a90110f102000bf329f909861f8be7c4ab8912d3f1a9809f08bdb3c197b1069bfb8dd5b502e9e6c0b2bb01d98aa6d1bd71daddb0e333d7e4d0ad1f81bcb09b0aab94908908ffd3f0d508d9898cd702fff1a5c702f383849d01e6aab09168d98a9f42f2ddb722f383b567000801ba0104fe92e302cdceb97fd0c76f9a9323e4f320a1dd15bcc509e1ab06b9f903a0b920000601bb01bf2097220bf306001a01bb01f00102000010e102000bfb2a8109861fa0dbb1c4a112e0b6eac2c708c38da4e48906a092a3c0ed02ebd9e1cc8301da9ca0fab572a797adeb33fac4e6a51f96a9a3e30ab28de1a10985da9a8d08def5bdbf0381f3b3af02f4fcbf9501e7c59ee9699fbcc764000501b8018abeed03000901b80181bfeb03000501b80180a6af6f9a9323fcfb20a1dd15cafd0f000701b801a2d102000501b8013be72097220bfb07001a01b801e001000504af010c872a8d09861fc08995aa8512f39f8ce68308cbd3fa978d06a6b584a28102eec6d3b2af01dbf798b7e97399eea9b734aed587991fb5ccd18f0abcc49b85098ee3d8a108e7d886db0384f6c88b02f7f2d7c901e9adc4ed6a8988835b000501bc01add88103000901bc0186c3b703000601bc01a78b6f9a9324a18720a1dd15e0d10e000701bc01a5f502000601bc01a32097220c8706001a01bc01c90101000001070081000c8d2a9309861fcfe0879cf712fcd39df7e108cff7a4f0cf06a9c6b4d2cb02effd8ca5c501dce4d496c373d399e79d34c8dd97d31fc59ea7e50ac1dfb7f70993a8b7ab08ec89aba90386b892b902f9ade3e301eaa1d7ef6abdede165000501bb01bfa4cb03000901bb0189859d03000501bb0181e7b96f9a9324b38d20a1dd15ebbb0f000701bb01a7c702000601bb01c12097220c8d06001a01bb01bd0101000010b702000c912a9709861fda99fde9c31382f5fed8f508d2e496d6fb06abd1ffc8a702f0f6dcf2a901ddadd1aaff73f9b6e5e134da8da2cf1fcfd4e1c90ac59ca0c30996abcc8708eeffc3dd0387b999ad02faaac19f01eaef8f9b6ae186f542f2ddb723cb82a7129fa58f09c79fd1058adbe102cdceb9018292ad6f9a9324bf9120a1dd15f2d70daecb06b9f903a8d301e1a175ff3cd52097220c910add0aaf0983038101e701a5694d372321150f0b070503011310b6010201be00390101000100
      (by decide) ⟨725, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_03Block22 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1373,2,true⟩],1629,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 130 0xfb102000506019501000506018b01000506010560010f830200050601e50100050601e10100050601dd0100051e01d1021009110730100503141b0c020206030110050200000ec31900050601c10100050601b50100050601ad0100050601a501000506019f010005060199020100000e87020100000dff02010f00430101000100
      (by decide) ⟨814, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_03Block23 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1373,2,true⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_03Block22 (.nil))
      36 222 0x10f302051301020439080614051c0805050102100510f11700052301e30100050601cb0100051d01c1020a101f220d011702170f03080c0510bf0203000010b91800050601af01000506019f01000506019901000506018b0201000010850700051e01ed02042c0103210804033003090203020204101300051801e70100051801dd02014d060d012c110a01010a050200000fdb1300053a01d5021a0101111f1516020118171c0c050fd31200051d01cb020d08030102191425080202031813110b010112050fc9020300000fc7020100000fbf02012600450101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1327component_03Block24 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1373,2,true⟩],1383,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_03Block23 (.nil))
      36 278 0x13a902010000138b021a0303040e0a18121704030e0a2a0403100513891d00053301e3023411070c1d0502040e1b030d0b011000064e01d70215060f080c0d010c0c09080501121f071101120512d51800051b01d10210070201170111040201131d02140201100512cf0203000012c70208060902012a0618130211220d0c0e2c00052001b50100052001a1020f03040311051a2306040317190d08020101120502000012971b00050601910201000012830700050601e50100052101cd020f0701022e0217140529090a05040301100511cb1600052101c90100052101bf02221a1106311514070303030804020101100511bd0203000011bb1c00050601b30100050601a502010000118b02010900450101000100
      (by decide) ⟨691, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_03Block25 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1373,1,true⟩],1375,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_03Block21 (.nil))
      22 1757 0x501cd01e102000ae528eb09861c98df928bff10f59fbe87990c8acdaca9db07d899f9a69705d1dfea82b30483c4b9b8c902c888d38cdd01c4ebcbbaeb678dd8a4f52eeef9cafb1c8fafacfd09afe58eff0894a3d19307f1a5aaa102dc8bf0b102d0b78e8b01d0edc3b75ef7cd9945cf96bd1fd2c4b312fea98509f9839b04c2d2f502db989373ddb16fed8b61adaf20b9e520a1dd13bca308eced06bee102f9cf01e2c9728535f91f8d250ae501a9001a01c801e001020300060a9e0113a702000af728fd09861cc7e3e7e4d51191bbf1bcb30c9ee1d186c907e583f9b2dd05db93fb949102ccabfde69f01c7b3fed6f968b9dadea72fbd91fca91cbea4b0ff09bfb6e5d508a1f1eeb107feb9988b02e0d0cfbb02d4e8b2d901d3c9fcbd61000501d90146c3a9bf2087aa91139dffd70a89cf8910000501d901dfdbb1759ebb71a7d962cfe520eff720a1dd13dce108fbcf06c9cb02fec501e5c3728536d31f8d240af72a001a01d901a601020000100807010430161703142a080212000d03c10181298709861ce1f4d0a49311a192e3afa50ca9fb908fbf07ec9495f2cb05e0b0f6bab702cedc87a69901c8eab7ca8f6999a39ad12fe8ca97df1cd8acc1b909c88eeb9308a9b9e2970885e0d58d02e393a0dd02d7a09caf01d58bc6eb5c000601eb0183ecf920a4d4b713afcca10a92eaff068ab78502e29d977689dd728faf63aa83218e8120a1dd13eee70983e906cfcd0381a301e79575ff37851f8d240b813e001901e8011387010100004402010f210114041701131a0307070b1000000013150b04130217011329030a26000c08bf018f299509861d86bfafb09d11b78cb683ab0cb9d28282b107f691a498e505e7d9bcd6b902d285e1b2f701cae9edd1e16a9f88d5bf30a5b2be911cfceb8bd709d4a3d99d08b484ead9088ffeaac302e6d6f8f302dad4e3c101d79ac8c55c000601d601de989720cddcb913c89def09f3e5cb04d49fbf13000501d6019ff36f9a9321b88f20a1dd1488890daecb06d88303858d01e9bb75ff37cb1f8d230b8f23001a01d601df0101000073190225030a2f0113110a010112000d03bf0193299909861d90f9a5fce911bdaf96e4bf0cbe8fb4ecad07f8fe95ff9105e9e587cc9502d2ffb1ffdb01cbb2eae69d6ac5a5d48330b6e2c98d1d87a1c5bb09d7e0c1e908b787ffb50892f4c2f702e7d7ffe702dbd1c0fd01d7e7fff15c000501d70147f7fffb20d9ba9513cfa2f309f7addf04d5f68314000501d701cae76f9a9321c49320a1dd148fa50daecb06dab703869901ea8f75ff37df1f8d230b9323001a01d701d3010100006e05013316031318051201190412000901e90112cf02000b95299b09861d9696a1a38f11c0c0c795890cc0ae8ea1ab07fab4cef2a705eaeaed878302d3bc9aa68d01cbd7a9b0bb6ad8b493a530bfbacecb1d8cbce2ad09d9bef68f08b8c9c9e30894afcf9102e898c3a102dc8fefdb01d88edbc761000601e80184f3ed20dfa98313d2e5b509f991e904d6e1a502cdceb977e0a16f9a9321ca9520a1dd1492f30daecb06dbd10386df01eab975ff37e91f8d230b953b001a01e801ce010200000419180a0704032a060d0202020613000603ac0102171405090f7302032a1e010e0d000b03aa0199299f09861da0d097efdb11c6e3a7f69d0cc4ebc18ba707fda1c0d8d305ecf6b7fcdf02d4b5eaf2f101cca0a6c4f76afed191e930d0ead9c71d96f39c9109dcfbdedb08bbccdebf0897a5e7c502e999ca9502dd8ccd9701d8dc92f3018facdabf489edbd120eb86df13d9eab909fcd9fd04d8b7e975000501c4018b956f9a9321d69920a1dd149a8f0daecb06de850387eb01eb8d75ff37fd2097230b9923001a01c401c3010100000107008112b302000b9f29a509861db0a789e2cd11d097b987fb0ccbc7cdaaa10881c4ebb29505f087e8ada902d5eca3e68701cd8de2a3d16bb7fccfcf30eaf2ea811da6c4f2e709e296fbcd08c091bdc9089bd78c9302eadb94c302dec7d9b101d9d0a5f562f5f9fb468eabbd20fcd3a9138fc6857a000501df01daf9cf02cdceb978cbc36f9a9321e89f20a1dd14a4f90daecb06e1d30389bd01ec8b75ff389b2097230b9f2b001a01df01b2010200001f03011405160b200202033d0b010e000000050217011b110a45050e05010c24000a01be010ba729ad09861dc59af6fbe511dcdcfacaa308879ecefeed05f49efe98e102d7dfc4ffcf01ce9fdcccc96c84b6ccd7318dd2fff91dbbb1e6af09e990cce508c697e78108a1c3bcfb02ecdda2ab02e0c194a901daeb94cd63bcaca346c09dd521948ee1139d93dd09c79fd104dea6d702cdceb979a1ab6f9a932280a720a1dd14b3b10daecb06e6bb038bd501edb375ff38c32097220ba70add0aaf0983038101e701a5694d372321150f0b0705030113129d010101b400250101000100
      (by decide) ⟨687, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_03Block26 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,2,true⟩,⟨1373,1,true⟩],1629,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 147 0xfb10200050601950100051d018d021b202a0501010711110519020c050f8b020300000f1700055e010f850200050601e50100050601e10100050601dd0100051c01d10213020407370d1107082701090e020e050200000ec31700050601c10100050601b50100050601ad0100050601a501000506019f010005060199010005060187020100000e8102010900430101000100
      (by decide) ⟨814, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_03Block27 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,2,true⟩,⟨1373,1,true⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_03Block26 (.nil))
      36 234 0x10f3020704010212064102020311071601011003020301140510f11b00052501e30100050601cb0100051f01c1021305023011180106181c0c0701010e0510bf0203000010b91a00050601af01000506019f01000506019901000506018b0201000010850700051c01ed021b0f09250a1702170109070107010e1100051e01e70100051e01dd02161a1c0904050117021e03070203030110050200000fdb1900053c01d502780d21190e04020301190c0c0a0f0e050fd31400051d01cb02181701180b0602050d090218020e0201020412050fc9020300000fc7020100000fbf02012600450101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_03Block28 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,2,true⟩,⟨1373,1,true⟩],1383,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_03Block27 (.nil))
      36 307 0x13a902010000138b02010228010180131e011802060f01010e0513891c00053901e302120b03150330071117190901060201020301121500055201d7020a070401020a0d3111040318180d030102020301140512d51a00051b01d1020b02192808060d0401181701020f0404100512cf1600053301c7023b0b1a08102d03110601170109080701101300053901b702160101130507102e032f011105010101100512b50203000012a102061e000534010c4e05120546020119470102070d0201160502000012971700050601910201000012830700050601e50100051f01cd0202020101025e05590611490702170e0511cb1400051f01c90100051f01bf02202e01190c010802012c0d0801070e0511bd0203000011bb1a00050601b30100050601a502010000118b02010900450101000100
      (by decide) ⟨691, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_03Block29 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1367,1,true⟩],1659,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 2365 0xcff2aff098614a3ffa7ebd1099bffd7f6df06e1aab7f99b0389aac7fcf501ebfff7fe937bcf9aa3cd3898aeeda321dbb5db950b9ebcc98709e48391fb09bfb1e2f303a1abdba9039590cbd101fab3e9ff52000a08cf01f8ab9b03000901b601b5e1cd03000501b6018ae0a9759dfd2789ff208fd717b9990f000701b601c6dd02000501b60140fb2085210cff07001a01b60195010100000f9102000d832b83098614aa9ec7c98d099eeafdcfe306e3b4ed98af038aa3d4c5a101ecc8cca9c77bf5a1f19938a9d59c9721e5e6aac10ba1f7b8eb09e784ce8f09c2a7fba703a2ac9a8503968da98d01fb80f6835a000a01df018482af03000901df01b7b79903000601df018b8575c289279683208fd717c0b50e000701df01c7e902000601df018f2085210d8306001a01df01900102000009091813031306783401080705010e00000008060503020132300c1f0401140202011028000a12f2010d852b85098614adae97b7eb09a0a0d0bca506e4ba87e7f9038ae09ae9b701ececf6bfa17c88a5d7ff38b2a8b3d121eafed2970ba3d4f0dd09e8c5ac9909c3e387c103a2ecb9b30396cbd7eb01fba7bc8551000a01b00189edf903000901b001b8a1ff03000501b0018ba0b375d48f279c85208fd717c4830f000701b001c8af02000501b00141992085210d8507001901b0010f8d020005048a01ef02000d9d2b9d098609b1a4b2d2bd06f0f8c7a2f10390b6e69bbf01f0a0f0c3d97decd3a9c7399a8ecd8922a9a2ae9f0bb8b68fb509face959109d5a899f903a8efb1db039cb888d301fef6849d4e000a01ad01cff8f103000901ad01c2a3c703000601ad01a0db77acd727e49d208fd717efab0e000701ad01cef702000501ad0142912085200d9d07001a01ad01ee010006089a01a12ba1098609b48fd8abc106f382fcc2850391aff2e3eb01f0e9c4ef8d7e92daf79339abb4fbfd22b3d2fdcb0bbbf0ff9909fdcfd1a509d89eb2ad03a9eff0b7039db4e68f01ffc390a14a000a01ad01dbd08503000a09c001f99302000601ad01cbb777d0e327f0a1208fd717f6c70e000701ad01b5c102000b01ad01a101001a01ad01e901010000000da32ba3098609b5c5ab988306f4889791cf0391ecb9888101f18def84e77ea5deddf939b48893b722b8eba5a10bbdceb78b09ff90afaf09d9d9bec703aab08fe5039df394ed01ffe9d6a351000a02e001e1bbcf03000901b001c4e3f903000501b0018de0e577e2e927f6a3208fd717fa950f000701b001b68302000b01b001a301001a01b001e701000506e801db02000dad2bad098609bcd1c9b6cd06f9a29c9fc103949b98bcef01f2c3c1f1a97f84f1dff739dfa888d922d2e4ebcf0bc6a1cec50a86d485e109e180fbc903acf1accb03a0aafec30281aab4ad4e000a09b601ecd1a903000a09b601f9f702000501b0018ecbcb78bd872894ad208fd7188c9b0f000701b001b8cd02000b01b001ad01001a01b001da01000502e501cd02000db92bb9098609c593bac1d906ffc1bbfcfd039786be95f301f49dbef3c57ff788c8db3a939b95b522f1f6d9d30bd0d29df10a8fd8ba9d09e9e3c4e503aff2e8df03a3a196f7028391d8b94e000a01b5018ed3c503000901b501cdfadb03000601b501cbdf79a9ab28b8b9208fd718a1ef0e000701b501bbd902000b01b501b901001a01b501cc01000909a101cb02000dbb2bbb098609c6c98dae9b0780c6d6ccc70397c384ba8901f4c1e9899f01808a8cafc13a9beeacef22f78f81a90bd2afd5e30a919998a709eb9ed0ff03b0b3888d03a3dfc5d50283b89ebb4f000a01ab0194a99f03000901ab01cee5c103000501ab018fe18d79bbb128bebb208fd718a5bd0f000701ab01bc9b02000901ab01200dbb03001a01ab01ca01000503fe01bf02000dc52bc509860785e0dbdab90399f1e3eef701f5f7bbf5e10180e99fb1bf3ac78ea291239188c7d70bdb82ed9d0a98dceed909f2c68e8103b2f4a4f303a697afab0284f8fcc549000a01a801b0d5e103000901a801d2fbbf03000501a80190cbf37a95cf28dcc5208fd718b7c30f000701a801bee502000b01a801c501001a01a801be01000603fe01cd2bcd09860789f5c698e1039be3fcffcf01f788e4ccc90181b5aeccd73ae9dafff923a5e9e6af0be1f8cce50a9edfe78109f8b2bee903b4f5a2ab03a890eaa302869394cd45000a01ab01c7acc903000901ab01c186af03000601ab01a1ab7adde728f4cd208fd718c5fb0e000701ab01c0ed02000b01ab01cd01001a01ab01b501000503fe01af02000dd32bd30986078d859687bf039d99cfec9101f7f5e38dd70181eeba81893b83d4c6a723b5b2ddb10be790f4bb0aa3a2819f09fce3e3b703b6b680b503a9cbf6bd028786e6d349000a01ab01d8add703000901ab01c3bdb103000501ab0191e1b57b93f92986d3208fd718d0e50f000701ab01c2b302000b01ab01d301001a01ab01ae010005058701a902000dd92bd90986079094e5f69d039ecfa2d8d301f8e2e1cee50182a7c5b5bb3b9dce8cd523c4fbd4b30beca99c910aa7e49bbd0a8195888503b7f6debf03ab8782d70287fab8d949000901a80126e9aee504000901a801c5f4b303000601a801a1bf7bca8b2998d9208fd718dbcf0e000701a801c3f902000b01a801d901001a01a801a801020000000ddf2bdf09860793a4b5e4fb03a084f5c59501f9cfe08ff30182e0d0e9ed3bb7c7d38323d4c4cbb50bf1c1c3e70aaca6b5db0a85c6acd303b9b7bcc903acc28ef10288ee8adf018edcc2fd510005019e01eb93e9030008019e0105c8abb5040005019e0192e1c97c809d29aadf208fd718e6b90f0007019b01c5bf020009019b011f0ddf03001a019b01a1010100000e8f02000df12bf1098601fc96dbd39d01848bf387833c85b4a68d24839fb0bb0c818abae90ab9ed84b50a92da9abd03bdf9d6e703b0f3b3bf0283deebd979cfddbf42cda7e5258dc69f4f0012019901a1e75dc68d29e0f11986f70b0007019901ca910200090199011c0df103001a0199018e01020000010700810e8902000df72bf709860184c4febbb53c9fadecbb2492e8a7bd0c86a2e2bf0abeaf9ed30a978bbf8b03bfbab4f103b2aebfd901c7e7f7af7a84a5d942cda7e51ea3928b12958aed09c1f3b304a9cbdd02cc93eb0194e1f15dc68d29f2f71991e10daecb06b6ab03cbd701e0a375bd35b320851b0df70ad70aaf0983038101e701a5694d372321150f0b07050301130e88010200000e8502030e03101013011c080107010c050201b0003f0101000100
      (by decide) ⟨829, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_03Block30 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1367,1,true⟩],1561,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_03Block29 (.nil))
      28 2366 0xc9f2a9f09861fecf2a2c3a7138e91aea8b108d7f0cf9dff06afb0ba8dbb02f2d09ab4d501deb08fecb374bde3ddad34f99687c31fe2a6eaf50acbb7cea7099bdfee9b08f99d999303899ffa8902fddf88b101ebf9c99f6b9ffeb15c000501bb01dfffbb03000901bb018ddbad03000501bb0182df896edbf924e99f208fd7168bf90f000701bb01acbd02000601bb019b2085220c9f06001a01bb01ab0101000010a502000ca32aa309861ff7a6acdf8b1394b0ce85ed08dadbf4f78306b1baefaccf02f3c9a6fd8101def8e497e774e3ebaaf9358abcb6b71fecd7baa10acef2be8b099ee1aaaf08fc93b1c7038aa0b8e502fedbe5ed01ecc6d5a36bc383ed42cda7e523ebd6cf6c000901bb018fb0f903000601bb0189e56edfe924f5a3208fd71693950e000701bb01adc902000601bb01af2085220ca306001a01bb01a401020000109702000cab2aab0986208c8ec196d313a0ef8dc0e508e0b2c0a98b06b5cfd9eaf702f5bbc08dd901e08a8ceecf75affac69135ad89949f2081b8d8f90ad5e89dd309a4e4a2d70981ffe2af038ca1b69d0380d5a0e501ede0edab6c898ee564000501dc018384f703000901dc0192dc9103000501dc0183df9d6fa881258dab208fd716a1cd0f000701dc01afe102000601dc01d72085220cab06001a01dc0196010200000e1022091d1b120201010a00000004100a2e240714061d0112010c20000b0bd601af2aaf09862096c2cbb2b713a78ead9ea108e39de6828f06b7da8f8a8b02f6b4ccd68501e0d2e19a8375d68293dd35beafc393208be9a8a50ad9a38db709a7e5deeb0984f5fae3038da1f4f90381d1fea101eeadf9af6cac94a15a000501bb018edc8b03000901bb0194b1dd03000501bb018489f96fcc8d2599af208fd716a8e90f000701bb01b0ed02000501bb013deb2085220caf07001901bb01108f02000502ed01f902000cbd2abd098620baf8ef93d513bcfbdca5b308ed95a9f9dd06befec9b79102f9dcb8d39f01e2d188b1f976db9ce3a735faf5e7a920b093bdff0ae5b194d509b2aaf1b1098f93d0990390e3d0bb038586c5b301f0bbe3bd6da6e7b35e000501b201b7cd9103000901b2019a9da703000601b2019fbb70cab725c3bd208fd716c28b0e000701b201b4d702000601b201b12085220cbd06001a01b201f801000602e701c12ac1098613c39afc82ef08f080cfd2e106c188fed6a502fad5c59bcb01e399dcddad7781a4b0f3368c9c969d20bac48dab0ae8ec84b909b5acadc5099289e8cd0391e48f97038683a2ef01f188efc16dc9ecef54000501b501c3a4a503000901b5019bf2f303000501b50185ca9770eec325cfc1208fd716c9a70f000701b501b5e302000601b501c52085210cc106001a01b501f101000502e701e902000cc72ac7098613ccc9ebcf8908f4a1c898a706c498cec58302fc8b98888d01e486db9ebb77baafe5a536a695dccb20ca8d84ad0aee84ac8f09b9eec7e30996bb8d9b0393a4eda10387beaf8901f1fcc1c76dfeb58958000501b201d4e78303000901b2019eb3a503000601b2018aa171a4d525e1c7208fd716d4910e000801b201b501000601b201e32085210cc706001a01b201e801000602e701c92ac9098613cfd9bbbde708f5d79b84e906c59de994cd02fcc7deaca301e4ab85b49577cdb3cc8b36aee8f48520cfa5ac830aefe1e48109bbafa5ed0997f699b50393e58ccf0387fcdde701f2a387c96e8ff7e754000501b501dad2cd03000901b5019f9e8b03000601b5019fcf71b6db25e7c9208fd716d7df0e000701b501b7fb02000501b5013eed2085210cc907001a01b501e5010100000fdf02000ccd2acd098613d5f8db9ba308f8c2c0dded06c7a89eb3e102fdc0eaf4cf01e4f3d9dfc977f3bb99d736c08fa2f920d9d5fbaf0af39cd3e509beb0e281099aecb1e90394e5cbab0388f9bba301f2f093cd6eb2fda35e000501b201e6a9e103000901b201a0f3d703000501b20186caab71dae725f3cd208fd716defb0f000701b201b98702000601b201812085210ccd06001a01b201de01000507ce010cd32ad3098613dfa7cae7bd08fce3b9a3b306cab7eea2bf02fef6bde19101e5e0d8a0d778acc6ce8936da88e9a720e99ef2b10af8b4fbbb09c2f2fc9f099f9dd6b70396a6a9b5038ab4c7bd01f3e3e5d36ee7c5bd55000501b901f7ecbf03000901b901a3b48903000601b9018ab57290f92685d3208fd716e9e50e000701b901bad902000601b9019f2085210cd306001a01b901d5010103000704e201d302000cd52ad5098613e2b79ad69b08fe998c8ff506cbbd88f28902ffb38485a701e68582b6b178bfcab4ef36e2dc80e120eeb79a870afa92b3ad09c4b3daa909a0d8e2d10396e6c8e3038af2f69b01f48aabd56ef9889b42cda7e524fdd88960000901dc01a49eef03000601dc019fe372a2ff268bd5208fd716edb30e000701dc01bb9f02000601dc01a92085210cd506001a01dc01d201000503a90101011610030717781122170c0000007304060a0918061217011815030a0d021020000a04c0010cdb2adb098613ebe68aa2b50982ba84d5bb06ceccd8e0e70380e8d6f1e901e6f280f7bf78f8d5e9a136fcd5c78f20fe8091890affaadb8309c8f5f4c709a58a879f0398a7a6ed038cae82b501f4fdfddb6fadd0b555000501cd018f9ae703000901cd01a6dfa103000501cd0187dfed72d991269ddb208fd716f89d0f000701cd01bcf102000601cd01c72085210cdb06001a01cd01c901010000471913031802170118180e03020203011016000702f4010fbb02000ce52ae5098613fbb499cc8b0989c6a2f48506d3e6ddeed9038397b6a6d701e8a7d3e48179d7e8eb9f37a7f5bcb12197f9d7b70b87fdf2bd09d0b9caf909acb1c4a1039ae8c3d3038ee5ec8b01f6bedbe570859e8b59000501ba01acb4d903000901ba01aaf59f03000501ba0188cad373b3af26bbe5208fd7178aa30f000701ba01bfcf02000501ba013ff92085210ce507001a01ba01ba01020000010700810f9f02000cf92af90986149ad0b89fb70997dedfb19906de9ae88abd0387f4f590b301eb92f9bd857b968eef9b37feb5a6f521cbece4930b99a4a1b109dfc0f7dd09bb80bea5039feafd9f0393d5bfb701f9c097f9018edcc2fd42cda7e525e6e8bd12958aed09c1f3b305b3a19b02cc93eb018aa09f74e7eb26f7f9208fd717aeaf0daecb06b6ab03c58b01e0a375bd40dd2085210cf90ad70aaf0983038101e701a5694d372321150f0b07050301130f9e010201bd00350101000100
      (by decide) ⟨780, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_03Block31 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1367,1,true⟩],1453,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_03Block30 (.nil))
      31 2735 0xbad29ad09861dc4a5ffabc511dc96e680c30886fedcf4cd05f487ccd5c102d7d4f4a6ef01ce99ac97a96c818af9f7318c90ced91dbabd95cf09e8e9dcc508c5f5fbe108a5f4e1c902ecd1fecb02e1fca0c301dae4b2ad58000501bb0146e5d3a721938bc113a7adff0c000501bb01de93f703000501bb019dcb6edbf92292ad208fd714be9b0daecb06ea89038da701eeb175bd38e12085220bad23001a01bb019f01010000129102000bb329b309861dd3f48ed59b11e5c5d5ccdd088b9fd5ba9305f7979cc49f02d98ac793b101cf86aad8b76cba96aea931a68a95871dca868cd109ee82849b08cab895ff08aaa6869702ee92dcd502e3b7acdd01dbd884b3018edcc2fd478b88f921a4ce9f13b1c8a171000501be01e0d4a902cc93eb79ddd566ed9922a4b3208fd714c98509aceb06b6ab038ef91f000501be0138ff2085220bb307001901be011290010204000601d20111f302000bbf29bf09861df390ada8c711f8a3b4e5910893e1c6c59f05fdb6bca1db02dbf5ececb501d0e0a7dad36dacad978d31d9fda1e31de997fad509f8b2d3c708d3bccabb08b388cfb302f19498e902e6adc59101ddbfa8bf64d6fb915f000501d401c7d3db03000901d401e5d58d02cc93eb7adde967d9bd22c8bf208fd714ded909b6d706b6ab03929d1f000601d401bb2085220bbf06001a01d401f20102000002131e0e0703040b040530020a0d0e0000001700070bfc010011db02000bc929c909861e8d92c6ee811287f1c48ee7089aede4e3e90682d0c1afcd02dea4cca1a301d295fac7956e8bc0998b32859d97851e8391c1830a8185eb8108db80a0ed08bab08cb502f3d5b5cf02e8e5aee701df8086c965aec8e760000501ba01e4edcd03000901ba01e9eb8b03000501ba01c8cf68b3db22e6c9208fd714f0df09bef106b6ab0394fb17000601ba01ed2085220bc906001a01ba01da01000501ba01d702000bcb29cb09861e92accbfbf3128b8193fdc5089ca3b7d0ab0683d5dbff9702dee192c5b901d2baa4dcef6e9ec3fff1328df0aebf1e88a9e8d90a82e3a2f308dcc0fef708bbeb98cf02f495d4fd02e9a3ddc501dfa6cccb65c08bc55e000501ba01ead99703000901ba01ead5f102cc93eb7bddfd68c5e122eccb208fd714f4ad09c0c306b6ab0395c11f000501ba0139f72085220bcb07001a01ba01d601000501ba01cd02000bcf29cf09861e9ce0d697d71291a0b3db81089f8edda9af0685e0919eab02dfda9f8de501d382f988a36ec4cbcdbd329f96ddb31e92dab8850a869e92d708dfc2bb8b08bee1b18302f59693d902eaa0bb8101dff3d8cf65e391815e000501ba01f6b0ab03000901ba01ecabbd03000501ba0188d96edbf922f8cf208fd714fbc909c3e706b6ab0396cd17000601ba018b2085220bcf06001a01ba01cc01000504d701c902000bd129d109861ea1fadba5c91294b083c9df08a0c4b095f10686e5abedf502e096e5b1fb01d3a7a39dfd6ed7cfb4a332a7e9f4ed1e97f2dfdb0a87fbcac908e183999508c09cbd9d02f5d6b38702eadee9df01e09a9ed165f4d3df42cda7e521fc9bf566000901e301ed96a303000501e3019e876edbf922fed1208fd714ff9709c5b906b6ab03979317000601e301952085220bd106001a01e301c801020000182e030e211517040805020901010e0000000e031c1604012d02011305060f0610061028000a0d8e010bd529d509861eacaee5c1ad129acfa3a79b08a3afd5eef50688efe18d8902e18ff1faa701d3eff7c9b16efdd781ef32b990a3e11ea2a3af870a8bb6baad08e484d5a908c392d5d102f6d6f1e302ebdbc79b01e0e7aad56697d99b5b000501ba0187f38903000901ba01eeebef02cc93eb7cc8e36edbf9238ad5208fd71586b309c8dd06b6ab03989f1f000601ba01a92085220bd506001a01ba01bf0101000011b302000bdb29db09861ebbfcf4eb8312a3fe92f3b508a7d0ceb4bb068bffb0fbe702e2c5c4e6e901d4dcf68abf6fb6e2b6a132d389ea8f1eb1eca6890a90cee28308e8c6efc708c7c3fa9f02f897cfed02ed96d3b501e1dafcdb66cca1b564000501ba0199b5e703000901ba01f1aca102cc93eb7d88ed6edbf9239cdb208fd715919d09cdd306b6ab0399f11f000501ba013ac72085220bdb07001a01ba01b201020000119902000be729e709861edb9993beaf12b6dbf28be908b092bfbfc706929ed0d9a302e5b0eabfed01d6b6f38cdb70a8f99f853386fcf6eb1ed0fe948d0a9affb1af08f1cba48308d0a6c3bb02fb998c8102f08cebe901e3c2a0e767b5b1e964000501b701bcbba303000901b701f6ad8502cc93eb7e89816edbf923c0e7208fd715a6f109d7bf06b6ab039d951f000601b701832085220be706001901b701119802000507a4010bf329f309861efab5b291db12c9b9d1a49d08b8d4b0cad30698bdf0b6df02e89c9098f101d890f08ef7719b9087e933baf083c71ef09082910aa5b080db08facfd8bf08d9898cd702fe9ac89502f383849d01e5a9c4f3689ec29d5b000501bb01dfc0df03000901bb01fbade903000501bb0189956edbf923e4f3208fd715bcc509e1ab06b6ab03a0b917000601bb01bf2085220bf306001a01bb01ff01000901bb010bfb29fb09861f8f9dc6c9a312d5f890df9508beaafbfcdb069cd2daf58702ea8ea9a9c901d9a298e5df71e79fa38133ddbce1af1f84f1a0e90aaca5e0a30980d2d0e708def5bdbf03809bc5cd02f4fcbf9501e6c3dcfb68e4cd9542cda7e522f6ef8763000801bb0104fed98102cc93eb7fdecd6edbf923fcfb208fd715cafd09e7f306b6ab03a2d120000501bc013be72085220bfb07001a01bc01ef0101000001070081000c872a8709861faeb9e59ccf12e8d5eff7c908c6eced87e706a2f1fad2c302ecf9cf82cd01dafc95e7fb72d9b68be53491afee8b1fa4838eed0ab6d6afcf0989d785a308e7d886db03839d81e102f7f2d7c901e8ab818769cdddc965000501bb0199f4c303000901bb0183d9e503000501bb0180dee16edbf924a187208fd715e0d10f000701bb01a5f502000601bb01a32085220c8706001a01bb01d70101000010cd02000c8d2a8d09861fbe87f4c6a512f284dfc3e308cb8de5cdad06a681cac1a102eeafa1ef8f01dbe994a9897392c1c09734aba9b4b91fb3cc85ef0abbeed7a5098e999fc108ec89aba90384dddfeb02f9ade3e301e99ed38d6a82a5e364000501bb01abb7a103000901bb01869a9703000601bb019eeb6edbf924b38d208fd715ebbb0e000701bb01a7c702000601bb01c12085220c8d06001a01bb01cc0102000010c502000c912a9109861fc8bbfee28912f8a3ffa19f08cdf98ba6b106a88bffe0b502efa8aeb7bb01dcb1e8d4bd73b8c98de334bccfe3ad1fbdfcd59b0abfa9c78909919adbd508eeffc3dd0385de9ec702faaac19f01e9ebdf916aa5ab9f64000501b801b78eb503000901b80187efe303000501b80181c9c76edbf924bf91208fd715f2d70f000701b801a8d302000601b801d52085220c9106001a01b801c401020000000c972a9709861fd88a8e8bdf1381d2eeedb908d29a83ebf706ab9bcfcf9302f0de81a3fd01dd9ee795cb73f1d4c29534d6c9a9db1fcdc5cc9d0ac4c1eedf0995dcf5f308f3b0e8ab03879efcd102fbe5cdb901eadfb1976ad9f3b942cda7e523c8d19312958aed09c1f3b3058ab09502cc93eb018289d16edbf924d197208fd715fdc10daecb06b6ab03aaa501e0a375bd3cf32085220c970ad70aaf0983038101e701a5694d372321150f0b070503011310b9010101bb003b0101000100
      (by decide) ⟨726, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1327component_03Block32 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1367,1,true⟩],1383,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_03Block31 (.nil))
      21 1744 0x13bb02000af728f709861cb7e6f5b4bf1187f0f9d2d90c97f5a0849b07e0d6a082d705d7fafdf0f302caf28ad69d01c6c4b9cdab67ffa4a2b52fa2cad5bb1caeace6bd09ba8ef7bf089da28fd307feb9988b02df8baff102d4e8b2d901d2d3cff761000601dc019beffd1ff5b2f313939ec50a83fddb0f000501dc01de96d374dcf171a7d962cfe520eff7208fd713dce108fbcf06c9cb02fec501e5c375bd36d31f8d240af72a001a01dc01ba01020000751b181610060103181806070204030315000806d501139b02000b81298109861cd1e98ef9f91197bf88fcaf0ca388bda1fd07e7e2bea1a105dd9582fee502cda0ea8b8b01c7fa8cb9ed68deb7a4b32fcdeacadd1cc8a6aceb09c2e28ef908a4e5e6850885e0d58d02e1ccccd702d7a09caf01d494ae81018edcc2fd46dc8fab2092cce513a4e1a30a8d94bd068783cf02e0d78575c7d7728faf63aa83218e81208fd713eee70983e906cfcd0381a301e79575bd37851f8d240b8101a5001901e301139a01020000090e3013060b0a01011d130e0b010e000000050817190f080143140a0a23000b04ed018f298f09861cf69fb2db9711adacb883c10cb2d6cccbd307f1da8298ef05e4b9bdabeb02d0c8d688a501c9f8b3d1e369e3d1f3fd308ab0eef31cecd0c2c509cef0969708afaaf8cb088ffeaac302e58ea89902dad4e3c101d6a2988f61b2b9c145aac78d20bbbdeb12f4aad56c000501c001d1d1fd02cc93eb76dd996edbf921b88f208fd71488890daecb06d88303858d01e9bb75bd37cb2085230b8f2b001a01c001f101000504ed01e702000b93299309861d80d3bcf6fb11b3cbd7e0fd0cb791bed7c707f4c5a7f1f305e6c3f2caff02d1c1e2d0d101cac187fd976a89d9c1c9309bd79de71cf78191f109d2ab85fb08b2acb4df0892f4c2f702e68ee6f502dbd1c0fd01d6efa49361d5befd45c3c09920c794ff12fb91c170000501c001d3a7c903000501c00187f56edbf921c493208fd7148fa50daecb06dab703869901ea8f75bd37df2085230b9323001a01c001e60102000012e102000b95299509861d85edc284ed11b6dba7cfdb0cb9aef7ddc107f5fafadeb505e7c98d9ac902d1fea8f4e701cae5b292f16a9cdda8af30a4aab5a11cfc99b9c709d488bded08b3ed92e90894afcf9102e6cf86a302dc8fefdb01d795ea9561e781db45cffcdf20cd80c912fec4f776000501ed01d492af03000501ed019da36edbf921ca95208fd71492f30daecb06dbd10386df01eab975bd37e92085230b9523001a01ed01e0010200002d0201130530130202012f010d0404010201120000000601020101070850010115634704152a000d03ab0199299909861d90a1cca0d111bcfac7ad970cbde9e9e9b507f8e6a0b7b905e9d3c2b9dd02d2f7b5bd9301cbae86bea56ac2e4f5fb30b5d0e4951d86ca88f309d7c3add108b6eecefd0897a5e7c502e7cfc4ff02dd8ccd9701d7e2f699628a879745e8f5eb20d8d7dd1385abe36c000501c001d5e7fb02cc93eb77c7ff6edbf921d699208fd7149a8f0daecb06de850387eb01eb8d75bd37fd2085230b992b001a01c001d50101000012c502000b9f299f09861d9fefdbcaa711c6a9b6f9b10cc4c294fba307fd8798fcff05ece392a8bb02d4ad88a9d501cc9b84ffb36afbf0aaad30cfcaaac31d9692fff509dcdbd5a708bbb0e99b089bd78c9302e990a38902dec7d9b101d8d6c89f62becfb1468eabbd20ea9abb138fc68576000501eb01d8a8ad03000501eb0188896edbf921e89f208fd714a4f90daecb06e1d30389bd01ec8b75bd389b2085230b9f23001a01eb01c40102000017191304012b05131c0509040402011400051401080203170113050f09602d1b031203011011000a0398010ba729a709861db4d7f081ef11d2e7f6b4a90ccdb7f9938b0882dde4af8705f0f7fce6e302d69fa1baad01cdacadd69b6bc7ffc5c530f29788ab1daaf49ecd09e3d1b4ef08c1b3e1c308a1c3bcfb02eb91a0c102e0c194a901d9f0e0a76384daa946c09dd52181c8e3139d93dd6d000501d401dbd3c502cc93eb78ddc16edbf92280a7208fd714b3b10daecb06e6bb038bd501edb375bd38c32085230ba72b001a01d401af010100000f0c02011617032d031701061202110301021218000701bf0112a502000bab29ab09861dbf8bfa9dd311d9879691e50885c98a888b05f382b285f702d798ae82d901cdf58281cf6bee8793913183bdb79f1db5a4edf909e78ca4d308c4b59dd708a4b9d5af02ec91df9d02e1bdf1e501dabdecab63a7dfe546d996e1218d9ff713a3fac909c1f3b304dda99102cc93eb79889d6edbf9228cab208fd714bacd0daecb06e8ef038ce101ee8775bd38d72085220bab0ad70aaf0983038101e701a5694d372321150f0b070503011312a4010201b800230101000100
      (by decide) ⟨691, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_03Block33 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1367,2,true⟩],1639,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 187 0xfa102132b02041404172a070905030201010410050f9f020300000f971d0005060193020100000f8f021a030b1413041005014b0d0c0c050200000ef11b00050601eb0100050601e90100050601dd0100050601cf0100051b01cd0219300a2303181c1301010a050ecb1000054101c10100050601b70100050601b10100050601ab0100050601a3010005060191020100000e8b0215070f1d2f010201011404180f030102020212050e89020300000e8702012600430101000100
      (by decide) ⟨819, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_03Block34 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1367,2,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_03Block33 (.nil))
      36 214 0x10f10200051d01db02420410371402040514240c010c0510d90203000010cf1800050601c70100050601bd0100050601ad0100050601a70100050601990201000010910229011e100601011206090d010118180d04060101141d00055601fb0100050601f50100050601eb0100050601e70100050601e10100050601d7020100000fd5020503150901018f1801181317070c050fd3020300000fcb02101313021b0118130201010127090d0a010112050200000fbd023f02150a140418130202010412120503170212050fbb02035200450101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_03Block35 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1367,2,true⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_03Block34 (.nil))
      36 249 0x139f0202060201012f05146e090f2f080102011005139b1700057101f5021505021204190116020908061603250404010201141700052401e90100050601e30100051e01d9020801010c170c011107110729070d010b101300051801c70100053101b3020b2403571d040d0602040a0502000012a702160401490c09022a1004040403010e0512a50203000012a30201000012933200050601f50100051f01dd02141e2113170501170218030b03080e0511db0203000011d91a00050601cf0100050601cb0100051e01c3020711140e0e0a11040102182505040201100502000011b519000506019b02010000118102010900450101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_03Block36 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,2,true⟩,⟨1367,1,true⟩],1639,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 196 0xfa1023b0a020112060b0d0a24010118141c0110050f9f020300000f991d0005060193020100000f8f0215010304140746022e0209060401010410050200000ef11f00050601eb0100050601e90100050601dd0100050601cf0100052201cd02100101010101a71005031205021815030110050ecb1700053f01c10100050601b70100050601b10100050601ab0100050601a3010005060191020100000e8b021906112004080c0b010505012a0b140110050e89020300000e8702012400430101000100
      (by decide) ⟨819, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_03Block37 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,2,true⟩,⟨1367,1,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_03Block36 (.nil))
      36 207 0x10f10200052101db020e0f022e010212061302020130110503100510d90203000010cf1c00050601c70100050601bd0100050601ad0100050601a70100050601990201000010910209043f6e0e091a011809010f0c1500055301fb0100050601f50100050601eb0100050601e70100050601e10100050601d7020100000fd5020f061f181c13190e0801011007020e050fd3020300000fcb020d180a39031a12050505070502020e050200000fbd021504072010290403180b0b0101040d01060112050fbb02034f00450101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_03Block38 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,2,true⟩,⟨1367,1,true⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_03Block37 (.nil))
      36 260 0x139f020c0d010a0e162b06012d0a02090402011005139b1700057b01f5020b0707141203062c0203041418090709101300052601e90100050601e30100052001d902190415110c012e01011816020901070403011400062001c70100053d01b30213010302011817011c0d06011719090a0204140005740112a7020301010116021818070a0403151b09070702120512a50203000012a30201000012932500050601f50100051f01dd02040a310b026e03072e02090c01030e0511db0203000011d91a00050601cf0100050601cb0100052001c302040501170218166017020b0e130509010609120502000011b51b000506019b02010000118102010900450101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_03Block39 (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,false⟩],1401,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,false⟩],1369,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_03Block18 (.cons hcut01 (.cons fangEightIntervalAt1327component_03Block8 (.cons fangEightIntervalAt1327component_03Block7 (.cons fangEightIntervalAt1327component_03Block25 (.cons fangEightIntervalAt1327component_03Block24 (.cons fangEightIntervalAt1327component_03Block28 (.nil))))))))
      34 212 0x13e5021811071613040a01080104040c0513e302031500060a0113e302000c01b40112bd02000506019701000506018d0201000012870207050101180d0b17011502011503170110030204140512852000055101fd02151d130601170e04020202250c0901060801120502000011ed1b00050601d90100050601cf0100050601cb0100050601bd0100051f01a1021e0c0c1a0a23020113011e080e010e05119f02030000118b0201000011870215040601290303191302020130090103040202010102160502000010fd02014000410101000100
      (by decide) ⟨684, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1327component_03Block40 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1361,1,true⟩],1695,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      27 2042 0xda12b9b098609aeeb999bd706ef92f0adf3038fceb3899d01efe29ed2ab7dcbebbdb5398b99cabb22a0a8f9bd0bb5b8a8bf09f881ecd309d89eb2ad03a880cef1039db4e68f01feb3c8f74c000a01b401c5eff303000901b401c0eb0200060cf0018cfbf177d0e327f0a11ffdd117f6c70f000701b401b5c102000b01b401a101001a01b401f501010000010700810ef302000da32b9d098609b0a08681c506f097c0929903908ad7ab9701f086b4b3c17ddee4cbdf3993e7f3f122a5beabf70bb794e3fd09f9c1deb909d9d9bec703a8c0ca93039df394ed01fed9f9a558000a038d01cbd89903000a07c101d5df02000601b001919377e2e927f6a31ffdd117fa950e000701b001b68302000b01b001a301001a01b001f20100050fbe01e702000dad2ba7098609b7a8a5feeb06f5aecf87d70392b88cd4f901f1bba199af7ebdc293b139beefc2ff22bfa9a8990bbfe38db30a818197b709e180fbc903ab80b2bd03a0aafec3028099eb8b4e000a08e101ecd1a903000a08e101e901000607b9018dfbbd78bd872894ad1ffdd1188c9b0f000701dd01b8cd02000b01dd01ad01001a01dd01e601020000402110030201010116021803030d0204100000000a01030302120630031202012c100902012a000d0bae01b92bb3098609bfe5b2e1ff06fbcaade1bb0395a1e6a0d501f394a3e0b37faf98e9ad39f2c5bbc322dea9d6f50bca8df2a70a8a80c29b09e9e3c4e503ae80968903a3a196f70282808d9f4a000a01db018ed3c503000901db01cae7ad03000501db018efb8979a9ab28b8b91ffdd118a1ef0f000701db01bbd902000b01db01b901001a01db01d7010100001b04010201190414110717012a061702100000001603151421120103022f010c04030105102a000b09d301bb2bb5098609c19a9fc7ed06fccefdc5e10395de8ac2cf01f3b8b9c1c97fc291f7d739fb93e4f922e3bf89af0bcbeaade50a8bc0b48109eb9ed0ff03aec091ab03a3dfc5d50282a6bdcd4a000a01ae0194a99f03000901ae01cbd1d703000601ae0190ab79bbb128bebb1ffdd118a5bd0e000701ae01bc9b02000b01ae01bb01001a01ae01d5010006048101c52bbf098609c8a2bfc5930781e68cbb9f03988bbfecb101f4eda6a7b70180a0efbfa93aa69bb48722fdaa85d10bd4b8d79b0a92ffecff09f2c68e8103b0fff9d503a697afab0283e6afb34b000a01ab01b0d5e103000901ab01cfe5a903000501ab018ffad57a95cf28dcc51ffdd118b7c30f000701ab01bee502000901ab01200dc503001a01ab01c901000503fb01c102000dcd2bc709860785f8cbccb70399fcd0f49901f5fdfdac8f0180ecd3f8d13ac8d4d9df2391ffcfb90bdbaac5930a98ffb49709f8b2bee903b2ffe6dd03a890eaa30284fff0eb49000a01a801c7ac02000a02d001c186af03000501a80190cfdd7adde728f4cd1ffdd118c5fb0f000701a801c0ed02000b01a801cd01001a01a801c001000603fb01d32bcd0986078986baf9a9039bb1bdda8701f6eabecfd10181a5bfa3cf3ae2bfd68123a1bfe6e70be0bff7cd0a9dbf89c909fce3e3b703b4bfd8c303a9cbf6bd0285f381f545000901a80126d8add704000901a801c3bdb103000601a8018fc37b93f92986d31ffdd118d0e50e000701a801c2b302000b01a801d301001a01a801b901010000000dd92bd30986078c94aaa69b039ce6aabff501f7d6fff3930181deaacecd3afcaad2a323b0fffe950be5d5aa870aa1fedefb0a8195888503b5ffcaa903ab8782d70286e692ff4c000a01ab01c5b9c903000901ab01c5f4b303000501ab0191cfa97bca8b2998d91ffdd118dbcf0f000701ab01c3f902000b01ab01d901001a01ab01b3010005049501ad02000ddf2bd90986078fa299d38d039e9b97a5e301f8c3c196d501829795f9cb3b9695cec523c0c095c30beaeadcc10aa6beb4ad0a85c6acd303b7bfbc8f03acc28ef10287d9a489018e8cabbb4e0005048201d5f2ef03000801a10105c8abb504000501a101928f8f7c809d29aadf1ffdd118e6b90f0007019e01c5bf020009019e011f0ddf03001a019e01ac010005059a010df12beb098603a2b9ddd7ad01fb8985819b0183c1d7fac53be3d6c3ab23ef80dbcd0bfaaaf3ef0ab3fdb4c30a92da9abd03bbff91c103b0f3b3bf3b000601cc018bb3a903001901cc0193cec15dc68d29e0f11986f70c000701cc01ca9102000901cc011d0df103001a01cc0199010100002e03180f0301030101090f1304010c06040101011400000030040205132a230005010101050d2f0502011208000a03cf010df72bf1098601fbf5c6a4dd0183fac3a5c33bfdc1bfcd23fec0f2fb0bffc0a6a90ab8bd89f50a978bbf8b03bdbf83a703b2aebfd901c6f7d6b979bfddff42a7f2931e9290fd4600120195018ea75dc68d29f2f71991e10daecb06b2dd03cbd714000b019801f701001a01980193010100000e8f02000dfb2bf509860184a0b5c2973c8ede92b92488ebd7ef0c82f99da50abbbcedc10a9a81d7bf03bebef9eb03b3ab9d95028599f7f379e2cfe3410005019801a8a3b5030012019801b8eb6e9ddf29fefb080007019801b9f3020011019801fb01001a0198018e010200000e8d02000dfd2bf709860184b3aed0c13c97acbbef248e818aa90c84d5d8e30abcfcdfa70a9bbce3d903befef58d03b3e9cbf30285bfadc579f488d542a7f29325adcfd3128af0cb09bcc79504a794db02cad99d0194ce8d6e9ddf2a84fd1ffdd11398970bbbc506b2dd02f49301dfa574fb35951ff31c0dfd0ad10aaf0983038101e701a5694d372321150f0b07050301130e8c0102019b00330101000100
      (by decide) ⟨847, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_03Block41 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1361,1,true⟩],1583,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_03Block40 (.nil))
      28 2508 0xcaf2aa909862084b8dfbcf1139ca2868af708dea6dfedd906b48bacd8fd02f4e29ff9f301dfd4c6afc57593f48cdb35a0a991b51ff9e5bdd30ad3a1e9f109a2c8969d0984f5fae3038bc2dcdf0381d1fea101eda884b96befa4f742a7f29323fab6fd64000901e60191bedb03000501e60183bfdf6fcc8d2599af1ffdd116a8e90f000701e601b0ed02000501e6013deb1ff3220caf07001a01e6019d010100003c131d15021e0d060b02020201030314000514010a0302021336102014071101010101011011000a14b3010cbd2ab7098620a8dac7f3a313b28391c59508e898d9b6db06bbabdb978702f8889de7c901e1d1ded7df7698c3f18135dccdb3af209dfb9ee90adfa98aa309ad87b2e7098f93d099038f82bbcd038586c5b301efb4d6fb6ce9b3955b000501b801a3918703000901b80197a78103000601b801d4cd70cab725c3bd1ffdd116c28b0e000812f401d701000601b801b11ff3220cbd06001901b801108501010000000cc12abb098620b388e5de9f13b89ef09ef908eb82b382b706bdb4fadfd302f980e6abbd01e29a8a9a8b76beb68dd535edea869b20a8a683dd0ae2e2819f09b08796b3099289e8cd039082b291038683a2ef01f081b7d76d8ca4f962000501b601aee1d303000901b60198fbd503000501b60184ff9170eec325cfc11ffdd116c9a70f000701b601b5e302000601b601c51ff3220cc106001a01b601ff01010300070397010cc72ac1098613c1c8bea5cf08efa0f9b48106c0c2ea8cc502fab5d391ab01e386cbbdcd76f7a1b8d33687d582bd20b7e69b8b0ae7f7b3d909b4c6ebe50996bb8d9b0391c2a3f70387beaf8901f0f4c8e16dc0cfcf55000501b501c09ac503000901b5019bbad303000601b501bef771a4d525e1c71ffdd116d4910e000801b501b501000601b501e31ff3210cc706001a01b501f5010005039901f302000cc92ac3098613c4d6add2c108f0d5e699ef06c1c7b9f0eb02faf1f7b3a501e3aae19ee3778a9ac6fd3690a3abf320bcfbcdc50ae9d3ef9709b686ddcb0997f699b50392829f990387fcdde701f19af98f6dd288c158000501e401c682eb03000901e4019ca4fd03000601e401d49971b6db25e7c91ffdd116d7df0e000701e401b7fb02000501e4013eed1ff3210cc907001a01e401f201020000100e1002090e0116110403010118180d0408120000000402012f15581c080e22021302020e2a00070a8601010700810000000ccd2ac7098613caf28caca508f3bfbfe5cb06c3d0d9b9b702fbeabff79901e3f38ce18f77b08ce3d136a1bffedf20c7a6b2b90aed8ce69309b986c197099aecb1e903938295dd0388f9bba301f1e7d9eb6df4faa55c000501b501d1d3b703000901b5019df9d103000501b50185fedd71dae725f3cd1ffdd116defb0f000701b501b98702000601b501811ff3210ccd06001a01b501eb01000502e701e302000cd32acd098613d49bdab2fb08f7de86979506c6dec8e6a902fd9facdd8701e4dfce84d177e8f88ecf36bbaafb8120d6e6c9e70af2a298cd09bdc696c9099f9dd6b70394c287c3038ab4c7bd01f2daeaf56ea9a4fb58000501b201e38ca903000901b201a0b8cf03000601b201bec37290f92685d31ffdd116e9e50e000701b201bad902000601b2019f1ff3210cd306001a01b201e201000602e701d52acf098613d7a9c9dfed08f992f2fd8306c7e398cacf02fddbd0ff8101e583e3e5e777fbf19cf936c3f9a4b720dbfbfca10af3fed48b09bf8688af09a0d8e2d103958282e5038af2f69b01f3819ba36ebadded54000501b501e8f4cf03000901b501a1a2f903000501b50186d3e572a2ff268bd51ffdd116edb30f000701b501bb9f02000601b501a91ff3210cd506001a01b501df01000502e701d702000cdb2ad5098613e0d397e6c308fdb1b9aecd06caf187f7c102ff90bde4ef01e5f0a589a978b4dcc7f736dde4a0d920ebbc93cf0af99486c509c3c5dde109a58a879f0396c1f4cb038cae82b501f3f4acad6eef88c342a7f29324faadc160000901b201a3e1f703000601b20193cb72d991269ddb1ffdd116f89d0e000701b201bcf102000601b201c71ff3210cdb06001a01b201d601000505e8010ce52adf098613f098c4c6fd0984b9d9abf306d08896ecff0381bdf38ed101e7a591ef977993ba8fc93788ebefe72185a78ff10b81e2affb09cb8596df09acb1c4a1039981dcf5038ee5ec8b01f5b49e936fc6a4fd55000501b60197b6ff03000901b601a7f5c903000501b60187fdf573b3af26bbe51ffdd1178aa30f000701b601bfcf02000501b6013ff91ff3210ce507001a01b601c7010100000fab02000cf92af30986148fa39e87f10992ca99a6bf06dab6b4d7fb038698dde29501ea8eebbaf37ad0f59eed37defb8e8321b8fd88b50b92ff82e709da8488db09bb80bea5039e81adc90393d5bfb701f8b481df5a000a01b601d1c9fb03000901b601b09ced03000501b60189d2c974e7eb26f7f91ffdd117aeaf0f000701b601c58b02000601b601dd1ff3210cf906001a01b601aa010200000fa302000cff2af909861498ccec8ec70996e8dfd88906ddc4a484ed0387cdcac88301eafbacdeb57b89e0c9eb37f8e68aa521c8bd9fe30b9894b5a109dec3de8d09bfb1e2f3039fc19faf039590cbd101f9a792e95a000a01ca01e382ed03000901ca01b2dbeb03000601ca0192af759dfd2789ff1ffdd117b9990e000701ca01c6dd02000501ca0140fb1ff3210cff07001a01ca01a201020000200412060e0a0444061c0e010c12000704a4010f9d02000d832afd0986149ee8cae8ab0999d2b9a3e506dfcdc3cdb90388c6938bf701ebc3d8a0e17bafd2e6bf388a82dd9121d2e884d70b9bcdac9d09e1c3c1d909c2a7fba703a0c195f303968da98d01f9f3f3c555000a01b301eed3b903000901b301b4b0bf03000601b301bcf375c2892796831ffdd117c0b50e000701b301c7e902000601b3018f1ff3210d8306001a01b3019c01000502e9010d852aff098614a1f6ba959d099b87a689d306e0d293b1df038982b7adf101ebe7ee81f77bc2cbf4e93892d186c721d7fdb7910b9da9e7db09e383b3bf09c3e387c103a18191950396cbd7eb01fa9aa3f351000901b60125f4bbdf04000901b601b59ae903000501b6018ad29575d48f279c851ffdd117c4830f000701b601c8af02000501b60141991ff3210d8507001901b6010f99010100000efb02000d9d2b97098614c79cf2aff509ac81bfcffb06ed89d0e5a7038ed5eac5a901ef99f38fff7da5f9a0e138f9fcf7cf2295fe94c90bb1ffb1c309f582898709d5a899f903a780d8ad039cb888d301fde6e89b018e8cabbb42a7f29326ba9fa7128af0cb09bcc79505bf96e102cad99d018cd1ad77acd727e49d1ffdd117efab0daecb06b2dd03b4bd01dfa574fb35951ff3210d9d0ad10aaf0983038101e701a5694d372321150f0b07050301130efa010201ba00350101000100
      (by decide) ⟨791, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_03Block42 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1361,1,true⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_03Block41 (.nil))
      27 2248 0x107008111d902000bd129cb09861e90faa2ab8f128a9694cd89089bf2e6baa70683b286ef8302ded0f7be8d01d2b0c7d8bb6e99b7eba5328bc7f6cb1e86f7faad0a82a7fe8f08dc8db1e308c09cbd9d02f484bba102eadee9df01df9ca3c765bbb38963000501b701e9918303000901b701eab9a502cad99d7bd8a16e9ddf22fed11ffdd114ff9709c5b906b2dd0397931f000601b701951ff3220bd106001a01b701d8010006038501d529cf09861e9ba8c0968b1290b1f3a6ed089edcc086830685bba6b7cf02dfc9c0828101d2f8f39ae76ebfaa87f9329ce4c9b71e91a2dfa10a85e0f58b08df8d95af08c392d5d102f584b1e502ebdbc79b01dfe984a365dea4ed42a7f29321f4e1cf62000901ce01ec8df903000501ce0182e56e9ddf238ad51ffdd11586b309c8dd06b2dd03989f17000601ce01a91ff3220bd506001a01ce01cf010100001a03040219080f312c02190211000809830111c302000bdb29d509861eaaedecf6c51299dbc1adc308a2fb86b7cd0688c995e4c102e0feace7ef01d3e5b4bea96ef895b2f732b6cfc5d91ea0e2f6cf0a8af6a7c508e3cceae108c7c3fa9f02f6c4a3cb02ed96d3b501e0dc95ad6692cfc35f000501b701869ac103000901b701eeccf702cad99d7cc2cb6e9ddf239cdb1ffdd115919d09cdd306b2dd0399f11f000501b7013ac71ff3220bdb07001a01b701c20100050abe010be729e109861ec9f8c6b7b912acaeddbaef08abb8939ae1068ee4f4bea502e3e886b3cb01d5beb785ad6fe9ec88f332eaa5be9d1ebfe3a5ab0a95a18cb908eccc95c508d0a6c3bb02f9c4879702f08cebe901e2c2b7c166fba4ef5b000501ba01a98ca503000901ba01f3caf302cad99d7dc2976e9ddf23c0e71ffdd115a6f109d7bf06b2dd039d951f000601ba01831ff3220be706001a01ba01a701010000118f02000bf329ed09861ee9839ff8ad12bf81f9c89b08b3f59ffdf5069580d3988902e6d1dfffa701d797b9ccb170dbc2deef339dfbb6e11edee3d4870a9fcbf1ad08f5cbc0a908d9898cd702fcc3eae302f383849d01e4a8d9d567e3fa9b64000501ba01cbfe8903000901ba01f8c8ef02cad99d7ec1e36e9ddf23e4f31ffdd115bcc509e1ab06b2dd03a0b91f000601ba01bf1ff3220bf306001901ba01118e02000501ba01ff02000bfb29f509861efddfdbcea512cbb9b6fbe308b9c8d395ad06999392a9a102e8c2f1878f01d8a890d18971a7a7989733c0b4dcb91ef3b99def0aa6bddfa508fbcb87c108def5bdbf02fec3d7eb02f4fcbf9501e5c29b8d68a9dde342a7f29322e39fa166000801ba0104fbf29702cad99d7f96eb6e9ddf23fcfb1ffdd115cafd09e7f306b2dd03a2d120000501bb013be71ff3220bfb07001a01bb01fe01000501bb01e702000c872a8109861f9ceab58f9912de8cd3898f08c285dff8c1069faef1838502ebaccad2eb01da8193988d7298fdee9333f48ad4fd1f92b9cccb0ab0e8c4990984cab2a508e7d886db0381c3bbb702f7f2d7c901e7a8bda16992b38f5e000501bb0186918503000901bb0180f09303000601bb0196b76e9ddf24a1871ffdd115e0d109f1df06b2dd03a5f517000601bb01a31ff3220c8706001a01bb01e601000507e301db02000c8d2a8709861facafe1efd312e7b6a18fe508c6a4a6aa8b06a2bce0aff702ece1b7b8d901daedd4bbcf72d1e99991348df5d19f1fa1f9e3f90ab5fdf6d309898a87d708ec89aba9038383ad9d02f9ade3e301e89bceab69c6dde55e000501e20197c9f703000901e20183af9103000501e20180d69d6e9ddf24b38d1ffdd115ebbb09f6d506b2dd03a7c718000601e201c11ff3220c8d06001a01e201da010200001d1848350b06010108020c0218021502100000000a07310c06241816021305010c26000a07c0010c912a8b09861fb6ddffdacf12edd1ffe9c908c98dfff5e706a4c5fff8c302edd9fffccd01dbb5fffdfb72f7dbb5e5349f92a48b1faca4c8ed0ab9b6edcf098c89eba308eeffc3dd038483a3e102faaac19f01e8e8af8769e9cfc95b000501bb01a39ac303000901bb018583e503000601bb0180e16e9ddf24bf911ffdd115f2d709f9f906b2dd03a8d317000601bb01d51ff3220c9106001a01bb01d30101000010c902000c972a9109861fc6a3acbb8912f6fbcdf09f08cdacc6a7b106a7d3efa5b502ef8eece2bb01dca2c1a1bd73b0c6e0e334b8fda0ad1fbbe4e09b0abecca0890990c9c0d508f3b0e8ab0385c395c702fbe5cdb901e9dbc0916a9dfa9f64000501b801b4d3b503000901b80187c2e303000501b80181c0c76e9ddf24d1971ffdd115fdc10f000701b801aaa502000501b8013cf31ff3220c9707001a01b801c801000504c6010c9f2a9909861fdaffe891811383b38ba3e708d2fff9bee906abe6aeb6cd02f0fffdeaa301ddb398a69573fcab9a8b34dbb6c6851fd0baaa830ac5be8e810996c987ed08f99d99930387c382cf02fddf88b101eaf581c96ae3dde75b000501d301cbf4cd03000901d3018aec8b03000601d30195cf6ebbdd24e99f1ffdd1168bf90e000701d301acbd02000601d3019b1ff3220c9f06001a01d301b901010000060201010304110201481848600612011016000702fb0110b302000ca32a9d09861fe5ae85fbfd1389cee9fdcb08d5e9d38ac506adefcdff9902f1f8c6ae9701ddfbc3e8c174a29db6df34ecd398f11fdae58ef70ac8f784fd0999c8ebb908fc93b1c70388c2f99302fedbe5ed01ebc1e2a56b86cfcb5f000501bb01d7c59903000901bb018cc0df03000501bb0182c0936edfe924f5a31ffdd11693950f000701bb01adc902000601bb01af1ff3220ca306001a01bb01b20102000010a502000cab2aa509861ffa8ac1d1f5139686a7b19308dbbd86a1fd06b2828d90b102f3e9d7b5ff01df8c9aed9974ee81f087358f8cbec91fefbad8df0acfe8f2f5099fc8b2d10981ffe2af038ac2e69b0380d5a0e501ecdba3dd6bccb39342a7f29323eee6b1128af0cb09bcc795058fea8702cad99d0183959b6fa881258dab1ffdd116a1cd0daecb06b2dd03afe101dfa574fb3dd71ff3220cab0ad10aaf0983038101e701a5694d372321150f0b070503011310a4010201be00350101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_03Block43 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1361,1,true⟩],1409,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_03Block42 (.nil))
      29 2503 0x13af02000b8128fb09861cc1ddcdcfdf118debaec9b90c9c95eab4bb07e3b0e6cff705d9f98fc39302cbe5cceffd01c789e1a9cb68a3cbae952fb38afddb1cb8a0989d09bdb5b2df08a091e9f30885e0d58d02e085f8d102d7a09caf01d39d95976100060ad801b4b1dd2080c5931399f6a50a87bdfb0683d09902df90f37585d1728faf63aa83218e811ffdd113eee70983e906cfcd0381a301e79574fb37851ff3240b813e001a01d801ae010200000e07032706021205021601012f031614000912b501138502000b8f298909861ce5ffb6869111a3ccba83d70cabdb9794f507eda2e098f905e199be819d02cf8bcaddd301c986f9d1e569a89b92bb2fefaf9fd51cdcb5f9b309c9bcd39108aad186bd088ffeaac302e3c5d7bf02dad4e3c101d5a9e7d960fbddd745aac78d20a99f9d12f4aad571000501c001cf84bb03000501c0019abf6e9ddf21b88f1ffdd11488890daecb06d88303858d01e9bb74fb37cb1ff3230b8f23001901c00113840102000012f902000b93298d09861cf0add3f18d11a9e898ddbb0cb093c8c2e107f08cb9e4d505e3a2ddc9e902d08493a1c701c9cfa5949169ce8daf8f3080cbf2c11ce6e0dea709ccf5ca8d08add0ea890892f4c2f702e4c5ce8302dbd1c0fd01d5f6c8b5619ecfbb45c3c09920b4efe912fb91c177000501bd01d0d98f03000501bd01c5836e9ddf21c4931ffdd1148fa50daecb06dab703869901ea8f74fb37df1ff3230b9323001a01bd01f801000607bd0195298f09861cf5c4e2e6cb11acf6888aad0cb2afe199d707f1c1a6cac305e4a7adae8f02d0c0b7c3c101c9f3baf5a769e186bdb930899a9bf71cebf690e109ced285cb08af90dbef0894afcf9102e585c9a502dc8fefdb01d69cf8e361b088ad45cffcdf20bad88f12fec4f76c000501bd01d1c3b902cad99d76daa56e9ddf21ca951ffdd11492f30daecb06dbd10386df01eab974fb37e91ff3230b952b001a01bd01f30100060adb0199299309861cfff380d1c711b391e6e4910cb6e892c7c307f4ab80969f05e6b0ccf6db02d1b98087b501cabbe6b7d36a86f8da8d309ab6eee31cf6a0f5d509d28afcc708b290bfbb0897a5e7c502e685bfe902dd8ccd9701d6e9d9bf61d2fa9145e8f5eb20c6a8db1385abe36c000501c101d3988d03000501c10184e96e9ddf21d6991ffdd1149a8f0daecb06de850387eb01eb8d74fb37fd1ff3230b9923001a01c101e701000a01c1019f299909861d8fb8adb28111bcbbb4eae70cbdbcdccca507f8c9c6c7e905e9bebca3cd02d2edeceda301cba8a7db956abfe4858b30b4a1eb851d85e18d8309d7a0af8108b6d094ed089bd78c9302e7c5b1cf02dec7d9b101d7dceac96287a4e7468eabbd20d7e1cd138fc6856c000501c101d5d78b02cad99d77c4cf6e9ddf21e89f1ffdd114a4f90daecb06e1d30389bd01ec8b74fb389b1ff3230b9f2b001a01c101d7010008099401000ba729a109861da494e987f911c8f2f29eaf0cc6adbfa7fd07fe9cf9dfa105edd0fbb4e502d4defdf58b01ccb8fedfed6b8bc8beb330d6db90dd1d9ab6d6eb09de929cf908bccfdc8508a1c3bcfb02e9c59ed702e0c194a901d8f6ac8162cd88af46c09dd520ef82e5139d93dd6e000501c101d980b303000501c10199d76e9ddf2280a71ffdd114b3b10daecb06e6bb038bd501edb374fb38c31ff3230ba723001a01c101c10101000012b702000bab29a509861daec386f2f511cf8ed0f8930ccae5f0d5e9088186d3aafd05efda9afdb102d5d7c6b8ff01cd81aaa2996bb1badb8730e7f7e3c91da4e1bbdf09e1cb93f508bfcfbfd108a4b9d5af02eac5959b02e1bdf1e501d9c38cdd66000601be01d996e120fad3b113a3fac90b000501be01dad58703000501be01c49b66a581228cab1ffdd114bacd09a6a306b2dd038ce117000601be01d71ff3230bab06001a01be01b601020000000bad29a709861db3da95e8b311d29cc0a5850ccd8289acdf0882bbc090eb05f0deeae1d702d693eadaf901cda5c083af6bc4b3e9b130f0c68cff1da9f6ee9909e3a7cfb308c18fb1b708a5f4e1c902eb8590bd02e1fca0c301d9e9bd8b63000501ce0146e5d3a72180bbd713a7adff0c000501ce01dbbfb102cad99d78d9bd66b7872292ad1ffdd114be9b09a7f506b2dd038da71f000601ce01e11ff3230bad06001a01ce01b101000501ce01012d7e130103101d1b01010c0c000b01d001b329ad09861dc39fc2c8ed11dbc68eabdb0886da86c2b505f3ecda8ec902d7c8d7c0e701ce9281a6f16bfd9f94af318ab189a11db9b785c709e8bd81ed08c5cf86e908aaa6869702ecc582a302e3b7acdd01dadcce95018e8cabbb478b88f92191f4c913b1c8a167000501cf01ddfeaf02cad99d7999a366ed9922a4b31ffdd114c98509aceb06b2dd038ef91f000501cf0138ff1ff3220bb307001a01cf01a1010005038601140413040a090316021b1602190e0e000b04d601bf29b909861de2aa9c89e111ee99aab987088f9793a5c905fa88b8e8ad02dab2b18cc301cfeb83edf56ceef5eaab31be8781e51dd8b7b4a309f2e7e6e108ceceb1cd08b388cfb302efc4e5ef02e6adc59101dcc2f0a9649eb3875a000501b701b4e6ad03000901b701e2fcab02cad99d7a98ef67d9bd22c8bf1ffdd114ded909b6d706b2dd03929d1f000601b701bb1ff3220bbf06001901b701128302000504d6010bc929c309861dfc9de6d59711fdded799c108969fb3a2ef05ff9fc7ddeb02dcdfe6b6a501d19ff0d3e36dcdd3b1fd31e98ed0f31df2a2b0c509fbb6909708d68deacb08bab08cb502f284ce9902e8e5aee701de82e28f64f5cfc15b000501be01d1efeb03000a01be018ffd02000501be0183996e9ddf22e6c91ffdd114f0df09bef106b2dd0394fb17000601be01ed1ff3220bc906001a01be01eb010100000107008111e702000bcb29c509861e81b4f5cad51280ecc6c6b30897d4a088dd0680a497c29102dd9c8ad89f01d1c486b4f96de0ccc0a731f1dcfaa91df7b7e2ff09fd92cbd508d7cddcb108bbeb98cf02f2c4c9bb02e9a3ddc501dea992bd658788b368000501e101d7d89103000901e101e7faa703000501e10198bb6e9ddf22eccb1ffdd114f4ad09c0c306b2dd0395c117000501e10139f71ff3220bcb07001a01e101e601020000025705010c070812050e0b010c0000006f01082d02012d0201180a0a041701011026000a01be010bcf29c909861e8be393b5d1128788a5a097089abdf9d4b90682adb78add02de94d39c9301d28cb1f7a56e86bedcfb3282f9cd951e81e2c7f30a80cbc2d108dacdbffd08bee1b18302f3c4bfff02eaa0bb8101def5f39965a9fa9742a7f29321e3a8dd128af0cb09bcc79504e9cefb02cad99d7bc2ff6e9ddf22f8cf1ffdd114fbc909c3e706b2dd0396cd01dfa574fb3a8b1ff3220bcf0ad10aaf0983038101e701a5694d372321150f0b070503011311dd010101b400310101000100
      (by decide) ⟨704, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_03Block44 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1361,2,true⟩],1657,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 219 0xfad0200050601a5020100000f9f0239081b083f0216051c1202010c050f9d020300000f1d0006018501fd0100050601f70100052101f5020806270a18300c0b010603080202030110050ef3020300000ee91c00053a01d902040d072709100812030228050404090308011400061a01d7021206011401132a08050101180f1602060202121500054001cb0100050601c30100050601bb0100050601b50100050601af01000506019b010005220195021a0119142d01010201010118130809050302010214050200000e91020100000e8f02012500430101000100
      (by decide) ⟨828, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_03Block45 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1361,2,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_03Block44 (.nil))
      36 214 0x11810200050601e90100050601dd0100051c01d50206030112061107121b3304090b010e1100054f01cb0100050601bb0100052301b5020f0204031812041304031503161319050101120510b30203000010a71e000506019f020100001089021a03050101260a0414130202011429080301120502000010812100050601f70100050601f50100053501ef0219012d03110403090804032905020413010112050fed020b08061534090a030129080c0109010210050400000fe53000050601e10100050601d9020100000fc902010900470101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_03Block46 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1361,2,true⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_03Block45 (.nil))
      36 262 0x13b1020100001387021d372706022e0201020f040102010e0513851b00052d01fd0100050601f70100050601eb0100053c01db0215181a2a04030821060d050302010101100512d91600051b01c5021a040201030e0a18131d170118160102100512c31600052701b90100050601b50201000012a5020a0b05010118170f0a18151b0c020a01100512a302030000128702040201220d01210a02032e0101190e0512853500054d01ef0100050601e90100052001e10229071811050228081816020d020204020101120502000011db1b00050601d30100052101c5020e03021b02181804261c020e03060101100511c30203000011ab02010000119102012400450101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_03Block47 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,2,true⟩,⟨1361,1,true⟩],1657,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 223 0xfad0200050601a5020100000f9f02150406240c0c010c110501351002010210050f9d020300000f9d2200050601fd0100050601f70100052101f50204071813011c070a0403182b0202010110050ef3020300000ee91c00053a01d902063710080b0b0101180b0a020703030903011400061a01d7020b0a0101010c222d0202011c0d1007050202121500054001cb0100050601c30100050601bb0100050601b50100050601af01000506019b010005220195021b16070c0c04210301030201011818030909020214050200000e91020100000e8f02012500430101000100
      (by decide) ⟨828, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1327component_03Block48 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,2,true⟩,⟨1361,1,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_03Block47 (.nil))
      36 213 0x11810200050601e90100050601dd0100052201d502130501010a0e12062c0301300907010202020101141700054901cb0100050601bd0100051f01b5020407182516070317042a010203010e0510b30203000010a71a000506019f02010000108902040502181602110316062907090c0301100502000010811f00050601f70100050601f50100053401ef020b030a02081c0a0c02130202310c0702030112050fed02031902019a0d01180b0708070705040e050400000fe52f00050601e10100050601d9020100000fc902010900470101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_03Block49 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,2,true⟩,⟨1361,1,true⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_03Block48 (.nil))
      36 260 0x13b3020100001387024701100803032f04090b01010c0513851900052901fd0100050601f70100050601eb0100053601db020c0e041a2b031702010a26190c0512d91200051901c50267281603111c02011818150102010e0512c31400052701b90100050601b50201000012a5020a0704030a2314181f17010c09020101100512a3020300001287021506010a0c1a1102050d0404020118150d0c0201140512853b00054d01ef0100050601e90100052001e1020718161a0d04010303110714040901020904120502000011db1b00050601d30100052101c5026b060105010f090a0e1817012f010a0f100511c30203000011ab02010000119102012400450101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_03Block50 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,false⟩,⟨1361,1,false⟩],1363,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_03Block43 (.cons fangEightIntervalAt1327component_03Block46 (.cons fangEightIntervalAt1327component_03Block49 (.nil))))
      12 861 0x14bf0202040717014203020f0a48063a1907021502121600083901ab0100193901085101bf02153403181e0b070b0b0416010c0514bd0203000014a902010000148d0201000013d1020126001206cd01090b031702182f011617050d040201031011000706aa0114bd02000ad728d109861bd4f894acc910ccc88c9adf0bedc5e4938d07c5daf9f4f105c4988488f503f9eccc86af02c1f3d3a6fb02afc19483e901c19298b0fd6595dc81a32dfe9e97ed1bcbdef4db09999fd1c90880d4949507e787d4eb02d5c6dc8702cd82c6f901ccf79dd15d93a4df44a7df9b1f86b6f512d0d49309e18dcd04b7e3a302d4d59571c7876edbf960af85208fd71ffdd113a38108e1af06b6ab02f5e501e0a3728535b31f8d260ad701b0001a01c901bc01000501c901a702000add28d709861be4bdc18d8310d5f1daa1b50bf49aae97ef07c9f9c0a6bb05c7a5f3b5e703fc88e4dda502c3a8c08ce901c1fed9d4bf65cec7aca12e9889948f1bdb9f8c89099eb58483088593e9c707ebb8f9b902d786cded02cebdd39301cdeaaedb5dc7cfb544ce8fc91f97efe712db8ff109e6cbaf04baa2a102d694c77286ed6f9a9360e59720a1dd1ffdd113adeb08e6a506b9f902f7b701e1a1728535d11f8d250add01a9001a01c901a601020000148b02000ae528df09861bf999fce2fb10e2a997d4fd0bfd8b90f3c707cfccf3bdf305cbb8b2c6ff03ff83dafbed02c599d194d101c38fb0d997669aabe5c92ebac2b9e71beff4d5f109a5a6f1fb088b93b0df07f1a5aaa102d986baf502d0b78e8b01cf83f0935e8db2fd4581a5b11faf90ff12e98a9909edf3870180000501c401d893df72dbf56fed8b61adaf20b9e51ffdd113bca308eced06bee102f9cf01e2c9728535f91f8d250ae52a001901c401148a0102000013cf02000af728f109861ca7ea8384a910fea681e8ff0c9188ef81ed07dca8c6d2d105d4e280cdd502c9b897c69b01c5d4f4c3dd67c4ede6c32f8883aecd1c9eb59bfb09b4e789a90898d2b0f507feb9988b02ddc690a702d4e8b2d901d1dda3b1018e8cabbb45f4b6bb1fe3bbd51388bdb309feacad0683d09902dcd1f5749ba771a7d962cfe520eff71ffdd113dce108fbcf06c9cb02fec501e5c374fb36d31f8d240af70ad10aaf0983038101e701a5694d372321150f0b070503011313ce010201c800170101000100
      (by decide) ⟨681, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_03Block51 (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,false⟩],1401,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,false⟩],1329,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_03Block50 (.cons (fangEightIntervalAt1327component_03Block39 hcut01) (.cons fangEightIntervalAt1327component_03Block32 (.cons fangEightIntervalAt1327component_03Block35 (.cons fangEightIntervalAt1327component_03Block38 (.nil))))))
      15 624 0x1495021208040218110105010a1f040101011204240e011418000a5c01060b0c170219110612040102180a07010502120513f702150110080645031101050121040103081028000d54010a6c0195021a07011a15151c01160101190f020701100514930203000013f9020a14340b0402040c271206010c0513f702081406182905020e081a0d0107040e0504000013bd0244000f03f90115290703270411021e01031404010e0f0009028f01149102000add28dd09861bf494b2fff510dfa5ebb3930bfaf6bab6e907ce9ceafffd05cab7a3e6b103fea7be92a302c4def8ffff01c2ec95b3996687f2ea872eb291a4c91beaf0e2df09a3d0a0f50889d8c8d107ebb8f9b902d8c8989b02cebdd39301cedec1dd5dfcb59344f4eb9f1fa9bcb112e5d7b709ec8fa904bce48702d7d5d172c79b6f9a9360e59720a1dd208fd713adeb08e6a506b9f902f7b701e1a1728535d11f8d250add01aa0019028c011490010200001009011305172a04031716030d0601030101120000004f0302120620270a0b050a2700071c01100604130517010e080d080201010130140202011415000a01cd010ae528e509861c88fcc7b7bd10ebe4aaee8b0c83ec9eced107d3f3b6b28505cecc8ea4d90481a48a9a9b02c6d19290d701c3fdbe8a8166d482859f2ed4de82b11bffd281b709aac680bd088fdbc0f907f1a5aaa102dac995d302d0b78e8b01cff8d9e55ec2c08b45a89df71fc0ead912f3d9cf09f3bb91068783cf02d9d5f9739cd36fed8b61adaf20b9e5208fd713bca308eced06bee102f9cf01e2c9728535f91f8d250ae50ad70aaf0983038101e701a5694d372321150f0b070503011313f5010101c300150101000100
      (by decide) ⟨664, rfl⟩ (by decide +kernel)
end

theorem fangEightIntervalAt1327component_03_closed (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,false⟩],1401,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,false⟩],1329,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  (fangEightIntervalAt1327component_03Block51 hcut01)

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
  change (rawFangClosedBelow [(3, 1, true), (5, 1, true), (7, 1, true), (11, 1, true), (1327, 1, false)] 1401 3 (10 ^ 21)) → rawFangClosedBelow [(3, 1, true), (5, 1, true), (7, 1, true), (11, 1, true), (1327, 1, false)] 1329 3 (10 ^ 21)
  intro hcuts
  have hcut01 := box_closedBelow_iff_raw.mpr hcuts
  exact box_closedBelow_iff_raw.mp (fangEightIntervalAt1327component_03_closed hcut01)
