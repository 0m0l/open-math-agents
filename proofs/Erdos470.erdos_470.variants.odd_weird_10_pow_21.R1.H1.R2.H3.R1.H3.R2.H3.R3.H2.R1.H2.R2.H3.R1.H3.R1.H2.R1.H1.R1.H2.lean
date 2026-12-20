import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H3_R1_H2_R1_H1_R1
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
  private theorem fangEightIntervalAt1373component_01Block0 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,false⟩,⟨1583,1,false⟩],1585,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      14 584 0x952010207300d0b0b020301050101200907090d0101011415000d4e0115060524080f091208000502a401181503090707021405020a00114f01db0100051e01d7021701110718240702180201090f0d0a0210050200000cd1021a000603a2011f0203540b01180f020c060103020e000703b801050202000701010b01d801bd2cc30986028fc5a3c693018e9e98dbcd40d3c5b5a326e5a9d3950cf78df1870af0a8be9909b7ceaffb03d08dbfb30392c4e5a90296bba68501acc286ed5ce98cd72a98bff919a8a6af0da1a6b107a8e89f03cef399019aa6b30185eaa970cab725c3bd2599af16c28b0a9e8506b9f903b4d773000601d801b120971e0cbd06001a01d801d90101000002050103010218250b015e080f02012b0c1212000000711c0005028b011918180f01030401131c0107050601020202180014000a028001c12cc7098602909caae2cf018ecbe5d29140e8a2c89f26f1e1c4f90cfba0c1d30af3e6eecd09bad1c4d703d1a2a4ef0393c5ec9d029794c9a901acf9aeb15d86ede32aa683ad19b0b59b0da5c6c507ab94cb03d087cd019ad7ef0186959d70eec325cfc12599af16c9a70aa1a906b9f903b5e301e1a175ff3ec520971e0cc10caf0add0983038101e701a5694d372321150f0b07050301130cd5010100000ccf02220f4f021e03050404040a050ccd02010e120905520105200803010c05040000030105010202010101011418020e010c6015020a26011801180000001a0203030119300b010402010201010113041103110a01021801f600090d010ccd02010400130101000100
      (by decide) ⟨792, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_01Block1 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,false⟩,⟨1579,1,false⟩],1581,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      15 770 0x1544011504060115020130171115040707020807011213001d4601ef0100050601df0100050601db020100000cd5020224201204020101020230010b0205010202010114050200000cd3020125000a01010b04b001ed02000caf2cb1098607d8b6f5ebbd03bfbbefdfb3028cbdc38685018cd0fec69b3ff6a29ff526adae93930ce4ba86b10ae0cfe4af09ad83a7b903caeff6e5038f818d930293a9c7a301ab80bcbf5be397e129dbd0cf1983e3c90d8e95d707a0cd8503c9d7af0198c7e50184d4936fcc8d2599af258dab16a8e90a92c706b9f903b0ed0183000501a3013deb2097200caf07001a01a301ec010200000cdf02000cbd2cbf0986028eedb9e39f018df09895c140bed0e6ef26d8e3d7a90cf2f6c7e30aece694bd09b7ceaffb03cef7b1bf0392c4e5a90295e19dd901acc286ed5ccb89f32a8aed9d19a08eab0d9d81b507a8e89f03cdddbd0199f4bf0185eaa970cab725c3bd258dab16c28b0a9e8506b9f903b4d77d000601a701b120971e0cbd06001a01a701de01020000010700810cdb02000cc12cc30986028fc4a4ebcb018e9dd6ac9540d3a79fdb26e597c69d0cf787ecdf0af0a3b4c109bad1c4d703d08be6eb0393c5ec9d0296baa48d01acf9aeb15ce8e1af2a98aca119a89ac70da1a09907ab94cb03cef1c1019aa5eb0186959d70eec325cfc1258dab16c9a70aa1a906b9f903b5e30181000601d001c520971e0cc106001a01d001da0102000014011b130203091b07020218190b02040301010101011600000001010b0e0612181201020101010c240d06061232000a01bc010cc72cc90986018ee1f3ce9340f2a8f4fd26f7e5accb0cfda1e4990af5bfa4c709bf96a3e103d1eab6ed039587b6cb0297bfeddb01adcca9d75d95a4c92aaccae719b4acf10da7ceaf07aed78d03d0cfc7019aefed0186d5cb71a4d525e1c7258dab16d4910aa69f06b9f903b7b501e1a175ff3ee320971d0cc70cab0add0983038101e701a5694d372321150f0b07050301130cd3010100000cd1021512110507040b01010101210a01020410050ccd020301b200170101000100
      (by decide) ⟨790, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_01Block2 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,true⟩,⟨1571,1,false⟩],1573,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      16 1007 0xcfb0200050601f702020005039301050601e30100050601dd0100050601db0201030005088b010101001c08b1010cfb02000cab2ca5098607d0fbdc8fd903bc89d8b5d7028ab981ed81018bc8c4829f3fb89ef5b1268892c6b70cd88697bd0ad69884a309aa8092dd03c7b2d6e1038e80869f02919eb48701aac994fb5b8a91ad29b393c318ebbef50d81b9ab079ea0d903c69ba30197b3e10184a99f6fa881258dab24f5a316a1cd0a8fa306b9f903afe10184000601ac01d72097200cab06001a01ac01fa01020000000caf2ca9098607d3b8c0f08503bd99d7d5eb028b8fb4cd8d018bf5e4d9933fcce7f9fd2694beafcb0cdc94e5990ad9d383c709ad83a7b903c8c6abed038f818d930291f780db01ab80bcbf5ba7d5c929c0c9e718f3c5f10d85d5af07a0cd8503c7aec70197e4ed0184d4936fcc8d2599af24f5a316a8e90a92c706b9f903b0ed0186000501a9013deb2097200caf07001a01a901f5010100000ce702000cbd2cb7098603c191d586b1028dbde69db7018d949789a94094e7ca8726bfd7dfd10ceac7f59b0ae5e1c18509b7ceaffb03cccb95d70392c4e5a90294ad8d8101acc286ed5c8f84ab29efc7e5198fdea30d94b7bd07a8e89f03cbb285019990d70185eaa970cab725c3bd24f5a316c28b0a9e8506b9f903b4d70183000601a301b120971f0cbd06001a01a301e601000501a301e302000cc12cbb0986028e9498fdc3018dc1b7e09d40a9b0ced326cc83c8e50ceed6c2f70ae99cc0a909bad1c4d703cddeeae30393c5ec9d029585d9d501acf9aeb15cacc8c729fcfe891997e59f0d98d3c107ab94cb03ccc5a90199c1e30186959d70eec325cfc124f5a316c9a70aa1a906b9f903b5e377000601a301c520971e0cc106001a01a301e201000502c401dd02000cc72cc10986028f95e58dd5018e85a8e2cb40c89e95c526dec5a6c30cf4ecb7c10aeeb4ff9f09bf96a3e103cfbcaab5039587b6cb02968accd301adcca9d75cd8eef12a918fbf19a3efd90d9efdc707aed78d03cea29f019a8bb50186d5cb71a4d525e1c724f5a316d4910aa69f71000501a101b501000601a101e320971e0cc706001a01a101dc01020000010700810cdb02000cc92cc30986018e9bf98e8540d2c2d7eb26e4db9b8d0cf6f3deaf0af092bef109c0d7ee8f03d08694fb0395c7fa850296b6f2fd01ade7fdb95ce7d0ff2a97ead119a7f3970da18bc907afeda303ceebf1019aa3fb0186eb8571b6db25e7c924f5a316d7df0aa7f106b9f903b7fb01e1a175ff3eed20971d0cc90ca30add0983038101e701a5694d372321150f0b07050301130cda010200000cd7020d1e05180502010808100d040c050cd5020f08190810040201110e01010302040810050cd3020501d0001d0101000100
      (by decide) ⟨786, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_01Block3 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,true⟩,⟨1567,1,false⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      18 1283 0xd890200050601ff0100050601fb0100050601ed0100050601e90201030005078d010101000508aa010100000cdb0201000800200ae7010ca32c99098607c9c5adeed503b8d9dad59b0288b5e9ccdd018ac0e1fdc33efac3e7cd25e38f8afb0ccbdaaea90acbe786b709a3f9e9a503c3f7d7bd038bfdf8b7028f94ce8b01a9dac5f35ab1c4d9298af0d718d3aa810cf4e59f0799c88103c2e1b70196a0bd0183d3b76edfe924f5a324e99f1693950a88db06b9f903adc90180000601b301af2097200ca306001901b3010d87010104000707f701ff02000cab2ca1098607cebda8f18d03baf8fba7e30289e296e4d5018b9b85ebcb3fa3c8bcc525fbded7c30cd3f4f2c10ad2dae49f09aa8092dd03c69ea1b5038e80869f0290c5add301aac994fb5aecb9f129a5d4bf18e3b2d90cfd9ac7079ea0d903c5879f019782b50184a99f6fa881258dab24e99f16a1cd0a8fa306b9f903afe10183000601af01d72097200cab06001a01af01fe01000503fe01fb02000caf2ca5098607d0f9a6b2a903bc88cbd187028ab8adb0d1018bc897e2cf3fb88ae781268886bde70cd88294cd0ad694d39309ad83a7b903c7b1c6b1038f818d9302919dddb701ab80bcbf5b89f4bd29b386b318ebb7850d81b59b07a0cd8503c69a930197b3b10184d4936fcc8d2599af24e99f16a8e90a92c706b9f903b0ed0183000501a6013deb2097200caf07001a01a601fa01020000000cbd2cb3098603bfffa4e1c5028ce5fcbac3018ce696c39d3ffff2fbd326b391e3e50ce6b0cbf70ae29f97a909b7ceaffb03cbb587e30392c4e5a90293d384d501acc286ed5bf181c729e1f5891987c69f0d9092c107a8e89f03ca9ca90198dee30185eaa970cab725c3bd24e99f16c28b0a9e8506b9f903b4d70180000601a901b120971f0cbd06001a01a901eb010100000ce702000cc12cb7098603c18ef58ae9028dbc9386bf018d93a8baa14094b5a68f26bfb9ca890ceabdee830ae5d9869d09bad1c4d703ccc8acdf0393c5ec9d0294abb4b901acf9aeb15c8ebc9329efa6fd198fcacb0d94ad9507ab94cb03cbaf9d01998fdf0186959d70eec325cfc124e99f16c9a70aa1a906b9f903b5e30183000601a301c520971f0cc106001a01a301e601000501a301e102000cc72cbd0986028ebdb4f8b9018dd783ace740b398e5e926d1f5a3bf0cf0d1e1950aeaefeccb09bf96a3e103cea5a499039587b6cb0295affc8f01adcca9d75cbad4852a83b1eb199bd18d0d9ad59307aed78d03cd8bcb0199d9990186d5cb71a4d525e1c724e99f16d4910aa69f71000501a301b501000601a301e320971e0cc706001a01a301e0010200000cdf02000cc92cbf0986028ee8c09eb7018dedcca8a940bdb9fb8726d88996d10cf2d8b29b0aeccce48509c0d7ee8f03ceeef6d70395c7fa850295dc948101ade7fdb95cc9b1ab2a8a8ae5199fd3a30d9ce2bd07afeda303cdd5850199f1d70186eb8571b6db25e7c924e99f16d7df0aa7f106b9f903b7fb7d000501a1013eed20971e0cc907001a01a101de01000801a1010cdb02000ccd2cc30986018e9ade9fad40d1fca5c326e4b0fcf50cf6e5d4a70af086d2f909c3db82eb03d0829bd30396c980f90296b4c3e501ae9fa4fd5ce6ebf72a97bcd919a7d7cf0da0fd9107b299cf03cee7f9019aa2d3018795f971dae725f3cd24e99f16defb0aab9506b9f903b98701e1a175ff3f8120971d0ccd0c9f0add0983038101e701a5694d372321150f0b07050301130cda010200000107008101a1001f0101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_01Block4 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,false⟩],1569,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1373component_01Block1 (.cons fangEightIntervalAt1373component_01Block0 (.cons fangEightIntervalAt1373component_01Block2 (.nil))))
      18 163 0xcfb0200050601f70100050601e90100050601e30100050601dd0100050601db020100000cd707001a019401091a01010928110672050101290c020e040e05021100075801c90213020501190c170d1503210c0311060210050215000639011b020101020101012d020d0c110402011829030103011600000002020201020223090301010a0c010172030101012e011901183300090d010cc702010400190101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_01Block5 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,true⟩,⟨1559,1,true⟩],1561,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      25 1602 0xc9f2c8d09860aa080bd8c8d07c291b5ab8103b5aae9d9af0286b3a5e8e90189b9ac98b73ebcfce89925be97d88f0cbfb2c8850ac1b9b9db09a0f6d4c903c0bde8c9038afcf1c3028d8bbedf01a9a39eaf59d994f528e2dafb18bb9cfd0ce895a307979bd503bfa8db01958dc90183a8c36ebbdd24e99f24d197168bf90a85b706b9f903acbd0187000601af019b2097210c9f06001a01af019501000502db019102000ca32c91098607c4cbe4adfd03b6b9dc94f3028789848cc50189e6a0cfdb3ed1b1deb525cab7b8d30cc3bd92f10ac4f187ef09a3f9e9a503c1d0ada5038bfdf8b7028de3b4e301a9dac5f359f6bca128f0848f18c39c890cecad970799c88103c0baef0195bea50183d3b76edfe924f5a324d1971693950a88db06b9f903adc90183000601ac01af2097200ca306001a01ac019001000604b101ab2c99098607c9c0c2b3f503b8d7c18bfb0288b4c0d3fd018ac089bea33efa9bcaed25e2f6f9db0ccbd2a8c90acbe0a49709aa8092dd03c3f5b6dd038e80869f028f93a0eb01aac994fb5ab18af9298ad6b718d39aa10cf4dcff079ea0d903c2df9701969fdd0184a99f6fa881258dab24d19716a1cd0a8fa306b9f903afe17f000601dc01d72097200cab06001a01dc0187010100000d070416270c0e010402181204041402030112000000120d01021a0e150d17190c0c0c04030610002d000a09aa01af2c9d098607cbfaf1b6f103b9e6b3c7bf02898a9ef7d9018aecfdf5c73f8ed0c18925ef96da9f0ccfdcf3b50acf97f2ab09ad83a7b903c587fbb9038f818d93028feb96ef01ab80bcbf5aceb2a52997ffcb18db99ad0cf8f4f307a0cd8503c3f1ab0196d0b90184d4936fcc8d2599af24d19716a8e90a92c706b9f903b0ed7f000501a9013deb2097200caf07001901a9010d83010100000cf502000cbd2cab098603bddac497ed028bb6a8f4db018c8a95b7853fd689deeb269a85ec8d0cde81f9af0adb9ac3f109b7ceaffb03c988ebfb0392c4e5a902929ef3fd01acc286ed5bb4fbff29c6cfd118f796970d87c8c907a8e89f03c7f0f10197fafb0185eaa970cab725c3bd24d19716c28b0a9e8506b9f903b4d70184000601a601b120971f0cbd06001a01a601f401020000000cc12caf098603bee9b6d3b1028c8c8798b7018cb789eea93feabed58726a6a5ccd10ce28cc49b0aded2928509bad1c4d703ca9bb0d70393c5ec9d0292f6ea8101acf9aeb15bd2a3ab29d3f8e518ff95a30d8be0bd07ab94cb03c983850198abd70186959d70eec325cfc124d19716c9a70aa1a906b9f903b5e30180000601a601c520971f0cc106001a01a601ef01000601a601c72cb5098603c0bfe2acd7028d8cd4ce81018cfab8c19f40898e86b126b8d59db70ce89cb4bd0ae3e5c7a309bf96a3e103cbf797e1039587b6cb0293fadb8701adcca9d75bfe9ead29e7f6c3198b93f50d9284ab07aed78d03cadea30198f4e10186d5cb71a4d525e1c724d19716d4910aa69f73000501a001b501000601a001e320971f0cc706001a01a001e901000601a001c92cb70986028db7c3dfef018d90f2dcf14093a8c1bf26bee58dd90ceaa1d9f30ae5c1aead09c0d7ee8f03ccc0ba8f0395c7fa850294a6d68901ade7fdb95c8cf28329eecb8d198f93bb0d9490a507afeda303cba7ad01998d8f0186eb8571b6db25e7c924d19716d7df0aa7f106b9f903b7fb73000501a0013eed20971e0cc907001a01a001e701000601a001cd2cbb0986028e8da283cb018dbde7949540a7ddb7db26cb84ee9d0ceeaca4df0ae8f8fcc109c3db82eb03cdd2feeb0396c980f90294fecc8d01ae9fa4fd5caa99af29fbf4a1199792c70d98a89907b299cf03ccb9c10199bdeb018795f971dae725f3cd24d19716defb0aab9506b9f903b9877300060194018120971e0ccd06001a019401e301010000000cd32cc1098640c6ace98526ddb4bf830cf4bc95810aee8cb1df09c89fe1f503cfaee5f503988acba7029682bd9301aef2a0a35cd694b12a8ff1ff19a391990d9ecc8707b5dc9103ce94df019a86f50187d6a77290f92685d324d19716e9e50ab08b06b9f903bad901e1a175ff3f9f20971c0cd30c970add0983038101e701a5694d372321150f0b07050301130cdd0101000023010b191a010405130513160301030110000000230118160711020c02020201b800050101011817010c090202180900090d010cdb02010400290101000100
      (by decide) ⟨780, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_01Block6 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,true⟩,⟨1559,1,false⟩],1561,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1373component_01Block5 (.nil))
      23 116 0xd97020005060191010005060189020100000d850202010203020101090f17011701542201012d03090f0116050200000cf52500050601f10100050601eb0100050601e90100050601e50100050601df020100000cdd021502021b18280201021b090c1303020101021205021d002b0101000100
      (by decide) ⟨780, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_01Block7 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,false⟩,⟨1559,1,false⟩],1561,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1373component_01Block6 (.nil))
      23 114 0xd97020005060193010005060189020100000d85020c020404035506021818020c0201030810050200000cf51f00050601f10100050601eb0100050601e90100050601e50100050601df020100000cdd020102040302011911170502015c0c0d0101011c13190116050221002b0101000100
      (by decide) ⟨780, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1373component_01Block8 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,true⟩,⟨1553,2,false⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      24 78 0xda702000506019d01000506019901000506018f020100000d8b0700050601fb0100050601f70100050601f10100050601ef0100050601eb0100050601e5020100000ce3020109002d0101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_01Block9 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,true⟩,⟨1553,1,false⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1373component_01Block8 (.nil))
      25 1844 0xc972bff09860a94a48b9b8307b9c590e0cf03b1b6d989810284879bebe701889c94d6f93df5c3cab72593a8c6a10cb18dc28b0ab5b6e895099af0ab9103bcbcf8870388fae3db028ad7e1d101a8b4cfa758f2cb9b28b48af5189fa0930cd9c1cd0792c2fd03bba9950193e3870182d2db6df3c524d19724bf9115fdc109feef06b9f903aaa50187000501b9013cf32097210c9707001a01b901a501010000010700810d9d02000c9f2c8709860a9afa93d2ab07beb7b9899703b3d3b19bb90285b283f6ef0188f5d1a5f13e9e99a8bf25abdbfed90cb99ed4f30abca2d3ad09a0f6d4c903bee0f18f038afcf1c3028c86f78901a9a39eaf59acfd8328ced08d18af96bb0ce1eda507979bd503bdccad0194c48f0183a8c36ebbdd24e99f24bf91168bf90a85b706b9f903acbd0193000601b2019b2097210c9f06001a01b2019c01000609ba01a32c8b09860a9ea597edff07c0f0cd9dbb03b4e1dda4d5028687b7fcb30189a2afcdad3eb2c497c325b7f5daf50cbda79ea70abfd8c8f909a3f9e9a503bff2edd3038bfdf8b7028cdec1e501a9dac5f359ca95f728dbf2d918b791cf0ce683910799c88103beddf90194f4d30183d3b76edfe924f5a324bf911693950a88db06b9f903adc90185000601af01af2097210ca306001a01af0197010100000d8f02000cab2c93098607c5e2f5c68303b6feb5b78d0287b2a087bb0189fbec9ca53edb99f5cb25d0a993ad0cc5b8b18f0ac6c4b49109aa8092dd03c296e6db038e80869f028e8dd79d01aac994fb5a84c7df28f6b7f118c787f70ceeaee9079ea0d903c181910195d5db0184a99f6fa881258dab24bf9116a1cd0a8fa306b9f903afe10189000601af01d72097200cab06001a01af018e010200000d8b02000caf2c97098607c89c89daa703b88ce1c0a9028887d48cff018aa8cac3e13eefc4e4cf25dcc2efc90cc9c0fac30ac9faa9dd09ad83a7b903c3a8e39f038f818d93028ee5a1f901ab80bcbf5aa1e0d32983dabd18cf838b0cf2c4d507a0cd8503c292dd0196869f0184d4936fcc8d2599af24bf9116a8e90a92c706b9f903b0ed0189000501af013deb2097200caf07001901af010d8a02000501af01fb02000cbd2ca5098607d0e490a1a503bbfefbe0cb028ab2caa0ad018bc594cdf33fb6dae99d26879cf2ab0cd7defbb90ad5f785a709b7ceaffb03c7a7d78d0392c4e5a9029197e7bb01acc286ed5b87f7e929b293c718eaf2910d81918f07a8e89f03c690a70197b08d0185eaa970cab725c3bd24bf9116c28b0a9e8506b9f903b4d70183000601a901b12097200cbd06001a01a901fa01000501a901f702000cc12ca9098603bd8da7e9e7028b87fea5f1018bf1f2f5af3fcb85d8a12693b6cec70cdbe7c4ed0ad9acfaf309bad1c4d703c8b9d3d10393c5ec9d0291efb29701acf9aeb15ba590dd29bfb69318f2eda50d85a6fb07ab94cb03c7a1f30197e0d10186959d70eec325cfc124bf9116c9a70aa1a906b9f903b5e37d000601a901c520971f0cc106001a01a901f601000501a901f102000cc72caf098603bee2e9f7d1028c888cae97018cb580b0c93fe9c5fee726a5dd98f10ce1f4b2fb0adebdeba509bf96a3e103ca94ceb7039587b6cb0292f2e2a101adcca9d75bd0f68b29d3aa8518fee6830d8bc7dd07aed78d03c8fca50198a9b70186d5cb71a4d525e1c724bf9116d4910aa69f77000501a901b501000601a901e320971f0cc706001a01a901f0010200000cef02000cc92cb1098603bfa9fffc9f028cb2e6b0f9018ccbafc4a73ff3dbb6a926abea86ff0ce3f8d7d50ae098e68b09c0d7ee8f03caddccd90395c7fa8502939ec7cf01ade7fdb95bdfc2c529d9fbab1982e3cd0d8dd2d307afeda303c9c58b0198c1d90186eb8571b6db25e7c924bf9116d7df0aa7f106b9f903b7fb0183000501a0013eed20971f0cc907001a01a001ee01020000000ccd2cb50986028d889ab6bd018cf88debe3408886a5ad26b883e39b0ce881a1890ae3cedbd709c3db82eb03cbefc99d0396c980f90293f692ab01ae9fa4fd5bfcdbb929e79df7198adee10d91e8bf07b299cf03cad6d70198f29d018795f971dae725f3cd24bf9116defb0aab9506b9f903b9877a0006019a018120971e0ccd06001a019a01e9010006019a01d32cbb0986018dbb9ba6fd40a6c6cbf326caaaadc50cee8e8f970ae8dfcc8909c89fe1f503cdcac48303988acba70294f9c2b501aef2a0a35ca8c0e729fb91e91996d7bf0d9889a107b5dc9103ccb1890199bb830187d6a77290f92685d324bf9116e9e50ab08b06b9f903bad96d0006019a019f20971d0cd306001a019a01e3010005019a010cd52cbd0986018dd1cabadb40b0dc83b526d0b79bd30cf092b3f10aeabac6ef09c9e1aca303ce93c2a50398cb8ee10295a5a7e301af8df4855cb78da12a81e38f199ad5890d9a949707b6f2a703ccf9ef0199d3a50187ebe172a2ff268bd524bf9116edb30ab1dd06b9f903bb9f01e1a175ff3fa920971d0cd50c910add0983038101e701a5694d372321150f0b07050301130ce101010197002f0101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_01Block10 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,false⟩,⟨1553,1,false⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1373component_01Block9 (.nil))
      25 78 0xda702000506019d010005060199010005060191020100000d8b0700050601fd0100050601f70100050601f10100050601ef0100050601eb0100050601e5020100000ce3020109002f0101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_01Block11 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,true⟩,⟨1549,1,true⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      26 2104 0xc912bf509860a8bf8c0d5f107b3b69eadf503aed2eaf1fb0282b1d9ddfd0187aca8f4a33dc2d8b4ed24f4e89fdb0ca6f88ac90aacf082970996abcc8703b9d080dd0387b999ad0288fce6eb01a7e1d48158a9ccf92892f4b7188baca10ccf8aff078f80bb03b8bd970192e9dd018292ad6dbdb324bf9124b38d15f2d709f9f906b9f903a8d30187000601b501d52097210c9106001a01b501b101000505fe01ab02000c972bfb09860a90f7b3e8b707b78ae1ddd303b0a7e6cdbd0283b1bdc88b0187efa09fd53de18ed49b258788e5dd0cad82f79f0ab1ff9a81099af0ab9103bbaab3ab0388fae3db0289ffebcd01a8b4cfa758d5a3ef28a6e1e11897a1870cd5a9d90792c2fd03ba97810193b2ab0182d2db6df3c524d19724b38d15fdc109feef06b9f903aaa50189000501e4013cf32097210c9707001a01e401aa010200001f041913021b0f0402010101090f0c180504030114000000030f020101011944022201090103011a102e000b05f8019f2c8309860a97cba2d6bf07bbfbbbc7fb03b2c3e0f2950284dbedaaf30188c8bfaeed3e89d6fe83259fb498b50cb591b2e70ab8e8e4b909a0f6d4c903bdcdcc93038afcf1c3028baec7a501a9a39eaf598fc2b728c19e9918a7928f0cddd2d107979bd503bcb9b9019493930183a8c36ebbdd24e99f24b38d168bf90a85b706b9f903acbd0185000601b9019b2097210c9f06001a01b901a101010000010700810d9d02000ca32c8709860a9af59a8dc307beb3e8bd8f03b3d1de84c10285b1859ca70188f58ef6b93e9dfb92f725abc9f1e10cb998d0cb0abc9dc9d509a3f9e9a503bedf98c7038bfdf8b7028c85f59101a9dac5f359acd1db28cebcb518af8ad30ce1e78d0799c88103bdcad50194c3c70183d3b76edfe924f5a324b38d1693950a88db06b9f903adc90193000601ac01af2097210ca306001a01ac019c0100050c94010cab2c8f098607c3a4c2a7b703b5edd8a9990286dbb4ff8f0189ceae85d13ec6c3bcdf25c3f5a4b90cc1a78c930ac387948d09aa8092dd03c182b1af038e80869f028db4d0e901aac994fb59e6f0a328e8f8ed18befbdb0cea9085079ea0d903bfed8d0195a4af0184a99f6fa881258dab24b38d16a1cd0a8fa306b9f903afe10180000601af01d72097200cab06001a01af0193010100000d8f02000caf2c93098607c5dcef9ccb03b6fbd5bbc50287b0ccf0c30189fafdcd9d3edae7d1d325d08afde50cc5aea9f70ac6bbf9a909ad83a7b903c293fde3038f818d93028e8bfed501ab80bcbf5a83ffc728f6978918c6f49f0ceea4c107a0cd8503c0fea90195d4e30184d4936fcc8d2599af24b38d16a8e90a92c706b9f903b0ed0189000501de013deb2097200caf07001901de010d8e0102000015040517191c0d030103180606091b01100000001108020101311805090203020201180c0a010119142f000a098e010cbd2ca1098607cea28cb6d103baeccbbbdf0289dae0bdb9018b979487e73fa1e69ae925fad6f6bf0cd3c7d2950ad2b4dbcb09b7ceaffb03c691c9990392c4e5a90290bddf8f01acc286ed5ae9f58529a4c0eb18e2da8d0cfcec9307a8e89f03c4facb0196fe990185eaa970cab725c3bd24b38d16c28b0a9e8506b9f903b4d70180000601a601b12097200cbd06001a01a601ff01010000000cc12ca5098603bbfac8ce8b028aaff8aeed018bc3e3cfb33fb68aafdd2686eccfeb0cd7ceeff90ad5e9c0e709bad1c4d703c7a395cd0393c5ec9d0291958cfb01acf9aeb15b8784a929b1df8718ead2d10d8180cf07ab94cb03c68be70197aecd0186959d70eec325cfc124b38d16c9a70aa1a906b9f903b5e30180000601a901c520971f0cc106001a01a901fb010100000cf502000cc72cab098603bdcfc4a9cd028bafdc98fb018c86dafae53fd4c0cf8b26998d95ed0cddd9dccf0adaf8d8d109bf96a3e103c8fdc89b039587b6cb02929891dd01adcca9d75bb2db9f29c5ccb118f6c7b70d879fa907aed78d03c7e5d10197f79b0186d5cb71a4d525e1c724b38d16d4910aa69f7d000501a901b501000601a901e320971f0cc706001a01a901f401000501a901f302000cc92cad098603be96c2f2e3028bdaa891d5018c9d82decb3fded2d9c5269f9882c30cdfddabc10adcd38b9f09c0d7ee8f03c9c6aeb50395c7fa850292c3e8d301ade7fdb95bc1a2f129cc9bbf18fac3d90d89a9c707afeda303c8ae9f01988fb50186eb8571b6db25e7c924b38d16d7df0aa7f106b9f903b7fb7d000501a3013eed20971f0cc907001a01a301f201000501a301ef02000ccd2cb10986028cafc08389018cc9d2a6973ff2f6eeb926abaddbef0ce3e4c9a50ae087f0bb09c3db82eb03cad7fae90396c980f902939b96bf01ae9fa4fd5bdeb29529d9b9db1982bc9d0d8dbe8307b299cf03c9bfbb0198bfe9018795f971dae725f3cd24b38d16defb0aab9506b9f903b98777000601a3018120971e0ccd06001a01a301ee01000501a301e902000cd32cb70986028dafa3ed97018d8cc9d1c94091ad8de726bdcea1f10ce9efb5fb0ae59788a509c89fe1f503ccb2adb703988acba702949e9ba101aef2a0a35c8a898b29eda785198eb1830d93dcdd07b5dc9103cb99a5019988b70187d6a77290f92685d324b38d16e9e50ab08b06b9f903bad9770006019d019f20971e0cd306001a019d01e8010200000ce702000cd52cb90986018da2f1b5af409bbf98a126c3d98ec70cebf384ed0ae6f1baf309c9e1aca303ccfb93d10398cb8ee10294c9f29701af8df4855c98d0dd29f3f6931992ada50d95e6fb07b6f2a703cbe1f30199a0d10187ebe172a2ff268bd524b38d16edb30ab1dd06b9f903bb9f01e1a175ff3fa920971d0cd50c8d0add0983038101e701a5694d372321150f0b07050301130ce6010201a000310101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_01Block12 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,true⟩,⟨1549,1,false⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1373component_01Block11 (.nil))
      27 118 0xdb30200050601ab0100051e01a30202020311171f0f0102010102330f020810050200000d9d19000506019501000506018f020100000d8102040207090f170d091202340318010e050200000cfd1d00050601f50100050601f30100050601ef0100050601e9020100000ce702010900330101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_01Block13 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,false⟩,⟨1549,1,false⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1373component_01Block12 (.nil))
      27 137 0xdb30200050601ad0100053701a302030102040101021902081070120b4107020212050200000d9f020101012009072c010101301a0c050d9d020300000d95320005060191020100000d81021b1237100107151b050f020101010e050200000cfd1d00050601f70100050601f50100050601ef0100050601e9020100000ce702010900330101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_01Block14 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,true⟩,⟨1543,1,true⟩],1553,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      27 2279 0x601041b02150201781731080b020e000604c901031604170910120102022c050c08020101011213000b04cb01912bef09860a86f7faacb307afe0c08fbf03acfda8e4910281b1cbd5d70186e99bb9893da4988ea724e2c1d5b10ca0eb9cbb0aa7df91e50996abcc8703b7f585f70387b999ad0287f9b6e101a7e1d48157fde7cb27ff80c517ffb3c30cc8ea9d078f80bb03b6e2e50192a0f7018292ad6dbdb324bf9124a18715f2d709f9f906b9f903a8d30185000601b201d52097210c9106001a01b201b90100060a8501972bf509860a8bf4b0dcc507b3b39b999903aed1baf4970282b0f092c10187abf1ccdf3dc2bfa2f124f4d994f70ca6f386fd0aacebe4e3099af0ab9103b9cecca10388fae3db0288fbfac701a8b4cfa758a9a8ed2892e483188ba2b50ccf85eb0792c2fd03b8bbe30192e9a10182d2db6df3c524d19724a18715fdc109feef06b9f903aaa50185000501b5013cf32097210c9707001a01b501b1010005039901a902000c9f2bfd09860a92c4f99cdd07b8a1bfa69103b0eca8b49f0283dacbb8f9018884e4bca73deaf3bea9258cf8beff0caefdbfd50ab3d1fe8b09a0f6d4c903bbf0d4d9038afcf1c3028aa9ffcf01a9a39eaf58e3aac528ad93ab189b8bcd0cd7aad307979bd503badd8b0193c9d90183a8c36ebbdd24e99f24a187168bf90a85b706b9f903acbd0189000601e4019b2097210c9f06001a01e401a801020000031404180e180504191701070d01020210000000020303010c15102b01020101181205010e020306142e000b08bc01a32c8109860a95ed9dbce907bad8d1accd03b1f9df94a30284afb98c950188b19df48b3dff8dcc8525998894830cb382dc810ab7858adf09a3f9e9a503bd81d8f5038bfdf8b7028b81829301a9dac5f35980abb128baaaff18a380990cdbbd870799c88103bbeddf0193f9f50183d3b76edfe924f5a324a1871693950a88db06b9f903adc90185000601af01af2097210ca306001a01af01a301000502db019b02000cab2c89098607bfc6f5b9c503b494ccd4ab0285d994b2cd01898a90e3d33ea7c1e7bd25b1a7be8b0cbb8d94d90abdeba48709aa8092dd03bfa3e1ad038e80869f028caf879b01aac994fb59baad8928d4daa718b2e9b10ce3e1ef079ea0d903be8f870194daad0184a99f6fa881258dab24a18716a1cd0a8fa306b9f903afe10183000601ac01d72097200cab06001a01ac019a0100050c82010caf2c8d098607c1fe87c08103b5a283b4af0286ae8285e90189b6ca9bb73ebbdbf59925bdb7938f0cbf92b1850ac19eb0db09ad83a7b903c0b4e5c9038f818d93028d8689df01ab80bcbf59d7adf528e1f1fb18baddfd0ce7f4a307a0cd8503bf9fdb01958ac90184d4936fcc8d2599af24a18716a8e90a92c706b9f903b0ed0180000501af013deb2097200caf07001a01af0195010100000d8702000cbd2c9b098607cabf86d6d303b9918384bd0288d781e98b018ad2939ed53f82b7a59b25e7edfcdd0ccda4d49f0acd919d8109b7ceaffb03c4b0b4ab0392c4e5a9028fb6d2cd01acc286ed5abcf0ef299084e118d6b6870cf6b4d907a8e89f03c39a810196b3ab0185eaa970cab725c3bd24a18716c28b0a9e8506b9f903b4d70189000601b001b12097200cbd06001a01b001860102000001070081000cc12c9f098607ccf698dd8f03ba9eb9e4c10289abefbca7018afeccd6b93f96d1b2f725f3fdd1e10cd1a9f0cb0ad0c4a9d509bad1c4d703c5c1b8c70393c5ec9d02908dd59101acf9aeb15ad9f1db299d9cb518deaad30cfac78d07ab94cb03c4aad50196e3c70186959d70eec325cfc124a18716c9a70aa1a906b9f903b5e3018a000601a601c52097200cc106001901a6010d8102000602f601c72ca5098603bbf2cbf4c7028aab93f991018bc1a2ea8f3fb4f8c7c126869591a70cd7b1db8d0ad5d0fcd309bf96a3e103c79afef1039587b6cb02919098f701adcca9d75b85b2fd29b0fff318ea99c50d80e2db07aed78d03c683d30197abf10186d5cb71a4d525e1c724a18716d4910aa69f73000501d001b501000601d001e320971f0cc706001a01d001fb010100000904041d0e062b46010201040c0000001c0305153314020107250302100305011026000a06ae010cc92ca7098603bcb9a7a4c9028ad5cae2df018bd7bfc6813fbf85ceaf268c9cfbe90cd9b4a9a30ad7aac2fd09c0d7ee8f03c7e3c0ff0395c7fa850291bbda9901ade7fdb95b93f3b329b7cbdd18ee93eb0d82ebf507afeda303c6cbfd0197c3ff0186eb8571b6db25e7c924a18716d7df0aa7f106b9f903b7fb7a000501a6013eed20971f0cc907001a01a601f901010000000ccd2cab098603bdc6de84cd028baab8b5fb018c83f8fde53fd39fdc8b2698acd0ed0cddb9c5cf0adaddcfd109c3db82eb03c8f4c59b0396c980f9029292dcdd01ae9fa4fd5bb0f49f29c4e3b118f688b70d86fea907b299cf03c7dcd10197f49b018795f971dae725f3cd24a18716defb0aab9506b9f903b9870180000601a3018120971f0ccd06001a01a301f5010100000cef02000cd32cb10986028ca9dcf2e5018cc6cf91bb3ff1c6f0d526aac490b30ce3c1b0910adfeaa2cf09c89fe1f503cace8bc503988acba7029395a0c301aef2a0a35bdcb5c129d8c6ef1981f7a90d8d99f707b5dc9103c9b5cf0198bcc50187d6a77290f92685d324a18716e9e50ab08b06b9f903bad97d0006019f019f20971e0cd306001a019f01ee010005019f01ed02000cd52cb30986028cd493dcb3018cdcebedad3ffbd3f7c326b0cbfaf50ce5c3fea70ae1c3e8f909c9e1aca303cb96cdd30398cb8ee10293c0e1e53d000501990151dbe9ad29df92d916a4d6f50bd6a1ab05fba79f14000501990198d4d372a2ff268bd524a18716edb30ab1dd06b9f903bb9f180006019901a920971d0cd506001a019901ec010200000ce702000cdb2cb90986018d9fc281834099fb8c8d26c2e3babb0cebcbe8e90ae6d0bbf709cea68bad03ccf093fd039a8cd98f0294c3a5cb01a6d7b1975282c58329f2f69716af9ebb0bdbe5a505fe90f10383f5a101999cfd72d991269ddb24a18716f89d0ab6d306b9f903bcf101e1a175ff3fc720971c0cdb0c870add0983038101e701a5694d372321150f0b07050301130ce60102019c00330101000100
      (by decide) ⟨776, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_01Block15 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,true⟩,⟨1543,1,false⟩],1545,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1373component_01Block14 (.nil))
      31 343 0xdbf0200051a01bb020202020f05021d2904023d0d0c0f00052401b30100050601a90100051e01a5021503180f08191717150210050102030110050200000d9b190005060197010005060187020100000d830700050601fd0100052601fb020f0402050101171918040a010205012509030f020202030118050200000cf72100050601f10100050601ef020100000ce7020109003001010a01bd010dbf02000c8d2beb09860a83cfd68ca707ada9ae898303abeff2848d0280dcde82bb0186bce281a53d8ffe80cb24d6b280ad0c9ce6808f0aa4ac85910993a8b7ab03b6e481db0386b892b90287a2b49d01a7aaacbd57e0e6df27f1e8f117f7bef70cc4d7e9078cd48f03b5d2910191f0db0181e7b96d99a724b38d24a18715ebbb09f6d506b9f903a7c701e1a175ff3cc12097210c8d0c870add0983038101e701a5694d372321150f0b07050301130dbe010201b300090101000100
      (by decide) ⟨772, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1373component_01Block16 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,false⟩,⟨1543,1,false⟩],1545,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1373component_01Block15 (.nil))
      31 154 0xdbf0200051e01bb0201062a15010131050602040301010102101300052601b30100050601a90100052001a502191d02180d0114070201010101011818091014000538010d9b020005060197010005060187020100000d830700050601fd0100052001fb0218070e06053018181701090106010302010212050200000cf71b00050601f10100050601ef020100000ce9020109003b0101000100
      (by decide) ⟨772, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_01Block17 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,true⟩,⟨1531,1,true⟩],1545,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 2441 0x60404012e23010c0101130518080904031100050fe7010b0901010214011c1817250c110302031011000b0fd3018d2bdf098609f9d1efe79b07a680a7a9c703a8c5facd8901fedd96ae9f0185b6f3aac13cd391c1ef24b1f0f4a90c90d0a6e30a9a8dd5bd0993a8b7ab03b3af9cbf0386b892b902859caad901a7aaacbd5789b8f327ca8e9d17dfd5ab0cb89ab5078cd48f03b29ebd0190dfbf0181e7b96d99a724b38d23fcfb15ebbb09f6d506b9f903a7c70185000601b501c12097210c8d06001a01b501cd010005049901c902000c912be3098609fcf6edd9b707a8b583d2d303a9d2a4c8bd01ffb1afc58b0185e380c2d53ce797c19b24bdf4c0dd0c94d1c09f0a9dbdb1810996abcc8703b4bf90ab0387b999ad0285f2d6cd01a7e1d48157a69cef27d798e117e7c2870cbca8d9078f80bb03b3ae8101918fab018292ad6dbdb324bf9123fcfb15f2d709f9f906b9f903a8d30189000601b201d52097210c9106001a01b201c8010006049901972be909860a81eeaac4e107ac848e90a503aba4e3c1cb0280afd5a7ad0186a594a6f33d85a0c09d24cff9f3ab0c9ad3a6b90aa2c4faa7099af0ab9103b696fe8d0388fae3db0286f498bb01a8b4cfa757d1b2e927eae8c717f3a5910cc2be8f0792c2fd03b585a70191d78d0182d2db6df3c524d19723fcfb15fdc109feef06b9f903aaa50185000501b2013cf32097210c9707001a01b201c101000609d2019f2bf109860a88b8a6a99907b0edc6e2bd03adbdb7b8b30281d887d5850186fdaed79b3dadacbef524e8818c930ca2d5d9b10aa9a4b1af09a0f6d4c903b8b6e5e5038afcf1c30288a0f0a301a9a39eaf588afae12884fdcf1882fec90ccadad707979bd503b7a4af0192b6e50183a8c36ebbdd24e99f23fcfb168bf90a85b706b9f903acbd0185000601b5019b2097210c9f06001a01b501b701000502e701b302000ca32bf509860a8bdda49bb507b3a2a38bc903aec9e1b3e70282aca0ebf10187a9bbefaf3dc1b2bea124f484d8c70ca6d6f2ed0aacd48cf309a3f9e9a503b9c6d9d1038bfdf8b70288f79c9701a9dac5f358a7dedd28928893188aeba50ccee8fb0799c88103b8b3f30192e6d10183d3b76edfe924f5a323fcfb1693950a88db06b9f903adc90189000601b201af2097210ca306001a01b201b201000605bf01ab2bfd09860a92a79fffed07b88bdbdde103b0e2b5aacf0283d4d399c9018881d69fd73de9bebcf9258c8bf1af0caed9a5e50ab3b3c3fb09aa8092dd03bbe6c1a9038e80869f028aa3f3ff01aac994fb58e1a6d528ac9d9b189ac4dd0cd785c3079ea0d903bad2fb0193c6a90184a99f6fa881258dab23fcfb16a1cd0a8fa306b9f903afe10185000601af01d72097210cab06001a01af01a9010100000da502000caf2c81098607bac0b886ed03b1eedfa6830284a8ecb0b50188ade3b7eb3dfdc4bca525988fbde30cb2dabfa10ab6e39fbf09ad83a7b903bcf6b595038f818d93028afa9ff301ab80bcbf58fe8ad128b9a7df18a2b1b90cdb93e707a0cd8503bbe2bf0193f6950184d4936fcc8d2599af23fcfb16a8e90a92c706b9f903b0ed0189000501af013deb2097200caf07001a01af01a401000501af019502000cbd2c8f098607c2f8fb96d703b5d9f295f90286cfc4c0af0189c891ccb13ec3d9b9ff25c29c89990cc0ded8b30ac2ca9fed09b7ceaffb03c0ee8acf0392c4e5a9028da8b9c901acc286ed59e2e8c328e78ccd18bdedfb0ce9c5e507a8e89f03bfd8ed01959dcf0185eaa970cab725c3bd23fcfb16c28b0a9e8506b9f903b4d70183000601af01b12097200cbd06001a01af0194010200000d9102000cc12c93098607c5add7bfe303b6e69c91ad0287a3ddd79b0189f49ee4c53ed7dfb9ab25ce9fd5cd0cc4dff1ef0ac5f9fbb109bad1c4d703c1fdfebb0393c5ec9d028dfee5bd01acf9aeb159ffccbf28f4979118c5dad70cedd48907ab94cb03c0e8b10195cdbb0186959d70eec325cfc123fcfb16c9a70aa1a906b9f903b5e30189000601ac01c52097200cc106001a01ac0190010005089f010cc72c99098607c8fce1fdb503b8b8db8abb0288a283b9bd018ab6b2c8e33ef5e8b8ad25e0a5889b0ccae1d8890acb81c4d709bf96a3e103c3d5ec9d039587b6cb028f80a7ab01adcca9d75aaae2b92987e6f718d1bde10cf3e9bf07aed78d03c2bfd70196959d0186d5cb71a4d525e1c723fcfb16d4910aa69f7a000501ac01b501000601ac01e32097200cc706001a01ac018901010000000cc92c9b098607ca979091fb03b8fef088950288cc9084f3018accb994ed3effebb88325e6a6eeb50ccce2a4e70accd9b2b909c0d7ee8f03c49de6930395c7fa85028fabbda501ade7fdb95ab994b7298eac9918d5b48f0cf5f0d107afeda303c387b90196ad930186eb8571b6db25e7c923fcfb16d7df0aa7f106b9f903b7fb0186000501de013eed2097200cc907001a01de0187010100000101030800080101012e032f300127040202017215030105011c0000000a02080201520b022607040f0202010302011228000a0592010ccd2c9f098603ba8b9a83c90289a0a99bdf018af8c6ad813f93f1b7af25f2aabae90cd0e3bea30ad0898dfd09c3db82eb03c5add9ff0396c980f9029081e99940000601a501a899e5299bb6dd1696cced0bcef1b305f1d0fb13000501a50196dcff71dae725f3cd23fcfb16defb0aab9506b9f903b98718000601a5018120971e0ccd06001901a5010d83010100000cfd02000cd32ca5098603bbddd8fcd7028a9ecefe81018bbada919f3fb1fab6b12684afedb70cd6e5a4bd0ad590d7a309c89fe1f503c785c7e103988acba7029183ab874a000601a501cef5bb29af86c316a194b30bd4b5ad05f4b7e513000601a501a4e17290f92685d323fcfb16e9e50ab08b06b9f903bad917000601a5019f20971e0cd306001a01a501fc01000501a501fb02000cd52ca7098603bca3edfab1028ac8dbc9b7018bd0e0dda93fbbfdb687268ab1d3d10cd8e5f19b0ad6e8c58509c9e1aca303c7cdc1d70398cb8ee10291aec181430005019f0151dbe9ad29b5cbe516a4d6f50bd6a1ab05f5afb3140005019f0197bcd772a2ff268bd523fcfb16edb30ab1dd06b9f903bb9f180006019f01a920971e0cd506001a019f01fa010200000cf502000cdb2cad0986028bc781abd9018c92f4c1c73fda86b589269cb7869f0cdee7d7b50adbf08eab09cea68bad03c9a5afb9039a8cd98f0292b082ef01a5b1bacb5282c58329c99bcb16af9ebb0bdbe5a505f8969d0380f38d019884b972d991269ddb23fcfb16f89d0ab6d306b9f903bcf101e1a175ff3fc720971d0cdb0bfb0add0983038101e701a5694d372321150f0b07050301130cf4010201a200390101000100
      (by decide) ⟨772, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_01Block18 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,true⟩,⟨1531,1,false⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1373component_01Block17 (.nil))
      33 338 0xdd70200052501cf0207010101011207140201010184080201161a030d02071800065a010dc90200050601c30100050601b90100050601b30100050601ab0100050601a501000506019501000506019101000506018b010005060189020100000d850201020a0008010101300111067918150218010116050200000cff1300050601fb020100000cf5020109003701010801bd010c872bd9098615e793d6c3df09f4dab2fbf107a2b19cebf503a6f3bbd3fb01fddef0cbfd0184f4dfc6a33cb588c2ed249febc1db0c8acec0c90a95868c97098ee3d8a103b1d7aedd0384f6c88b02849ae8eb01a6d7b19756dea2f927b6beb717d3f2a10cb284ff078991cd03b0c797019097dd0181a78b6ce39524a18723fcfb15e0d109f1df06b9f903a5f501e1a175ff3ca32097220c870bfb0add0983038101e701a5694d372321150f0b07050301130dd5010101b500070101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_01Block19 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,false⟩,⟨1531,1,false⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1373component_01Block18 (.nil))
      33 136 0xdd70200051e01cf02150212070f180511040431010a08070110050200000dcb1900050601c30100050601b90100050601b50100050601ab0100050601a501000506019701000506019101000506018b010005060189020100000d850203040501492f140202050d0401030e050200000cff1d00050601fd020100000cf5020109003f0101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_01Block20 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,true⟩,⟨1523,1,true⟩],1543,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      31 2599 0x4012c0216026f070203161505070e04100000000f0d0304240d0a0e11030232140101031025000a1697010c872bd1098615d8c8ea9cf709ee89eabbd9079dc2f8defd03a4d8ce93f301fcb595a5c501849becd6db3c8cd4a7b52487cc97d30c82c487f10a8e9ff2ef098ee3d8a103afb5a6a50384f6c88b0282ece3e301a6d7b19756a4a1a1279c8f8f17c489890ca9e097078991cd03aea5ef018fb7a50181a78b6ce39524a18723e4f315e0d109f1df06b9f903a5f5018c000601bc01a32097220c8706001a01bc01df0101030006128c01000c8d2bd7098615e3aee8bddd09f2fe80f99307a18fcdbf9f03a6aa80a8b101fdb2e6cbb70184ddd49ba93caac998872499c5c1d10c88c1eb9b0a93a48b850993a8b7ab03b18c83d70386b892b90283edcf8101a7aaacbd56cf9aab27afd1e517cfe4a30caff1bd078cd48f03affc85018ffed70181e7b96d99a724b38d23e4f315ebbb09f6d506b9f903a7c7018d000601d101c12097220c8d06001a01d101d701010000180a240204140f0301030101180f040515020101141a00071385010dd302000c912bdb098609f6a0e5a28f07a3c2dbaa8b03a7b5ccb68501fe86c7ba83018589c3f3dd3cbec1e39324a5c188a50c8cc0adb70a96d1c5e90996abcc8703b29b97a30387b999ad0284c3c19501a7e1d48156ebeb8727bcd3c917d7cbdf0cb3fd81078f80bb03b18ae90190aea3018292ad6dbdb324bf9123e4f315f2d709f9f906b9f903a8d3018a000601b201d52097210c9106001a01b201d2010006049901972be1098609fb94fbdfc907a78fb08aad03a986fecac301ff8498dff50185cbabb8ab3cdcb6d3e524b7bab2a30c92be90e10a9bd5ddff099af0ab9103b3f1f4d50388fae3db0285c4acb301a8b4cfa75796e49127d0969f17e3a6f90cba8ea70792c2fd03b2e0ff0190f5d50182d2db6df3c524d19723e4f315fdc109feef06b9f903aaa50185000501b2013cf32097210c9707001a01b201cb01000608a9019f2be909860a81dac4b1c107abf5cbe08503ab9e96e5eb0280abdabd8d0186a38ae9933d84a7e9fd24cfb1bfcb0c9abb95990aa2b0d3c709a0f6d4c903b6909bed038afcf1c30286f090db01a9a39eaf57d085c927ea99e717f2f5f10cc2a5af07979bd503b4fec70191d4ed0183a8c36ebbdd24e99f23e4f3168bf90a85b706b9f903acbd0185000601b5019b2097210c9f06001a01b501c101000502e701bd02000ca32bed09860a84fda8dabd07aea8d9caf103aca9e2f3bf0280ffbbabd90186cefac1c73d98a0b58924dbad869f0c9eb9d7b50aa5de8eab09a3f9e9a503b79fafb9038bfdf8b70287c682ef01a9dac5f357ecd6a527f79bcb17faddad0cc6b0f30799c88103b68dab019284b90183d3b76edfe924f5a323e4f31693950a88db06b9f903adc90189000601b201af2097210ca306001a01b201bc010006049601ab2bf509860a8bc2f1acb507b38ef5a0c903aec0fb8ee70282a6fd88f10187a6d9f2af3dc091cba124f3a493c70ca6b6dbed0aacb983f309aa8092dd03b9bdd6d1038e80869f0288f1e79701aac994fb58a5f7dd28919f93188aaca50ccec7fb079ea0d903b8aaf30192e3d10184a99f6fa881258dab23e4f316a1cd0a8fa306b9f903afe10185000601b501d72097210cab06001a01b501b301000506e401af02000caf2bf909860a8ee5d5d5b107b5c2838bb503afccc79cbb0282faddf7bd0187d2c9cae33dd48a96ad24ff9fda9b0caab59e890aafe6bed709ad83a7b903baccea9d038f818d930289c7d9ab01ab80bcbf58c2c8b9289ea0f7189293e10cd2d3bf07a0cd8503b9b9d70193939d0184d4936fcc8d2599af23e4f316a8e90a92c706b9f903b0ed0189000501af013deb2097210caf07001a01af01ae01000506da019f02000cbd2c87098607bdf4f3c1af03b3b591cca102859ff0fac70188ec90c0993e99f09d9725a99091c10cb8b085eb0abbc5ccb509b7ceaffb03bec1eee70392c4e5a9028bf4a8f101acc286ed59a6e2fb28cbe79518adbdf30ce0fbed07a8e89f03bdadb50194b9e70185eaa970cab725c3bd23e4f316c28b0a9e8506b9f903b4d70183000601ac01b12097200cbd06001a01ac019e01000607f901c12c8b098607c0a881ac9b03b4c0ddd9f50285f3d1e9930189988098cd3eade8e8a325b58bd8950cbcaec8870abef3879909bad1c4d703bfd182b30393c5ec9d028cca9b8501acf9aeb159c3b3d728d8e8f918b5a5af0ce587b107ab94cb03bebc990194e9b30186959d70eec325cfc123e4f316c9a70aa1a906b9f903b5e37f000601ac01c52097200cc106001a01ac019901000601ac01c72c91098607c3f4d68cbd03b6928feeb30286f1a38f850189d9e7dd9b3ecbddd8f525c78582930cc2acabb10ac3f79faf09bf96a3e103c1a7dfe5039587b6cb028dcb86a301adcca9d759eeace128ecabcf18c180c90ceb98d707aed78d03c092af0195b0e50186d5cb71a4d525e1c723e4f316d4910aa69f79000501a801b501000601a801e32097200cc706001a01a8019301000506c4010cc92c93098607c58e9d81f303b6d7f5f59d02879b93c6ab0189efdfc9b53ed5d9febb25cd82e5bd0cc4abccbf0ac5cdfce109c0d7ee8f03c1efa9cb0395c7fa85028df5ffad46000601ab018eb28128f2ecc1168fc7e90bcb99b705ebeaf713000601ab01c8cb71b6db25e7c923e4f316d7df0aa7f106b9f903b7fb17000501ab013eed20971f0cc907001a01ab0191010100000d8d02000ccd2c97098607c7c1aaecdf03b7e3c282f10287eef4b4f7018a9bcfa1e93ee9d2c9c725d8feac910cc8aa8edb0ac8fbb7c509c3db82eb03c2febd970396c980f9028ecbf1c14f000601a501a899e528ffeea51696cced0bcef1b305edd8f313000501a50195f89771dae725f3cd23e4f316defb0aab9506b9f903b98718000601a5018120971f0ccd06001a01a5018c010200000d8702000cd32c9d098603b9b4f497af0288ecc5dae9018addb6e6b73f87c7ba9925eaf7d68f0ccea7f2850acdffcfdb09c89fe1f503c4d59ac903988acba7028fccdcdf49000601a901cef5bb2993b0fb16a194b30bd4b5ad05f0bded13000601a901bfc97290f92685d323e4f316e9e50e000701a901bad902000601a9019f20971e0cd306001a01a9018601020000010700810d8502000cd52c9f098603b9fada9e99028996b6928f018af3aed2d13f91c3dfdf25f0f5b9b90cd0a793930acfd6ad8d09c9e1aca303c59ce4af0398cb8ee1028ff7d5e94d000501a20151dbe9ad2999f1ed16a4d6f50bd6a1ab05f1b4eb14000501a20196d7af72a2ff268bd523e4f316edb30f000701a201bb9f01e1a175ff3fa920971e0cd50e001901a3010d8401020000000cdb2ca5098603bbcc8cb2d7028a9487b881018bb596979f3fafb8d0b12682eee3b70cd6a4f6bd0ad4dac5a309cea68bad03c6f3c1e1039a8cd98f0290f8c18701a4c2ebc35282c58329adb4c316af9ebb0bdbe5a505f499e502fef1d501979ee172d991269ddb23e4f316f89d0de9f107949703bcf101f9ef0182f13fc720971e0cdb0bf30add0983038101e701a5694d372321150f0b07050301130cfd010101a7003b0101000100
      (by decide) ⟨771, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_01Block21 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,true⟩,⟨1523,2,false⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      34 153 0xdf10200052601e10275010101061d0d180c08010101011701170c02060202010118050200000dd92100051f01d5020112400602042f010201060d02040e050dd3020300000dcd1a00050601c30100050601bd0100050601b50100050601af01000506019f01000506019b01000506019501000506019301000506018d010005060187020100000d85020100000cff02010f00410101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_01Block22 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,2,false⟩,⟨1523,1,false⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      34 151 0xdf10200052001e1020501180118180d0a3109010304030101010212050200000dd91b00052301d50208020104020130300d08031502110402010212050dd3020300000dcd1e00050601c30100050601bf0100050601b50100050601af01000506019f01000506019b01000506019501000506019301000506018f010005060187020100000d85020100000cff02010f00410101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_01Block23 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,true⟩,⟨1511,1,true⟩],1543,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 2719 0x60fef01872bc5098615c2d8c7e2db09e490fddbb507969dc2cbc903a1b0a9f3e701fab6ccabf1018396c0afaf3bd085fea123e39d98c70bf6b4b2ed0a8486ccf3098ee3d8a103ac8299d10384f6c88b0280e7dc9701a6d7b19755cd9edd26f4c89317acaba50c9da8fb078991cd03aaf3f3018ea6d10181a78b6ce39524a18723c0e715e0d109f1df06b9f903a5f5018b000601bb01a32097220c8706001a01bb01ef0100050bd801e902000c8d2bcb098615cdb3d49fa909e9809ad4870799e6c6dfe303a38088f1ad01fbb39ef79b0183d7e5c4c53beddcd9ab23f584b5cd0bfcac91ef0a8985dbb10993a8b7ab03add79ebb0386b892b90281e7c5bd01a7aaacbd55f7ecbf2787f79117b7fad70ca3b489078cd48f03acc8b1018eedbb0181e7b96d99a724b38d23c0e715ebbb09f6d506b9f903a7c7018f000601bb01c12097220c8d06001a01bb01e801000505d801e302000c912bcf098615d4c5dcc7dd09ec9fd8cf93079c979eed9f03a48ac89ab101fc86aba9b7018483a8fda93c81c196872480f3f3d10c80a6d19b0a8cafe5850996abcc8703aee5a1d70387b999ad0282bce18101a7e1d4815694a0ab2794ebe517bfdaa30ca7bbbd078f80bb03add685018f9cd7018292ad6dbdb324bf9123c0e715f2d709f9f906b9f903a8d3018f000601b201d52097220c9106001a01b201e201000605d201972bd5098609f18ef5c7e5079fe0a381b903a5daa797f701fd82fdf4e10184c4ce92bf3c9f97f1912492db90d70c869eb09d0a91aef3c3099af0ab9103b0baa6c10388fae3db0283bccaa701a8b4cfa756beee8d27a89ae317cba9d50cadc6cb0792c2fd03afaac3018fe3c10182d2db6df3c524d19723c0e715fdc109feef06b9f903aaa50185000501b2013cf32097210c9707001a01b201db0100060bb8019f2bdd098609f7cdf1bdfd07a4c1d39cb103a7efa5e9ff01fea996d99901859bd584873cc6e0eac924aaba8cdf0c8e93aef50a988386eb09a0f6d4c903b2d6acf9038afcf1c30284e781af01a9a39eaf56f7d5e527c2848b17dae8ed0cb5d5b307979bd503b1c5eb0190c1f90183a8c36ebbdd24e99f23c0e7168bf90a85b706b9f903acbd0185000601b9019b2097210c9f06001a01b901d1010103000707a901cd02000ca32be1098609faedafb98907a6f2aba9ed03a8f9e5938301fefca38bb50185c798bceb3cdac5a7a524b6a9cae30c928deea10a9bad90bf09a3f9e9a503b3e4b095038bfdf8b70285bc9cf301a9dac5f3579489d127cef8df17e2c8b90cb9dce70799c88103b2d3bf0190f1950183d3b76edfe924f5a323c0e71693950a88db06b9f903adc90189000601b501af2097210ca306001a01b501cc0100050ccb01c302000cab2be909860a81acabafa107abd3dbc4e503ab8ee3e58b0280a2bbefed01869e9faeb33d828ea0dd24ce88c6eb0c9a82ecf90aa281a3e709aa8092dd03b680b6cd038e80869f0286e6d3fb01aac994fb57ccf1a927e8e28717f287d10cc1ebcf079ea0d903b4eee70191cfcd0184a99f6fa881258dab23c0e716a1cd0a8fa306b9f903afe10189000601b201d72097210cab06001a01b201c20100060cbc01af2bed09860a84cbe9aaad07ae84b3d2a103ac99a38e8f0280f5c8a2890186c9e2e7973d95f2ddb924d9f884ef0c9dfdaca50aa5abadbb09ad83a7b903b78eb9e9038f818d930287bbefbf01ab80bcbf57e9a59527f5d6db17f9e79d0cc5f38307a0cd8503b5fcbb0191fee90184d4936fcc8d2599af23c0e716a8e90a92c706b9f903b0ed0185000501de013deb2097210caf07001a01de01bd010100002704021b170118090501020201010318180609021900070101011c000000070a030512101d21430401010c12000a0bf8010cbd2bfb098607b6aee881b303affe80dddd028398b3d1eb0187e28eedf53ddb92b1fb2583be9dfd0cabea89ff0ab0fecfa109b7ceaffb03baffc58b0392c4e5a90289e68fed46000601ab01c0fad528a2ef8115fab8dd0bc091c305e0b4b713000601ab01a48b70cab725c3bd23c0e716c28b0e000701ab01b4d702000601ab01b120971f0cbd06001a01ab01ad01000506da01a902000cc12bff098607b8dfc08eef03b188c086e10283ebc0848701888dd2a6d93deef6eed7258faddc810cafe4c9ab0ab4a8d8f509bad1c4d703bc8dc8a70393c5ec9d028abbabb149000501af0150dae2b928afe3d51681bde10bc3e9bf05e2a0c314000501af0193d3a770eec325cfc123c0e716c9a70f000701af01b5e301e1a175ff3ec520971f0cc10e001a01b001a801000801b0010da302000cc72c85098607bca8c4a38903b2d89f84a70284e892cfb10188cef7bbef3e8ccdc9e125a194f9870cb5dca8ad0ab9a7e7b309bf96a3e103bde2cd91039587b6cb028bbb94d74a000601ad0181be8f28c392d3168c85a70bc9adb905e582d513000601ad019a9171a4d525e1c723c0e716d4910e000801ad01b501000701ad01e320971f0cc706001a01ad01a20102000001070081000cc92c87098607bdc0f0a9e703b39dbed8e9028591d8e8bf0188e4d998a13e96bfe88f25a78cd8890cb7d9c8830abafcec9d09c0d7ee8f03bea9cedf0395c7fa85028be5e2b950000601a9018eb28128c9ccfd168fc7e90bcb99b705e5f8db13000601a901b1df71b6db25e7c923c0e716d7df0e000701a901b7fb02000601a9013eed20971f0cc907001a01a9019f01000601a901cd2c8b098607bff1c8b7a303b4a7fe81ed0285e4e59adb0189909cd1853eaaa4a4eb25b2fc968d0cbbd487af0abea6f5f109c3db82eb03bfb7d1fb0396c980f9028cbafdfd45000601a901a899e528d6c1d11696cced0bcef1b305e7e4e713000501a90194e0fb71dae725f3cd23c0e716defb0f000701a901b98702000701a9018120971f0ccd06001a01a9019b0100050598010cd32c91098607c3bacccbbd03b5f7dcffb30286e1b7e6850189d1c1e69b3ec7fafff525c4e3b3930cc1cbe6b10ac3a684af09c89fe1f503c18cd6e503988acba7028dbae7a346000601ac01cef5bb28e9f0cf16a194b30bd4b5ad05eac6f913000601ac01a7e57290f92685d323c0e716e9e50e000701ac01bad902000701ac019f20971f0cd306001a01ac0195010100000d9302000cd52c93098607c4d2f8d29b03b6bcfcd3f502878afdff930189e7a3c2cd3ed1ed9ea325cadb92950cc3c986870ac4fb899909c9e1aca303c1d3d8b30398cb8ee1028de5b5854f000501a60151dbe9ad28f0aaf916a4d6f50bd6a1ab05ebbcff14000501a60195bfb372a2ff268bd523c0e716edb30f000701a601bb9f02000701a601a920971f0cd506001a01a60192010200000d8d02000cdb2c99098603b88cdbd1bb028887d0cabd018aa8c8d7e33eefc3f9ad25dcc2af9b0cc9c0e5890ac9fa97d709cea68bad03c3a8dd9d039a8cd98f028ee59eab490006019d0182c5832983d9f716af9ebb0bdbe5a505ee9f91130006019d01869d72d991269ddb23c0e716f89d0e0007019d01bcf1020007019d01c720971e0cdb06001a019d018c01020000000ce52ca309860289d7afc883018b95b1a5dd3fa0ff919325fa998aa50cd3b383b70ad2a3afe909d5edff9303c68be5a3039ccfaab10290baa39501a39cf4f752c388bd29a3fdc916c0eb850be5819b05f2edaf02fbefc10196fca373b3af26bbe523c0e7178aa30de9f1078cfb03bfcf01f7f30181ed3ff920971d0ce50be70add0983038101e701a5694d372321150f0b07050301130d81010101a0003f0101000100
      (by decide) ⟨771, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1373component_01Block24 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,true⟩,⟨1511,2,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 132 0xe810200050601f10100050601e90100050601e50100050601dd0100050601d30100050601cd0100050601c30100050601bf0100051e01af023a0e1107182e0101090a05140303160110050200000dab1900050601a30100050601a101000506019d01000506019701000506019501000506018d020100000d8302010900450101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_01Block25 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,2,true⟩,⟨1511,1,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 136 0xe810200050601f10100050601e90100050601e50100050601dd0100050601d30100050601cd0100050601c50100050601bf0100052201af0212081a1817010d0407250402020201090404070114050200000dab1d00050601a30100050601a101000506019d01000506019701000506019501000506018d020100000d8302010900450101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_01Block26 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,false⟩],1513,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1373component_01Block19 (.cons fangEightIntervalAt1373component_01Block16 (.cons fangEightIntervalAt1373component_01Block13 (.cons fangEightIntervalAt1373component_01Block10 (.cons fangEightIntervalAt1373component_01Block7 (.cons fangEightIntervalAt1373component_01Block4 (.cons fangEightIntervalAt1373component_01Block3 (.cons fangEightIntervalAt1373component_01Block22 (.cons fangEightIntervalAt1373component_01Block21 (.cons fangEightIntervalAt1373component_01Block20 (.nil)))))))))))
      32 264 0xbfb2bc5098615c2fceddbab09e4a1bdc0e50796a9cf9eb903a1b5e9eaf701fab9f2d9e10183989dcdbf3bd0eac69123e3d9c3d70bf6c8c19d0a8497c2c30985da9a8d03ac87ebc10381f3b3af0280eb8da701a5b1bacb55ceaf8d26f589e317acd2d50c9dbdcb07828cc903aaf9c3018ea8c10180a6af6bf6f123fcfb23e4f315cafd09e7f306b9f903a2d101e1a175ff3be72097220bfb0bf30add0983038101e701a5694d372321150f0b07050301130def0101b5000d51010d89020100000d810217201118110302012e01010106070405020112050cff020300000cfb2500050601ed0100050601e90100050601e30100050601e1020100000cdb020109003d0101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_01Block27 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,true⟩,⟨1499,1,true⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 2431 0xc912bc3098615bec3a7919909e29ecbfc970794ebe2b0b303a0dfc3fedd01fa868f98eb0182fd8e86f53bc4c0c8fb23dca6defd0bf48cf4ff0a828e84a10996abcc8703abafac8b0387b999ad0280b680ed01a7e1d48155bcd5cf26ed848117a7e8e70c9af9f9078f80bb03aaa1a1018e8b8b018292ad6dbdb324bf91239cdb15f2d709f9f906b9f903a8d3018d000601b801d52097220c9106001a01b801f301000601b801972bc9098615c993c1e9cf09e788efb0810798b195f8c503a2adcfe5ab01fb81e389cd0183bdf0ecd33be1f98ebd23edfbef8b0bf9fecfd90a87888987099af0ab9103ad82d8ad0388fae3db0281b4e89b01a8b4cfa755e6f88927809fa717b3acb10ca0feef0792c2fd03abf487018ed1ad0182d2db6df3c524d197239cdb15fdc109feef06b9f903aaa501e1a175ff3cf32097220c970197001a01b201eb01000605f8019f2bd1098609edc19ecab9079d8ddad8dd03a4c0b4ee9301fca6d2f5a50184949f9efb3c8999eb952485c2d9f30c81ebc8d10a8dd5ba8f09a0f6d4c903af9cbe85038afcf1c30282ddf28301a9a39eaf569fa6812799eeaf17c2dbe90ca985b707979bd503ae8d8f018faf850183a8c36ebbdd24e99f239cdb168bf97c000701b501acbd02000601b5019b2097210c9f06001a01b501e101000509fd01dd02000ca32bd5098609f0ddb697d5079fbbfd88e903a5c9e7b2c701fcf98aeb910184bfb6b88f3c9cea99c12491a68fa70c85e2858d0a90fc92d309a3f9e9a503b0a9b0f1038bfdf8b70283b2b6f701a9dac5f356bbbcfd27a6d5f317cab3c50cad88db0799c88103af99d3018fddf10183d3b76edfe924f5a3239cdb1693950180000701b501adc902000601b501af2097210ca306001a01b501dc010203000704c001d302000cab2bdd098609f795e5b28d07a498c1e98103a7dcccbbaf01fe9dfad6e9018595e4eab73cc48af69924a8ecfa8f0c8dcefe850a97c9c3db09aa8092dd03b2c396c9038e80869f0284dbc0df4f000601dc01cce7d327c0a4fb15dae28b0bafc5d505d2a9ed13000601dc01bbc96fa881258dab239cdb16a1cd0e000701dc01afe102000601dc01d72097200cab06001a01dc01d2010200002e04390c02190c0b0107020a02040e00000002040203010231781401020515170a0c0301122a000a0dea010caf2be1098609fab1fcffa907a6c6e4998d03a8e5feffe301fef0b2ccd50185c0fc83cb3cd7dba4c524b4d0afc30c91c5bac10a9af09c9f09ad83a7b903b3d089b5038f818d930285b085d34c000501ae014fe6cfb727cd8cbf15e1e78f0bb39dd105d4948914000501ae0190eab56fcc8d2599af239cdb16a8e90f000701ae01b0ed01f5f775ff3deb2097200caf0e001a01af01cd010006048e01bd2bef09860a85d4cfcdcb07aee8dcc1b703acc6efef99028190f6a98f0186d88d9bd13d9cb4c6df24ddecaab90c9fa48e930aa6b7d28d09b7ceaffb03b7bd9baf0392c4e5a90287d7f6e94b000601b601c0fad527f9f6ed15fab8dd0bc091c305dac7eb13000601b6018eaf70cab725c3bd239cdb16c28b0e000701b601b4d702000701b601b12097200cbd06001a01b601bd01010300060788010db902000cc12bf309860a88f0e79ae707b196fef1c303add0a2b3cd0281e3ae9efb018783a4b4e53db084f58b24e9cfdfed0ca39acacf0aa9deaad109bad1c4d703b8ca8e9b0393c5ec9d0288acbbdd50000501a90150dae2b92886deb11681bde10bc3e9bf05dcb28714000501a90192bd9b70eec325cfc1239cdb16c9a70f000701a901b5e302000701a901c52097200cc106001a01a901b801000509d0010cc72bf9098607b4dcb2b9d503af9eae9a9b0282df828fdd0187c4879ac33dcdbdbacd24fba4effb0ca98ca5a90aaed8afb709bf96a3e103ba9dbabd039587b6cb0289aba38b46000601a90181be8f2899f9d7168c85a70bc9adb905df91b113000601a90183bd71a4d525e1c7239cdb16d4910e000801a901b501000701a901e320971f0cc706001a01a901b101000605d801c92bfb098607b5f3c3d1db03afe387bcb50283889e8ad30187d9d2e78d3dd7a5d1e3258196cad50cab87c3c70ab0abdbd909c0d7ee8f03bae3f3f30395c7fa850289d5c5c545000601ac018eb28128a0adb9168fc7e90bcb99b705e086bf13000601ac019af371b6db25e7c9239cdb16d7df0e000701ac01b7fb02000601ac013eed20971f0cc907001a01ac01af01000505d801ab02000ccd2bff098607b8a1e681e703b0ecba80e90283dad680bf018884ea80a13deaf6808f258cfa80890caefe80830ab3d2b49d09c3db82eb03bbf0e6df0396c980f9028aaa8ab949000601ac01a899e528ad94fd1696cced0bcef1b305e1f0db13000501ac0193c9df71dae725f3cd239cdb16defb0f000701ac01b98702000701ac018120971f0ccd06001a01ac01aa010200000da502000cd32c85098607bbe799c9f903b2bac5e7b70284d6a9f1a10188c5cce5ff3e88aec5d1259ecf90970cb4efdadd0ab8ccb98309c89fe1f503bdc4938103988acba7028ba8f1e74f000601d701cef5bb28c0b0a316a194b30bd4b5ad05e4d08513000601d70190817290f92685d3239cdb16e9e50e000701d701bad902000701d7019f20971f0cd306001a01d701a4010200000f021f13010401013f01070102020e00000022022f012b010214060e0302120c0e260007048301010700810000000cd52c87098607bcfeaae1ff03b2ff9f89d10284ffc5ec970188db98b2c93e9296dce725a4c0eaf10cb6eaf8fb0aba9fe5a509c9e1aca303be8accb70398cb8ee1028bd394a14d000501a90151dbe9ad28c6e48516a4d6f50bd6a1ab05e5c59314000601a901a7b772a2ff268bd5239cdb16edb30e000701a901bb9f02000701a901a920971f0cd506001a01a901a101010000000cdb2c8d098607c0c3deaa9103b4cdaaf09f0285fb99dcf901899bfb98a73eafcfa2a925b695faff0cbcdcd3d50abf99ea8b09cea68bad03bfddf8d9039a8cd98f028cd1fbcf4c000601a60182c58328d9ffab16af9ebb0bdbe5a505e8a4bd13000501a60194edd972d991269ddb239cdb16f89d0f000701a601bcf102000701a601c720971f0cdb06001a01a6019b010100000d9102000ce52c97098603b7a4e99ba10287c9a5c3c7018a87f597993ee0d8969725d3cec0c10cc6c4eaeb0ac7bac7b509d5edff9303c2be97e7039ccfaab1028ea5a7f101a1f6feab52c388bd28fa829516c0eb850be5819b05ecee8302f8edad0195e2e773b3af26bbe5239cdb178aa30de9f10785df03bfcf01f5f70180e93ff923911e0ce50bdb0add0983038101e701a5694d372321150f0b07050301130d90010201a900390101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_01Block28 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,true⟩,⟨1499,2,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 146 0xe0100050186010e830200050601fb0100050601f50100050601ed0100050601e30100050601dd0100050601d30100051c01cf020101183a0104020201012c140a021000063a01bf0100050601b90100050601b30100050601b10100050601ad0100050601a50100051c01a302710d0f0f33021f180b02040502010e050200000d9d020100000d9302011f00450101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_01Block29 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,2,true⟩,⟨1499,1,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 197 0xe01000501b8010e830200050601fb0100050601f50100050601ed0100050601e30100050601df0100053901d502111b182803010101011d08090316020110050dd31600053501cf020202023118060b04022c02020a080404101300055501bf0100051d01bb020e09011107165a1f192505070c050db9020300000db31800050601b10100050601ad0100050601a50100052601a3020a0102030103020119160218670b0301011921040403010418050200000d9d020100000d9302012900450101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_01Block30 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,true⟩,⟨1493,1,true⟩],1573,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      27 1999 0xddb02000cab2bd7098609f28ac2b3c307a0baf4fb8f03a683c0e6c101fd9bda8aa70184d1c7c8b93ca589a0f724969f93e10c87b586cb0a92add3d509aa8092dd03b0e4c6c7038e80869f0283d5f79150000601af01cce7d327ac86b515dae28b0bafc5d505cfb7e313000501af018ff1c76fa881258dab238ad516a1cd0f000701af01afe102000701af01d72097200cab06001a01af01da01020000000caf2bdb098609f5a586e9e707a2e7fcbcc303a78cacf8cd01fdede7e1fb0184fcc8d1e53cb8cfc88b24a1fcc4ed0c8ba9c1cf0a95d2d3d109ad83a7b903b1f0f19b038f818d930284aa90dd52000501db014fe6cfb727b8e7b115e1e78f0bb39dd105d1a18714000501db0190a09b6fcc8d2599af238ad516a8e90f000701db01b0ed02000601db013deb2097200caf07001a01db01d5010100000518050d5f04030c0301030203010e000000011602080e02700303021818140301011028000b039701bd2be909860a80c1f6a7e507ab85d6e1b903aaeba7b7f702808d97d4e10186938cb2bf3cfd85d19124cb83b0d70c9981909d0aa19493c309b7ceaffb03b5dc86c10392c4e5a90286d0eaa74b000601b201c0fad527e5bae315fab8dd0bc091c305d7d1c513000601b201c3c170cab725c3bd238ad516c28b0e000701b201b4d702000701b201b12097200cbd06001a01b201c501000504ba01c102000cc12bed09860a83dcbade8907adb2dea2ed03abf493ca830280dfa5acb50186be8dbbeb3d90cbf8a524d6e0e1e30c9cf5cba10aa4b993bf09bad1c4d703b6e8b1950393c5ec9d0287a583f34f000501df0150dae2b927f29bdf1681bde10bc3e9bf05d9bae914000501df0191f29570eec325cfc1238ad516c9a70f000701df01b5e302000701df01c52097200cc106001a01df01c0010200001b0401010201171006290104010101014601010214000000400304010e080212062d0101011818100303020131000c0a8901c72bf3098607b0f6a9c4fb03adc1b5e5950281dab9eff30186fecf89ed3dadf5b38324e8acebb50ca2e4a3e70aa9b0d3b909bf96a3e103b8baf193039587b6cb0288a3aaa545000601a90181be8f2885ad99168c85a70bc9adb905dc98df13000601a901b89371a4d525e1c7238ad516d4910e000801a901b501000701a901e320971f0cc706001a01a901b9010006048201c92bf5098607b28ceda5d503ae85ebee9b028283c0dbdd0187948fcec33db7d8c6cd24ee9bc3fb0ca4dec1a90aab8393b709c0d7ee8f03b98186bd0395c7fa850288cdb78b45000601ac018eb281288bddd7168fc7e90bcb99b705dd8db113000601ac01cfbd71b6db25e7c9238ad516d7df0e000701ac01b7fb02000601ac013eed20971f0cc907001a01ac01b701000505dd01b302000ccd2bf9098607b4b9f4e78903af8ed880a70282d5ceb3b10187bf90d7ef3dcb9eede124f9f8f5870ca8d2fcad0aaea893b309c3db82eb03ba8db1910396c980f90289a1d0d749000601ad01a899e52898bed31696cced0bcef1b305def6d513000501ad0192fe9171dae725f3cd238ad516defb0f000701ad01b98702000701ad018120971f0ccd06001a01ad01b20102000001070081000cd32bff098607b7fdc0899703b0dbfa9bb90283d0e2f6ef0187ffd2a5f13de8c8a8bf258bc4fed90caec1d4f30ab39fd3ad09c89fe1f503bbdff18f03988acba7028a9ff78950000601a901cef5bb28abd08d16a194b30bd4b5ad05e1d4cb13000601a901c48f7290f92685d3238ad516e9e50e000701a901bad902000701a9019f20971f0cd306001a01a901ab01000505ef010cd52c81098607b99483e9f103b1a0b0a4bf0283f9e9e2d901889592eac73df2abbc892591b3d79f0cb0bbf2b50ab4f293ab09c9e1aca303bca686b90398cb8ee1028aca83ef46000501db0151dbe9ad28b280cb16a4d6f50bd6a1ab05e2c99d14000501db0193dbb972a2ff268bd5238ad516edb30f000701db01bb9f02000701db01a920971f0cd506001a01db01a9010100000f060315031817010c09031c0f05060f0316000516012202180c0c180e01010305201c05040201011213000b038301db2c87098607bcd7cf8bff03b2edd2bfd10284f4fea6970188d5d4b8c93e8fd4f6e725a2ffe0f10cb6aacafb0ab9e9d3a509cea68bad03bdf8c6b7039a8cd98f028bc8aaa145000601a60182c58328c5928516af9ebb0bdbe5a505e5a79313000501a60194a1b772d991269ddb238ad516f89d0f000701a601bcf102000701a601c722ff1f0cdb06001a01a601a3010100000d9902000ce52c91098603b5c3e0ecef0286c2a0c1a90189c1978ff73ec0c4d8d925c0a99bcf0cc08ddec50ac286939b09d5edff9303c0d7b189039ccfaab1028d9aea9f49000501c50152c388bd28e584bb16c0eb850be5819b05e9eead14000501c50195968973b3af26bbe5238ad5178aa30f000701c501bfcf02000601c5013ff922ff1e0ce507001a01c50198010200001a010301041404192c0103050112180c0b021200000002030102021701182307030101011701050e05191430000a0198010cf92ca509863fa2a49cbd25fafc918b0cd3d485d90ad2bf938709e4fde6df03c69586ad03a1d4ccf50290bfea9b01a1a4838553c48fb129a4e9a716e484990bf7b98705f2fce102f7aca30196ffad7d8ee126f7f9238ad517aeaf0de9f107829103c58b01f4f90180a740dd22ff1b0cf90bd50add0983038101e701a5694d372321150f0b07050301130d830101018e002d0101000100
      (by decide) ⟨786, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_01Block31 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,true⟩,⟨1493,2,true⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 232 0xe8b022e011801300b04020202020130020702040202020101010118050200000e832200050601fd0100050601f50100050601eb0100050601e70100050601dd0100050601d70100052a01c70203030202010700052a0111061602015418080201010e0a180c0902021c1300052001c10100052001bb02140503184402010117010f020208060602081400063301b90100050601b30100050601ad0100050601ab0100052101a5020602040201090f08040507018d03181816010212050200000d99020100000d85021502013008100c090318090807090301040601011405023a00450101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1373component_01Block32 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,2,true⟩,⟨1493,1,true⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 214 0xe8b021d0201041417190d040402012613070913000568010e830200050601fd0100050601f50100050601eb0100050601e70100050601dd0100050601d70100052601c7020f0405010115030a0d240204060118180a06010302010101181b00051e01c10100051e01bb02230904180e170103030201013009040c101300052c01b90100050601b50100050601ad0100050601ab0100051a01a5020c09041f131d1f290c0903010c050200000d99020100000d85020f0813084002220005010101180d0402020c040407011605020e00450101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_01Block33 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,true⟩,⟨1493,1,false⟩],1495,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1373component_01Block30 (.cons fangEightIntervalAt1373component_01Block31 (.nil)))
      23 1807 0xecb0200052001b902180302070e141a1f02032f0109060202020412050200000ea7021c000604e2010101000901010b01e001db2b87098614d4a19c9cfd09b1f7e9f5f306f1b5dedeff0390d2cdfcd101f0b1c8b1977df5b28dc9399e8b91e722abd3bdf10bb99be9fb09d0c9d4a508edc0f4ad039aedf1b702f9eafc8f01f6c1f7a101a1f6feab5295fd8b25acf38516b4c5830bdec8dd06efa9e90399e5a50188ccb77dcf8f69d691239cdb238ad515919d09cdd306b9f90399f10189000501e0013ac72097220bdb07001a01e001c9010100000f080202024f0b040101010c1f051801100000000f140d150b04141018210d030c26000a04d5010be72b93098614e9b6dfe9d109bbc7b798df06f8bcf5a39b0393ed92b2f501f2a7f1b8937ef6b5a9cd39d8de87a322ceebd1950bc4f99b8709dab8d49908f6cab2c1039e92f1b302fcee90eb01f8bec48501a39cf4f752ea96d725d395f916cbc0af0beaccb106f6aeed039d89990189d8b37ecfeb6ac2b523c0e7238ad515a6f109d7bf06b9f9039d95018a000601b601832097220be706001a01b601b701000504d7010bf32b9f098614fecca3b6a509c59784bbcb06ffc48be7b7039787d6e99901f49e9abf8f7ff7b8c5d13a93b0fcdf22f283e4b90bd0d6cc9309e4a7d48d08ffd3f0d503a1b7f1af02fff1a5c701fabb90e901a4c2ebc353beb0a325f9b8ed16e2bbdb0bf6d08506fdb3f103a0ad8d018ae4af7fd0c76baed923e4f3238ad515bcc509e1ab06b9f903a0b9018a000601bb01bf2097220bf306001a01bb01a5010100000e9b02000bfb2ba70986158cdad0bedd09cbcc8da89307849e9aea9f039999af8db101f5c2b5eeb70180cdbad8a93ababdcb872389bec6d10bd8bfc29b09eaf1d4850985da9a8d03a3d0c6d70381f3b3af01fbe3c48101a5b1bacb53f6c1ab2692fae516f1e3a30bfed2bd07828cc903a2c585018bc1d70180a6af6bf6f123fcfb238ad515cafd09e7f306b9f903a2d10195000501e6013be72097220bfb07001a01e6019a01020000010b26181104020116060f04010213041000000006100102021106012d03140201310b0e102a000a08da010c872bb3098615a1f0948bb109d59bdacaff078ba5b1aebb039cb3f3c3d501f7b8def5b30181cebdf4ad3af590c0c323acd6d9f50be49cf3a709f4e0d3f9098ee3d8a103a6f5c6d30384f6c88b01fde090e501a6d7b19754cadaf726b99dd91788decf0c8ad691078991cd03a5e8f9018ccdd30181a78b6ce39524a187238ad515e0d109f1df06b9f903a5f501e1a175ff3ca32097220c870198001a01b8018901010000000c8d2bb9098615acbaf5f1db09da83c19cb5078ee8fcd0c9039e8195dee701f8b3f3b8f101828effc2af3b92b9fba123bea2e3c70bea8bcbed09f9d893f30993a8b7ab03a8c886d10386b892b901fedeb79701a7aaacbd54f4e7dd26ccaf9317949ca50c90d7fb078cd48f03a7baf3018d93d10181e7b96d99a724b38d238ad515ebbb0189000701bf01a7c702000601bf01c12097220c8d06001901bf010e8101010000010700810dfd02000c912bbd098615b3c28cb5f709dd9e85d2d90791968491fd039f8a81f0f301f9868190c50182ba80cbdb3ba680a2b523ca8094d30bee8086f109fcfd93ef0996abcc8703a9d4b1a50387b999ad01ffb2d0e301a7e1d4815590f0a126d9908f179bf0890c94d997078f80bb03a8c6ef018dc2a5018292ad6dbdb324bf91238ad515f2d70191000701bb01a8d302000601bb01d52097220c9106001a01bb01fc010200000df502000c972bc3098615be8cee9ca109e285eca48f0794d9cfb48b03a0d7a48c8501fa8195d4830182fac299dd3bc3a9dd9323dbcc9ea50bf3eedfb70a81f4d3e9099af0ab9103aba6f1a30388fae3db0280b0f79501a8b4cfa755bafd8726eca1c917a7addf0c9adb810792c2fd03aa98e9018e88a30182d2db6df3c524d197238ad515fdc1018c000701b801aaa502000501b8013cf32097220c9707001a01b801f401000502e9010c9f2bcb098615cc9b9ba4d909e8baf590d70799b3deb6f303a2e8fcb09d01fba5b183ab0183d0c4acb53beab6abbb23f38780bd0bfbd7d5bf0a88bed3e109a0f6d4c903adbfc6cb038afcf1c30281d9aaad01a9a39eaf55f38e8f2785e3c117b6d5a70ca2ddb907979bd503acb0e1018ee5cb0183a8c36ebbdd24e99f238ad5168bf90183000701b101acbd02000601b1019b2097220c9f06001a01b101e9010100000de502000ca32bcf098609ebd5b9c6fb079be0e5f8a703a3f1e8c2a901fbf7bedaff0183fbc5b5e13bfdfcd2cf23fee4b1c90bffcc90c30a8be3d3dd09a3f9e9a503aecbf19f038bfdf8b70282adc3f901a1a483854f99988b2792c4bd15ccd8830ba895dd05cbe59b02f7aca3018f949f6edfe924f5a3238ad51693950de9f107829103adc901f4f975ff3daf2097200ca30bd50add0983038101e701a5694d372321150f0b07050301130de4010201b4002b0101000100
      (by decide) ⟨747, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_01Block34 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,false⟩],1495,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1373component_01Block26 (.cons fangEightIntervalAt1373component_01Block23 (.cons fangEightIntervalAt1373component_01Block24 (.cons fangEightIntervalAt1373component_01Block25 (.cons fangEightIntervalAt1373component_01Block27 (.cons fangEightIntervalAt1373component_01Block28 (.cons fangEightIntervalAt1373component_01Block29 (.nil))))))))
      16 1179 0xa14010b07ca01af020100000e9f07000607c4010807ca01e72b99098614f491eca69f09c0b6d491b106fc85f9b7b50395bcf1b0bb01f3a4c483bd7fb7dabee339f6b4e2ad22e0d2ee9b0bcaf0fa8909dfb7e2d708f6cab2c1039fe7f69d02fcee90eb01f9beadab01a39cf4f75394e4b925e6c4f716d78fe10bf0d7bf06f6aeed039eddd7018a9f9d7ecfeb6ac2b523c0e7239cdb15a6f109d7bf06b9f9039d950189000601ba01832097220be706001a01ba01ad01000502f2019d02000bf32ba509861589b2a1d78b09ca8b9af985078390e0c7d90398d988fdd701f59bebe5810180b9a08a9f3ab1a5edb12383fd8eb70bd6d4afbd09e9abeca3410006069101a38ecee1040006069101fbbbfc8704000506910153e9a9ad268cfbc316ee96f50bfce1ab100005069101a283a3018babe107000a0691019cdb0200180691011a01b8019c01000504ae010bfb2bad09861597c7eff7d309d0c3ca93bd0787eda5a7f1039aebee86bf01f6c0dbd0d901818fcebcc73ad8c6ca89239bc3f99f0bdec1a8b509eff99dab3e0006069401a5a8b4b9040006069401fce585ef040006069401a1d7a526a6cacb16fdc6ad0c84e7f30f0005069401a49cab018c89b907000b0694019cdb0200180694011a01bb019101000804d9010c8702000504d901ace8a5a8bf09da9890fb91078ef88cb895039e8885d3db01f8b883b29d0182919488833b93b7d58d23beee99bb0beaa4dde909f9eda6f7098ee3d8a103a8cf8cfd0384f6c88b01fee2d4cb01a6d7b19754f69c9926cd81971794cdc10c90f1df078991cd03a7c1f7018d95fd0181a78b6ce39524a187239cdb15e0d109f1df06b9f903a5f50185000601bb01a32097220c870bdb08001d04d9010df902000c8d2bbf098615b7b8c080f509df82b4aefb0792bdc080a7039fd691baa901f9b3d7a2ff0182d1f6ede13bb0f09acf23d0c3a9c90bf096b8c309fee7abdd0993a8b7ab03aaa2b99f0386b892b901ffe1bbf901a7aaacbd55a0bed326e09cbd17a0918b0c96f6d5078cd48f03a994dd018ddc9f0181e7b96d99a724b38d239cdb15ebbb09f6d506b9f903a7c70190000501e3013cc12097220c8d0bdb09001701e3010df8020016039e01100a010e8d020104000702f6010bf32bb10986159efe9e98d709d3f3c7f3f9078aaa8a889d039bfbeda6d301f7978eb0e50181bcef93bb3aed8fced523a7efe2b30be2cff69109f3b49ccf08ffd3f0d503a6bc89c502fff1a5c701fdbdd2c301a4c2ebc354bf9bc126b480ef1785cda90c8983f706fdb3f103a5afcf018cbac57fd0c76baed923e4f323c0e715bcc509e1ab06b9f903a0b9018b000601bb01bf2097220bf306001a01bb018b010100000e8102000bfb2bb9098615ada2aee9bf09dab2c3ea91078f8bbaa395039e90ebf8db01f8bda7959d018293f685833b94d8c88d23bfcedebb0beac4f4e909fa88aff70985da9a8d03a8d88ffd0381f3b3af01fee889cb01a5b1bacb54f8839926cdea9717958cc10c9192df07828cc903a7caf7018d98fd0180a6af6bf6f123fcfb23c0e715cafd09e7f306b9f903a2d101e1a175ff3be72097220bfb0be70add0983038101e701a5694d372321150f0b07050301130e80010201be00170101000100
      (by decide) ⟨747, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_01Block35 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,true⟩,⟨1489,1,true⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      31 2422 0x60ceb01972bbf098615b6dde193ad09ded994f1c307929fa0b18f039fc8b1d0c101f9abb7b0a70182cdcde2b93baef4e6f723cfacbde10befe494cb09febd85d5099af0ab9103aa94acc70388fae3db01ffd9819101a8b4cfa7559dd5db26def8b5179faed30c96c38d0792c2fd03a986d5018dd7c70182d2db6df3c524d19722fed115fdc10182000701b401aaa502000501b4013cf32097220c9707001a01b401f90100060cdb019f2bc7098615c4e7a2e18509e58c8494eb0796f7e0f5d703a1d9ac86f901facf9ab7af0183a3b2b5b13bd5f480ff23e6df9a990bf7cab3b30a8584e4ed09a0f6d4c903acaca1cf038afcf1c3028180fac951000501b1014effb0a726f8b1cd15c5d2ff0ba4bde105c8878b14000601b101b4cf6ebbdd24e99f22fed1168bf90e000701b101acbd01f4a575ff3d9b2097210c9f0e001a01b101ef010005049001eb02000ca32bcb098609e8a5bbe6bf0799a48197fb03a2e1e9a29501fba18bfaf30183cea4deed3be9b3ce8323f2b8c8b50bfbbdc2e70a88a8d4b909a3f9e9a503adb89c93038bfdf8b70281d4f7a54f000601b10199988b27858e9915ccd8830ba895dd05c9efdf13000501b1018ee3936edfe924f5a322fed11693950f000701b101adc902000601b101af2097200ca306001a01b101ea010005079f01e102000cab2bd3098609eed8ab89e7079dfcc1dcc303a4f2e3d8cd01fcc4ef81fb0184a489b1e53c90b2e88b2489eba4ed0c83a3e1cf0a8ef0b3d109aa8092dd03afd0919b038e80869f0282fcf0dd4f000601ae01cce7d3279ec7b115dae28b0bafc5d505cdc18713000601ae01c09b6fa881258dab22fed116a1cd0e000701ae01afe102000601ae01d72097200cab06001a01ae01e001020000000caf2bd7098609f1f1e2dbbb07a0a8e1fee703a5fba0f3e901fd96e0c5bf0184cefbdba13ca3f2b58f2495c4d3890c8796f1830a9294a39d09ad83a7b903b0dc8bdf038f818d930283d0edb952000501b1014fe6cfb727aba3fd15e1e78f0bb39dd105cfa9db14000501b1018feedf6fcc8d2599af22fed116a8e90f000701b101b0ed02000501b1013deb2097200caf07001a01b101db010005038f01cb02000cbd2be5098609fd8ae5b9a107a8c3d2f6e503a9d8f7938b01ffb5adf1ed0185e58becb33ce89182dd24bebdb4eb0c94e9e6f90a9dd1e9e709b7ceaffb03b4c5f8cd0392c4e5a90285f6e1fb4f000601de01c0fad527d7e88715fab8dd0bc091c305d5d88113000601de0191cd70cab725c3bd22fed116c28b0e000701de01b4d702000601de01b12097200cbd06001a01de01ca0102000021460511054716020201480409060501100000000c010101302b020201210d01030a04030402122c000b09ee01c12be909860a80a49d8af507aaeff3998903aae1b4aea70280879fb5b101868ffe95ef3cfbd0cfe124ca96e3870c98dcf6ad0aa0f5d9b309bad1c4d703b5d1f3910393c5ec9d0286caded74b000501b10150dae2b927e4c4d31681bde10bc3e9bf05d7c0d514000501b10191c09170eec325cfc122fed116c9a70f000701b101b5e302000601b101c52097200cc106001a01b101c501000505b001bf02000cc72bef09860a858ab0c5b307aeb2a3ccbf03acae90979102818289dad70186d0a9d4893d98f083a724dbdce8b10c9ec9cdbb0aa5ebc0e509bf96a3e103b7a3eaf7039587b6cb0287c8d9e14f000601ab0181be8f27f7cfc5168c85a70bc9adb905da9dd313000601ab0185f771a4d525e1c722fed116d4910e000801ab01b501000601ab01e32097200cc706001a01ab01be01000505aa01bd02000cc92bf1098607afc8b3ddd103acf2aee4df0281ab82bcb90186e5e2e8e73da2cfe9e924e1c9bfbf0ca0c395950aa7bdb8cb09c0d7ee8f03b7e9e8990395c7fa850287f2d88f49000601ac018eb28127fdfdeb168fc7e90bcb99b705db91fd13000601ac019d9971b6db25e7c922fed116d7df0e000701ac01b7fb02000501ac013eed20971f0cc907001a01ac01bc010009089f010ccd2bf5098607b1f4d3fff503adfaebfffb0281fcf3fffd018790d592a33db68fb6ed24eda2eddb0ca4b6a4c90aaae1a89709c3db82eb03b8f5e2dd0396c980f90288c6d4eb46000601a801a899e5288adab71696cced0bcef1b305dcfad113000501a80192cbdd71dae725f3cd22fed116defb0f000701a801b98702000601a8018120971f0ccd06001a01a801b701010000000cd32bfb098607b5b784b3ab03afc7c7e8e50282f7dea5a30187d180d0bd3dd3aeeab324fee8f3850caaa2fbd70aafd78fc909c89fe1f503bac7dac303988acba70289c4cff54c000601ab01cef5bb289de5a916a194b30bd4b5ad05dfd7cf13000601ab0191c37290f92685d322fed116e9e50e000701ab01bad902000601ab019f22f31f0cd306001a01ab01b101000504b201af02000cd52bfd098607b6cd94c4bd03b08be6b6b30283a0d787850187e6b9e59b3ddd8ed0f52584d5ca930cac9cc3b10ab1a987af09c9e1aca303bb8dd7e50398cb8ee10289eecea349000501ab0151dbe9ad28a493cf16a4d6f50bd6a1ab05e0cbf914000601ab01a8e572a2ff268bd522fed116edb30e000701ab01bb9f02000601ab01a922f31f0cd506001a01ab01ae010200000da902000cdb2c83098607ba8fc4f7f303b1d8c29f9d02849bc1acab0188a6e5a3b53dfaae84bb25969bcfbd0cb2899abf0ab69eeee109cea68bad03bcdfcfcb039a8cd98f028aecc9ad4f000601dc0182c58328b79ec116af9ebb0bdbe5a505e3a8f713000501dc0193eecb72d991269ddb22fed116f89d0f000701dc01bcf102000601dc01c722f31f0cdb06001a01dc01a80102000010040419140301180e0104020101010526050c0a1900061a01130303140908251108000601010118180c080201021609000a02c8010ce52c8d098603b4addba3a30285e89d9595018992838b8b3eab8d858525b3bb83830cbbe981810abeb8c5df09d5edff9303bfbdc1f5039ccfaab1028cbec19340000501990152c388bd28d785ff16c0eb850be5819b05e7eec914000501990194e2f57ce3ed26bbe522fed1178aa30f0007019901bfcf0200050199013ff922f31e0ce507001a0199019d010100000d8902000cf92ca10986018ae8bedab73f8ccb869925edf9ea8f0ccfa8ce850aceebf3db09e4fde6df03c4f9a6c903a1d4ccf5028fe2b0df01a0ecdbc153c48fb12996d4fb16e484990bf7b98705f0f9ed02f6abc70196cbc97ce3ed26f7f922fed117aeaf0de9f106ffdd03c58b01f4a57ffb40dd22f31c0cf90bd10add0983038101e701a5694d372321150f0b07050301130d88010200000107008101a200370101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_01Block36 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,true⟩,⟨1489,2,true⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 142 0xe910200050601057e010e830200050601fb0100050601f10100050601eb0100050601e10100050601dd0100050601cb0100051c01c70212110117192d02091f020d06010c0e1100053801c10100050601bd0100050601b90100050601b30100050601b10100050601a9020100000d9f024106120201041502040b0a010c050200000d8902011d00450101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_01Block37 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,2,true⟩,⟨1489,1,true⟩],1545,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 169 0xe89020100000e830800050601fb0100050601f10100050601ed0100050601e10100050601dd0100050601cd0100052001c7020d0202030e0a18161601020130090a1100093e01c10100050601bf0100050601b90100050601b30100050601b10100050601a901000520019f021c163608010404031818090403010202030112050200000d8b020100000d8502140b082117120403300b080203010e050d8302033600450101000100
      (by decide) ⟨772, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_01Block38 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,true⟩,⟨1489,1,false⟩],1491,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1373component_01Block35 (.cons fangEightIntervalAt1373component_01Block36 (.nil)))
      19 1443 0xedb0200052001d102200201010e1c141f011a170d01060202010112050200000ebf1b00050601ad0202000606a501170c82010ed902000bd52afd098614c2cfa3f2b709a9f5beee9906ebc58bfbbd038dfcbfcfb301eee4a696857d89efb69b38ed9baff5228eaa83930bafb8d6b109c8ad94af08e8fc95a303988f86e502f8a9b1e101f4efb7a301a1a4838551cfe7e1258d80cf16a1b3c90bd4c5d706ebe7a7039787af0187d7e57d8ee1699fff238ad522fed11586b309c8dd06b9f903989f018e000601e601a92097220bd506001a01e601d801020000220704021918141c18150101010904020403020114000000091c011b150610320c0d0a2800070a9001010700810000000bdb2b83098614cd96b58cd909aedbd2a8d706ef87bcaef3038fc99bb89d01efdf90bbab7dca9af4b5398abae3bb229ff088bd0bb5a5adbf09cda2fbe108edc0f4ad0399e0fecb02f9eafc8f01f5edb2ad01a1f6feab51f9e68f25a08bc116aceda70bdac5b906efa9e90398d8e101889dcb7dcf8f69d691239cdb22fed115919d09cdd306b9f90399f10191000501b6013ac72097220bdb07001a01b601cf01000601b601e72b8f098614e2a4d7c19d09b8a7f99dd306f68c9d95df0392e2d389f101f1d4e585f77ecaf1f0e939c4f9cac722c2fc93910bc0fedbdb09d78ecac508f6cab2c1039d84ee9702fcee90eb01f7e9a8c101a39cf4f752cde2eb25c6a1a516c3e0e30be6c4fd06f6aeed039bfbc50189a9977ecfeb6ac2b523c0e722fed115a6f109d7bf06b9f9039d950189000601b601832097220be706001a01b601bd01000504a9010bf32b9b098614f7b2f9f5e109c1f4a092cf06fd90fdfccb0395fc8adbc501f3cab9d0c37fcbc8ed9d39ffb8b1d322e6889de50bccd889f709e0fa99a908ffd3f0d503a0a8dde302fff1a5c701f9e59ed501a4c2ebc353a1dfc725ecb78916dad49f0bf2c4c106fdb3f1039f9ea9018ab4e37fd0c76baed923e4f322fed115bcc509e1ab06b9f903a0b9018a000601bb01bf2097220bf306001a01bb01ab010100000ea102000bfb2ba309861585bcbbc3b909c8a78fb5f70781e9bec19303988d8591fd01f4ee9cd7cb0180a1adc0953aa6b7cbdb22fdbafa9d0bd4bea8df09e7c1f8c10985da9a8d03a2c0d2eb0381f3b3af01fb8d988d01a5b1bacb53d9ddaf2685f0a116e9f6c70bfac49907828cc903a1b5c1018b91eb0180a6af6bf6f123fcfb22fed115cafd09e7f306b9f903a2d101e1a175ff3be72097220bfb01a1001a01b801a001020000000c872baf0986159acaddf7fd09d1f3b6aaf30788ee9fa7ff039ba6bce3d101f6e3f1a2970181a284bcc93ae0f6b2e723a0c784f10be097d6fb09f1adc7a5098ee3d8a103a5e4c2b70384f6c88b01fd898ea101a6d7b19754adda8b26ac86851780ea830c86c3dd078991cd03a4d8a5018c9db70181a78b6ce39524a18722fed115e0d10189000701b801a5f502000601b801a32097220c8706001a01b8018f01000601b8018d2bb5098615a591ef929f09d6d9c9e5b1078cb0cfdbb5039cf398ccbb01f7dedbc7bd0181e2affae33afe95e6ad23b28d8a9b0be684ae8909f6a3aed70993a8b7ab03a7b6ba9d0386b892b901fe8789ab01a7aaacbd54d7d8b926bf90f7178ca3e10c8cc3bf078cd48f03a6a9d7018ce39d0181e7b96d99a724b38d22fed115ebbb0182000701b801a7c702000601b801c12097220c8d06001a01b8018701000501b8010c912bb9098615ac96cff98b09d9f381b785078edceffdd9039dfbd5e7d701f8b0cd8b8101828da2a49f3b91d5b3b123bde6b8b70be9f7bdbd09f9c79ea30996abcc8703a8c2b4e10387b999ad01fedb868701a7e1d48154f3d7ad26cbedc31793f4f50c90c3ab078f80bb03a7b5a3018d91e1018292ad6dbdb324bf9122fed115f2d70de9f106ffdd03a8d301f4a575ff3cd52097220c910bd10add0983038101e701a5694d372321150f0b07050301130e81010101b500230101000100
      (by decide) ⟨745, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_01Block39 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,true⟩,⟨1487,1,true⟩],1561,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 2247 0xdf302000c9f2bc5098615c18da6bf9b09e3b4cbd6f50795d9e2958903a191c3f2a701faa48f91b101838ce9b9ef3bcbd2ebe123e0cba7870bf5c3e2ad0a83a7edb309a0f6d4c903abe2cf91038afcf1c30280d4e2d756000501ae014effb0a726f1d8d315c5d2ff0ba4bde105c78cd514000601ae019c916ebbdd24e99f22f8cf168bf90e000701ae01acbd02000601ae019b2097210c9f06001a01ae01f2010006079601a32bc9098609e6cdbcf6a1079885cee7e503a299e9d28b01faf5f2caed0183b7d4b3b33bdf8f8bdd23eca2d3eb0bf9b69bf90a86cb94e709a3f9e9a503aceeb1cd038bfdf8b70281a8d0fb4b000601ae0199988b26feb38715ccd8830ba895dd05c8f58113000501ae018ecacd6edfe924f5a322f8cf1693950f000701ae01adc902000601ae01af2097200ca306001a01ae01ed010006079601ab2bd1098609ecff9fb4f9079cdda88d9d03a4aab591d301fc99b9bde501848daaa6bb3c8687cbd52483d1adb30c819b8f910a8d91e3cf09aa8092dd03af85f6c5038e80869f0282d0adc34b000601b501cce7d32797e7ef15dae28b0bafc5d505ccc5d913000601b501a7c56fa881258dab22f8cf16a1cd0e000701b501afe102000601b501d72097200cab06001a01b501e3010009079001df02000caf2bd5098609f09890d4a5079f8994dff903a5b2daf1b701fceb9cf7a10184b8959fff3c99c3ebd1248fa8da970c858dc8dd0a90b58b8309ad83a7b903b091d981038f818d930283a49be74f000501d4014fe6cfb727a4c2a315e1e78f0bb39dd105ceae8514000501d4018fd6816fcc8d2599af22f8cf16a8e90f000701d401b0ed02000501d4013deb2097200caf07001a01d401de010200000f0232010b1f0301010d0c2b05010e0000001204110f48101b1902030a22000a0de6010cbd2be3098609fbaf9d81ff07a7a2d181bb03a98fdf80d501ff89b980b30185ce8bc9ad3cddd6dbc324b89ab6f50c92de92a70a9bf0d4f909b7ceaffb03b3faf1d30392c4e5a90285c9dde54c000601b101c0fad527d0fed915fab8dd0bc091c305d4db9f13000501b10190f8d370cab725c3bd22f8cf16c28b0f000701b101b4d702000601b101b12097200cbd06001a01b101cd010005088601c902000cc12be7098609fec88ea1ab07a9cebdd49703aa9884e0b901ffdb9cb9ef0185f8f6c2f13cf192fbbf24c3f1e3d90c96d0cbf30a9f93fcad09bad1c4d703b586d48f0393c5ec9d02869dcc894f000501ae0150dae2b927ddd98d1681bde10bc3e9bf05d6c3cb14000601ae01a78f70eec325cfc122f8cf16c9a70e000701ae01b5e302000601ae01c52097200cc106001a01ae01c8010006048501c72bed09860a83adb890ad07ad90a0d0a103abe4bdb08f0280d5f1d0890186b996f9973d8eadabb924d5b4e6ef0c9cbca2a50aa488f7bb09bf96a3e103b6d8a7e9039587b6cb02879bb1bf4b000601a80181be8f27f0e0db168c85a70bc9adb905d9a08d13000501a80191ece971a4d525e1c722f8cf16d4910f000801a801b501000601a801e32097200cc706001a01a801c101000603ff01c92bef098607aea696f9cf03aca8d0a0810280fee3ace70186ceccb5f93d988bbbb724dba0bda10c9eb5bf8b0aa5dacb9509c0d7ee8f03b79e99870395c7fa850287c5a8d145000601af018eb28127f78df5168fc7e90bcb99b705da94a313000601af01848771b6db25e7c922f8cf16d7df0e000701af01b7fb02000501af013eed20971f0cc907001a01af01bf010103000705aa01bb02000ccd2bf3098607b0d283ccab03adb0f5ffe50281d0c6e6a30186f9b7afbd3dabc7dbb324e6f7ea850ca2a7f8d70aa8fdf2c909c3db82eb03b8a9fbc30396c980f902889996f549000601a801a899e52883e8a91696cced0bcef1b305dbfccf13000601a801b2c371dae725f3cd22f8cf16defb0e000701a801b98702000601a8018122ed1f0ccd06001a01a801ba01000605a401d32bf9098607b493e6c8b503aefdaecfbb0282cb9bfcbd0187b9d7e5e33dc8e28bad24f8baed9b0ca893cf890aadf2edd709c89fe1f503b9fbcf9d03988acba7028996fcab45000601a801cef5bb2896eff716a194b30bd4b5ad05ded99113000501a80192f89d7290f92685d322f8cf16e9e50f000701a801bad902000601a8019f22ed1f0cd306001a01a801b301010000000cd52bfb098607b5a9dcf1e303afc1c1bfad0282f48dd99b0187cf8da2c53dd2c09bab24fea6c3cd0caa8cebef0aafc4c1b109c9e1aca303bac1c0bb0398cb8ee10289c0f3bd4c000501ab0151dbe9ad289d9d9116a4d6f50bd6a1ab05dfcda714000601ab018fbb72a2ff268bd522f8cf16edb30e000701ab01bb9f02000601ab01a922ed1f0cd506001a01ab01b1010100000dab02000cdb2c81098607b8ebbfeded03b18dfa8f830283eee2efb501888fadd8eb3defdacba5258fe9c6e30caff8c2a10ab4b9bcbf09cea68bad03bc939495039a8cd98f028abed8f34f000601a90182c58328b0a4df16af9ebb0b000502bf01e2a9e903000501a90193d59572d991269ddb22f8cf16f89d0f000701a901bcf102000601a901c722ed1f0cdb06001a01a901aa01020000010700810da102000ce52c8b098603b3e2d8bebd0285bb9bbf8b0188fab988d53ea0b19b9b25ad83f6dd0cb9d6d29f0abcd1df8109d5edff9303bef0caab039ccfaab1028c90accd4d000501960152c388bd28d086e116c0eb850be5819b05e6eed714000501960194c9ab7cceb326bbe522f8cf178aa30f0007019601bfcf0200050196013ff922ed1e0ce507001a019601a001020000000cf92c9f0986018ad0cfe8a93f81debb8725e7b8d6d10ccd92f29b0acd82a48509e4fde6df03c4abb6d703a1d4ccf5028fb3d48101a0d187df53c48fb1298fcae514b8eeaf0adadeb105eff8b302f5eb990196b1d77cceb326f7f922f8cf17aeaf0de9f106fec303c58b01f3fb7fe540dd22ed1c0cf90bcf0add0983038101e701a5694d372321150f0b07050301130d8b010100003605130b0d0c03040101032d15070e000000294310031a0118010106040603060e01bc00091e010d8502050d030f0107090f101109080c050d8302031500390101000100
      (by decide) ⟨780, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1373component_01Block40 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,true⟩,⟨1487,2,true⟩],1545,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 179 0xe8b020100000e870800052901ff0217010106101a2102040202021b1302030b0814000501010118050dfd020300000df30b00050601ef0100050601e50100050601df0100051c01cf020f023b18040702350111050102010e050200000dc91700050601c30100050601c10100050601bb0100050601b50100050601b30100050601ad0100050601a101000506018d020100000d8702131f132606020601081011050105100301011205021d00450101000100
      (by decide) ⟨772, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_01Block41 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,2,true⟩,⟨1487,1,true⟩],1545,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 195 0xe8b020100000e870800052401ff02020101010102010107121104018c1f1711050412050dfd1900055b01f30100050601ef0100050601e50100050601df0100051c01cf02011d0f051701160130040a0407010e050200000dcb1700050601c30100050601c10100052101bd020501010232010e0a5e0f09011929060210050dbb020300000db51c00050601b30100050601ad0100050601a101000506018d020100000d87020404020127012d04040212181901020201011205021d00450101000100
      (by decide) ⟨772, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_01Block42 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,true⟩,⟨1487,1,false⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1373component_01Block39 (.cons fangEightIntervalAt1373component_01Block40 (.nil)))
      24 1765 0xee50200050601dd0100050601d50100050601c10100050601b10100050601a5020100000e93020109001c0ef1010ee302000bd12af7098614b88892d89509a58fabb3db06e882dbc887038cafe3e6c901ede9bbf0df7cc9c3f88138cffbfcaf21fce3fde90ba9cbffa309c3b7acfd08e5f980c70396bd8eff02f7a8aaed01f3f1bc9901a0ecdbc151a5e9b324f9f5dd1695f9eb0bcec5f506e9bafb0395b5fd018791ff7ce3ed68fbf322fed122f8cf14ff9709c5b906b9f9039793018e000601b901952097220bd106001a01b901e201000501b901dd02000bd52afb098614bf8bd8d0a909a8a89cd38706eaaec89ae3038db889c6ad01eebb9faa9b7cf4aef1c538e3b89cab2288bbaacd0badbeb8ef09c6dad4b108e8fc95a30397c8f1bb02f8a9b1e101f4c5aabd01a1a4838551c1e3bf2586d091169dc9d70bd2c58906ebe7a70396c1b10187c0bb7d8ee1699fff238ad522f8cf1586b309c8dd06b9f903989f018d000601b901a92097220bd506001a01b901dc01000501b901d302000bdb2b81098614c9d181c4c709ad8dc6c28906edf0ab96ed038f84c2968301efb5f4c0b57db4cfa7eb3980d2cca52299feade30bb3aa8fa109cbcfcfbf08edc0f4ad03999ac59502f9eafc8f01f5c38ff301a1f6feab51ebdad12599d7df16a981b90bd8c3e706efa9e9039892bf018886957dcf8f69d691239cdb22f8cf15919d09cdd306b9f90399f1018d000501b9013ac72097220bdb07001a01b901d201000501b901c102000be72b8d098614dedbd3ad8309b6d89aa08d06f4f3f18f8103929db3b5af01f1ab9eece97eb59094b739bb87ac9922bd84b48f0bbf81bc8509d5b9c5db08f6cab2c1039cbdecc902fcee90eb01f7bedadf01a39cf4f752bfc8f525bfe6fb16bff0fd0be4c1a306f6aeed039bb4db018991c97ecfeb6ac2b523c0e722f8cf15a6f109d7bf06b9f9039d95018d000601b901832097220be706001a01b901c001000504b001af02000bf32b99098614f3e6a595bf09c0a2edfe9106fbf7b787950395b6a4d4db01f3a0c9999d7fb5d1818339f5bc8c8d22e08ababb0bcad8e8e909dfa3bbf708ffd3f0d5039fe193fd02fff1a5c701f9baa5cb01a4c2ebc35393b79925e5f69716d6e0c10bf0bedf06fdb3f1039ed6f7018a9cfd7fd0c76baed923e4f322f8cf15bcc509e1ab06b9f903a0b901e1a175ff3bbf2097220bf30199001a01b801ae01000507ba010bfb2ba109861581edb185e709c6d4d0bce90780cf90accd0397c6f094a301f4c4908c9501808ba6f48b3a9cb4cc8522f7b994830bd2bddc8109e5ea8adf0985da9a8d03a1f8d8f50381f3b3af01fae2829301a5b1bacb53cbabb125ffaaff16e680990bf8bd8707828cc903a0eddf018af9f50180a6af6bf6f123fcfb22f8cf15cafd0183000701bf01a2d102000501bf013be72097220bfb07001a01bf01a301010000010700810e9302000c872bad09861596f882eea309d09fa49aed0787d2d6a4e1039adfe1b3cf01f6b9bab8c901818be7e0d73ad6e9abf9239abf9aaf0bde9588e509efd480fb098ee3d8a103a59c80a90384f6c88b01fcddccff01a6d7b197549f99d526a5ba9b16fcefdd0c84bac3078991cd03a48ffb018c85a90181a78b6ce39524a18722f8cf15e0d10190000701bb01a5f502000601bb01a32097220c8706001a01bb019201000501bb018b02000c8d2bb3098615a1bdabe2c109d584ce89ef078b94b9a0eb039cac9a83a501f7b48fcee30181cc8896fd3af483dbf323ac829dc50be480df9709f4c8fc890993a8b7ab03a6edd4830386b892b901fddbb2b501a7aaacbd54c990e726b8c1e91788a7bf0c8ab9a1078cd48f03a5e189018ccb830181e7b96d99a724b38d22f8cf15ebbb0186000701bb01a7c702000601bb01c12097220c8d06001a01bb018a010200000e8502000c912bb7098615a8c0f1dad509d89dbfa99b078dc0a5f3c7039db4bfe38901f885f3889f0181f6f390c13b87bffbef23b7d9caa90be7f398e309f7eca3bd0996abcc8703a7f9b6bf0387b999ad01feafa0d901a7e1d48154e58af326c59c9d178ff7ab0c8eb8b5078f80bb03a6ecbd018cf9bf018292ad6dbdb324bf9122f8cf15f2d7018c000701cd01a8d302000601cd01d52097220c9106001901cd010e84010200001a142e370c04030301020a11000701c0010dfd02000c972bbd098615b3869acef309dd82e9989d07918288efd1039f80f8b2df01f980c89eb90182b793c6e73ba4daabe923c99ccdbf0beddeef9509fce19ecb099af0ab9103a9cb8a990388fae3db01ffad868f01a8b4cfa7558f828526d8a3eb179baf8d0c94b7930792c2fd03a8bdcb018dbf990182d2db6df3c524d19722f8cf15fdc10de9f106fec303aaa501f3fb75ff3cf32097220c970bcf0add0983038101e701a5694d372321150f0b07050301130dfc010201b900290101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_01Block43 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,false⟩],1489,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1373component_01Block34 (.cons fangEightIntervalAt1373component_01Block33 (.cons fangEightIntervalAt1373component_01Block32 (.cons fangEightIntervalAt1373component_01Block38 (.cons fangEightIntervalAt1373component_01Block37 (.nil))))))
      16 105 0xedb0200051e01d1020d03060119420617010a070e020a0204101300054e01bf0100050601ad0100050601a10100052601910201000005001a40010ecb0200051c01b9020118160d0c0207101918021303010e050200000ea7020100000e9b02011f00190101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_01Block44 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,true⟩,⟨1483,1,true⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 2253 0xdf302000ca32bc5098615c0dabe96ab09e39dbf95e50795c8ea87b903a189eab1f701fa9fbfeae101838ab3dcbf3bcac6879123dff6ead70bf5a7ce9d0a839095c309a3f9e9a503abdadcc1038bfdf8b70280d084a756000601b10199988b26f0fce315ccd8830ba895dd05c6ffc513000601b10199c16edfe924f5a322eccb1693950e000701b101adc902000601b101af2097210ca306001a01b101f201000508dc01e902000cab2bcd098609e9cd888b9d079a9ef4eed103a399d883df01fbc2ceb5b90183dfec8fe73bf1b192e923f79dbebf0bfd89ea950a89d4c3cb09aa8092dd03adf1c199038e80869f0281f7a78f4f000601ae01cce7d3278aa8eb15dae28b0bafc5d505cacefd13000501ae018ef6996fa881258dab22eccb16a1cd0f000701ae01afe102000601ae01d72097200cab06001a01ae01e80100060cfa01af2bd1098609ece4ecc5f9079cc9faa29d03a4a1ceecd301fc9495dae501848ac8a9bb3c84e6d8d52482f0e8b30c80faf8910a8cf6dacf09ad83a7b903aefcf3c5038f818d930282caf8c34b000501b5014fe6cfb72796feef15e1e78f0bb39dd105ccb6d914000501b5018fa4c56fcc8d2599af22eccb16a8e90f000701b501b0ed02000501b5013deb2097200caf07001a01b501e3010103000704c801d302000cbd2bdf098609f7f88c93bb07a4e0cd96e703a7fdaedbe901feb1cf9dbf0185a08b83a13cc8e28d8f24abd4bb890c8ec6e9830a98aeab9d09b7ceaffb03b2e4e3df0392c4e5a90284efd5b94f000601e201c0fad527c3abfd15fab8dd0bc091c305d2e1db13000601e201c6df70cab725c3bd22eccb16c28b0e000701e201b4d702000601e201b12097200cbd06001a01e201d201020000150c02193b010604010613131101040102010101010116000000020101012e230c3e03030201010201021030000b05e501c12be3098609fb8ff0ce9707a78bd2cab303a985a5c4dd01ff8396c2eb0185cae79cf53cdc97d2fb24b7a7e4fd0c92b7f6ff0a9bd0c2a109bad1c4d703b3f0968b0393c5ec9d0285c3a6ed4b000501b10150dae2b927d082811681bde10bc3e9bf05d4c9b714000501b10190f58b70eec325cfc122eccb16c9a70f000701b101b5e302000601b101c52097200cc106001a01b101cd01000505df01c702000cc72be9098609fff3c7a6a107aacc9ad7e503aad197e28b01fffdc1baed01868af1c3b33cf9a7fbdd24c8e4e3eb0c98a1cbf90aa0c3e4e709bf96a3e103b5c1a1cd039587b6cb0286c0e0fb4f000601b50181be8f27e38387168c85a70bc9adb905d7a58113000601b501bacd71a4d525e1c722eccb16d4910e000801b501b501000601b501e322e1200cc706001a01b501c601020000010700810dc502000cc92beb09860a81bfb9c3cf07abe1ddb1cb03ab959396c50280a6a58dc30186a09fd09d3d8382ded324ceceb8e50c9a9a92f70aa294f0a909c0d7ee8f03b686fae30395c7fa850286eac9d559000601ab018eb28127e9ae89168fc7e90bcb99b705d898ef13000501ab0191d1e371b6db25e7c922eccb16d7df0f000701ab01b7fb02000501ab013eed22e1200cc907001a01ab01c401000504a401c102000ccd2bef098607ae8ce2e59703ac9d89ffb90280f7ecb2ef0186cafbe9f13d96b8a4bf24daa1e2d90c9e8ba0f30aa5b787ad09c3db82eb03b792ad8f0396c980f90287be9b8949000601ce01a899e527f6848d1696cced0b000501ce01da80cb03000601ce01808f71dae725f3cd22eccb16defb0e000701ce01b98702000601ce018122e11f0ccd06001a01ce01c0010200000301110c2b02571f1d2605060c0000000f2b062905011009130515040c22000a07f3010cd32bf5098607b1cdaaf2c903ade8fc9ce70281f297aaf101878b8690af3db3c8cda124ebdee1c70ca3f4f5ed0aaaaaa9f309c89fe1f503b8e3b8d103988acba70288bbd59746000601ab01cef5bb2889859316a194b30b000501ab01dcdc9503000601ab01c5d17290f92685d322eccb16e9e50e000701ab01bad902000601ab019f22e11f0cd306001a01ab01b901000503fe01b702000cd52bf7098607b2e2edccaf03aeacf7d1a102829afafdc70187a0b49d993dbda3b09724f1c8b6c10ca5edbceb0aabfbb5b509c9e1aca303b9a991e70398cb8ee10288e5bdf149000501ab0151dbe9ad288fb09516a4d6f50c000501ab01ddd08303000501ab0192dce772a2ff268bd522eccb16edb30f000701ab01bb9f02000601ab01a922e11f0cd506001a01ab01b601000503f201b102000cdb2bfd098607b6a3b5d9e103aff8e9eecf028395a5f5c90187e0bec3d73ddab3d8f9258385b5af0cabd791e50ab0eed7fb09cea68bad03bafa9da9039a8cd98f0289e2f7ff49000601a80182c58328a2b19b07000902c701e0abcd03000501a80193a2a972d991269ddb22eccb16f89d0f000701a801bcf102000601a801c722e11f0cdb06001a01a801b001020000000ce52c87098607bc8f839adf03b2ccd2f4f10284e19892f70188cba583e93e8af9c7c725a095de910cb5b1f4db0ab98491c509d5edff9303bdd6db97039ccfaab1028bb483c14c0005019f0152c388bd28c288a516c0eb850be5819b05e4eef3140005019f019496977ca3bf26bbe522eccb178aa30f0007019f01bfcf020005019f013ff922e11f0ce507001a019f01a5010100000d9102000cf92c9b09860287f8fccdd3018aa0f2848d3eec85a4e325dab6afd50cc8e7bac70ac9af84d909e4fde6df03c38fd6f303a1d4ccf5028ed69ac5430006019301c48fb12981b6b9070009019301edf5bf03000501930195fdf37ca3bf26f7f922eccb17aeaf0f0007019301c58b020006019301dd22e11d0cf906001a019301900100050193018b02000cff2ca109863f8995cdc525ebf3aec30cced18fc10acea2a79f09e9c2c5e903c4e0e2b503a39697a3028fd3d4d301a099e09b53eaeb872994b7bf14b1e9ab0ad786b505f0d18902f4eabd0196c3b57ca3bf2789ff22eccb17b9990de9f106fc8f03c6dd01f3a77fb940fb22e11b0cff0bcb0add0983038101e701a5694d372321150f0b07050301130d8a010200000d87020f110c0f0f010203100d0f050c050201a400390101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_01Block45 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,true⟩,⟨1483,2,true⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 179 0xe8d020100000e850800050601f90100050601f50100050601eb0100050601e50100053f01d5020a0157010204032b010418010c050dd3020300000dcf0241040219061e0c0801020402020202011817010d0202020203011a3400052c01c90100050601c50100050601c10100052001bb0215080202010218080633041704180908070112050200000db91b00050601b10100050601a701000506019101000506018b020100000d8702010900450101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_01Block46 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,true⟩,⟨1483,1,true⟩],1485,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1373component_01Block44 (.nil))
      25 2033 0x10700810eed02000bcf2af1098621f6c4dafbf114adc2e9e3f709a0aa81c4d906e4c0f8cbfd038ae3ab96f301eceee6dac57c89a3c1db38b2e1ccb521eba0fad30ba3e0a8f109bec2b1ef08e4b7b6990394ebbba502f6e7e7b301f2f3d6e301a0d187df50fbf2a124e6ee8f168ac2890bc8c79706e8a4e50393e4ef0186cca57cceb368e9ed22f8cf22eccb14fbc909c3e706b9f90396cd0198000601bc018b2097230bcf06001a01bc01ec01000602f501d12af3098621fcb0a8bcef14b183b1f1a909a1f5f3e28706e5d6bba5e3038ba7a6cbad01ed97caad9b7c9ed1cec538bcbcafab21f18acfcd0ba5d8efef09c093bdb108e5f980c70395b194bb02f7a8aaed01f39dbfbd01a0ecdbc15189eabf24ed9991168ea8d70bcac68906e9bafb0394aab10186e3bb7ce3ed68fbf322fed122eccb14ff9709c5b906b9f9039793018f000601b901952097230bd106001a01b901e901000502ef01e302000bd52af7098614b884c28c8d09a58dd89ce306e881c0d9af038caf9db4a101ede991d2c77cc9ade89938cff1f59721fcddf9c10ba9c9fdeb09c3b5d4b508e8fc95a30396bcc6e702f8a9b1e101f3f190f101a1a4838551a5dafb24f9ef951695f5f30bcec3ed06ebe7a70395b5b5018791e77d8ee1699fff238ad522eccb1586b309c8dd06b9f903989f018d000601b601a92097220bd506001a01b601e201000604a801db2afd098614c2c69ab4a309a9f1aef4ed06ebc288e6e1038dfb8fd1cf01eee3bccac97d89b88ed738ed829df9228e9af8af0bafb3d2e509c8a8f6fb08edc0f4ad03988dd2a902f9eafc8f01f4eecaff01a1f6feab51cfc3d5258cf09b16a1a9dd0bd4c0c306efa9e9039785fb0187d7a97dcf8f69d691239cdb22eccb15919d09cdd306b9f90399f10189000501b9013ac72097220bdb07001a01b901d901000504a901c702000be72b89098614d7c9cb84cf09b3b8dca58106f2c39981c5039192f48cab01f0d892bacd7e89ccdbd339a7a2efbd22b194f68b0bbb86fcd909d28fbc8708f6cab2c1039bafe9ad02fcee90eb01f6e9bf9b01a39cf4f752a3958925b2f2a716b891b10be0b9ef06f6aeed039aa7870188e2ad7ecfeb6ac2b523c0e722eccb15a6f109d7bf06b9f9039d9501e1a175ff3b832097220be70199001a01b901c6010005079e01b502000bf32b95098614ecccfbd4fb09bd8089d59506f9c4a99ca90394aad8c78701f2cce8aad17f89e1a8cf39e1c3c18122d48ef3e70bc6daa6cd09dbf6819308ffd3f0d5039ed280b102fff1a5c701f8e4b3b701a4c2ebc352f6e6bd25d8f4b316cef9850becb39b06fdb3f1039dc8930189edb17fd0c76baed923e4f322eccb15bcc50184000701b701a0b902000601b701bf2097220bf306001a01b701b401000502f2010bfb2b9d098614facf9c8ac309c3afd2cacd06fe9ab483c10396bac698ef01f3eff6f5a97fdf99dbf73a88aeccd922ebb5c7cf0bcebcc2c509e2baaf9b0985da9a8d03a0e8e5890381f3b3af01fa8bd69f01a5b1bacb53aec7b525f2a0bb16de93bd0bf4aee307828cc9039fde9b018aca890180a6af6bf6f123fcfb22eccb15cafd0182000701bb01a2d102000501bb013be72097220bfb07001a01bb01a901000502f3019902000c872ba90986158fd2ccdaef09ccf6fffae107859bc49ea50399d2aad3cb01f5e4cce5ad0180dfaea8f33ac2cf9e9d238eafc5ab0bda8fecb909eca0f4a7098ee3d8a103a48afc8d0384f6c88b01fc86cabb01a6d7b197548298e92698a2c716f4fb910c80a88f078991cd03a2ffa7018bd58d0181a78b6ce39524a18722eccb15e0d10186000701b801a5f502000601b801a32097220c8706001a01b8019801000505e5010c8d2baf0986159a94a5838509d1dad6d2eb0788dc8cabd7039b9e9cf0f901f6def7ddaf01819fb8cfb13adfdfc6ff239fecc4990bdff9c1b309f19496ed0993a8b7ab03a5dc87cf0386b892b901fd8484c901a7aaacbd54ac81c326aba3cd1780aefb0c86a4e5078cd48f03a4cfed018c9acf0181e7b96d99a724b38d22eccb15ebbb0183000701bb01a7c702000601bb01c12097220c8d06001a01bb018f010100000e8b02000c912bb3098615a195b59de909d4f2bb8dc7078b8791dfa3039ca693d9ed01f7b0bf82db0181ca94e9853af3958ceb23abbfee8d0be3eacfaf09f4b6adf10996abcc8703a6e7b9fb0387b999ad01fdd7d5fd01a7e1d48154c7f1ff26b7f9d11787fc970c8aa2c9078f80bb03a5daf1018cc8fb018292ad6dbdb324bf9122eccb15f2d7018c000701bb01a8d301f3a775ff3cd52097220c910e001a01bb018a010200000e8302000c972bb9098615abd78dc5ff09d9d691e5d1078ec7d9ecd5039df285f79b01f8aae9fadd01828a9f8fc33b90a5b5cd23bcfcecfb0be9d4a4a909f9a9d0b7099af0ab9103a8b8c5bd0388fae3db01fed5908b01a8b4cfa754f1dad926cafad71793b0810c909f9f0792c2fd03a7abb7018d8ebd0182d2db6df3c524d19722eccb15fdc1018c000701b701aaa502000501b7013cf32097220c9707001901b7010e82010200000df902000c9f2bc1098615b9d9adfbc709e085dadb8907939de4d3ed03a081f3c98301f9cdf8c5b50182dfd7c2eb3bb790c1a523d4a3c0e30bf1b6c0a109ffedfebf09a0f6d4c903aacfaa95038afcf1c301fffcb2f301a099e09b4effb0a726e4a6df15c5d2ff0ba4bde105c597e902f4eabd018deb956ebbdd24e99f22eccb168bf90de9f106fc8f03acbd01f3a77fb93d9b2097210c9f0bcb0add0983038101e701a5694d372321150f0b07050301130df8010201bb002f0101000100
      (by decide) ⟨742, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_01Block47 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,2,true⟩,⟨1483,1,true⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 204 0xe8d020100000e850800050601f90100050601f50100050601eb0100050601e50100054101d502120718230d07080204011a18080803010101010214050dd31a00054301cf020103000503010203011941140b41071749090f01140f00054301c90100052701c7020f08020101011206142e0c000501010130140101010216050dc5020300000dc11100051c01bb020101290105011778072c130201010e050200000db91700050601b10100050601a701000506019101000506018b020100000d8702010900450101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1373component_01Block48 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,false⟩,⟨1483,1,false⟩],1485,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1373component_01Block46 (.cons fangEightIntervalAt1373component_01Block45 (.cons fangEightIntervalAt1373component_01Block47 (.nil))))
      21 86 0xeef020e18183010190601060909010c050eed020315005458010eed0200050601eb0100050601e50100050601db0100050601c90100050601b70100050601ab010005060199020100000e9102010900270101000100
      (by decide) ⟨742, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_01Block49 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,true⟩,⟨1481,1,true⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 2255 0x1070081000ca32bc3098615bcffa785e909e1c5c0a5c70794aab7d7a303a0c1eae1ed01f9f4a6badb0182f3e3b1853bc0a1c4eb23d9e0f68d0bf3a0a7af0a81b2d5f109a3f9e9a503ab90f1fb038bfdf8b70280a3ddfd57000601ae0199988b26eaa1d115ccd8830ba895dd05c684e713000601ae0180fb6edfe924f5a322e6c91693950e000701ae01adc902000601ae01af2097210ca306001a01ae01f501000606ec01ab2bcb098609e7f3fcb6af0798ffdb9fab03a2d1a9bce501fb9798f1a30183c98d84bd3be785f6b323f183c7850bfb8197d70a87f5f3c909aa8092dd03ada7a6c3038e80869f0281cae3f54b000601b101cce7d32783c9a915dae28b0bafc5d505c9d3cf13000501b1018eddc36fa881258dab22e6c916a1cd0f000701b101afe102000601b101d72097200cab06001a01b101eb01000502df01e702000caf2bcf098609eb8b9abee3079baaad83af03a3d988eaa101fbe8d28cc70183f3e1ee993bfab88f9723fcd4efc10bfef1cfeb0a8b97c2b509ad83a7b903aeb2c0e7038f818d9302829ea6f14f000501ae014fe6cfb727909d9515e1e78f0bb39dd105cbbb8314000501ae018f8be76fcc8d2599af22e6c916a8e90f000701ae01b0ed02000501ae013deb2097200caf07001a01ae01e601000602df01bd2bdd098609f69cc3dc9907a3bfcba1bd03a7b496c9b301fe85daac850185898ae09b3cbea7e5f524a5b1bd930c8cbb94b10a96cd96af09b7ceaffb03b299dce50392c4e5a90284c2d1a34b000601b101c0fad527bcc2cf15fab8dd0bc091c305d1e4f913000601b101ade570cab725c3bd22e6c916c28b0e000701b101b4d702000601b101b12097200cbd06001a01b101d5010005048d01d102000cc12be1098609f9b3e1e4cd07a5ea9d85c103a8bbf5f6ef01fed793c7a90185b3dfc9f73cd1d9fed924b182e5cf0c90abccc50a99eee59b09bad1c4d703b3a4f7890393c5ec9d028596949f4f000501ae0150dae2b927c996bb1681bde10bc3e9bf05d3ccad14000501ae0190dc8970eec325cfc122e6c916c9a70f000701ae01b5e302000601ae01c522db200cc106001a01ae01d001000608e401c72be7098609fe96cef19b07a9aa97dbc703aa87c4fb8901ffd1a9b09f0185f3dee8c13ceee5a3ef24c2bce2a90c9694a0e30a9ee19bbd09bf96a3e103b4f5debf039587b6cb028693b8d94b000601ae0181be8f27dc949d168c85a70b000501ae01d6a7bb03000601ae01a1bf71a4d525e1c722e6c916d4910e000801ae01b501000601ae01e322db200cc706001a01ae01c901010000000cc92be9098609ffe29df5b507aabfc0cdc903aacbb4d1e701fffa85fdf1018689899daf3cf8beb0a124c8a5b6c70c988cbced0aa0b282f309c0d7ee8f03b5bbabd10395c7fa850286bd9a9752000601ab018eb28127e2be93168fc70a000607b001d79b9503000601ab01b8d171b6db25e7c922e6c916d7df0e000701ab01b7fb02000501ab013eed22db200cc907001a01ab01c701000504dd01c302000ccd2bed098607acea92b1cd03abd393ffa30280cbbf99950186b3de878b3d8bf0c98524d3f6df830c9bfcf5810aa3d3d1df09c3db82eb03b6c6c5f50396c980f9028790dd9349000601da01a899e527ef91ff1696cced0b000501da01d982c903000501da0191e6f571dae725f3cd22e6c916defb0f000701da01b98702000601da018122db1f0ccd06001a01da01c2010200001d03010324330403011914010f0101010401010414000000242607031814010101012e0207090306102e000b01d801d32bf3098607b0aa8d87d303ad9ee383bd0281c5d5828b0186f3dda5d53da8fbee9b24e5b0dbdd0ca1e5c99f0aa8c6888109c89fe1f503b897adab03988acba702888e81cd45000601d801cef5bb28828fe116a194b30b000501d801dbddd703000601d801acab7290f92685d322e6c916e9e50e000701d801bad902000601d8019f22db1f0cd306001a01d801bb010100001d10060102182d02191a0c0104030201100000000f0d031d121e17011813050a020403030201122c000a06d2010cd52bf5098607b1bfb5f9d503ade2d2da9b0281eeb1cfdd01878987dac33db2d4facd24eb99affb0ca3dde5a90aaa96efb709c9e1aca303b8dcfabd0398cb8ee10288b7e38b46000501ab0151dbe9ad2888b9d716a4d6f50c000502d301dcd1b103000501ab0192c3bd72a2ff268bd522e6c916edb30f000701ab01bb9f02000601ab01a922db1f0cd506001a01ab01b901000502d301b302000cdb2bfb098607b4ffb0cfdb03afaea1deb50282e8c7b8d30187c986f98d3dcfe09fe324fcd3acd50ca9c6b9c70aaf89a5d909cea68bad03baade1f3039a8cd98f0289b587c549000601a80182c583289bb7b916af9ebb0bdbe5a505dfacbf13000601a80188f37c8e85269ddb22e6c916f89d0e000701a801bcf102000601a801c722db1f0cdb06001a01a801b201020000000ce52c85098607bae9fd89e503b281d0908b0284b496bced0188b3db81b33e809ddddd2599ded1eb0cb39fc5f90ab79daae709d5edff9303bd89e3cd039ccfaab1028b85eefb4c0005019f0152c388bd28bb8987080009019f01e3ef81030005019f0193fccd7c8e8526bbe522e6c9178aa30f0007019f01bfcf020005019f013ff922db1f0ce507001a019f01a7010100000d9302000cf92c9909860287cbb4c5a1018a898391ff3ee198d9d125d3f59c970cc6d1dedd0ac7c5b58309e4fde6df03c2c1e78103a1d4ccf5028ea7bde7430006019901c48fb128faaca3070009019901ecf48503000501990195e4817c8e8526f7f922e6c917aeaf0f0007019901c58b020006019901dd22db1d0cf906001a019901920100050199018d02000cff2c9f0986018ac982b0c93efea3fee725e5af98f10cccbab2fb0accb7eba509e9c2c5e903c492ceb703a39697a3028fa4e2a1019ffe8cb953eaeb87298daa8514aea6e90ad59ab705efcf9302f4aa8f0196a9b77c8e852789ff22e6c917b9990de9f106faf503c6dd01f2fd7fa340fb22db1c0cff0bc90add0983038101e701a5694d372321150f0b07050301130d8c010200000d89020f021508040b1401230203010501010110050201ae00390101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_01Block50 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,true⟩,⟨1481,2,true⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 173 0xe8f020100000e870800052301fd021409051a2a060906021e011104031105020112050dfb020300000df71e00050601ed0100050601e90100050601d70100050601d30100050601cb0100050601c90100050601c50100053601bd02020301011148072d01010109030102020602121500051601bb0223140518141505012a0709040b010e050200000db51700050601a901000506019501000506018d020100000d8902010900450101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_01Block51 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,true⟩,⟨1481,1,true⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1373component_01Block49 (.nil))
      28 2286 0xef702000bcb2aeb098621e581f2b8f714a38191bbe1099bc6aaeccf06e180b0becb038997b8f9c501ebf4bbe2c37bc9999b9d3895d1a3d321d9e3fbe50b9df6d3f709b9cf8fa908e1b4a1bd03939aafe302f5e6e0bf01f1f69cd501a099e09b50d289c724d3ed8915ff8e9f0bc2cac106e5f8b9039294a9018686e37ca3bf68c5e122eccb22e6c914f4ad09c0c306b9f90395c10194000501bc0139f72097230bcb07001a01bc01f601000602ff01cf2aef098621f0d78bad8b14aa8186e7ed099eddc8f58306e3ab82a2cf038a9f98a78101ecc5f4fde77bf3ee84f938a983bcb721e5b5a4a10ba1e78c8b09bcf0de9508e4b7b6990394a5ca8702f6e7e7b301f2c9dfd101a0d187df50edf59b24e0c0f51686da930bc6c7cd06e8a4e503939f950186b5877cceb368e9ed22f8cf22e6c914fbc909c3e706b9f90396cd018f000601c3018b2097230bcf06001a01c301ef010103000604b2010eed02000bd12af1098621f6c1d7e79514adc181bdf309a0a997f99d06e4c0ab94d1038ae387fddf01eceed1cbb97c8998b9e738b2dcc8e921eb9df8bf0ba3dfa89509bec1c5cb08e5f980c70394eb979902f7a8aaed01f2f3c18f01a0ecdbc150fbeb8524e6eaeb168ac08d0bc8c69306e9bafb0393e4cb0186cc997ce3ed68fbf322fed122e6c914ff9709c5b906b9f90397930194000601b601952097230bd106001a01b601ec01000507cb010bd52af5098614b4c0f6e9ff09a3c0b681d106e6eafcf8d5038beae7ab9b01edc08ae6dd7cb3eda3c338c68ee1cd21f6efa0fb0ba7cfe0a909c1e394b708e8fc95a30395f6b1bd02f8a9b1e101f3c7848b01a1a483855197d6d924f3bed716928c810bccc39f06ebe7a70394efb70186fabd7d8ee1699fff238ad522e6c91586b309c8dd06b9f903989f018a000601b901a92097220bd506001a01b901e501000504db01dd02000bdb2afb098614bf80e6ec9109a8a3a38e9f06eaaaf7cedb038db6b6afb501eebaa0cfd37cf3ecc28d38e39a86e32288a99dd50badb8b4c709c6d5cad908edc0f4ad0397c798f302f9eafc8f01f4c4a8c501a1f6feab51c1b8972586bcb9169dbdef0bd2bef106efa9e90396bfd90187bff37dcf8f69d691239cdb22e6c915919d09cdd306b9f90399f101e1a175ff3ac72097220bdb0199001a01ba01dc0102000001070081000be72b87098614d480c6f0b509b1e8fda7bb06f1aaecfae70390cdd4b7e901f0aecca1bf7df3eaffa1399db0d18f22ab9d97890bb989dd8309d0bab79d08f6cab2c1039ae8e7df02fcee90eb01f6bef1b901a39cf4f75294fb9325acb7fd16b4a1cb0bdeb69506f6aeed0399e09d0188cadf7ecfeb6ac2b523c0e722e6c915a6f1018b000701e8019d9502000601e801832097220be706001a01e801c90101000015020130210602020203160d0d0904020406120000000b0803030119181e0c020201191318020301122e000a0abf010bf32b93098614e980a6f4d909bbaed7c0d706f8aae2a6f30393e4f2c09d01f2a2f7f3ab7ef3e9bcb539d7c79bbb22ce9190bd0bc4db85bf09da9fa3e108ffd3f0d5039e8ab6cb02fff1a5c701f8b9baad01a4c2ebc352e8be8f25d2b3c116cb85a70beaadb906fdb3f1039d80e10189d5cb7fd0c76baed923e4f322e6c915bcc50181000701ba01a0b902000601ba01bf2097220bf306001a01ba01b7010100000ead02000bfb2b9b098614f78091ccf109c1dd93d1bf06fd8085eefb0395f4b19b9501f3c5eaa9f37fc9938fed39feabcd8322e5b3e1b50bccbbf5e709e0e2c1b90985da9a8d03a0a0eb930381f3b3af01f9e0c0a501a5b1bacb53a095b725ebdb9916da9d8f0bf2a7d107828cc9039f96b9018ab2930180a6af6bf6f123fcfb22e6c915cafd018b000701b801a2d102000501b8013be72097220bfb07001a01b801ac010006038b01872ba70986158bfff1d19509cba2edeadb0783fffb9b8703998bcfa3c901f5ba95fbdf0180c991cd813ab8c297af2388a7dae90bd88d9ea309eac7adfd098ee3d8a103a3c2b9ff0384f6c88b01fbdb899901a6d7b19753f3d8b32691d6dd16f180eb0bfe9ef5078991cd03a2b6fd018bbcff0181a78b6ce39524a18722e6c915e0d10182000701d301a5f502000601d301a32097220c8706001a01d3019b010100000c0702022403221104191901110403011016000704c1010e9302000c8d2bad09861596bfe1d3a709d085daf7a90787bff5f18d039ad79ea7e301f6b4abe4d501818990ebcb3ad5cdbcc52399e1d7c30bddf5f2c109efb9e49f0993a8b7ab03a593a1b50386b892b901fcd8add301a7aaacbd549db9f126a4d4bf16fcb2d90c849ac7078cd48f03a4879f018c82b50181e7b96d99a724b38d22e6c915ebbb0187000701b801a7c702000601b801c12097220c8d06001a01b8019201000504bd010c912bb10986159dbfd6ffb309d39cf8ffdd0789eac7d591039bdefdd59f01f785e4fff90181b3e5d5a73ae8ffd5a923a5b2ffff0be1e6aad509f2dbb38b0996abcc8703a69ebbd90387b999ad01fdabf0cf01a7e1d48154b9a5c526b1a8ab1783fecd0c8897d3078f80bb03a5928b018cb0d9018292ad6dbdb324bf9122e6c915f2d70183000701b801a8d301f2fd75ff3cd52097220c910e001a01b8018d01010000000c972bb7098615a7ffc781c509d7ffe68cab078daac2ab97039daaccd9b901f7fffae8ef0181f3e4f3f13b868afabf23b6ecfcd90be7cefef309f7cde9ad099af0ab9103a7efa38f0388fae3db01fea9958901a8b4cfa754e3878326c4a68d178fb0bb0c8e93a50792c2fd03a6e2ad018cf68f0182d2db6df3c524d19722e6c915fdc10189000701cd01aaa502000501cd013cf32097220c9707001901cd010e85010100000204011701180f21111c0f0a01020e15000701bc010dfb02000c9f2bbf098615b5ffb1d9dd09deaea29d930791ffe5f39f039fba8bb4b101f9a2ed9fb70182c98ec7a93bacefac8723ce8fcdd10befafef9b09fe91878509a0f6d4c903aa85d7d7038afcf1c301ffd09b81019ffe8cb94effb0a726ddcde515c5d2ff0ba4bde105c49db302f4aa8f018dd2d76ebbdd24e99f22e6c9168bf90de9f106faf503acbd01f2fd7fa33d9b2097210c9f0bc90add0983038101e701a5694d372321150f0b07050301130dfa010201b500310101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_01Block52 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,2,true⟩,⟨1481,1,true⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 172 0xe0100050199010e870200052301fd020402040402010825140758120c011819100912050dfb020300000df71e00050601ed0100050601e90100050601d70100050601d30100050601cb0100050601c90100050601c50100053401bd020e0202290c0218302104040103020101101300051601bb0271020203104b1d0d0407090507040e050200000db51700050601a901000506019501000506018f020100000d8b02010900450101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_01Block53 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,true⟩,⟨1481,1,false⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1373component_01Block51 (.cons fangEightIntervalAt1373component_01Block50 (.nil)))
      21 107 0xef70200050601f10100050601ed0100050601e70100050601dd0100050601cb0100052001b9020e05020a0b1e2b020201141a01010d08030112050200000ead1b000506019d020100000e9502050501192f0109060204141a0218030110050e9302031e00270101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_01Block54 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,true⟩,⟨1471,1,true⟩],1567,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      31 2501 0x3309281a040119170e0207030c000000380803051818051f0603010101120616160202011425000a15d5010c9f2bb5098615a3bdc4b0cb09d5f987e7c5078be9ec9099039cd382cd9701f7cbb4e1c10181d8a1dddf3af9c9c1f123afac8df70be58ed9fd09f5c0b1e309a0f6d4c903a795bba1038afcf1c301fdf3a3c752000501b7014effb0a726bc918315c5d2ff0ba4bde105bfb9a514000501b7018cd8a16ebbdd24e99f22c8bf168bf90f000701b701acbd02000601b7019b2097210c9f06001a01b70189010100000e8502000ca32bb9098615aab7b3b39f09d98dc5f4b1078e92bbe6b5039dd9ecd1bb01f89ca7cabd018282d1d7e33b8ceaf9ad23baf3af9b0be8fbe58909f8df97d709a3f9e9a503a89fdd9d038bfdf8b701fec69eab5b000601bb0199988b26c8d9f715ccd8830ba895dd05c19f9113000601bb01869d6edfe924f5a322c8bf1693950e000701bb01adc902000601bb01af2097210ca306001901bb010e8401020000010700810dfb02000cab2bc1098615b8ab91b8c709dfb6c28e890792e3db92ed039fe7c0da8301f9be8d9cb50182d7b1cbeb3bb3ade8a523d281f1e30bf0d5fba109ff9ce3bf09aa8092dd03aab4a195038e80869f01ffec93f360000601ae01cce7d326e1ebdf15dae28b0b000501ae01c4eae903000501ae018de2956fa881258dab22c8bf16a1cd0f000701ae01afe102000601ae01d72097210cab06001a01ae01fa01000604a701af2bc5098609e2cb809af507958caae98903a0eeaadea701fa8f8085b1018381e1c5ef3bc6cf9fe123ddc993870bf4c386ad0a82bbc9b309ad83a7b903abbec391038f818d930280bf8ed74b000501ae014fe6cfb726eeb4d315e1e78f0c000501ae01c6d0d503000501ae018e90916fcc8d2599af22c8bf16a8e90f000701ae01b0ed02000501ae013deb22bd200caf07001a01ae01f501000604a701bd2bd3098609edd2d9c7ef079d9ac1d6eb03a4c69deda501fcaa91f4e301849689b0fd3c8a84a1f3248682c7c50c8280ed970a8de7ae8909b7ceaffb03afa2ba830392c4e5a90282e1bcb54b000601cb01c0fad5279ab3e915fab8dd0b000501cb01ccf58f03000601cb01b18370cab725c3bd22c8bf16c28b0e000701cb01b4d702000601cb01b122bd200cbd06001a01cb01e30101000023071101131d110301010101301501010101121800070eb7010ddf02000cc12bd7098609f0e797d4db079fc391ad8703a5cd87f1c901fcfb84dddf0184c0b9ab813c9da5d9af2491c9e8e90c85edf8a30a918693fd09bad1c4d703b0acdbff0393c5ec9d0283b4b79950000501ae0150dae2b927a6fcdd1681bde10c000501ae01cedafb03000501ae018fdeff70eec325cfc122c8bf16c9a70f000701ae01b5e302000601ae01c522bd200cc106001a01ae01de010006048d01c72bdd098609f5c5f4e7fd07a38088eeb103a797a6f7ff01fdf4b0fb9901858081a2873cba97ecc924a2f4dadf0c8bd1c8f50a95f4aceb09bf96a3e103b1fc8ef9039587b6cb0284b0efaf4b000601ae0181be8f27b9ea8b07000901ae01d1b3dd03000601ae01a3f971a4d525e1c722c8bf16d4910e000801ae01b501000601ae01e322bd200cc706001a01ae01d7010006048701c92bdf098609f79093eeb307a494b0d9bf03a7dadbfa9101fe9ceaafd7018595999f893cc3e8c8a724a8d8abb10c8dc88ebb0a97c3dfe509c0d7ee8f03b2c19ff70395c7fa850284daace14b000601b1018eb28127c08ec507000902d901d2a6d303000601b101baf771b6db25e7c922c8bf16d7df0e000701b101b7fb02000501b1013eed22bd200cc907001a01b101d5010005048101d102000ccd2be3098609faa4d1fb9f07a6bd80afdb03a8e1c5feb501feeddd98d30185bfc9998d3cd789ffe324b49fccd50c91b599c70a9ae2c5d909c3db82eb03b3cbc1f30396c980f90285ada7c54f000601a801a899e527ccd7b91696cced0b000501a801d48cbf03000501a80190e8f37ba2e325f3cd22c8bf16defb0f000701a801b98702000601a8018122bd200ccd06001a01a801d001000603fb01d32be9098607a9f9f7f18503aaabe584eb01ffe789b68d0185ff9190933cf3fc92fd24c5cabecb0c9798ea990a9fd0dec709c89fe1f503b59af4ed03988acba70286a9dfdb45000601a801cef5bb27dfc4e707000901a801d6e5a103000601a801aded7ba2e32685d322c8bf16e9e50e000701a801bad902000601a8019f22bd1f0cd306001a01a801c901000603fb01d52beb098607ab8e9fdc9303aaef9a86fd02808fc2eacb018694a98d953cfdcceedb24cbae8f9d0c998fafdf0aa1a091c109c9e1aca303b5e085eb0398cb8ee10286d39d8d45000501ab0151dbe9ad27e5e9a108000901ab01d7d89703000501ab0191c4eb7ba2e3268bd522c8bf16edb30f000701ab01bb9f02000601ab01a922bd1f0cd506001a01ab01c7010100000dc102000cdb2bf1098607aecb979dbd03acb9b98db3028188ef88850186d3f1849b3d9abf81f524dcd981930c9ef380b10aa68eaaaf09cea68bad03b7afb8e5039a8cd98f0287cfd5a34f000601a80182c58327f8d6cf07000901a801dab0f903000601a80189e57ba2e3269ddb22c8bf16f89d0e000701a801bcf102000601a801c722bd1f0cdb06001a01a801c001020000000ce52bfb098607b4b0deb58303af8ac2988d0282d38e8ebb0187bde8f5a53dcad2cccb24f9cb94ad0ca8c3dc8f0aae9ba99109d5edff9303ba898ddb039ccfaab102899f889d019ef3e9cf52c388bd28988cf159000901a101deefc703000501a10192fcdb7ba2e326bbe522c8bf178aa30f000701a101bfcf02000501a1013ff922bd1f0ce507001a01a101b501000601a101f92c8f098603b4acd4adc10285e7cc9ba7018991d8d7b93eaaf9e1f725b3afbae10cbbe593cb0abeb5a6d509e4fde6df03bfbcb7c703a1d4ccf5028cbdee917a84ec9f430005019b01d6f9b5030009019b01e7ece3030005019b0194e2c77ba2e326f7f922c8bf17aeaf0f0007019b01c58b020006019b01dd22bd1e0cf906001a019b019f010005019b010cff2c9509860286e0f8b8e10189d1a0cebf3ec7ebf59125c4daacd70cc1c8e49d0ac3a3bfc309e9c2c5e903c18beac103a39697a3028dbaa6a77abdb4a93e0005019501e9e6e3030009019501eac5c5030006019501a7c17ba2e32789ff22c8bf17b9990e0007019501c6dd02000501950140fb22bd1d0cff07001a019501990100050195010d832c9909860189fbd0c8c33edb8daccd25d0a1cdfb0cc5b5efa90ac6c2a5b709ecc5dac503c2968cbd03a4979e97028e8da18b7ae38f854a93f5c728f6afd7149cda9f0acbfec105ecabb102f1e8a90195d5bd7ba2e327968322c8bf17c0b50de9f106f4f303c7e901f1ab7eb5418f22bd1c0d830bbf0add0983038101e701a5694d372321150f0b07050301130d9501010192003b0101000100
      (by decide) ⟨783, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_01Block55 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,true⟩,⟨1471,2,true⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 153 0xe9f020005060195020100000e8b0207231a1818180b060709030102020501010112050200000e852100050601fb0100050601f70100050601e50100051f01e102041b0a3c010106111814010103010e050ddf020300000dd91a00050601d70100050601d10100050601cb0100050601c90100050601c10100050601b70100050601a101000506019b020100000d9702010900450101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1373component_01Block56 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,true⟩,⟨1471,1,true⟩],1473,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1373component_01Block54 (.nil))
      26 2242 0x4010c0d0e0a27041d040e0519010e0f000707cd010f8b02000bc92adf098621c282a7dcbb148e81b1b7bd099280d0d3b306da80bb92bf0386809af19101ea809090d77ac99ade8937dbbad9a721b6f082b10b92a5abbb09afeaa2e508dff2d78f038ff8e0f702f5a69d8501effbd3e1019ffe8cb94ffec6cb24adf1c515e8aac30bb6d39d06e4e2a3038ef3e50184fbf77c8e8568b3db22e6c922c8bf14f0df018b000701bc0194fb02000601bc01ed2097230bc906001a01bc018a01000602fb01cb2ae1098621c7e7eef4811491bea8f8e70993caefd9e906db94e2fdcd0386c3cff3a301eaa8c9c5957adeb2db8b37e58bb58521bcd3d3830b949bf18109b1b9d5df08e1b4a1bd0390bdf1f502f5e6e0bf01f0a5919301a099e09b508cb0b124b495ff15ec8d990bb8d08706e5f8b9038fb8df018592f57ca3bf68c5e122eccb22c8bf14f4ad0186000701bf0195c102000501bf0139f72097230bcb07001a01bf0187010100000f8102000bcf2ae5098621d3b2fda38d1498b897fbbb0996dfade6d506ddbdb2d3e90387cab9f7c701eaf9bcae917b88e2d58f37f8acecc121c89af4a70b9888fc8d09b4d8bbd308e4b7b6990391c893f102f6e7e7b301f0f88bf701a0d187df50a883fd24c0def315f3d2c50bbcc9db06e8a4e50390c2d30185c0f17cceb368e9ed22f8cf22c8bf14fbc90190000701bc0196cd02000601bc018b2097230bcf06001901bc010f8002000604cc01d12ae7098621d998c4bad3149bf58fbce50998a9cced8b06ded1dabef703888deef9d901eba1f5e2cf7b9dfad2913881fdc89f21cdfec4f90b99ffc1d309b6a7eecd08e5f980c703928da4ef02f7a8aaed01f1a1c9a901a0ecdbc150b5ede324c783ad15f7b59b0bbec6c506e9bafb039187cd0185d7ef7ce3ed68fbf322fed122c8bf14ff970186000701bf01979302000601bf01952097230bd106001a01bf01fd01000507b301f702000bd52aeb098621e4e3d2e9df14a2eefebfb9099bbe8af9f706e0faaa9593038994d8fdfd01ebf2e8cbcb7bc8aacc9538959effdb21d9c5e69d0b9decccdf09b9c6d4c108e8fc95a3039397c6eb02f8a9b1e101f1f4c48d01a1a4838550d1c1af24d3cca115fefac70bc2c09906ebe7a7039291c1018685eb7d8ee1699fff238ad522c8bf1586b3018a000701d101989f02000601d101a92097230bd506001a01d101f6010200001f0219320902060402121f0903030406101600070bc8010eed02000bdb2af1098614ada5e583b709a09ce88d9906e4b7a1d6bd038adef884b301ecec94e9857c87f2c39b38b29192f521eaf0d8930ba3d09db109beb4edaf08edc0f4ad0394e6f9e502f9eafc8f01f2f0fca301a1f6feab50fafee124e6b9cf168aa2c90bc8b6d706efa9e90393e0af0186cae57dcf8f69d691239cdb22c8bf15919d0185000701b60199f102000501b6013ac72097220bdb07001a01b601ec0100050a8a010be72afd098614c293b28bb309a9daa2b3dd06ebb190d991038df3b6919f01eedeeda3f97d8782b1a738ebf5b9a9228dc6bbff0baf97bed509c8919f8b08f6cab2c1039885dfd902fcee90eb01f4e9eccf01a39cf4f751cdf9c5258c94ab16a0f2cd0bd4a3d306f6aeed0396fe8b0187d4d97ecfeb6ac2b523c0e722c8bf15a6f10181000701b6019d9502000601b601832097220be706001a01b601d901000601b601f32b89098614d780ff93af09b397dcdaa106f2aaffdbe5039187f49e8b01f0d1c5deed7e86929fb339a5d9dfdd22b09c9feb0bbadedff909d1edd0e708ffd3f0d5039ba4c5cd02fff1a5c701f6e2dcfb01a4c2ebc352a0f4a925b1ef8716b7c2d10be090cf06fdb3f1039a9be70188decd7fd0c76baed923e4f322c8bf15bcc50180000701b701a0b902000601b701bf2097220bf306001a01b701c701010000000bfb2b91098614e4f4dd98d709b9c0d8f3f906f6fc9f889d039395c8a6d301f1f3abb0e57edaf293bb39cc9cced522c7aae2b30bc2b8f69109d8ab9ccf0985da9a8d039db989c50381f3b3af01f888d2c301a5b1bacb52d89bc125cb80ef16c6cda90be883f707828cc9039cafcf0189bac50180a6af6bf6f123fcfb22c8bf15cafd0188000701ba01a2d101f1ab75ff3be72097220bfb0e001a01ba01bb010100000eab02000c872b9d098614f9e2aaa0d309c2fe939abd06fdf68e8af10396aa86b3bf01f3e683ebd97fda8281c73a8680f58922ea80c69f0bce8097b509e287ceab098ee3d8a103a0d7efb90384f6c88b01fa81c2ef01a6d7b19753ab96a525f0dbcb16dd9dad0bf3f0f3078991cd039fcdab018ac4b90181a78b6ce39524a18722c8bf15e0d1018b000701bb01a5f502000601bb01a32097220c8706001a01bb01aa01000501bb01a302000c8d2ba3098615849990e4d109c7dcf0addf0781b385cc9b0397f4a5b9f501f4dfb08993018099c9f8cd3aa2f388a322fbabb8950bd3e3e88709e6f5e7990993a8b7ab03a2a7a2b30386b892b901fafdfb8501a7aaacbd53d4d3d72683c8f916e8c5af0bf9e7b1078cd48f03a19c99018b89b30181e7b96d99a724b38d22c8bf15ebbb0186000701bb01a7c702000601bb01c12097220c8d06001a01bb01a201000501bb019d02000c912ba70986158b92ffe7a509caf1aebacb0783dbd5a2b70398fb8fbe9901f5b0a2f28f0180c3f9f2d13ab694bfdf2386f2d9b90bd7d0f39309ea94cd8d0996abcc8703a3b1c4af0387b999ad01fbd0f5e901a7e1d48153f0a7a3269091ed16f08adb0bfde185078f80bb03a2a68d018bb7af018292ad6dbdb324bf9122c8bf15f2d70186000701b701a8d302000601b701d52097220c9106001a01b7019c010200000e9502000c972bad09861595c9e6aba309cfd08bcded078798cce3e1039ac5aec4cf01f6a9cf8fc9018183c1e9d73ad386d2f923989dcbaf0bddb4c3e509ef82e5fb099af0ab9103a580f7a90388fae3db01fccdadff019ef3e9cf4ecbe0df26a2ff9b15b7c8f70b9d8de905bbedcd02f1e8a9018bfca96df3c524d19722c8bf15fdc10de9f106f4f303aaa501f1ab7eb53cf32097210c970bbf0add0983038101e701a5694d372321150f0b07050301130e94010201ba00330101000100
      (by decide) ⟨736, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_01Block57 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,2,true⟩,⟨1471,1,true⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 148 0xe9f0200050601050183010e8b02070d0604310d041f1808010701080e050200000e871800050601fb0100050601f70100050601e50100051f01e1020a03073015031817070b040218020e050ddf020300000dd91a00050601d70100050601d30100050601cb0100050601c90100050601c30100050601b70100050601a101000506019b020100000d9702010900450101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_01Block58 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,true⟩,⟨1471,1,false⟩],1473,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1373component_01Block56 (.cons fangEightIntervalAt1373component_01Block55 (.nil)))
      23 108 0xf8d021702190c24090602100c181c0c050f8b020300000f89020100000f831f00050601ff0100050601f90100051f01ef02051a161a0f02340f0305020101010e050eed020300000edb1a00050601c90100050601bd0100050601ad020100000ea3020109002b0101000100
      (by decide) ⟨736, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_01Block59 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,false⟩],1473,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1373component_01Block48 (.cons fangEightIntervalAt1373component_01Block43 (.cons fangEightIntervalAt1373component_01Block42 (.cons fangEightIntervalAt1373component_01Block41 (.cons fangEightIntervalAt1373component_01Block53 (.cons fangEightIntervalAt1373component_01Block52 (.nil)))))))
      23 174 0xef90200050601f10100051f01ef021208041a0a181e081812031801030e050eed020300000ee71a000b018101cb0100052401b9020202020110080437020401010202011821060402030116050200000ead1f000506019d0100054b0195020402041d021503040410481c110101011815031914050e9302031c002850010ee50200050601df0100050601d50100050601c30100050601b10100050601a5020100000e9302010900270101000100
      (by decide) ⟨736, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_01Block60 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,true⟩,⟨1459,1,true⟩],1561,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 2657 0xe9d02000c9f2ba90986158da1dae5cf09cbecb4f4810784b5f3ccc50399a491d1ab01f5c8f0fdcd0180d0ebf8d33abc82c2bd238ab4db8b0bd8e6f3d909eb92e58709a0f6d4c903a3dbccad038afcf1c301fbea949b56000501b7014effb0a72693fba715c5d2ff0c000501b701b9dae103000601b701c5ad6ebbdd24e99f22a4b3168bf90e000701b701acbd02000601b7019b2299210c9f06001a01b7019c01000501b7019702000ca32bad0986159494a8d09309cefdccd2fd0786dc8dc5b1039aa9eef0ff01f6998faa990180faefd3873acf8febc92395eff3df0bdccffbf509eeae99eb09a3f9e9a503a4e4ddf9038bfdf8b701fcbcb8af55000601b70199988b26a0b78b15ccd8830b000501b701bbbedd03000501b7018bf2f96edfe924f5a322a4b31693950f000701b701adc902000601b701af2299210ca306001a01b7019601000501b7018d02000cab2bb5098615a1f9c4a59b09d59ffc90f5078ba8c1b789039cb5a9b0a701f7b9cc83b10181cef787ef3af5aabde123ace6a5870be4a28cad09f4e583b309aa8092dd03a6f78191038e80869f01fde180d755000601b701cce7d326b9aed315dae28b0b000501b701bf86d503000601b701ce916fa881258dab22a4b316a1cd0e000701b701afe102000601b701d72299210cab06001a01b7018c010200000e8702000caf2bb9098615a8ec928fdf09d8b193eff1078dcedbaff5039dbb86cffb01f889eaaffd0181f8fae2a33b88b7e6ed23b8a1bddb0be88b94c909f880b89709ad83a7b903a88092dd038f818d9301feb3a4eb5b000501ae014fe6cfb726c5eab715e1e78f0c000501ae01c0ead103000501ae018cfbdd6fcc8d2599af22a4b316a8e90f000701ae01b0ed02000501ae013deb2299210caf07001901ae010e8602000605c501bd2bc7098609e3ada6fca30795d4b696ef03a18f8cfee101faa2d4cc8701838c87ded93bcba6b6d723e0b0d4810bf5baf1ab0a83a0b0f509b7ceaffb03abe090a70392c4e5a90280d3a3b14b000601b501c0fad526f1bbd507000901b501c788c303000601b5019ba77aa28725c3bd22a4b316c28b0e000701b501b4d702000601b501b12299200cbd06001a01b501f5010103000706f501f102000cc12bcb098609e6bebedb9f0797fad08fdb03a294ea9eb501faf2f2f8d30183b68bb98d3bdeb3dfe323ebebecd50bf9a3f9c70a86bbe5d909bad1c4d703ace9a1f30393c5ec9d0281a5c7c54f000501b10150dae2b926fdf7b908000901b101c8ecbf03000501b1018ec8f37aa28725cfc122a4b316c9a70f000701b101b5e302000601b101c52299200cc106001a01b101f001000501b101e902000cc72bd1098609eb98a2a9d9079bb3f784fd03a3ddb68df301fbeba0bbc50183f59180db3bfb87ddb523fd84d1d30bff81c5f10a8ba4f4ef09bf96a3e103aeb6fca5039587b6cb0282a0fde34f000601b10181be8f2790d18f07000901b101cbc2b903000601b1018da57aa28725e1c722a4b316d4910e000801b101b501000601b101e32299200cc706001a01b101e8010005089401e702000cc92bd3098609ece0ee9997079cc78481b303a4a0a4dddd01fc93afd1eb01848a92edf53c84ceb1fb2482e29dfd0c80f689ff0a8cf2cfa109c0d7ee8f03aefbc58b0395c7fa850282ca8fed4f000601ae018eb2812796ef8107000901ae01ccb4b703000601ae01a48b7aa28725e7c922a4b316d7df0e000701ae01b7fb02000501ae013eed2299200cc907001a01ae01e6010006049201cd2bd7098609eff285f893079eed9dfa9f03a5a681fdb101fce3cdfeb70184b496c8a93c97dbdb87248e9db6d10c84df929b0a908e848509c3db82eb03b084d6d70396c980f902839cb481019dcdf38351a899e527a3aae558000901b001ce98b303000501b0018fd1d77aa28725f3cd22a4b316defb0f000701b001b98702000601b001812299200ccd06001a01b001e1010005048b01db02000cd32bdd098609f4cbe9c6cd07a2a6c4efc103a6eecdecef01fddbfbc1a90184f39c8ff73cb4afd8d9249fb69bcf0c8abcdec50a94f7939b09c89fe1f503b1d2b18903988acba7028497ea9f76a28db153000501b401b684bb03000901b401d0eead03000601b40196897aa2872685d322a4b316e9e50e000701b401bad902000601b4019f2299200cd306001a01b401da01020000010700810dd902000cd52bdf098609f694b5b68b07a3b9d1ebf703a7b1bcbcd901fe848ad7cf0185889dfd913cbdf6ad9f24a593e7f90c8cb1a2d30a96c4edcd09c9e1aca303b296f9ef0398cb8ee10284c0fca976b4e7875d000501a701bca2ad03000901a701d1e0ab03000601a701acef7aa287268bd522a4b316edb30e000701a701bb9f02000601a701a92299200cd506001a01a701d801000603f501db2be5098607a6f2f8e19903a8fa88ac9701fefcb89ac10185c7a3c4df3cdacaaaf124b6acccf70c928eeefd0a9badfce309cea68bad03b3e4d4a1039a8cd98f0285bcb2c776ecf48949000501aa01cefc8303000901aa01d4b6a503000501aa0190f1a17aa287269ddb22a4b316f89d0f000701aa01bcf102000601aa01c722991f0cdb06001a01aa01d1010100000dc702000ce52bef098607acd2b9cfa703abc8b1bba90280c58489ff0186b0ace6e13d8aabd1cf24d380cac90c9bd5c3c30aa3b2c0dd09d5edff9303b6bbc09f039ccfaab102878a8cf977cab4b749c6be9b27ee91bd5b000901a401d8f09b03000501a40191e39f7aa28726bbe522a4b3178aa30f000701a401bfcf02000501a4013ff922991f0ce507001a01a401c6010200000db102000cf92c83098603b0e583d9cd0283d69be8fb018882bfaae53de9ee9f8b258ca8c5ed0caee2eccf0ab3bbc8d109e4fde6df03bbe9989b03a1d4ccf5028aa5c1dd7985b5934d000501a101acbcb103000901a101e1e48703000501a10193c79b7aa28726f7f922a4b317aeaf0f000701a101c58b02000601a101dd22991e0cf906001a01a101b001020000000cff2c89098603b2adcfc98b0284cec9abed0188c1c4f2b33e86c29cdd259dc1aaeb0cb4c0b8f90ab8a4d7e709e9c2c5e903bdb6f2cd03a39697a3028ba0f7fb79bdc2954a0005019b01bf9687030009019b01e4ba81030006019b018bcd7aa2872789ff22a4b317b9990e0007019b01c6dd020005019b0140fb22991e0cff07001a019b01a901000502ec010d832c8d098602859ee7d8b90188ebc8cce73e99cfc5e925a8fcc3bf0cb8a9c1950abbc08ccb09ecc5dac503bec0849903a4979e97028bf39c8f79e2f5c13e000501d101cbd1eb03000901d101e69dfd03000601d101b9997aa28727968322a4b317c0b50e000701d101c7e902000601d1018f22991d0d8306001a01d101a501010000050102010104190f1e61151c2b070e0000001603010202110730100102010101011801170f020102010202011a32000a01a2010d852c8f09860285c6f6eedf018980caba813ea3969aaf25aeda8fe90cba9e85a30abd8de6fd09ee87a4f303bf84ccff03a4d7e1d1028c9cae9979f5cf9749c6be9b28d1efdd1487cb930ac0f6cd05e78ffb02eee6950194cfff7aa287279c8522a4b317c4830de9f106edd703c8af01efaf7db1419922991d0d850bb30add0983038101e701a5694d372321150f0b07050301130da301010198003f0101000100
      (by decide) ⟨780, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_01Block61 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,true⟩,⟨1459,1,true⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1373component_01Block60 (.nil))
      26 2184 0x10700810f9d02000bcb2ad5098621a4e29dee8d13fcbaf8a8bb098a83c2a9d506d493d2e2e90383abebb8c701e8b3f3d59179de9e8e8f37aaeae3c12199d9d5a70b88c8c78d09a7d390d308e1b4a1bd038d9bdaf102f5e6e0bf01eeaa9cf701a099e09b4fb8defd248e93f315d5a5c50bacd6db06e5f8b9038c97d3018487f17ca3bf68c5e122eccb22a4b314f4ad09c0c306edd70395c10198000501bc0139f72097230bcb07001a01bc019c0100050e9c010bcf2ad9098621b0a19fcaa91483adc692ff098d94da88d106d6b9ecdbd50384b1c8d89b01e9849281dd7a88a1e8c337bdf88ccd21a594edfb0b8cb1cfa909aaeec5b708e4b7b699038ea4ecbd02f6e7e7b301eefcc18b01a0d187df4fd495d9249acfd715dce3810bb0cc9f06e8a4e5038da0b70184b5bd7cceb368e9ed22f8cf22a4b314fbc909c3e706edd70396cd0190000601bc018b2097230bcf06001a01bc019501000603b401d12adb098621b680e0b8b71486e6ed88a1098edda5f88f06d7ccf9d88b0384f4b7a88501e9aca198837a9da3d5dd37c7bee19321aaf2baa50b8ea693b709acbc9fe908e5f980c7038ee9b5a302f7a8aaed01efa5d39501a0ecdbc14fe1f18724a0edc915e0c1df0bb2c78106e9bafb038de4e90184cca37ce3ed68fbf322fed122a4b314ff9709c5b906edd7039793018f000601f801952097230bd106001a01f8019101010000040303030900050101010e1d0119025b120609000506ce011305011a0000000b0118180a1d0401020216021304010c060302021b000c03ae01d52adf098621c1bfe294d3148dd9baf2e50991eebdd78b06d9f393d0f70385fa94c7d901e9fcbfc4cf7ac7a7b09137dacc8a9f21b6add2f90b928f9bd309afd7d4cd08e8fc95a3038ff2c6ef02f8a9b1e101eff7f7a901a1a483854ffda7e324ada9ad15e7ff9b0bb6bcc506ebe7a7038eedcd0184f9ef7d8ee1699fff238ad522a4b31586b309c8dd06edd703989f018f000601bc01a92097230bd506001a01bc018b01000603a801db2ae5098621d2dea4defd149885afd2cb0996c8a1a5c506ddacbac6990387c2e0b79701eaf4ed87c17b86acf7df37f7a087f121c7c6b7f70b97ece7fd09b4c0e3e308edc0f4ad0391c0a1a102f9eafc8f01f0f3adc701a1f6feab50a6b9ed24c0838315f39bb50bbcaceb06d7eeb10390bae30185bea17dcf8f69d691239cdb22a4b315919d09cdd306edd70399f1018f000501ec013ac72097230bdb07001901ec010f81010100000208010115033b060419020f041214000501010214000000050b030201011603182c02021302171008020201141a000b039601e72af1098614acdd999297099ffbe8c2b906e49f88b0dd038ad3f8969301ece5c88da57c84b886fb38b0c8839521e9f881f30ba3a880d109be93828f08f6cab2c10394dbd68502fcee90eb01f2ea9a8301a39cf4f750f8de8124e5b6af1689d3e90bc88db706f6aeed0393d58f0186c7857ecfeb6ac2b523c0e722a4b315a6f10180000704ce019d9501efaf75ff3b832097220be70e001a01b601ed0100050397010bf32afd098614c1b582d1e309a9afafdfad06eb91d69ba1038de58ff58f01eed6a393897d82c3969738e9effeb9228ca9cbef0baee399a509c7e5a0bb08ffd3f0d50397f78ae902fff1a5c701f4e186bf01a4c2ebc351cb8295258ae9db16a08c9d0bd3ee8306fdb3f10396efbb0187cfe97fd0c76baed923e4f322a4b315bcc50de9f107949703a0b901f9ef7db13bbf2097220bf30196001a01e101db010100003f041c010b0d040e06120401011818150301120000002c015202330c070202020a26000a07aa010bfb2b85098614cf9a9ea6eb09afd1df9da506efde8a8cf9038ff0cab4b701eff6dfeca17dd6cacaff39908ad0d122a39ffd970bb6b5a9dd09ce9c8a830985da9a8d039a89ae810381f3b3af01f685cee701a5b1bacb5281efcd25a3e1a316af87950bdbd98b07828cc9039981830188ab810180a6af6bf6f123fcfb22a4b315cafd0de9f10798ff03a2d101fb977db13be72097220bfb0197001a01b701cf01010000000c872b91098614e3f287e6b709b985a6ba9906f6d0d7f7bd039381e293b301f1e7baf2857ed4d5da9b39c9b2cbf522c5d1c7930bc1f0c2b109d7eea8af098ee3d8a1039da4e2e50384f6c88b01f7fcbba301a6d7b19752d493e125c994cf16c5bfc90be7b9d7078991cd039c9baf0189b3e50181a78b6ce39524a18722a4b315e0d10188000701b601a5f502000601b601a32097220c8706001a01b601bd010100000eb502000c8d2b97098614ee9dfcc69d09bddf8a88d306fa89feecdf0394caae82f101f2dfe8b4f77f93dba1e939e686c9c722d6eaac910bc7ce8edb09dcd7b7c50993a8b7ab039ef2bd970386b892b901f8f7f1c15a000601b3018b9da525dbeea515a5fcad0b000501b301b1d8f303000501b30189f8976d99a724b38d22a4b315ebbb0f000701b301a7c702000601b301c12097210c8d06001a01b301b401000502ff010c912b9b098614f590cab0e109c0f0a1e7cf06fcb098e5cb0395d08ba2c501f3b086e1c37fbddefc9d39f993f2d322e2a5c4e50bcbb796f709dff2eca90996abcc87039ffbcee30387b999ad01f9ca95d551000601cc01a5858925e8aa8915ad81b10b000501cc01b3bcef03000601cc01a5e36dbdb324bf9122a4b315f2d70e000701cc01a8d302000601cc01d52097210c9106001a01cc01af010100000d02020d1b2112040116181506010e14000701bb010ea702000c972ba1098614ffbcbf90c709c5ca85b68906ffe9bfdaed039798d7928301f4a8b4a4b57ffce4c3eb3a95e7f0a522f3bea9e30bd194e3a109e4dbfbbf099af0ab9103a1c9a9950388fae3db01fac5cbf3019dcdf3834ecbe0df25fb83df15b7c8f70ac0f6cd05b692e902eee695018aea956df3c524d19722a4b315fdc10de9f106edd703aaa501efaf7db13cf32299210c970bb30add0983038101e701a5694d372321150f0b07050301130ea6010201b4002d0101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_01Block62 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,true⟩,⟨1459,2,true⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 147 0xea9021a03072d0912172a050e0c010c050ea7020300000e9d19000506019901000506018d020100000e890700050601f70100050601f10100050601eb0100050601e90100050601e30100050601dd0100050601d90100050601d30100050601c70100050601b10100050601ab0100050601a7020100000da502211704300e0501020101151b05140e05021900430101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_01Block63 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,2,true⟩,⟨1459,1,true⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 157 0xea90203010402010b1931040403141c110202030112050ea7020300000e9d1f000506019901000506018d020100000e890700050601f70100050601f10100050601eb0100050601e90100050601e30100050601dd0100050601d90100050601d30100050601c70100050601b10100050601ab0100050601a7020100000da5021c0f1d0503070c10020402020330090707021205021d00430101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1373component_01Block64 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,true⟩,⟨1459,1,false⟩],1461,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1373component_01Block61 (.cons fangEightIntervalAt1373component_01Block62 (.nil)))
      27 556 0xfb30200051a01a1020a162b06010e2e01010502040c0f00052e019d010005060197010005060193020100000f8d020f0202020318040e270602050119080f0117011b000622010f830200052201ef021d0401011916020e1a010501011404180d080301141700051a01dd0100051a01d10207021d11090c1b02072d1b010c050200000ebf1500050601b7020100000eb1020109002901010b01e601bf2ac909862182a598d9b913e7e38ee8ef0980cffb8ce106cda184f8a503809ad3d9cb01e6c398cfad78e092fef336f1c2e89d20f7a88bab0afd8daeb9099e80f2a708d8aae3a9038a80a68d02f2e3cbe301ecb3b0bb019ef3e9cf4ee6bae923e8e0c715beed910ba0f68f06def3b50388fda70182ff8d7ba2e367d9bd22c8bf22a4b314ded909b6d706edd703929d018f000601e601bb2097230bbf06001a01e601b1010100000c0b012502180a1204012e0f01080301100000001001030437050930160218010c26000a01c3010bc92ad30986219f82dcffff13f981d1b3990988baf6ba9706d380c5e6b30382e8fce8dd01e88be4beeb79c99ca0f537a1a48efb2193fc88fd0b86d482ff09a685b6a108dff2d78f038cd7928b02f5a69d8501ee818aed019ffe8cb94fab83cf2487f68115d1c6e70baadbf906e4e2a3038bd3a10183f18b7c8e8568b3db22e6c922a4b314f0df09bef106edd70394fb01efaf75ff39ed2097230bc90bb30add0983038101e701a5694d372321150f0b07050301130f9f010101b9000b0101000100
      (by decide) ⟨730, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_01Block65 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,false⟩,⟨1459,1,false⟩],1461,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1373component_01Block64 (.cons fangEightIntervalAt1373component_01Block63 (.nil)))
      27 177 0xfb30200053901a102110901011205011f26031821070302020101121500053b019f0213010701293712040211041308010e050f9d020300000f971a0005060193020100000f8d021112070218181401010101280a171600053e010f830200052201ef020c0704031806080a160218182104030101030301141700051c01dd0100051c01d102070201480d0405020a081c040e090e050200000ebf1700050601b7020100000eb102010900330101000100
      (by decide) ⟨730, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_01Block66 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,true⟩,⟨1453,1,true⟩],1573,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      31 2375 0xcab2baf09861596e0dddbc509d094d992ab0787caf4c997039adc9ddbb901f6b7abb6ef01818ad9e5f13ad6a8e8bf239a98bed90bde8894f309efc993ad09aa8092dd03a598b18f038e80869f01fcdbb78953000601b701cce7d326a5908d07000901b701bc94cb03000601b701848f6fa881258dab2292ad16a1cd0e000701b701afe102000601b701d72287210cab06001a01b70195010100000e9102000caf2bb30986159dcfdafa8109d3a49ddaaf0789eff3d3ab039be1b4c8e501f7879fc5a30181b4c7b0bd3ae9ac8ab323a5cdd3850be1ef9bd709f2e2efc909ad83a7b903a6a0fac3038f818d9301fdadaff55b000501b1014fe6cfb726b1c5a908000901b101bdf7cf03000501b1018cb1c36fcc8d2599af2292ad16a8e90f000701b101b0ed02000501b1013deb2287210caf07001901b1010e900200050ba001ff02000cbd2bc1098609de9acdd6bd0791f1b0b6f1039fb3c4c7bf01f99ef5f7d90182c786f5c73babf7c18923cdc7da9f0bef97f3b509fdfcf2ab09b7ceaffb03a9fefbb90392c4e5a901ffcc96ef019cfaf7dd50c0fad526dcffcb5c000901ad01c4929d03000601ad01d0b979e1d925c3bd2292ad16c28b0e000701ad01b4d702000601ad01b12287200cbd06001a01ad01fe01000605e501c12bc5098609e1aa929ec1079496afc18503a0b8dbb4eb01f9eeea868d0182f0f4c0933bbefae2fd23d8fceecb0bf2fefa990a8196cec709bad1c4d703ab87c4ed0393c5ec9d02809e8fdb74bc9eb54f000501db01e9b4e703000901db01c5f5a103000501db018dfded79e1d925cfc12292ad16c9a70f000701db01b5e302000601db01c52287200cc106001a01db01f9010100001101093f1333010d0106010103010e00000005060302022b0401134d2b04011401031a17122a000a0cc4010cc72bcb098609e681b98ac70797cdee90a303a280bdd8ed01fae6d89bdb0183afd8f0853bdbbfd5eb23ea8ccd8d0bf8d9c4af0a85fd98f109bf96a3e103acd4b2fb039587b6cb02819984fd74f48df3499fe2c526fc84d158000901ad01c8c9e703000601ad01c1fb79e1d925e1c72292ad16d4910e000801ad01b501000601ad01e32287200cc706001a01ad01f1010006048a01c92bcd098609e7c99baec90798e0add5ad03a2c3898fc301fb8ed2a2f50183c4cfd5ab3be581a6e523efe797a30bfacd87e10a87ca86ff09c0d7ee8f03ad98d7d50395c7fa850281c281b37586dddd4f000501b001829f9f03000901b001c9bba903000501b0018ed8d579e1d925e7c92292ad16d7df0f000701b001b7fb02000501b0013eed2287200cc907001a01b001ef010005048a01eb02000ccd2bd1098609ead8dff6cd079b85acdfc103a3c89ffcef01fbdec6b1a90183eebd9ff73bf884c8d923fb9cabcf0bfeb48ec50a8ae3e39b09c3db82eb03aea1a1890396c980f9028293fa9f75abfdb153000501ad018ed4bb03000901ad01cb9ead03000601ad01868979e1d925f3cd2292ad16defb0e000701ad01b98702000601ad01812287200ccd06001a01ad01ea01020000000cd32bd7098609efb086e2d3079ebcebaedf03a59082a0f101fcd6b4c6f70184ada1cfe93c94c9bbc7248cac8a910c848ed8db0a8fcaadc509c89fe1f503afee8f9703988acba702838eefc175e3ecef56000501ad01a1a4a503000901ad01cdf2f303000601ad01ca9779e1d92685d32292ad16e9e50e000701ad01bad902000601ad019f2287200cd306001a01ad01e301000508ae010cd52bd9098609f0f7e986d5079fcfaaf3e903a5d2cdd7c701fcfeaece910184c298b58f3c9e8b8cc1249286d4a70c86829c8d0a91979bd309c9e1aca303b0b2b3f10398cb8ee10283b7ebf775f6bcd950000501b001a7bef303000901b001cee4b503000501b0018fe0f179e1d9268bd52292ad16edb30f000701b001bb9f02000601b001a92287200cd506001a01b001e1010100000ddb02000cdb2bdf098609f5cf8ff2db07a386e9c38703a79aaffbc901fdf69ce3df018580fce5813cbacfffaf24a396b2e90c8bdce6a30a95fde5fd09cea68bad03b1ffa1ff039a8cd98f0284b2e19976aeac9759000501aa01ba8edd03000901aa01d1b8fb03000501aa0190a4ff79e1d9269ddb2292ad16f89d0f000701aa01bcf102000601aa01c72287200cdb06001a01aa01da01000502d801cf02000ce52be9098607a8e3a79cb903a9e7a98cf701ffbdff87e10185e9cedfbf3cea98949124bfdba5d70c959eb79d0a9dfe8cc309d5edff9303b4d4d9c1039ccfaab10285ffcfa7778bbba9499fe2c527d993e355000901ae01d5f0c503000501ae019196c179e1d926bbe52292ad178aa30f000701ae01bfcf02000501ae013ff922871f0ce507001a01ae01ce01020000010700810db902000cf92bfd098607b49ca2cf9d03af819bafd30282cdc3cfe50187baf2d4bb3dc9a8bdd524f8e58bb30ca8a1d9910aadfed9cf09e4fde6df03b9ffc8c503a1d4ccf5028999abc378c5d9cd57000501a401979def03000901a401dedfd903000501a40192f9c579e1d926f7f92292ad17aeaf0f000701a401c58b02000601a401dd22871f0cf906001a01a401b8010200000db302000cff2c83098603b0c8fdd3d50283c5b1e5b30187f9d784ad3de5edb0c32589f4e9f50cadfca3a70ab2e5a3f909e9c2c5e903bbccb6d303a39697a3028a94a0e578fdc98b4d000501d501a9edd903000901d501e1b49f03000601d501bdd379e1d92789ff2292ad17b9990e000701d501c6dd02000501d50140fb22871e0cff07001a01d501b201020000120f16021b2e02181807080202010104100000001a010612131d13010101011918040d022900050101011602000a02c9010d832c87098603b1ce94c181028495a5f3e70188a3c4cef93df8f0d2b72595a9fea10cb1e3aa8b0ab5ff809509ecc5dac503bcd5808703a4979e97028ae699d179a2e8df44000501a101b6a2f503000901a101e397a303000501a10193eb8779e1d92796832292ad17c0b50f000701a101c7e902000601a1018f22871e0d8306001a01a101ad01000501a1010d852c89098603b290dff7d70284bd9ffb810188b8bbb49f3e82b2a3b1259b84c8b70cb3d6edbd0ab7cbeea309ee87a4f303bd99a4e103a4d7e1d1028b8f968779b5b8c9499fe2c528bcbdc313fd83cd0abbb2d305e488e502eda58b019481e179e1d9279c852292ad17c4830de9f106ea8903c8af01eeb17cef419922871e0d850bad0add0983038101e701a5694d372321150f0b07050301130dab0101019e00370101000100
      (by decide) ⟨786, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_01Block67 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,true⟩,⟨1453,1,true⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1373component_01Block66 (.nil))
      28 2479 0xfa702000bcb2acf098621939fb5ab9313f1f9a080a509859febd1cb06d0d38ad5b70381dff99b9901e7b9c8dd8f799e93e7d1378ddabadf21889cd6b90b82def29309a2dfee8d08e1b4a1bd038bcacfaf02f5e6e0bf01edace2e901a099e09b4f8ef6a323fb92ed15c9f1db0ba6da8570000501ec018ac78d0183c2af7ca3bf68c5e122eccb2292ad14f4ad09c0c306ea890395c11f000501ec0139f72097230bcb07001a01ec01a60102000003011914021a040d020202012e020c010801010214000000180302191624022418020c0503030e2c000a13b6010bcf2ad30986219ed8b0ddf713f8e89d9ee10988afb099cf06d2f889dfcb0382e59088c501e889bcebc379c881b29d37a0dddcd32193d1eae50b86c5f8f709a5f9caa908e4b7b699038cd398e302f6e7e7b301edfedbd501a0d187df4faa9ec72487c88915d1ab9f0baacdc16c000501df018bcfa90183efe37cceb368e9ed22f8cf2292ad14fbc909c3e706ea890396cd1f000601df018b2097230bcf06001a01df019f010100007601150418180906020202032e01010b0402010102010102181e000703a7010f9d02000bd12ad5098621a4b4eeb7a913fc9fdbedff0989f792bdd106d48ac9a4d50383a7dbbf9b01e8b1b6f2dd79dcf897c337aa9fadcd2199acb4fb0b88b9bca909a7c6b8b708e5f980c7038d97bdbd02f7a8aaed01eea7d88b01a0ecdbc14fb7f2d9248de2d715d588810bacc79f70000501bc018c93b7018486bd7ce3ed68fbf322fed12292ad14ff9709c5b906ea890397931f000601bc01952097230bd106001a01bc019c01000604e701d52ad9098621afede9ea8d14838ed98cbb098d86d785d506d6afc8aee90384acf2acc701e981ab81917a86e5e28f37bda2cfc121a4e1c9a70b8ca0c38d09aae094d308e8fc95a3038ea086f102f8a9b1e101eef9d0f701a1a483854fd39afd249a97f315dcc1c50bb0badb6b000501ee018d9bd30184b3f17d8ee1699fff238ad52292ad1586b309c8dd06ea8903989f1f000601ee01a92097230bd506001a01ee01950101000003160226030202020f0a180d010402020102120000001003010713011c092418230902030e2a000501010601c2010000000bdb2adf098621c183a2f6a3148db594fa950991ddfdf1db06d9e786fe870385f4d4d0c901e9f99996df7ac5ca928137d9e7c2af21b5f1a7e90b91fb8da309afc6defd08edc0f4ad038fecf4ff02f9eafc8f01eff4c69901a1f6feab4ffc97b324ace7dd15e7d7eb0bb6a7f506d4abef038ee7fd0184f7ff7dcf8f69d691239cdb2292ad15919d09cdd306ea890399f101eeb175ff3ac72097230bdb019f001901bd010f8b01010000010700810ef902000be72aeb098614a2828cd5c9099b8ccbc9e706e0d6849cc30389849998cd01ebe8f5c1fb7bc392f1e53892f1a88b21d890e4ed0b9db0a1cf09b993f3d108f6cab2c1039386d19b02fcee90eb01f1eab0dd01a39cf4f750ce909f24d287b115fe84b70bc282a906f6aeed039280d10186809b7ecfeb6ac2b523c0e72292ad15a6f10de9f1078cfb039d9501f7f37cef3b832097220be701a4001a01b601f801000508c2010bf32af7098614b6cf84b0fd09a4bb99a1f306e7c581baff038c93dde0d101edd8d1ed977cc0dbd1c938cbfb8de721fab0a1f10ba8e5b5fb09c2e188a508ffd3f0d50396a0adb702fff1a5c701f3e09ba101a4c2ebc351a0898b24f7a7851694b1830bcddcdd06fdb3f1039599a5018788b77fd0c76baed923e4f32292ad15bcc50de9f107949703a0b901f9ef7cef3bbf2097220bf30196001a01b701e501000501b7010bfb2aff098614c4acfeedf509aadaa2b1fb06ec8effcfa7038e9e8bbba901eef8ba89ff7d94b6e6e138f281d1cf22919acac90bb0b3c3c309c994c0dd0985da9a8d0398b1c09f0381f3b3af01f5848cf901a5b1bacb51d6d9d3259091bd16a3a48b0bd5c3d507828cc90397a9dd0187e39f0180a6af6bf6f123fcfb2292ad15cafd0182000701b301a2d102000501b3013be72097220bfb07001a01b301d901010000000c872b8b098614d8f9f6c9a909b488f08a8706f2fdfcede30391add083ad01f0e896b59b7e91ffc6c539ab8bb7ab22b3ba87cd0bbbe8d7ef09d2e1d5b1098ee3d8a1039bcb9cbb0384f6c88b01f6f9f7bd57000501b6014de4c1cf25b5b191159bb4e70c000501b601ac99a703000501b60188ebbb6ce39524a1872292ad15e0d10f000701b601a5f502000601b601a32097210c8706001a01b601c701000505d601bf02000c8d2b91098614e3a0b2b78309b8e096f68d06f6b5bbbd810392f5b2a7af01f1e084cae97ed0e3f6b739c7d0aa9922c4c9e68f0bc1c3a28509d7c89fdb0993a8b7ab039d988ac90386b892b901f7f4ecdf54000601b6018b9da525c880fb15a5fcad0b000501b601aeeded03000601b601afc96d99a724b38d2292ad15ebbb0e000701b601a7c702000601b601c12287210c8d06001a01b601be01000501b601b902000c912b95098614ea8fafd5bf09bbefdbbe9106f8dabac7950393fac994db01f2aff8d99d7efad1c18339dad3cc8d22cffefabb0bc5aaa8e909dae1fbf70996abcc87039ea0d3fd0387b999ad01f8c6e5cb54000601b601a5858925d4b69715ad81b10b000501b601b0d0f103000501b60189dcfd6dbdb324bf912292ad15f2d70f000701b601a8d302000601b601d52287210c9106001a01b601b8010200000eb102000c972b9b098614f4b5ebc39909c0c782aa9706fc91f996b30395c2abb8dd01f3a7e6eeeb7fb9b5f0f539f798befb22e18ed8fd0bcb84f2ff09dfc8c6a1099af0ab91039fedc28b0388fae3db01f9c1daed5a000601b401cbe0df25e7868115b7c8f70b000501b401b3a5b703000601b401a18b6df3c524d1972292ad15fdc10e000701b401aaa502000501b4013cf32287210c9707001a01b401b001000502eb010c9f2ba30986158293e6809109c6e68bba9f0780dbf7aadb0397ccd993b501f4c7cf8bd301808d91868d3a9d9f82e322f7f981d50bd2d380c709e5fbfed909a0f6d4c903a1fed4f3038afcf1c301fae5ccc552000501b7014effb0a725fff0b915c5d2ff0c000501b701b6ebbf03000501b7018afbf36ebbdd24e99f2292ad168bf90f000701b701acbd02000601b7019b2287210c9f06001a01b701a5010100000ea102000ca32ba70986158982e39ecd09c9f5d082a3078380f6b4ef0398d1f080e101f597c39a870180b6fed0d93ab0a2a4d72383ae96810bd6ba87ab09e995daf509a3f9e9a503a3879ea7038bfdf8b701fbb7c5b1019cfaf7dd4f99988b268ca5d515ccd8830abbb2d305b8cec302eda58b018ba9a76edfe924f5a32292ad1693950de9f106ea8903adc901eeb17cef3daf2287210ca30bad0add0983038101e701a5694d372321150f0b07050301130ea0010201ba00350101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_01Block68 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,true⟩,⟨1453,2,true⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 156 0xeb30200050601a70100050601a1010005060197020100000e910700050601ff0100050601fb0100052201f302060401010118062a111e0115020e040202020101141700054a01f10100050601ed0100050601e50100050601e30100050601db0100050601cf0100050601b90100050601b3020100000daf021302021b170114040a070501011c0d14060612050200000dad02012300430101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_01Block69 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,2,true⟩,⟨1453,1,true⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 173 0xeb30200050601a70100050601a1010005060197020100000e910700050601ff0100050601fb0100052201f3026b06040314041503181402010118111007070101141700055b01f10100050601ed0100050601e50100050601e30100050601db0100050601d10100051f01bb02302d020e06020101012d021207010e050db9020300000db3020100000daf020c0704020118182806011d1d0d01010110050200000dad02013a00430101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_01Block70 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,true⟩,⟨1453,1,false⟩],1455,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1373component_01Block67 (.cons fangEightIntervalAt1373component_01Block68 (.nil)))
      29 745 0xfd50202160218180e01020712061809080402010112050fd31900054b01bf0100050601ad0100050601a90100053f01a102110501010c1e06061b0602020201012b060d080414050200000f9f021207010101170f1c190202012d0f0505010212050f9d020300000f97020100000f8d0210070a01010d52011207150f0106020410050200000ef95800050601e70100050601db0100050601c90100050601c1020100000ebb020109002601011004e501220117100a141303010301191501021602011213000704c2010fd302000bb32ab7098620cec9d0fabb13c8dfb0c9bd08f2c2d0a1b306c2f59098bf02fbc0f08b9101e3da9086d777a382a889369bc6efa720c3dddcb10aebf4c9bb098fc5c4e508cfa1a59503859796f702efe0b78701e9c18de1019dcdf3834deb84cb23b0d3c5159d98c30b8fa59d70000501bf018495e50181b1f77aa28766ed9922a4b32292ad14c98509aceb06edd7038ef901efaf75ff38ff2097230bb32b001a01bf01d201000501bf01bd02000bbf2ac3098620f0f4c392e713ddaca8a4f108fbf19df9bf06c9e48db6fb02fed0b4d39501e5c9ecb1f378a0cb87ed36d4d0d58320e5fd99b50af7a9dde7099992d9b908d8aae3a90388b0f39302f2e3cbe301ebb6f8a5019ef3e9cf4ebcfdb723d5f39915b3c58f0b9affd16f000501bf0187aeb90182ba937ba2e367d9bd22c8bf2292ad14ded909b6d706ea8903929d1f000601bf01bb2097230bbf06001a01bf01bc010200000fab02000bc92acd0986218dc2f7d1e113eec1e1b1870983d889adc906cfc0cb90ad03819dade4c301e791ced5f579899d82ab378498e9e52182c28ca30b80ebaee109a192ffff08dff2d78f038b86aad502f5a69d8501ed83e6b3019ffe8cb94f81a29123f4f89f15c694f90ba4e0a706d4abef038a82ff0183abd57c8e8568b3db22e6c92292ad14f0df09bef106ea890394fb01eeb175ff39ed2097230bc90bad0add0983038101e701a5694d372321150f0b07050301130faa010201c2000f0101000100
      (by decide) ⟨727, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_01Block71 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,false⟩,⟨1453,1,false⟩],1455,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1373component_01Block70 (.cons fangEightIntervalAt1373component_01Block69 (.nil)))
      29 188 0xfd5022904020f0a1001072d030d0b1815010310050fd31700054601bf0100050601ad0100050601a90100053a01a10201020401052b040192160221010704020210050200000f9f02110401020612162702021f160210080110050f9d020300000f97020100000f8d02150401100a0a181f0601182107040101010212050200000efb02170808090830182d031701010c050ef9020300000ee76c00050601db0100050601c90100050601c1020100000ebb02010900370101000100
      (by decide) ⟨727, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1373component_01Block72 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,true⟩,⟨1451,1,true⟩],1573,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 2373 0xe9902000cab2bad098615938390edd309cebbcdbdbd0786abdaf9f1039a93ef94bf01f68bf5f2d90180f3fadac73acbfdcc892393fec79f0bdbffc2b509edeac3ab09aa8092dd03a4ce96b9038e80869f01fcaef3ef56000601e201cce7d3269eb0cb07000901e201bb999d03000501e2018bebb96fa881258dab228cab16a1cd0f000701e201afe102000601e201d72281210cab06001a01e20198010200000f02020202010f0f122e01010c23010f0402030114000000100a1309151a1908101806130c2a000b0e8401af2bb109861599f0f39db709d1cacbd3990788d0a6b4bd039b98eec6b301f6dbdbf78501819de0f59b3adefdc0f5239fb1da930bdfe5f3b109f183d7af09ad83a7b903a5d6c7e5038f818d9301fd80dea3019cdfa3fb4fe6cfb726aae3cf5e000901ad01bcfbf903000501ad018c98e56fcc8d2599af228cab16a8e90f000701ad01b0ed02000501ad013deb2281210caf07001a01ad019301010000000cbd2bbf098609dcbf859f9b0790d0aec1c7039eeaacb58901f8f381869f0182b086d2c13ba1bd99ef23c7a4dca90bed8c9ee309fc9bddbd09b7ceaffb03a9b3f4bf0392c4e5a901ff9f92d97482c2d756000501b401d6969d03000901b401c395bb03000601b401b7bf79cc9f25c3bd228cab16c28b0e000701b401b4d702000601b401b12281200cbd06001901b4010e8101010000010700810dfd02000cc12bc3098609dfce83b4f70792f4f9fc93039fefabe6fd01f9c2e78acb0182d9eced953bb4bd8edb23d2d7ef9d0bf0f2cfdf09ffb4f1c109bad1c4d703aabca5eb0393c5ec9d01fff0fd8d74a7dbe35e000501b001e2c9a103000901b001c4f89703000501b0018de4eb79cc9f25cfc1228cab16c9a70f000701b001b5e302000601b001c52281200cc106001a01b001fc01000501b001f502000cc72bc9098609e4a4c0d5c10796abeb948503a1b6eaf1eb01fabac0918d018398c695933bd0fcfdfd23e3e4cbcb0bf6cc99990a849acfc709bf96a3e103ac88efed039587b6cb0280ebdcdb74dfc1b553000501b001f595e703000901b001c7cca103000601b001a8ed79cc9f25e1c7228cab16d4910e000801b001b501000601b001e32281200cc706001a01b001f40100050b8a01f302000cc92bcb098609e5ebffe0af0797be90f1ab03a1f9aacae501fae2b393a30183adb9a2bd3bdabcf8b323e9be95850bf8bfb1d70a85e799c909c0d7ee8f03accd88c30395c7fa85028194d1f574f28dfb4992eed326fbafa95b000901ad01c8bdcf03000601ad01bfc379cc9f25e7c9228cab16d7df0e000701ad01b7fb02000501ad013eed2281200cc907001a01ad01f201000602dd01cd2bcf098609e8fafdf68b0799e2dcabf703a2fea9fcd901fbb29997cf0183d79fbd913bedbced9f23f4f1a7f90bfca5e2d30a8980adcd09c3db82eb03add5b9ef0396c980f90281e6bca97597a7874f000501b00187e2ad03000901b001caa0ab03000501b0018eecef79cc9f25f3cd228cab16defb0f000701b001b98702000601b001812281200ccd06001a01b001ed01000502dd01e702000cd32bd5098609edd1bb96d5079d99cdc3e903a4c5e987c701fca9f29e91018495f8e58f3c89fcdcc12485fe84a70c81ffac8d0a8de68bd309c89fe1f503afa283f103988acba70282e19bf775cf8cd953000501ad019aaef303000901ad01ccf4b503000601ad01b0f179cc9f2685d3228cab16e9e50e000701ad01bad902000601ad019f2281200cd306001a01ad01e601000602dd01d52bd7098609ef98faa1c3079eabf3a18f03a588a8e0c101fcd1e5a0a70184aaebf2b93c93bcd6f7248bd7cde10c83f2c4cb0a8fb2d5d509c9e1aca303afe69cc70398cb8ee102838a919175e1d99f4f000501b001a0c8b503000901b001cde5e303000501b0018fc7c779cc9f268bd5228cab16edb30f000701b001bb9f02000601b001a92281200cd506001a01b001e301000504ac01dd02000cdb2bdd098609f3efb7c28d07a1e2e4b98103a6cfe7ebaf01fdc9bea6e90184e9c59ab73caffcc699249ce4aa8f0c89cc8e850a9498b3db09cea68bad03b1b2e6c9039a8cd98f028484f0df7699bef153000501a701b394fb03000901a701d0b9ed03000601a7018bc979cc9f269ddb228cab16f89d0e000701a701bcf102000601a701c72281200cdb06001a01a701dc01000506e8010ce52be7098607a7bea18bbf03a99ca6a89101ff90fdb1d70185d284dd893cdfbcaaa724b9a499b10c938c88bb0a9c97a5e509d5edff9303b487e1f7039ccfaab10285d1bae176f6bdcf4992eed327d294c552000901d501d4f0d303000501d50190fcf779cc9f26bbe5228cab178aa30f000701d501bfcf02000501d5013ff922811f0ce507001a01d501d1010100001905170908082704021506180f02071400051401165509010202010111060128030401011011000a059a010cf92bfb098607b2f59ab0bb03aeb5a3a1d502829ffbc7b30187a383e2ad3dbebbf2c324f2a3f7f50ca68bfda70aac9589f909e4fde6df03b9b1d8d303a1d4ccf50288eacee578b0bb8b4a000501a4019093d903000901a401ddde9f03000501a40192dfd379cc9f26f7f9228cab17aeaf0f000701a401c58b02000601a401dd22811f0cf906001a01a401bb010100000db502000cff2c81098603affce2acc3028397d4cdf50187e1dd8aab3ddafbe1e52583b0d4a30cabe5c6e10ab0fae7ff09e9c2c5e903bafea2d503a39697a30289e5aeb378e8a0dd4d000501a401a2e09f03000901a401e0b2a903000601a401a3d579cc9f2789ff228cab17b9990e000701a401c6dd02000501a40140fb22811e0cff07001a01a401b401000501a401b102000d832c85098603b181e1deb70283e7bad2a101888bc3a4ff3dedfbd6d1258ee3e7970cafcbf7dd0ab493fc8309ecc5dac503bc86d48103a4979e97028ab798e7798db9e947000501a401af93a303000901a401e2958503000601a401d18179cc9f279683228cab17c0b50e000701a401c7e902000601a4018f22811e0d8306001a01a401b0010200000daf02000d852c87098603b1c4a1b7b102848fadd4b70188a0b6b2a93df7bbd1872594bdb0d10cb1bf909b0ab5e0c68509ee87a4f303bccaecd703a4d7e1d1028ae08e8179a086af4992eed328b5ace513f9c18b0ab9c6d505e386b302ece4dd0193e7d779cc9f279c85228cab17c4830de9f106e8ef03c8af01ee877cd9419922811e0d850bab0add0983038101e701a5694d372321150f0b07050301130dae010201a700370101000100
      (by decide) ⟨786, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_01Block73 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,true⟩,⟨1451,1,true⟩],1455,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1373component_01Block72 (.nil))
      34 2877 0xfd702000bb32ab5098620c8ea908cad13c5a689d49b08f0fa84b1f506c1e2839c8902fafe81bba701e3b280f0b1778e80baef3692809ae120be8090870aea8085ad098df7eab308cfa1a5950384d2ce9102efe0b78701e997fbd7019dcdf3834ddda99d23aab5d31599b9e50b8daabb70000501bc0183d1b301819b917aa28766ed9922a4b3228cab14c98509aceb06edd7038ef901efaf75ff38ff2097230bb32b001a01bc01d601000604b701bf2ac1098620eb8efbfba113d9efb0e3c708faa6fef38906c8cfe5cbed02fe8cffd18301e5a1b2fdb5788bb38aeb36cafff9a520e099c8e30af5b398a10997c3a6bf08d8aae3a90387ebe29502f2e3cbe301eb8dbaf3019ef3e9cf4eaf93d123cfcedf15afe2b90b9982e76b000501bc0186e9bf0182a3957ba2e367d9bd22c8bf228cab14ded909b6d706e8ef03929d1f000601bc01bb2097230bbf06001a01bc01bf01000607b201c92acb09862187d8ab97d713eb81e6db8109828cbaa9af06ceaba29eab0380d9be8de501e6e8f288a378f3f2cdbd36fabfddb320fcd9b8850afef392d7099fc298c908dff2d78f038ac0ddc302f5a69d8501ecda84f5019ffe8cb94ef3aca723eecea915c2aeff0ba2e1e16b000501bf0189bdc9018394c37c8e8568b3db22e6c9228cab14f0df09be1800050bdb0194fb02000601bf01ed2097230bc906001a01bf01ad01000502fb01ab02000bcb2acd0986218db3e7ea9513eeb8d7f2f30983d3f9b49d06cfbdc7fbd103819bfde6df01e790e58ab97988e5dae73783ffd7e92182b381bf0b80e6ab9509a18ee2cb08e1b4a1bd038b84f69902f5e6e0bf01ed82fa8f01a099e09b4f80fe8523f4e7eb15c68b8d0ba4db936f000501bc018a81cb0183ab997ca3bf68c5e122eccb228cab14f4ad09c0c306e8ef0395c11f000501bc0139f72097230bcb07001a01bc01aa01000602fb01cf2ad109862198eae18f9113f5a6baa2d70986e2f7c9f906d1e293b69d0382a0fd98d301e7e0cb8ee579b2cbf5bb3796ffccd5218de694b30b84ccdc9109a4a7f6cf08e4b7b699038c8da7c502f6e7e7b301edd4e4c301a0d187df4f9ca1c124819aef15cdc3a90ba8cdf76b000601bf0189cf0183d8c57cceb368e9ed22f8cf228cab14fbc909c3e706e8ef0396cd1e000601bf018b2097230bcf06001a01bf010511ae010fa102000bd12ad30986219ec69de1cf13f8ddabbac90988aab6d4e706d2f4b993c30382e3bcf1cd01e888be90fb79c7bf82e537a0bfc78b2193bfdded0b86bff4cf09a5f4c0d108e5f980c7038cd1c09b02f7a8aaed01edfdd9dd01a0ecdbc14fa9f39f2487b4b115d19fb70baac7a970000501bc018bcdd10183ef9b7ce3ed68fbf322fed1228cab14ff9709c5b906e8ef0397931f000601bc01952097230bd106001a01bc01a001000508e9010bd52ad7098621a9fd9786cb13ffcb8deaad098bb9b4eac306d59984ce8f0383e8bca3c101e8d8a495a779f1a59db937b3bfbbf7219ef2f0e10b8aa6a5cb09a98dd4d508e8fc95a3038dd9f1c702f8a9b1e101eecfc49101a1a483854fc596db2493e7b515d8d7d30baeba8d6c000501bc018cd5d501849cc77d8ee1699fff238ad5228cab1586b309c8dd06e8ef03989f1f000601bc01a92097230bd506001a01bc019901000601bc01db2add098621bb8fccfe851489efe1b28309908ff28b8d06d8cff5e6810385affbaeaf01e9cffd9be97aaffec5b737cfffab9921afffcd8f0b8fffef8509adf3b2db08edc0f4ad038fa6bbc902f9eafc8f01efcaa3df01a1f6feab4fee8bf524a6b3fb15e3ebfd0bb4a6a36b000504a8018ea1db0184e0c97dcf8f69d691239cdb228cab15919d09cdd306e8ef0399f101ee8775ff3ac72097230bdb2b001901b6010f8f0200050cf7010be72ae90986149eb988c1af0999bceccca106dfbdd895e50388bef9c48b01ebbfafa8ed7badb195b33888ff89dd21d29985eb0b9bb381f909b7beeee708f6cab2c10392bfcfcd02fcee90eb01f1bfe2fb01a39cf4f750bff6a924cbcd8715fa94d10bbffecf06f6aeed0391b9e70185e8cd7ecfeb6ac2b523c0e7228cab15a6f10de9f1078cfb039d9501f7f37cd93b832097220be70196001a01b901fb01000505ee01e902000bf32af5098614b382afd0db09a2e9e78db506e6abbac5c9038bcdf7d9e701edaee1b5f17caae3e5af38c1fee8a121f4b2bec70ba6e694ed09c18aaaf308ffd3f0d50395d8e3d102fff1a5c701f3b5a29701a4c2ebc35191e0dd24f0e6931690bda50bcbd6fb06fdb3f10394d1f30186f0d17fd0c76baed923e4f3228cab15bcc50de9f107949703a0b901f9ef7cd93bbf2097220bf30199001a01ba01e8010200000edd02000bfb2afd098614c0ddf4b0a309a987e3b8ed06eaf4d1bae1038dd7f6bdcf01eeceadbec97cfeb09ad738e7fed1f9228b98e4af0baeb2f6e509c7bcd2fb0985da9a8d0397e9c6a90381f3b3af01f4d8f6ff01a5b1bacb51c8a7d52589cc9b169faddd0bd3bcc306d395d90396e1fb0187cba90180a6af6bf6f123fcfb228cab15cafd018b000701c801a2d102000501c8013be72097220bfb07001a01c801dc010200003015011121161a1403020a10000708c1010ecb02000c872b89098614d5a79bbfcf09b2b4ddfa8106f1e2b3eac50390e6f4d3ab01f0bddfcbcd7dfbe2ead339a0feb0bd22adb29d8b0bb9e689d909d1888f87098ee3d8a1039b82daad0384f6c88b01f6ceb69b55000501b3014de4c1cf25aee5a7159bb4e70c000501b301aba0e103000501b30188d3ad6ce39524a187228cab15e0d10f000701b301a5f502000601b301a32281210c8706001a01b301ca01000602e9018d2b8f098614dfcbef87a509b78b9b9acb06f599a582b70392aeb3de9901f1b5b8d28f7ebabc92d139bdbe9fdf22bebef9b90bbfbfd39309d5eded8d0993a8b7ab039ccfa4af0386b892b901f7c995e950000601b6018b9da525c1b1ed15a5fcad0b000501b601adf4eb03000601b60197af6d99a724b38d228cab15ebbb0e000701b601a7c702000601b601c12281210c8d06001a01b601c101000502e901bd02000c912b93098614e6b9d1b78909ba9a99b0a706f7bdf0bd830393b3b3908d01f2859ed6bb7ee4a2ada539d0be94cb22c9f28cad0bc3a6848f09d98781910996abcc87039dd7d5db0387b999ad01f89b809d54000601b301a5858925cde4f115ad81b10b000501b301afd7c703000501b30189c4db6dbdb324bf91228cab15f2d70f000701b301a8d302000601b301d52281210c9106001a01b301bc01000602e901972b99098614f0dea4fedf09bef0d6d0f106faf4e1d4f50394faf29afb01f2fcf7dcfd7fa2fbd5a339ecfe83ed22dafee8db0bc8ffcdc909ddecdf97099af0ab91039fa49fdd0388fae3db01f995dfeb50000601b601cbe0df25e0b1b715b7c8f70b000501b601b2abd103000601b60188dd6df3c524d197228cab15fdc10e000701b601aaa502000501b6013cf32281210c9707001a01b601b3010100000ea902000c9f2ba1098614feb9e9dea709c58ed2fca906ffbdf8ca8d039784f0fee301f49cc3e5d57ff6c88acb3a92fdedc522f1e58ec30bd0ccafc109e49f879f09a0f6d4c903a1b582b5038afcf1c301fab9b4d35a000501b4014effb0a725f997bf15c5d2ff0c000501b401b5f18903000501b4018ae3b56ebbdd24e99f228cab168bf90f000701b401acbd02000601b4019b2281210c9f06001a01b401a801020000000ca32ba509861585a7cc8e8b09c89dd192850781e2c484d9039889f0b0d701f4eca9ea810180a0aea59f3aa5fde2b122fd98a1b70bd4b2e0bd09e7b89ba309a3f9e9a503a2bdb3e1038bfdf8b701fb8b9f87019cdfa3fb4f99988b2685cac315ccd8830ab9c6d505b7d3e502ece4dd018b90e16edfe924f5a3228cab1693950de9f106e8ef03adc901ee877cd93daf2281210ca30bab0add0983038101e701a5694d372321150f0b07050301130ea3010101b700410101000100
      (by decide) ⟨727, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_01Block74 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,true⟩,⟨1451,2,true⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 146 0xeb50200050601ab0100050601a501000506019b020100000e95021e3501181601010b1c0204050a0d1600054c010e830200050601fd0100050601f70100050601f30100050601ef0100050601e70100050601e50100050601df0100050601d30100051c01bd0205030201190348180f08150201020e050200000db71700050601b3020100000daf02010900430101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_01Block75 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,2,true⟩,⟨1451,1,true⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 148 0xeb50200050601ab0100050601a501000506019b020100000e95020203241d0601581e32050e020101010110050200000e831f00050601fd0100050601f70100050601f50100050601ef0100050601e90100050601e50100050601df0100050601d30100051c01bd022f031814080d0402012f040e04040e050200000db71700050601b3020100000db102010900430101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_01Block76 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,true⟩,⟨1451,1,false⟩],1453,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1373component_01Block73 (.cons fangEightIntervalAt1373component_01Block74 (.nil)))
      30 379 0xfe30207021702110403177601020e0406180c0104070114050200000fd91e00050601c10100050601af0100050601ad0100050601a50100050601a101000506019b020100000f910700050601fd0100050601eb0100050601df0100051f01cd021140060201020101011504080f1a0e050ecb020300000ec3020100000ebd020122002e01010a3101230126310403010f061b01090301050301010101140000000206031d4716034601010a0566040e000000002b000601be010bad2aaf098620b7d7da94f313bb81b68cc508eca3c791ab06beab92849702f9b6c2b0b901e2baa7e9ef76cfa792f135f5c0abbf20acf3b3d90ae4a6bbf30989928cad08cadcc68b038386848f02ee9eecd901e89d9c8969c7bba74db4b4832397e98d158ea5bb0b87bea50583b3cb038285ad0180d78f79e1d966b7872292ad228cab14be9b09a7f506ea89038da701eeb175ff38e12097230bad0bab0add0983038101e701a5694d372321150f0b07050301130fe1010101b800050101000100
      (by decide) ⟨726, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_01Block77 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,false⟩,⟨1451,1,false⟩],1453,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1373component_01Block76 (.cons fangEightIntervalAt1373component_01Block75 (.nil)))
      30 141 0xfe3021201061826100c0202012f010a070106010112050200000fd91c00050601c10100050601b10100050601ad0100050601a50100050601a301000506019b020100000f910700050601fd0100050601eb0100050601df0100052501cd02190501010414410201020101170118100302030114050ecb020300000ec3020100000ebd02012800390101000100
      (by decide) ⟨726, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_01Block78 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,false⟩],1449,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1373component_01Block77 (.cons fangEightIntervalAt1373component_01Block71 (.cons fangEightIntervalAt1373component_01Block65 (.cons fangEightIntervalAt1373component_01Block59 (.cons fangEightIntervalAt1373component_01Block58 (.cons fangEightIntervalAt1373component_01Block57 (.nil)))))))
      30 118 0xf8d021102020201250a2a0301010119080e010110070214050f8b020300000f89020100000f832700050601ff0100050601f90100052101ef020e04020223090730160217110302030110050eed020300000edb1c00050601c90100050601bd0100050601ad020100000ea302010900390101000100
      (by decide) ⟨724, rfl⟩ (by decide +kernel)
end

theorem fangEightIntervalAt1373component_01_closed : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,false⟩],1449,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  fangEightIntervalAt1373component_01Block78

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H3_R1_H2_R1_H1_R1.H2 := by
  change rawFangClosedBelow [(3, 1, true), (5, 1, true), (7, 1, true), (11, 1, true), (1373, 1, false)] 1449 3 (10 ^ 21)
  exact box_closedBelow_iff_raw.mp fangEightIntervalAt1373component_01_closed
