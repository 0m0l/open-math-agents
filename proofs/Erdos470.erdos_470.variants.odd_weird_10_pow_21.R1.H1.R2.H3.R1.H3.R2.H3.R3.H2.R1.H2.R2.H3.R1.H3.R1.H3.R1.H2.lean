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
  private theorem rankEight1155Head1423component_01Block0 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1423,1,false⟩,⟨1559,1,false⟩],1561,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      12 625 0x162801132901d10100050601cd0100050601c5020100000cc1020800140596010c9f2cbf098603c5a1b19db5028ffab791d3018eba84c08d40e099a8e326ecf5cbd50cf9d1eec70ac1b9b9db09cc89fef303c0bde8c90399adffd1028d8bbedf01afb8a4b559d994f528e2dafb18bb9cfd0ce895a307b8d8b703bfa8db01958dc901888cd16ebbdd24e99f24d197168bf90a85b706d88303acbd7a000601a6019b21ad1f0c9f06001a01a601cf01000601a601a32cc3098603c6b5bde2e10290d3a58887018ee8caa2d940f5adb2d726f9ceb8810cfdefbdab0ac4f187ef09cf9ba0a703c1d0ada5039ab3e08d028de3b4e301aff1cde159f6bca128f0848f18c39c890cecad9707bb8fdb03c0baef0195bea50188b98d6edfe924f5a324d1971693950a88db06d88303adc979000601a001af21ad1f0ca306001a01a001cb01000601a001ab2ccb098602928580f4ef018fc5d5e7f1419fd5c6bf27938090d90d86aadaf30acbe0a49709d5bde38f03c3f5b6dd039cbfa185028f93a0eb01b0e4a0b95ab18af9298ad6b718d39aa10cf4dcff07bffea303c2df9701969fdd018992856fa881258dab24d19716a1cd0a8fa306d88303afe1730006019a01d721ad1e0cab06001a019a01c3010005019a010caf2ccf0986018ff49bcabd41b4e9d0b3279fd8fd850d8ac8a9d70acf97f2ab09d8cf84c303c587fbb9039dc581c1028feb96ef01b19dc9e55aceb2a52997ffcb18db99ad0cf8f4f307c2b5c703c3f1ab0196d0b90189bec16fcc8d2599af24d19716a8e90a92c706d88303b0ed01e9bb7aa53deb21ad1d0caf0c970b8f0983038101e701a5694d372321150f0b07050301130cbf0101019700150101000100
      (by decide) ⟨780, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1423component_01Block1 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1423,1,false⟩,⟨1553,1,false⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      15 909 0xce102001344011a011503080d4b250406012d0c040408101100204a01050601d70100050601d3020100000ccb020102020202301908070203020101180f0206010f020816050200000cc70226000d0798010b04c501df02000c972cb1098607dca1f2919503c19b85aadb028dc3b6b39d018d9790a783409693868d26c0bed0bb0ceaea9ae90ab5b6e89509c5e7bc8b03bcbcf8870397a2bed9028ad7e1d101aec5d1dd58f2cb9b28b48af5189fa0930cd9c1cd07b3e9ef03bba9950193e3870187b3d96df3c524d19724bf9115fdc109feef06d88303aaa50183000501a9013cf321ad200c9707001a01a901de010200000cd702000c9f2cb9098603c3c28cc0c3028ef4bad9f5018df3edfeab40c0a6ade526d9e3e8a30cf3a1a2e10abca2d3ad09cc89fef303bee0f18f0399adffd1028c86f78901afb8a4b559acfd8328ced08d18af96bb0ce1eda507b8d8b703bdccad0194c48f01888cd16ebbdd24e99f24bf91168bf90a85b706d88303acbd0183000601aa019b21ad1f0c9f06001a01aa01d60102000001070081000ca32cbd098603c4d5d08bb7028fccfceda1018ea29ce9ff40d5b081d126e6b6b4970cf7bce6dd0abfd8c8f909cf9ba0a703bff2edd3039ab3e08d028cdec1e501aff1cde159ca95f728dbf2d918b791cf0ce6839107bb8fdb03beddf90194f4d30188b98d6edfe924f5a324bf911693950a88db06d88303adc90184000601e201af21ad1f0ca306001a01e201d1010100000104040108103012010201010118160101110103010101011800000002042300090101012d02140554160a0202230d0c070401011c12000a02c7010cab2cc509860290fe8193f9018efefac1a740ffc3a9a926ffdbcbff0cfff3eed50ac6c4b49109d5bde38f03c296e6db039cbfa185028e8dd79d01b0e4a0b95a84c7df28f6b7f118c787f70ceeaee907bffea303c181910195d5db018992856fa881258dab24bf9116a1cd0a8fa306d88303afe174000601a001d721ad1e0cab06001a01a001c901000501a0010caf2cc909860291d6c3a7a5018fada9acfb4194ccfd95278cae97f30d848fb2d10ac9faa9dd09d8cf84c303c3a8e39f039dc581c1028ee5a1f901b19dc9e55aa1e0d32983dabd18cf838b0cf2c4d507c2b5c703c292dd0196869f0189bec16fcc8d2599af24bf9116a8e90a92c706d88303b0ed01e9bb7aa53deb21ad1e0caf0c910b8f0983038101e701a5694d372321150f0b07050301130cc50101019d00190101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1423component_01Block2 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1423,1,true⟩,⟨1549,1,false⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      18 1104 0xceb0200050601e50100050601db020103000504df010100000ccf024104184802180116010a040101020402010112050200000ccb0201020101012a05011811040101181213010a010114050237001101010b05e901912ca7098607d5f6beb59703beaa9cafb9028be69182ef018ca39b99f13fe1baf4bf26a0f092d90ce0a5b0f30aacf0829709c18dc9fd03b9d080dd0395d9edff0288fce6eb01adefd3db58a9ccf92892f4b7188baca10ccf8aff07b096f903b8bd970192e9dd0186f0ff6dbdb324bf9124b38d15f2d709f9f906d88303a8d37f000601ac01d521ad200c9106001a01ac01e901000507b1010c972cad098607d9dc89df8103c086f8e5af028ceac8bce9018ce8cac4b74080fefc9926b3e5e48f0ce6cccc850ab1ff9a8109c5e7bc8b03bbaab3ab0397a2bed90289ffebcd01aec5d1dd58d5a3ef28a6e1e11897a1870cd5a9d907b3e9ef03ba97810193b2ab0187b3d96df3c524d19724b38d15fdc109feef06d88303aaa50180000501b3013cf321ad200c9707001a01b301e301010000010700810cdb02000c9f2cb5098607dee3c3c1b903c2ad9ed7f7028e9b92b4e1018dc589d2bf40ab84b19126cd82d0d70cef80f09d0ab8e8e4b909cc89fef303bdcdcc930399adffd1028baec7a501afb8a4b5598fc2b728c19e9918a7928f0cddd2d107b8d8b703bcb9b90194939301888cd16ebbdd24e99f24b38d168bf90a85b706d88303acbd018d000601a9019b21ad200c9f06001a01a901da010200000cd702000ca32cb9098603c3c0b1d19b028ef3b7b0dd018df3a999c340c0878bcd26d9d186fb0cf39b82a90abc9dc9d509cf9ba0a703bedf98c7039ab3e08d028c85f59101aff1cde159acd1db28cebcb518af8ad30ce1e78d07bb8fdb03bdcad50194c3c70188b98d6edfe924f5a324b38d1693950a88db06d88303adc90183000601db01af21ad1f0ca306001a01db01d6010200000202019f1d0202031718010d0602040e0000001902161901180a060201010101011801090f0d03030401011831000b01d401ab2cc1098603c5e6d7c3e30290a481a8d5018ecfe8a7cb40ea8cc0c526f2edf3c30cfbcfa6c10ac387948d09d5bde38f03c182b1af039cbfa185028db4d0e901b0e4a0b959e6f0a328e8f8ed18befbdb0cea908507bffea303bfed8d0195a4af018992856fa881258dab24b38d16a1cd0a8fa306d88303afe179000601ce01d721ad1f0cab06001a01ce01cd010100000401144b1742041a4b0702100c00000013030219130f020c11030201012e02070d020201142a000a01a7010caf2cc509860290fca6a4d1018efe87eecf40ff8f9b8126ffbca9e70cffe9b8cd0ac6bbf9a909d8cf84c303c293fde3039dc581c1028e8bfed501b19dc9e55a83ffc728f6978918c6f49f0ceea4c107c2b5c703c0fea90195d4e30189bec16fcc8d2599af24b38d16a8e90a92c706d88303b0ed01e9bb7aa53deb21ad1e0caf0c8d0b8f0983038101e701a5694d372321150f0b07050301130cc90101019d001b0101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1423component_01Block3 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1423,1,false⟩],1551,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1423component_01Block1 (.cons rankEight1155Head1423component_01Block0 (.nil)))
      14 458 0x71401bd020103000b1501c50202000601ae010101000c02c801a32ccb0986029286b0818f018fc6b1c3d1419fff9edf27939992b90d86b386930acbe786b709cf9ba0a703c3f7d7bd039ab3e08d028f94ce8b01aff1cde15ab1c4d9298af0d718d3aa810cf4e59f07bb8fdb03c2e1b70196a0bd0188b98d6edfe924f5a324e99f1693950a88db06d88303adc9730006019d01af21ad1e0ca306001a019d01c3010100000cbb07000501bd01d309860190a3fa9ba941cac3988727acdbc1d10d8ef3eb9b0ad2dae49f1d000601bd01c69ea1b504000601bd0190c5add304000501bd015aecb9f129a5d4bf18e3b2d90cfd9ac710000501bd01c5879f019782b507000b01bd01e99f02001901bd019f01001801bd01ba01000a01bd01130a010101000601a1010cb702000cab2cd709860190d38cb58541dffa80eb27b9c99a8d0d9398b3af0ad69884a309d5bde38f03c7b2d6e1039cbfa18502919eb48701b0e4a0b95b8a91ad29b393c318ebbef50d81b9ab07bffea303c69ba30197b3e1018992856fa881258dab24f5a316a1cd0a8fa306d88303afe101e9bb7aa53dd721ad1d0cab0ca30b8f0983038101e701a5694d372321150f0b07050301130cb60102019b00190101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1423component_01Block4 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1423,1,true⟩,⟨1543,1,true⟩],1545,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      21 1145 0xc8d2c9d098607cfcd969a9103bbbaad809f028a89b4ccf9018bafcca8a73facf492a92681ac8aff0cd5e483d50aa4ac859109bdfca8c903b6e481db0394d48dc30287a2b49d01adb6aaaf57e0e6df27f1e8f117f7bef70cc4d7e907addfd503b5d2910191f0db0186c4c36d99a724b38d24a18715ebbb09f6d506d88303a7c70181000601af01c121ad200c8d06001a01af01f5010005048a01f102000c912ca1098607d28fd2cae503bcccf6ff8b028ae1ade5ed018bddd4f8b33fc1ecb6dd268df4a0eb0cd9fc8af90aa7df91e509c18dc9fd03b7f585f70395d9edff0287f9b6e101adefd3db57fde7cb27ff80c517ffb3c30cc8ea9d07b096f903b6e2e50192a0f70186f0ff6dbdb324bf9124a18715f2d709f9f906d88303a8d30183000601af01d521ad200c9106001a01af01f001000505b101eb02000c972ca7098607d5f3ad93e303bea8e5fdad028be5a3cb9b018ca2e1f0c53fe1a0edab26a0e0c1cd0ce0a095ef0aacebe4e309c5e7bc8b03b9cecca10397a2bed90288fbfac701aec5d1dd58a9a8ed2892e483188ba2b50ccf85eb07b3e9ef03b8bbe30192e9a10187b3d96df3c524d19724a18715fdc109feef06d88303aaa50183000501ac013cf321ad200c9707001a01ac01ea01020000000c9f2caf098607daf8a5f58b03c0cdf9fb85028d9595fd83018cfef390dd408b91b69326b9f0eda50ce8d0a4b70ab3d1fe8b09cc89fef303bbf0d4d90399adffd1028aa9ffcf01afb8a4b558e3aac528ad93ab189b8bcd0cd7aad307b8d8b703badd8b0193c9d901888cd16ebbdd24e99f24a187168bf90a85b706d88303acbd0186000601a9019b21ad200c9f06001a01a901e1010100000cdd02000ca32cb3098603c1e0c3f9f1028ded8f95f7018dacfbe0e940a089dac726c6b983910cece8abdb0ab7858adf09cf9ba0a703bd81d8f5039ab3e08d028b81829301aff1cde15980abb128baaaff18a380990cdbbd8707bb8fdb03bbeddf0193f9f50188b98d6edfe924f5a324a1871693950a88db06d88303adc90183000601ad01af21ad1f0ca306001a01ad01dc01020000010700810cd502000cab2cbb098603c485d7f7c9028f9d81c7df018e898d818140c9faa3af26dfc9aee90cf598baa30abdeba48709d5bde38f03bfa3e1ad039cbfa185028caf879b01b0e4a0b959baad8928d4daa718b2e9b10ce3e1ef07bffea303be8f870194daad018992856fa881258dab24a18716a1cd0a8fa306d88303afe10187000601a301d721ad1f0cab06001a01a301d4010200000cd102000caf2cbf0986028ff4fae0d3018eb795d18d40def2c7e326ec91c4d50cf9b0c1c70ac19eb0db09d8cf84c303c0b4e5c9039dc581c1028d8689df01b19dc9e559d7adf528e1f1fb18baddfd0ce7f4a307c2b5c703bf9fdb01958ac90189bec16fcc8d2599af24a18716a8e90a92c706d88303b0ed01e9bb7aa53deb21ad1e0caf0c870b8f0983038101e701a5694d372321150f0b07050301130cd001020000150e01170127061701010119120102100b0112000000100803023116021d0d061501010e0b011001cf00090d010cc102010400210101000100
      (by decide) ⟨772, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1423component_01Block5 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1423,1,false⟩,⟨1543,1,false⟩],1545,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1423component_01Block4 (.nil))
      20 116 0x76e01f30100256e01020202000801010118100701602401040401010111072108081c13002466010cf70200050601f10100050601eb0100050601e30100050601df0100050601d50100050601d1020100000cc3026c05020203113414041a01130202010d010102081405021f00250101000100
      (by decide) ⟨772, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1423component_01Block6 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1423,1,true⟩,⟨1531,1,true⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      22 1569 0xd8b02000c872c8b09860aa2f4a090ab07c4a286bf9703b6a6e085b90286fdd39cef0189e0a5bff13eced6eebf25c8e7a8d90cc2f7e2f30a95868c9709b9a2b6bb03b1d7aedd03938bbce902849ae8eb01ace0acad56dea2f927b6beb717d3f2a10cb284ff07a2e6f303b0c797019097dd018681e96ce39524a18723fcfb15e0d109f1df06d88303a5f501e9bb7aa53ca321ad210c870196001a01e6018a010200001504041917010810110301010101172a03010202140000000105020102010101184815010248031401611230000a0bf0010c8d2c9109860aa882dcbd9907c881ffc6bd03b880f494b3028880c5d985018aa4edd39b3eedec82f525dbc0e8930cc995cdb10a9a8dd5bd09bdfca8c903b3af9cbf0394d48dc302859caad901adb6aaaf5789b8f327ca8e9d17dfd5ab0cb89ab507addfd503b29ebd0190dfbf0186c4c36d99a724b38d23fcfb15ebbb7d000701b301a7c702000601b301c121ad210c8d06001901b3010d8301010000010700810cff02000c912c95098607cac1faf68103b992ac9eaf0288d7e7abe9018ad2c8b5b73f82cfbb9925e7fcbd8f0ccda9bf850a9dbdb18109c18dc9fd03b4bf90ab0395d9edff0285f2d6cd01adefd3db57a69cef27d798e117e7c2870cbca8d907b096f903b3ae8101918fab0186f0ff6dbdb324bf9123fcfb15f2d70185000701ac01a8d302000601ac01d521ad200c9106001a01ac01fe010006048a01972c9b098607cea1f3fda703baecc0ada90289dad9e7ff018b9790c8e13fa1e4cfcf25fad5fcc90cd3c7a9c30aa2c4faa709c5e7bc8b03b696fe8d0397a2bed90286f498bb01aec5d1dd57d1b2e927eae8c717f3a5910cc2be8f07b3e9ef03b585a70191d78d0187b3d96df3c524d19723fcfb15fdc176000701af01aaa502000501af013cf321ad200c9707001a01af01f7010100000cef02000c9f2ca3098607d3a1eadcaf03bd8fb0c1a1028b899d8dc7018bf2c68d993fcbabc0972693cda6c10cdbef8ceb0aa9a4b1af09cc89fef303b8b6e5e50399adffd10288a0f0a301afb8a4b5588afae12884fdcf1882fec90ccadad707b8d8b703b7a4af0192b6e501888cd16ebbdd24e99f23fcfb168bf90180000701af01acbd02000601af019b21ad200c9f06001a01af01ee010200000ceb02000ca32ca7098607d5e1e68bf303bea0e8cb9d028be0bee0ab018ca0a0efb53fe08ef8bb26a088fbbd0ce082febf0aacd48cf309cf9ba0a703b9c6d9d1039ab3e08d0288f79c9701aff1cde158a7dedd28928893188aeba50ccee8fb07bb8fdb03b8b3f30192e6d10188b98d6edfe924f5a323fcfb1693950180000701a601adc902000601a601af21ad200ca306001a01a601ea01020000000cab2caf098603c0c3d8df95028d8f8285f3018cfbd6b3ed4089d5e98326b980a5b50ce8aae1e70ab3b3c3fb09d5bde38f03bbe6c1a9039cbfa185028aa3f3ff01b0e4a0b958e1a6d528ac9d9b189ac4dd0cd785c307bffea303bad2fb0193c6a9018992856fa881258dab23fcfb16a1cd77000701a601afe102000601a601d721ad1f0cab06001a01a601e101000601a601af2cb3098603c1d590e991028de6a3d8d7018da9b19689409eb9a1a726c5bbfab10cecbed3bb0ab6e39fbf09d8cf84c303bcf6b595039dc581c1028afa9ff301b19dc9e558fe8ad128b9a7df18a2b1b90cdb93e707c2b5c703bbe2bf0193f6950189bec16fcc8d2599af23fcfb16a8e9700007019a01b0ed020005019a013deb21ad1f0caf07001a019a01dd010006019a01bd2cc10986018ec9aeedeb40e795a6a526f18ce3e30cfb84a1a10ac2ca9fed09e3cbb9b903c0ee8acf03a1999393028da8b9c901b2e69abf59e2e8c328e78ccd18bdedfb0ce9c5e507caf78503bfd8ed01959dcf018ada9370cab725c3bd23fcfb16c28b640007019401b4d7020006019401b121ad1d0cbd06001a019401cf0100050194010cc12cc5098640fbf8dec926fdc8b8df0cff9892f50ac5f9fbb109e6dcdaed03c1fdfebb03a29ef3cf028dfee5bd01b39fc3eb59ffccbf28f4979118c5dad70cedd48907cdaea903c0e8b10195cdbb018b86cf70eec325cfc123fcfb16c9a70eaaab0798ff03b5e301fb977aa53ec521ad1c0cc10bfb0b8f0983038101e701a5694d372321150f0b07050301130ccb0101019100290101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1423component_01Block7 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1423,1,true⟩,⟨1531,1,false⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1423component_01Block6 (.nil))
      23 88 0xd8b020100000d85020f020619090f240b01230a03060902030201010114050200000cff2400050601f90100050601f10100050601eb0100050601e30100050601df0100050601d1020100000ccd020109002b0101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1423component_01Block8 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1423,1,false⟩,⟨1531,1,false⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1423component_01Block7 (.nil))
      23 109 0xd8b020100000d85023706020207360808180119150101190110050200000d8102020402010117120711770402012a17010402010114050cff020300000cf93f00050601f10100050601eb0100050601e30100050601df0100050601d1020100000ccd020109002b0101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1423component_01Block9 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1423,1,true⟩,⟨1523,1,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 1825 0x10700810da302000bfb2bf709860a91eed6fae707b7e29dd1c303b0cfc7d3cd0283c9aafefb0187fbdfd4e53de6e5d58b258abcffed0cae94aacf0a8497c2c309afeed29f03ac87ebc1038ffa9bb50280eb8da701abb4b0a955ceaf8d26f589e317acd2d50c9dbdcb07a2e6f303aaf9c3018ea8c10184fcb56bf6f123fcfb23e4f315cafd0185000701b201a2d102000501b2013be721ad210bfb07001a01b201a2010006049c01872c8309860a9c84e497a307bf9d8dddef03b481cc87e10285cde0eb87018984949fd93ea4e6a5d725afd6fd810cbac7d4ab0a8e9ff2ef09b9a2b6bb03afb5a6a503938bbce90282ece3e301ace0acad56a4a1a1279c8f8f17c489890ca9e09707aa8cdf03aea5ef018fb7a5018681e96ce39524a18723e4f315e0d17c000701b501a5f502000601b501a321ad210c8706001a01b50193010100000d8d02000c8d2c8909860aa18feae5c107c2fac5e48503b5dacea1eb0286cffbe18d0189c8aec5933ec3e6cdfd25c2a3fbcb0cc0e1a9990a93a48b8509bdfca8c903b18c83d70394d48dc30283edcf8101adb6aaaf56cf9aab27afd1e517cfe4a30caff1bd07addfd503affc85018ffed70186c4c36d99a724b38d23e4f315ebbb0186000701b501a7c702000601b501c121ad210c8d06001a01b5018c010200000d8902000c912c8d09860aa4c1ef99d507c5b8eb92e903b6eba588c70287a6e385910189f5eade8f3ed8bc93c125ced7a5a70cc4f2b78d0a96d1c5e909c18dc9fd03b29b97a30395d9edff0284c3c19501adefd3db56ebeb8727bcd3c917d7cbdf0cb3fd8107b096f903b18ae90190aea30186f0ff6dbdb324bf9123e4f315f2d70186000701ac01a8d302000601ac01d521ad210c9106001a01ac018801000602df01972c93098607c996a398ff03b8c4a7a2d10288a8fdfb97018aba8583c93ef7bcbbe725e1a4a3f10ccb8c8bfb0a9bd5ddff09c5e7bc8b03b3f1f4d50397a2bed90285c4acb301aec5d1dd5796e49127d0969f17e3a6f90cba8ea707b3e9ef03b2e0ff0190f5d50187b3d96df3c524d19723e4f315fdc176000701b301aaa502000501b3013cf321ad200c9707001901b3010d8101010000010700810cf902000c9f2c9b098607ce92edf6c703bae5d4f0890289d6ccc39f018b94fdb5c13fa0e7c6ef25fa8af7a90cd3aea7e30aa2b0d3c709cc89fef303b6909bed0399adffd10286f090db01afb8a4b557d085c927ea99e717f2f5f10cc2a5af69000501ac01b4fec70191d4ed01888cd16ebbdd24e99f23e4f3168bf917000701ac01acbd02000601ac019b21ad200c9f06001a01ac01f801020000000ca32c9f098607d0d193a5ab03bbf6abd6e5028aadb3e7a3018bc2b9cebd3fb5bd8cb32686bea1850cd7bfb5d70aa5de8eab09cf9ba0a703b79fafb9039ab3e08d0287c682ef01aff1cde157ecd6a527f79bcb17faddad0cc6b0f361000501ac01b68dab019284b90188b98d6edfe924f5a323e4f316939517000701ac01adc902000601ac01af21ad200ca306001a01ac01f301010000000cab2ca7098607d5cdde82f303be97d9a49d028bdb82afab018c9db280b53fdee897bb269fa4f4bd0cdfe1d1bf0aacb983f309d5bde38f03b9bdd6d1039cbfa1850288f1e79701b0e4a0b958a5f7dd28919f93188aaca50ccec7fb61000501a901b8aaf30192e3d1018992856fa881258dab23e4f316a1cd17000701a901afe102000601a901d721ad200cab06001a01a901eb010100000ce702000caf2cab098603bfa8b08af9028cb1e9d3af018ccaee99b13ff3bddcff26abd89e990ce3f2dfb30aafe6bed709d8cf84c303baccea9d039dc581c10289c7d9ab01b19dc9e558c2c8b9289ea0f7189293e10cd2d3bf5e000501a301b9b9d70193939d0189bec16fcc8d2599af23e4f316a8e917000702f801b0ed01f9ef7aa53deb21ad1f0caf0e001a01a401e6010200000cd902000cbd2cb90986028ee1d391bd018dea80f0e340bbe990ad26d78bf09b0cf2aed0890abbc5ccb509e3cbb9b903bec1eee703a1999393028bf4a8f101b2e69abf59a6e2fb28cbe79518adbdf30ce0fbed58000501d501bdadb50194b9e7018ada9370cab725c3bd23e4f316c28b0eaaab07c0d903b4d70286810182f13eb121ad1e0cbd2d001a01d501d801020000150c01015307030103211c0a01010e00000018010b0d180a04021f00050b011418050c0105030101010118000d000a01ca01c12cbd0986028fb8bab5c1018e97bd89df40d0bed5f126e3bf99f70cf6bfddfd0abef3879909e6dcdaed03bfd182b303a29ef3cf028cca9b8501b39fc3eb59c3b3d728d8e8f918b5a5af0ce587b1079df8ab03bebc990194e9b3018b86cf70eec325cfc123e4f316c9a70eaaab07949703b5e301f9ef0182f13ec521ad1e0cc10bf30b8f0983038101e701a5694d372321150f0b07050301130cd301010000321d060d0b0404020213061304010d0c100000002f041729031d2202010a01010c01c0000917010ccd020f0128050b1424090805020e00310101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1423component_01Block10 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1423,1,true⟩,⟨1523,1,false⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1423component_01Block9 (.nil))
      27 124 0xda302000506019501000506018f010005060189020100000d830700050601f90100050601f50100050601ed0100050601e70100050601d9020100000cd50213020202011503170127020101020101010c0c0f0202050d0b011a050200000ccf023f0818112029180707050104030201021005023d00330101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1423component_01Block11 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1423,1,false⟩,⟨1523,1,false⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1423component_01Block10 (.nil))
      27 111 0xda302000506019501000506018f010005060189020100000d830700050601f90100050601f50100050601ed0100050601e90100050601d9020100000cd5020204060101a01504071712060515000918010ccf02122a30020405011519020104050807011005021600330101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1423component_01Block12 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1423,1,true⟩,⟨1511,1,true⟩],1545,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      28 1921 0xc8d2bfd09860a96e3c0a1fd07bbafaf90b103b2a195b5ff0284c78ced990188bdcff0873e84debec9259cb8d8df0cb492f2f50a8985dbb109bdfca8c903add79ebb0394d48dc30281e7c5bd01adb6aaaf55f7ecbf2787f79117b7fad70ca3b48962000501b501acc8b1018eedbb0186c4c36d99a724b38d23c0e715ebbb09f6d5078cfb03a7c720000601b501c121ad210c8d06001a01b5019b01000502e7019702000c912c8109860a9a928ef7c107bdeb93be8503b3b0daa7eb02859d9ccb8d0188eade9b933e999f97fd25a8dfc1cb0cb89feb990a8cafe58509c18dc9fd03aee5a1d70395d9edff0282bce18101adefd3db5694a0ab2794ebe517bfdaa30ca7bbbd64000501b201add685018f9cd70186f0ff6dbdb324bf9123c0e715f2d709f9f9078cfb03a8d320000601b201d521ad210c9106001a01b2019601020000000c972c8709860a9f9884f7e707c1c4ea82c303b58881d2cd02869eb497fb0189aeb3dbe53eb8809e8b25bb99deed0cbeb39fcf0a91aef3c309c5e7bc8b03b0baa6c10397a2bed90283bccaa701aec5d1dd56beee8d27a89ae317cba9d50cadc6cb67000501af01afaac3018fe3c10187b3d96df3c524d19723c0e715fdc117000701af01aaa502000501af013cf321ad210c9707001a01af018f010100000d8702000c9f2c8f098607c6bcb2ddeb03b7a78bb6a50287cad3d3e3018a88d0b1fd3ee181d0f325d3e7b0c50cc6cd90970a988386eb09cc89fef303b2d6acf90399adffd10284e781af01afb8a4b556f7d5e527c2848b17dae8ed0cb5d5b364000501b301b1c5eb0190c1f901888cd16ebbdd24e99f23c0e7168bf917000701b301acbd02000601b3019b21ad200c9f06001a01b3018601020000010700810d8302000ca32c93098607c8f8978bbf03b8b6d0a8910288a0e3b1d7018ab5dedd893ef5c2aaa725e08e99b10ccada88bb0a9bad90bf09cf9ba0a703b3e4b095039ab3e08d0285bc9cf301aff1cde1579489d127cef8df17e2c8b90cb9dce768000501e401b2d3bf0190f1950188b98d6edfe924f5a323c0e716939517000704f301adc901f7f37aa53daf21ad200ca30e001901e5010d820102000011020101021939050104030101130510081204010101160000001e010202141607171202010231010e02030332000e039501ab2c9b098607cdefdfe6e703bad5da8be90289cd82edbf018b8ffbb3a13f9ec3dd8f25f8dbeb890cd2f3f9830aa281a3e709d5bde38f03b680b6cd039cbfa1850286e6d3fb01b0e4a0b957ccf1a927e8e28717f287d10cc1ebcf5a000501b001b4eee70191cfcd018992856fa881258dab23c0e716a1cd0eaaab07b5ef03afe10283870181ed3dd721ad200cab2d001a01b001f9010100000cf502000caf2c9f098607d0abc494bb03bbe59efdd5028aa392cbb3018bbd89dead3fb384b6c3268582d3f50cd780f1a70aa5abadbb09d8cf84c303b78eb9e9039dc581c10287bbefbf01b19dc9e557e9a59527f5d6db17f9e79d0cc5f38364000501df01b5fcbb0191fee90189bec16fcc8d2599af23c0e716a8e90eaaab07b8a303b0ed0283db0181ed3deb21ad200caf2d001a01df01f40102000014010101440a00050696010716011725010804160000001a021a0e280a010111000605d50118170e0902011407000b02fa01bd2cad098603bfdbd08c8f028cd0c9d489018cdafbf5973ffae6efb926b08ac2ef0ce5ae96a50ab0fecfa109e3cbb9b903baffc58b03a19993930289e68fed01b2e69abf58ccdacf28a2ef811894f5e70cd48cf954000501a101b9eca10193a48b018ada9370cab725c3bd23c0e716c28b17000701a101b4d702000701a101b121ad1f0cbd06001a01a101e501000602f401c12cb10986028da6d9b1fd018d888aa0a3408fa7c8ed26bcb1abdb0ce9bb8ec90ab4a8d8f509e6dcdaed03bc8dc8a703a29ef3cf028abbabb101b39fc3eb58e98ebb28afe3d5189cd5b30cd894ad4e000501d301baf9f50193d3a7018b86cf70eec325cfc123c0e716c9a717000701d301b5e302000701d301c521ad1e0cc106001a01d301e1010100000a040203470110010102010101220f150301120000000402031d061015650c040303012c1a01010212002f000a02f901c72cb70986028ea7f0feeb018dcbdfe0f540ae88cefb26ceebc8fd0cefcec2ff0ab9a7e7b309ebb6ccfb03bde2cd9103a3e7c4a9028bbb94d701b3f5c1ed5993dc9d28c392d318a8a4e50cde9fbb4e0005019b01bcceb301949a91018bc9a971a4d525e1c723c0e716d491170008019b01b5010007019b01e321ad1e0cc706001a019b01db01010000000cc92cb90986018de2a6f6bb40b8a8fbd526d4fefdb30cf1d4ff910abafcec9d09ecff9dd503bea9cedf03a4aab4c7028be5e2b901b49296c359a1f69328c9ccfd18ac94cb0ce0a3950796d2bf03bd959d0194b1df018bdfc771b6db25e7c923c0e716d7df0eaaab078cfb03b7fb01f7f30181ed3eed21ad1d0cc90be70b8f0983038101e701a5694d372321150f0b07050301130cd90101000004010102141a03151501a90005010101130516011403010101180000001804030102013118060b0201022a0304010e0203010201021827000922010cd5020e01021724050201101008010101020410050cd3020319002f0101000100
      (by decide) ⟨772, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1423component_01Block13 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1423,1,true⟩,⟨1511,2,false⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      31 219 0xdbd0214072d0f030203020118011302020e04060212050200000db31c00052101a5021533270204010101181302010211070110050da3020300000d9d1c0005060199010005060191010005060187020100000d830700052601fb02020101020311071818110302010112050113020201160102181b00051a01f70100051a01e7020809032d300b110201250a020c0f00051c01e30100051c01dd02191305240903111f020f040201010e050200000cdb020100000cd70209060203020101150318301503090806080208030101010218050239003b0101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1423component_01Block14 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1423,2,false⟩,⟨1511,1,false⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      31 208 0xdbd021906010e170b48160b01030404021100077b010db30200052501a5021505010118120501270402031f0a07150101010114050da3020300000d9d200005060199010005060191010005060189020100000d830700052001fb0206040403183012010216051501020d040701121500051e01f70100051e01e7023d041c1a1617020108100121070701011200061e01e30100051e01dd02100b192c04111f0f020501010904040810050200000cdb020100000cd7022030061d050402010d08190615010e050231003b0101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1423component_01Block15 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1423,1,true⟩,⟨1499,1,true⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 2249 0xdb302000c872beb09860a87b6b0ac8b07b08ea3b9f703ad92908ed90281be89d5cf0186efe0bf913da794cb9f24e4a5f9f90ca1b7a8d309f9eda6f709b9a2b6bb03a8cf8cfd03938bbce901fee2d4cb01ace0acad54f69c9926cd81971794cdc10c90f1df65000501b501a7c1f7018d95fd018681e96ce39524a187239cdb15e0d109f1df0785df03a5f520000601b501a321ad210c8706001a01b501b201000501b501ab02000c8d2bf109860a8cb795deb907b3e498bcdd03aee7dcca930282be9df9a50187b2f19afb3dc5d6af9524f6cdb5f30ca7c4bcd109fee7abdd09bdfca8c903aaa2b99f0394d48dc301ffe1bbf901adb6aaaf55a0bed326e09cbd17a0918b0c96f6d564000501b501a994dd018ddc9f0186c4c36d99a724b38d239cdb15ebbb09f6d50785df03a7c701f5f77aa53cc121ad210c8d2c001a01b601aa01000501b601a702000c912bf509860a8fe2aed5ad07b69dbbe9a103aff68fc78f028393d691890187dfd1d8973dda829cb92582e7ddef0cabcd9fa50a828e84a109c18dc9fd03abafac8b0395d9edff0280b680ed01adefd3db55bcd5cf26ed848117a7e8e70c9af9f964000501b601aaa1a1018e8b8b0186f0ff6dbdb324bf91239cdb15f2d70eaaab07a69d03a8d301fee50180e93cd521ad210c912d001a01b601a6010200000d9f02000c972bfb09860a94e39487db07b9f3b0ec8703b1cbdc82c9028493eab4df0188a2e2b4813df8c480af25958f99e90cb1dab3a30a8788898709c5e7bc8b03ad82d8ad0397a2bed90281b4e89b01aec5d1dd55e6f88927809fa717b3acb10ca0feef6a000501b301abf487018ed1ad0187b3d96df3c524d197239cdb15fdc10eaaab07a9eb03aaa501ffe30180e93cf321ad210c972d001a01b3019e01000602e3019f2c8309860a9bb9c5f5c307bee5f7c58f03b3e8c1fcc10285bedae4a70188fca3aeb93ea19bdaf725adc3e9e10cb9ebf8cb0a8dd5ba8f09cc89fef303af9cbe850399adffd10282ddf28301afb8a4b5569fa6812799eeaf17c2dbe90ca985b760000501b001ae8d8f018faf8501888cd16ebbdd24e99f239cdb168bf90eaaab07aed303acbd02818b0180e93d9b21ad210c9f2d001a01b00195010100000d9102000ca32c87098607c19f9af1d303b4f6f4f9bd02869492fc8b0189a983ebd53eb5c7c89b25b9de91dd0cbdf4db9f0a90fc92d309cf9ba0a703b0a9b0f1039ab3e08d0283b2b6f701aff1cde156bbbcfd27a6d5f317cab3c50cad88db64000501ad01af99d3018fddf10188b98d6edfe924f5a3239cdb1693950eaaab07b18703adc90281df0180e93daf21ad200ca32d001a01ad019001000604b801ab2c8f098607c691e1cadb03b793daf3b50287bf83abd3018a82c4e68d3ede9fa2e325d292e1d50cc686a0c70a97c9c3db09d5bde38f03b2c396c9039cbfa1850284dbc0df01b0e4a0b956f3eaf527c0a4fb17d9e2fd0cb58fa35a000501e101b1b2db0190bbc9018992856fa881258dab239cdb16a1cd17000701e101afe102000701e101d721ad200cab06001a01e1018701010000040201010d0c390104010202010103180810140102021600000002040202020102024960173115010201100031000a09ab01af2c93098607c8cb84f79f03b8a28df0b1028894bbc3b7018aafa5a3a93ef2cb908725dead89d10cca8f839b0a9af09c9f09d8cf84c303b3d089b5039dc581c10285b085d301b19dc9e5579081f127cd8cbf17e1bad90cb992c75a000501aa01b2bf9f0190eab50189bec16fcc8d2599af239cdb16a8e917000701aa01b0ed02000601aa013deb21ad200caf07001901aa010d83010100000cf502000cbd2ca1098603bc94c0a5e3028abfc096d5018bcbf6f9cb3fb9e4cec526898995c30cd8addcc10aa6b7d28d09e3cbb9b903b7bd9baf03a19993930287d7f6e901b2e69abf57f2d2a327f9f6ed17fcaddb0cc79e855f000501a701b6ab8d01928eaf018ada9370cab725c3bd239cdb16c28b17000701a701b4d702000701a701b123911f0cbd06001a01a701f401020000000cc12ca5098603bda2f3a2df028b94f8aeb9018bf8d7b6e73fce90bbe92695a3bdbf0cdcb6bf950aa9deaad109e6dcdaed03b8ca8e9b03a29ef3cf0288acbbdd01b39fc3eb588ee99f2886deb1188485b70ccba1a95b000501a701b7b7d10192bd9b018b86cf70eec325cfc1239cdb16c9a717000701a701b5e302000701a701c523911f0cc106001a01a701ef01000601a701c72cab098603bef8bfde99028c958cd28f018cbbe892d13fecd29fdf26a7caf9b90ce2c3d3930aaed8afb709ebb6ccfb03ba9dbabd03a3e7c4a90289aba38b01b3f5c1ed58b98bd92899f9d7188fc9810cd1a69f54000601a1018ab7019383bd018bc9a971a4d525e1c7239cdb16d49116000801a101b501000701a101e323911f0cc706001a01a101e901000601a101c92cad0986028cbfe8de81018cd298b19f3ff6e896b126add88db70ce4c884bd0ab0abdbd909ecff9dd503bae3f3f303a4aab4c70289d5c5c501b49296c358c7979728a0adb91893b4ef0cd3a7f14e000501a101b9d0d901939af3018bdfc771b6db25e7c9239cdb16d7df17000701a101b7fb02000601a1013eed23911e0cc907001a01a101e701000601a101cd2cb10986028d95a0f5e5018cfef8eebb408b9483d526b9f2b5b30ce8d0e7910ab3d2b49d09f090bf8903bbf0e6df03a5b09583028aaa8ab901b4cbbfef58e3ae9328ad94fd189b8ccb0cd7ab954e0005019501badd9d0193c9df018c8c8371dae725f3cd239cdb16defb170007019501b9870200070195018123911e0ccd06001a019501e301010000000cd32cb7098640a9d5e7cb26cc99f1ad0ceeddfb8f0ab8ccb98309f4eab19703bdc4938103a6f8e5dd028ba8f1e701b5a1bdf1598dd0cd28c0b0a318a6d0950cddb08b078facd303bcb08301949081018ccedd7290f92685d3239cdb16e9e50eaaab0785df03bad901f5f70180e93f9f23911c0cd30bdb0b8f0983038101e701a5694d372321150f0b07050301130cdd0101000003012a02040117010e010402010101491000000005131d16020c02020102010101010b320b021201c100090d010cdb02010400390101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1423component_01Block16 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1423,1,true⟩,⟨1499,2,false⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 156 0xddd0200050601cd0100050601c30100050601b30100050601ad0100050601a70100050601a1010005060197010005060193010005060189020100000d85020d060203020149090802030119041413020412050200000cf52100050601f10100050601eb0100050601e90100050601e50100050601df020100000cdd02050102030201121e011868093304040d020203011405021f00450101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1423component_01Block17 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1423,2,false⟩,⟨1499,1,false⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 162 0xddd0200050601cd0100050601c30100050601b30100050601ad0100050601a70100050601a1010005060197010005060193010005060189020100000d850201010101011801082103037402021911101012050200000cf52100050601f10100050601eb0100050601e90100050601e50100050601df020100000cdd0203010204010102010114050b0d106712020201010118181104041a05022500450101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1423component_01Block18 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1423,1,false⟩],1501,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1423component_01Block11 (.cons rankEight1155Head1423component_01Block8 (.cons rankEight1155Head1423component_01Block5 (.cons rankEight1155Head1423component_01Block3 (.cons rankEight1155Head1423component_01Block2 (.cons rankEight1155Head1423component_01Block14 (.cons rankEight1155Head1423component_01Block13 (.cons rankEight1155Head1423component_01Block12 (.nil)))))))))
      25 671 0x26180b040202020317180e020402010101011200000002030202020203010102010f04019f06030d0f015f0101162e000a04c8010bf32be30986168280a8b6ed0a80f4c0f68307abaae2e7cf03aafc95d281028097a6cae7018698b2d7f93cffb9f9b724ccbcafa10c99bee58b09f3b49ccf09a9cc8fb703a6bc89c5038deedabd01fdbdd2c301aac1ddd154bf9bc126b480ef1785cda90c8983f705bea4d903a5afcf018cbac50184a3bd6baed923e4f323c0e715bcc509e1ab07949703a0b901f9ef7aa53bbf21ad220bf30198001a01b201bb01010000000bfb2beb09860a87d1dea18b07b0a2abc2f703ad9b9fb5d90281c3c686cf0186f2cfae913da8bbac9f24e58a80f90ca1d8d5d309fa88aff709afeed29f03a8d88ffd038ffa9bb501fee889cb01abb4b0a954f8839926cdea9717958cc10c9192df67000501d701a7caf7018d98fd0184fcb56bf6f123fcfb23c0e715cafd09e7f3078cfb03a2d120000501d7013be721ad210bfb07001a01d701b10101000006050103010101120401013c0604010d480601030148091015041a20000701ba010da302000c872bf709860a91ddcaa1d707b7d5d8cbf303b0c9ee8b9d0283c5f5a0ab0187f9faafb53de5fdb8bb2589febbbd0cadffbebf0a8486ccf309b9a2b6bb03ac8299d103938bbce90280e7dc9701ace0acad55cd9edd26f4c89317acaba50c9da8fb0796d2bf03aaf3f3018ea6d1018681e96ce39524a18723c0e715e0d109f1df078cfb03a5f501f7f37aa53ca321ad210c870be70b8f0983038101e701a5694d372321150f0b07050301130da20101b2001358010ceb0200050601e50100050601db0100050601d7020100000ccf020a06100910082b0202011811100202030105010214050200000ccb02061e18127507031404210f010c050233002f0101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1423component_01Block19 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1423,1,true⟩,⟨1493,1,true⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 2420 0x10700810dbb02000c872be509860a82a2e3b1a507acaac8f0f903abb6a190b70280ba93f0a10186aad3c6ff3d87e094d124d1b9d9970c9b939ddd09f4e0d3f909b9a2b6bb03a6f5c6d303938bbce901fde090e554000601b601cadaf726b99dd91788decf0c8ad6910f000501b601a5e8f9018ccdd3018681e96ce39524a187238ad515e0d10eaaab07a09b03a5f501fd930180a73ca321ad210c872d001a01b601ba010200000db302000c8d2beb09860a87a180bcd707affecd92f303ad8b80949d0281b9e6bfab0186edc1f0b53da692a7bb24e3d7e4bd0ca19da1bf09f9d893f309bdfca8c903a8c886d10394d48dc301fedeb79755000501df0154f4e7dd26ccaf9317949ca50c90d7fb10000501df01a7baf3018d93d10186c4c36d99a724b38d238ad515ebbb0eaaab07a3e903a7c701fe910180a73cc121ad210c8d2d001a01df01b20102000010070c010c0c3017011c11030d0803011000000018010a0e11041b18300703020a030e28000b039501912bef09860a8acabec4a307b2b6cffeef03ae98ea96e102828ef2f48701879a8bb6d93dbab3ded724efebec810ca5a3f9ab09fcfd93ef09c18dc9fd03a9d4b1a50395d9edff01ffb2d0e34b000601b60190f0a126d9908f179bf0890c94d9970f000501b601a8c6ef018dc2a50186f0ff6dbdb324bf91238ad515f2d70eaaab07a69d03a8d301fee50180a73cd521ad210c912d001a01b601ad010005039501a702000c972bf509860a8fc8dbcfd507b68ad4a0e903afedc99ac702838ec5c3910187dcf9e08f3dd8e5f1c1258289f7a70cabadfd8d0a81f4d3e909c5e7bc8b03aba6f1a30397a2bed90280b0f7954f000601df01bafd8726eca1c917a7addf0c9adb810f000501df01aa98e9018e88a30187b3d96df3c524d197238ad515fdc10eaaab07a9eb03aaa501ffe30180a73cf321ad210c972d001a01df01a601020000050201010201153c05010402030c07300204120000000201012d0417172a081602010c28000a0ed9010c9f2bfd09860a969bd7deed07bafad9f8e103b2899d9fcf0284b8deacc90188b68cecd73e81a8dff9259ab286af0cb3bbace50a88bed3e109cc89fef303adbfc6cb0399adffd10281d9aaad4c000501b60155f38e8f2785e3c117b6d5a70ca2ddb910000501b601acb0e1018ee5cb01888cd16ebbdd24e99f238ad5168bf90eaaab07aed303acbd02818b0180a73d9b21ad210c9f2d001a01b6019d01000502e3019902000ca32c8109860a99c595e6b907bdb2dce4dd03b39787a29302858deae1a50188e2d6b2fb3e95ca979525a6c68df30cb7c284d10a8be3d3dd09cf9ba0a703aecbf19f039ab3e08d0282adc3f94f000601ad018f96d32792c4bd17bea98b0ca6ded50f000501ad01adbcdd018f949f0188b98d6edfe924f5a3238ad51693950eaaab07b18703adc90281df0180a73daf21ad210ca32d001a01ad019801000602dd01ab2c89098607c2a2e2bcd503b5b2dba79b0286b883cadd0189bbe9bfc33ebe8d85cd25beee9cfb0cbfcfb4a90a92add3d509d5bde38f03b0e4c6c7039cbfa1850283d5f79145000601b001c7a7db27ac86b517cdd0d30caee18d0f000501b001afd4d5018ff1c7018992856fa881258dab238ad516a1cd0eaaab07b5ef03afe10283870180a73dd722ff200cab2d001a01b0018f010100000d8b02000caf2c8d098607c4dae5a8d103b6c0c5a9df02878d8fffb90189e8b385e73ed2aebce925cb82a4bf0cc3d68c950a95d2d3d109d8cf84c303b1f0f19b039dc581c10284aa90dd4f000501ad0156e3b09f27b8e7b117d5a4b70cb2e2a910000501ad01b0e0d10190a09b0189bec16fcc8d2599af238ad516a8e90eaaab07b8a303b0ed0283db0180a73deb22ff200caf2d001901ad010d8a020005098c010cbd2c9b098607cd9eefa2c303bab0f8b2cd0289b6fbb7fb018b84b4bbe53f99a3be8b25f5c8beed0cd1edbfcf0aa19493c309e3cbb9b903b5dc86c103a19993930286d0eaa746000601a701c5ce8d27e5bae317f089d50cc0e6cb0f000501a701b4cac30191c3c1018ada9370cab725c3bd238ad516c28b17000701a701b4d702000701a701b122ff200cbd06001a01a701fb01010000000cc12c9f098603bbbee2b591028a8c87ecd7018bb0fe82893fadc4f5a72681dcc6b10cd5f497bb0aa4b993bf09e6dcdaed03b6e8b19503a29ef3cf0287a583f346000501aa0157e1d6d127f29bdf17f7ddb90cc4e7e710000501aa01b5d6bf0191f295018b86cf70eec325cfc1238ad516c9a717000701aa01b5e302000701aa01c522ff1f0cc106001a01aa01f7010100000cf102000cc72ca5098603bd93c1b8f7028b8bdabbe1018bf3ecabbf3fcbf788912693fad1d70cdbfe9b9d0aa9b0d3b909ebb6ccfb03b8baf19303a3e7c4a90288a3aaa549000601aa018be3b72885ad9918839b8f0ccae9d10f000601aa01a8b90192b893018bc9a971a4d525e1c7238ad516d49116000801aa01b501000701aa01e322ff1f0cc706001a01aa01f001000501aa01ef02000cc92ca7098603bddab6ba99028bb6a0d68f018c8a918ed13fd687e3df269a84d5b90cde81c7930aab8393b709ecff9dd503b98186bd03a4aab4c70288cdb78b43000601a40199e7d9288bddd7188785810cccea9f0f000501a401b7eeb70192cfbd018bdfc771b6db25e7c9238ad516d7df17000701a401b7fb02000601a4013eed22ff1f0cc907001a01a401ee01000502c601eb02000ccd2cab0986028c8bad8aeb018cb6dad4f53feaa99afb26a698dcfd0ce2889eff0aaea893b309f090bf8903ba8db19103a5b095830289a1d0d73d000601a201b5f09d2898bed3188ed8e50cd0ebbb0f000501a201b8fab30192fe91018c8c8371dae725f3cd238ad516defb17000701a201b98702000701a2018122ff1e0ccd06001a01a201ea01020000010700810ce502000cd32cb10986018cf9c8feab4088dbade526b8b6e8a30ce892a2e10ab39fd3ad09f4eab19703bbdff18f03a6f8e5dd028a9ff789410006019e01dffd8328abd08d189a96bb0cd6eda50f0005019e01baccad0193c48f018ccedd7290f92685d3238ad516e9e5170007019e01bad9020007019e019f22ff1d0cd306001a019e01e4010200000ce302000cd52cb30986018d8fede1bd4092ec89b326bec0ec850cea95ced70ab4f293ab09f6b381f103bca686b903a7bbd5fb028aca83ef01a793e7c758ee81a528b280cb189e80ad0cd8edf3078bd9dd03bb92ab0193dbb9018ce4fb72a2ff268bd5238ad516edb30eaaab07829103bb9f01f4f90180a73fa922ff1d0cd50bd50b8f0983038101e701a5694d372321150f0b07050301130ce2010201a100390101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1423component_01Block20 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1423,1,true⟩,⟨1493,2,true⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 184 0xde50200052801d50273020101120403182103030203010101011816020904020205031a1d00052e01cb0100050601bb0100050601b50100052201af021d0403173111040327020202030b020702010101141700052001a701000520019f020d080601291c0f050302010d1f020101071312050200000d991b0005060191020100000d8d0700050601fd0100050601f90100050601f30100050601f10100050601eb0100050601e5020100000ce302010900450101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1423component_01Block21 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1423,2,true⟩,⟨1493,1,true⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 175 0xde50200052201d50215040101011020290403181809060101020203011600062e01cb0100050601bb0100050601b50100052201af02020301030201141a1902581c0101011907100a10141700051e01a90100051e019f020c090407182e0210040201011e09061c10050200000d99190005060191020100000d8d0700050601fd0100050601f90100050601f30100050601f10100050601ed0100050601e5020100000ce302010900450101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1423component_01Block22 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1423,1,true⟩,⟨1489,1,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      32 2534 0xdcf02000bfb2bd5098615e7c7cef8c309f4f280fccd07a2c2c4fdc103a6fbaafeef01fde3ccffa90184f79c91f73cb698b6d924a0c1edcf0c8aeba4c509e7c1f8c109afeed29f03a2c0d2eb038ffa9bb501fb8d988d56000501b20153d9ddaf2685f0a116e9f6c70bfac49910000501b201a1b5c1018b91eb0184fcb56bf6f123fcfb22fed115cafd09e7f306ffdd03a2d101f4a57aa53be721ad220bfb2c001a01b201ce01000602eb01872be1098609feeb85b4e107a9e88cc0a503aaa3d791cb01ffe29ad7ad0185fccaf6f33cf2e7f09d24c4f1c3ab0c96fb96b909f1adc7a509b9a2b6bb03a5e4c2b703938bbce901fd898ea14b000601b901adda8b26ac86851780ea830c86c3dd0f000501b901a4d8a5018c9db7018681e96ce39524a18722fed115e0d10eaaab07a09b03a5f501fd937ffb3ca321ad210c872c001a01b901bf01000904a101b902000c8d2be709860a83e7c7d0eb07adbaf0a1d703abf7ed9af90280e1c1c3af0186bfa2a9b13d918fccff24d789ae990c9d838fb309f6a3aed709bdfca8c903a7b6ba9d0394d48dc301fe8789ab4f000601b201d7d8b926bf90f7178ca3e10c8cc3bf0f000501b201a6a9d7018ce39d0186c4c36d99a724b38d22fed115ebbb0eaaab07a3e903a7c701fe917ffb3cc121ad210c8d2c001a01b201b80100060bb301912beb09860a878ff3e3c707aff2888da303ad85a6cbed0281b6b0e0db0186ebdccb853da5aa8aeb24e399a08d0ca188b5af09f9c79ea309c18dc9fd03a8c2b4e10395d9edff01fedb86874b000501b60154f3d7ad26cbedc31793f4f50c90c3ab10000501b601a7b5a3018d91e10186f0ff6dbdb324bf9122fed115f2d70eaaab07a69d03a8d301fee57ffb3cd521ad210c912c001a01b601b301000801b601000c972bf109860a8c8cb5ffd107b3c4ebeed503aed9bcd59b0282b5d7ccdd0187aeb3fdc33dc3d1e7cd24f5b18afb0ca790aea909febd85d509c5e7bc8b03aa94acc70397a2bed901ffd981914d000601b9019dd5db26def8b5179faed30c96c38d0f000501b901a986d5018dd7c70187b3d96df3c524d19722fed115fdc10eaaab07a9eb03aaa501ffe37ffb3cf321ad210c972c001a01b901ab01010000010700810da302000c9f2bf909860a92dd8ea58907b8b39bc5ed03b0f4afb7830283dfb687b5018887a8c0eb3dec86e3a5258dd0eee30caf9afaa10a8584e4ed09cc89fef303acaca1cf0399adffd1028180fac959000601dc01d5d3c326f8b1cd17aed0fb0c9ec2e50f000501dc01ab9ded018eb4cf01888cd16ebbdd24e99f22fed1168bf90eaaab07aed303acbd02818b7ffb3d9b22f3210c9f2c001a01dc01a2010200000918140412330305080c0a0000000b0501020103010118300a09052d130305011226000a0d9b010ca32bfd09860a9685bab7e507baeab3b1b903b281e8e7f70284b4a5a4e10188b3e2e2bf3e80a1a1912599e0e0d70cb3a0a09d0a88a8d4b909cf9ba0a703adb89c93039ab3e08d0281d4f7a54c000501af0155f1d2b727858e9917b6a28f0ca2c2d110000501af01aca9b9018ee3930188b98d6edfe924f5a322fed11693950eaaab07b18703adc90281df7ffb3daf22f3210ca32c001a01af019d010100000d9502000cab2c85098607bfd8e388d103b49cdbc9df0285de83dfb901898cd7a5e73ea8d69ce925b280c4bf0cbbaaec950a8ef0b3d109d5bde38f03afd0919b039cbfa1850282fcf0dd4f000601af01a9d09f279ec7b117c5c4b70caac2a90f000501af01aec0d1018fc09b018992856fa881258dab22fed116a1cd0eaaab07b5ef03afe10283877ffb3dd722f3200cab2c001a01af019401000501af019102000caf2c89098607c28ffaf49d03b5aa94fad30286b2f2fce50189b991c7bb3ebcf0dad525be90b6b30cbfb092910a9294a39d09d8cf84c303b0dc8bdf039dc581c10283d0edb949000501af0156c5cf9327aba3fd17cd95cb0caec29510000501af01afcc9d018feedf0189bec16fcc8d2599af22fed116a8e90eaaab07b8a303b0ed0283db7ffb3deb22f3200caf2c001a01af0190010200000d8102000cbd2c97098607cad18eace703b9999de5e90288dbf8a3bf018ad4ddbda13f83cdb38f25e8c885890ccdc2d7830a9dd1e9e709e3cbb9b903b4c5f8cd03a19993930285f6e1fb4f000601a901a7cba927d7e88717e7f1d10cbcc1cf0f000501a901b3b4e7019191cd018ada9370cab725c3bd22fed116c28b17000701a901b4d702000601a901b122f3200cbd06001901a9010d80010200000cfd02000cc12c9b098603baa6d796dd0289b0e7c0eb018b8197def53f97e7f0fb25f4d7f6fd0cd1c7fcff0aa0f5d9b309e6dcdaed03b5d1f39103a29ef3cf0286caded74a000601a601c3ca9d27e4c4d317efc2e50cc0c1bb0f000501a601b4c0b30191c091018b86cf70eec325cfc122fed116c9a717000701a601b5e302000601a601c522f31f0cc106001a01a601fc01020000000cc72ca1098603bbfaeda08b028ab08eaced018bc3ef91b33fb68fcddd2686efe1eb0cd7cff5f90aa5ebc0e509ebb6ccfb03b7a3eaf703a3e7c4a90287c8d9e146000601a601edc8cb27f7cfc517fafcc30cc6c19d0f000601a60191e5019285f7018bc9a971a4d525e1c722fed116d49116000801a601b501000601a601e322f31f0cc706001a01a601f501000601a601c92ca3098603bcc1c9f8c5028adac5fbc3018bda8ca29d3fc09cecd3268cf7dae50cd9d2c8f70aa7bdb8cb09ecff9dd503b7e9e89903a4aab4c70287f2d88f3f000501a60157fbc88527fdfdeb17fee58d0cc8c19310000501a601b6d7cb01929d99018bdfc771b6db25e7c922fed116d7df17000701a601b7fb02000501a6013eed22f31f0cc907001a01a601f301000601a601cd2ca7098603bdcf83a9b9028bafb598ef018c86c6c3f13fd4b7aabf269987ccd90cddd7eef30aaae1a89709f090bf8903b8f5e2dd03a5b095830288c6d4eb3f000601a00197c6f9288adab71886b6a10cccc0ff0f000501a001b7e3970192cbdd018c8c8371dae725f3cd22fed116defb17000701a001b98702000601a0018122f31f0ccd06001a01a001ef01000601a001d32cad0986028caedc84f1018cc99df6af3ff2df87a126ab9fb7c70ce3dfe7ed0aafd78fc909f4eab19703bac7dac303a6f8e5dd0289c4cff5390006019a01c1c5a7289de5a91891efff0cd2c0e10f0006019a01b4c9019391c3018ccedd7290f92685d322fed116e9e5160007019a01bad9020006019a019f22f31e0cd306001a019a01e9010005019a010cd52caf0986018cdfbb87993ffceca69726b1a7b0c10ce5e2baeb0ab1a987af09f6b381f103bb8dd7e503a7bbd5fb0289eecea301a6dabe9b58cfc4e128a493cf1895d8c90cd4c0d70789a2b903b9faaf0193a8e5018ce4fb72a2ff268bd522fed116edb30eaaab06ffdd03bb9f01f4a57ffb3fa922f31d0cd50bd10b8f0983038101e701a5694d372321150f0b07050301130ce701010197003d0101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1423component_01Block23 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1423,1,true⟩,⟨1489,2,true⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 158 0xdeb0200052401db021b0204020d1f05180b0301020201010101310f020503161900053e01d10100050601c10100050601b90100050601b50100050601ad0100050601a301000520019f02170e2717010906021f22010101040202030112050200000d951b0005060191020100000d810700050601fd0100050601f70100050601f50100050601f10100050601eb020100000ce902010900450101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1423component_01Block24 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1423,2,true⟩,⟨1489,1,true⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 149 0xdeb0200051e01db02020405012b0a121703180d04050116041200063c01d10100050601c10100050601b90100050601b50100050601ad0100050601a30100051e019f02130618191e100118190906040202010110050200000d95190005060191020100000d810700050601fd0100050601f70100050601f50100050601f10100050601eb020100000ce902010900450101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1423component_01Block25 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1423,1,false⟩],1491,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1423component_01Block18 (.cons rankEight1155Head1423component_01Block17 (.cons rankEight1155Head1423component_01Block16 (.cons rankEight1155Head1423component_01Block15 (.cons rankEight1155Head1423component_01Block19 (.cons rankEight1155Head1423component_01Block20 (.cons rankEight1155Head1423component_01Block21 (.nil))))))))
      15 1196 0xd0a0107069c010df502000bdb2bb9098615b4c6fce7ef09dddab8dde10791c2a9cda5039f9e92f4cb01f9928bacad0182c0aac1f33ba8f0b59d23cbdd86ab0beec9d7b909d0c9d4a50996e4c6ff039aedf1b70387cc97d501f6c1f7a17086d98f5295fd8b25acf38516b4c5830bdec8dd05aafe930399e5a50188ccb7018298d569d691239cdb238ad515919d09cdd30785df0399f1018f000507e2013ac721ad220bdb07001a01b801f4010203000604f201c5098615cabf96b3cb09e7d6f2f4c50798eab2919903a2c7d0fc9701fb91b0cac10183c68794df3be5d4daf123f0999cf70bfadddefd09dab8d4993b000604f2019e92f1b304000604f201f8bec48504000501ee0152ea96d725d395f916cbc0af0beaccb105b0b9ff039d89990189d8b31c000b04f2018ad502001804f2011a01ee01e3010100001d18190e09010f030102010101141304050d0b011400000010060303110903181514010101191814010101021432000701010604bc01d1098615e0b7afffa709f1d3ad8ba907a092bad58d03a5f18f83e301fd90d5e8d50184cbe3e7cb3ca2b980c52494d5b3c30c86f1e6c109e4a7d48d3b000604bc01a1b7f1af04000604bc01fabb90e904000601b801beb0a325f9b8ed16e2bbdb0bf6d0850f000501b801a0ad8d018ae4af07000b04bc018ad502000704bc01829103a0b901f4f908000904bc011a01b801d301000804bc01d9098615ef87c1878f09f8a6a99ac107a582c0ad8503a88ce388eb01febaeed28d0185a4f6f4933ccafbeefd24acfdc2cb0c8eff969909eaf1d4853b000604bc01a3d0c6d704000604bc01fbe3c48101a793e7c753f6c1ab2692fae516f1e3a30bfed2bd078bd9dd03a2c585018bc1d725000b04bc018ad502000704bc01829103a2d101f4f908000a04bc01d501001801cc01c901001904bc010be72bcb098615d5cc9a818509ecdce8f4eb079cc488d5d703a49ef8a6f901fc92c897af018489dcd5b13c84b5e0ff2482d3ba990c80f193b309dfb7e2d709a098ab9b039fe7f69d038addb98901f9beadab01a7e9e5c95394e4b925e6c4f716d78fe10bf0d7bf05b39c91039eddd7018a9f9d01839e896ac2b523c0e7239cdb15a6f109d7bf078cfb039d9501f7f37aa53b8321ad220be70198001a01b801db01000601b801f32bd7098615ebcfd891e909f6deb3d9c707a3eff2dba303a7ca919ded01fe92f0dedb01858ffe8d853cc1b9a8eb24a7a2b28d0c8d8bbbaf09e9abeca309a9cc8fb703a38ecee1038deedabd01fbbbfc8701aac1ddd153e9a9ad268cfbc316ee96f50bfce1ab66000501b801a283a3018babe10184a3bd6baed923e4f3239cdb15bcc509e1ab0785df03a0b920000601b801bf21ad220bf306001a01b801cb01000501b8010bfb2bdf098615faa7ac9d8109fdb4e5c7af07a8e2b9b4ab03a9e6f797e501ffbde18ea30185e9bf87bd3cea9183b324bfd782850c959d80d709eff99dab09afeed29f03a5a8b4b9038ffa9bb501fce585ef01abb4b0a954a1d7a526a6cacb16fdc6ad0c84e7f3078facd303a49cab018c89b90184fcb56bf6f123fcfb239cdb15cafd09e7f30785df03a2d101f5f77aa53be721ad220bfb0bdb0b8f0983038101e701a5694d372321150f0b07050301130dc1010101b500190101000100
      (by decide) ⟨745, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1423component_01Block26 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1423,1,true⟩,⟨1487,1,true⟩],1523,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 2732 0xddd02000bf32bcb098615d59f87ece509ecc8a6bd8b079cb582cef703a4988ce9d901fc8ebaf2cf018487c9c2913c83b8d89f248288b4f90c80d891d309dfa3bbf709a9cc8fb7039fe193fd038deedabd01f9baa5cb56000601b80193b79925e5f69716d6e0c10bf0bedf0f000501b8019ed6f7018a9cfd0184a3bd6baed923e4f322f8cf15bcc509e11900050ead01a0b902000601b801bf21ad220bf306001a01b801dc01000504a6010bfb2bd3098615e3e7d5f19d09f397ecedd307a1a2c7a5df03a6b2cef9f101fdb7fc95f70184e0aee0e93cabe6dac7249aa483910c88e1abdb09e5ea8adf09afeed29f03a1f8d8f5038ffa9bb501fae2829352000501b50153cbabb125ffaaff16e680990bf8bd8710000501b501a0eddf018af9f50184fcb56bf6f123fcfb22f8cf15cafd09e7f306fec303a2d101f3fb7aa53be721ad220bfb2c001a01b501d101000504a001c302000c872bdf098609fd8f96b6bf07a8c6eea7fb03a9dab2929501ffb69e8af30185e5c6ceed3ce8abde8324becdb8b50c94ef92e709efd480fb09b9a2b6bb03a59c80a903938bbce901fcddccff4f000601b9019f99d526a5ba9b16fcefdd0c84bac30f000501b901a48ffb018c85a9018681e96ce39524a18722f8cf15e0d10eaaab07a09b03a5f501fd937fe53ca321ad210c872c001a01b901c2010203000705d201bb02000c8d2be509860a828aeb9af507ac9981e98903abaea3dea70280b5af85b10186a892c5ef3d86ce9fe124d0e293870c9af686ad09f4c8fc8909bdfca8c903a6edd4830394d48dc301fddbb2b54f000601b201c990e726b8c1e91788a7bf0c8ab9a10f000501b201a5e189018ccb830186c4c36d99a724b38d22f8cf15ebbb0eaaab07a3e903a7c701fe917fe53cc121ad210c8d2c001a01b201ba01000602e701912be909860a85b2ceb39907aecfe494bd03acbbc4e6b302818a8fd7850186d4c5959b3d9ae5a0f524dceffa930c9efad3b109f7eca3bd09c18dc9fd03a7f9b6bf0395d9edff01feafa0d94b000501b50154e58af326c59c9d178ff7ab0c8eb8b510000501b501a6ecbd018cf9bf0186f0ff6dbdb324bf9122f8cf15f2d70eaaab07a69d03a8d301fee57fe53cd521ad210c912c001a01b501b501000505cc01af02000c972bef09860a8aaea397cf07b2a1f7d5cb03ae8fb6b2c5028289a0d1c3018797918c9d3db987e2d324ef84d4e50ca581c6f709fce19ecb09c5e7bc8b03a9cb8a990397a2bed901ffad868f4f000601b2018f828526d8a3eb179baf8d0c94b7930f000501b201a8bdcb018dbf990187b3d96df3c524d19722f8cf15fdc10eaaab07a9eb03aaa501ffe37fe53cf321ad210c972c001a01b201ae01000602eb019f2bf709860a90fde9c89707b78fbcacb303b0a9f8c2dd0283b2e1f4eb0187eff6aaf53de1b5e4fb2587a0a2fd0cad8ae0ff0a83a7edb309cc89fef303abe2cf910399adffd10280d4e2d74b000601b901c6f69d26f1d8d317aacee50c9cb5bb0f000501b901aad4b3018e9c9101888cd16ebbdd24e99f22f8cf168bf90eaaab07aed303acbd02818b7fe53d9b22ed210c9f2c001a01b901a501000805ee010da102000ca32bfb09860a94a5cce0bb07b9c69ed7e703b1b799cae9028487c2c6bf01889ca8faa13df5cce68f2593ae8a890cb18fae830a86cb94e709cf9ba0a703aceeb1cd039ab3e08d0281a8d0fb50000501ac0155e2f0a926feb38717b29ed10ca0b4cf10000501ac01abdfe7018ecacd0188b98d6edfe924f5a322f8cf1693950eaaab07b18703adc90281df7fe53daf22ed210ca32c001a01ac01a001000608be01ab2c83098607beb3e3aecf03b3d1dbdb810285b183e9e70188f58e98f93e9dfae8b725abc9d8a10cb998c88b0a8d91e3cf09d5bde38f03af85f6c5039cbfa1850282d0adc345000601af019ae4c12797e7ef17c1bea90ca8b2f70f000501af01adf6cf018fa7c5018992856fa881258dab22f8cf16a1cd0eaaab07b5ef03afe10283877fe53dd722ed200cab2c001a01af0197010100000d9302000caf2c87098607c0eac5da8303b4defce38d028685e4bbbb0189a1c0e8a53eb291e9cb25b7d7bfad0cbd9d958f0a90b58b8309d8cf84c303b091d981039dc581c10283a49be74f000501da0156b6decd27a4c2a317c98e950cacb28b10000501da01af8283018fd6810189bec16fcc8d2599af22f8cf16a8e90a92c706fec303b0ed20000501da013deb22ed200caf07001a01da0192010200000501020101030e0702011716020175023d0d120000001e181305060d1d130412030202010e2a000a09a2010cbd2c95098607c9aa9df1f903b8cdb0bfb70288aeb6d9a1018abcf1fdff3ef8e2add125e287e8970ccbada2dd0a9bf0d4f909e3cbb9b903b3faf1d303a19993930285c9dde546000601b30198c9f727d0fed917e3e5cf0cbaaf910f000501b301b2e9f90190f8d3018ada9370cab725c3bd22f8cf16c28b17000701b301b4d702000601b301b122ed200cbd06001901b3010d83010104000701b301ff02000cc12c99098607cbe1809dad03b9dad1c7c302898397aaf5018ae9a4cdab3f8cf9aee525ee95cfa30ccfb1efe10a9f93fcad09e6dcdaed03b586d48f03a29ef3cf02869dcc8949000601ad01b4c48327ddd98d17ebb5bb0cbeaea50f000501ad01b3f5ad0191a78f018b86cf70eec325cfc122f8cf16c9a717000701ad01b5e302000601ad01c522ed200cc106001a01ad01fe01020000010700810cf902000cc72c9f098603bbaec393d5028a82a8a5b3018babf0c4ad3fab9bf0c32680aaa9f50cd5b8e3a70aa488f7bb09ebb6ccfb03b6d8a7e903a3e7c4a902879bb1bf4d000601a901debb9527f0e0db17f6ed9d0cc4ad830f000501a901b5c6bb0191ece9018bc9a971a4d525e1c722f8cf16d49117000801a901b501000601a901e322ed1f0cc706001a01a901f8010200000cf702000cc92ca1098603bbf593d7db028aacd8ce9d018bc289ec833fb5a7b18d2686b19dbb0cd7bb89e90aa5dacb9509ecff9dd503b79e998703a4aab4c70287c5a8d149000501a60157ecb89b27f78df517fad5930cc6accd10000501a601b68c9501928487018bdfc771b6db25e7c922f8cf16d7df17000701a601b7fb02000501a6013eed22ed1f0cc907001a01a601f601020000000ccd2ca5098603bd82b4dfe7028b81b99ff1018beebcbbaf3fc9beb2a12692bf84c70cdbbfd6ed0aa8fdf2c909f090bf8903b8a9fbc303a5b0958302889996f546000601a00188b2a72883e8a91882a4ff0ccaabe10f000501a001b797c90192b2c3018c8c8371dae725f3cd22f8cf16defb17000701a001b98702000601a0018122ed1f0ccd06001a01a001f101000601a001d32cab0986028c80ca9aaf018cb188b2b13fe7e0f3ff26a4d3df990ce1c6cab30aadf2edd709f4eab19703b9fbcf9d03a6f8e5dd028996fcab39000601a001b2a9b92896eff7188ddce10cd0aabf0f000501a001b8e8d70192f89d018ccedd7290f92685d322f8cf16e9e517000701a001bad902000601a0019f22ed1e0cd306001a01a001eb01000501a0010cd52cad0986028caafac399018cc7a1da873ff1ecb4c926aadad2df0ce3c8f0f50aafc4c1b109f6b381f103bac1c0bb03a7bbd5fb0289c0f3bd01a6bde9c558c0a6bf289d9d911891c4d70cd2aa89078886e703b9aeb101938fbb018ce4fb72a2ff268bd522f8cf16edb30eaaab06fec303bb9f01f3fb7fe53fa922ed1e0cd50bcf0b8f0983038101e701a5694d372321150f0b07050301130ce90101019d003f0101000100
      (by decide) ⟨761, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1423component_01Block27 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1423,1,true⟩,⟨1487,2,true⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 151 0xded0200050601dd0100050601d30100050601c30100051d01bd02210b0e321104142b0a0101010c050dbb020300000db71800050601af0100050601a70100050601a1010005060199010005060193020100000d8502120202032d0201210806011130030201010112050200000cff2100050601f90100050601f70100050601f30100050601ed020100000ceb02010900450101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1423component_01Block28 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1423,2,true⟩,⟨1487,1,true⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 176 0xded0200050601dd0100050601d30100050601c30100051b01bd02151b1708581d022a07190a050dbb020300000db71600050601af0100050601a70100050601a1010005060199010005060193020100000d850212070202031719182f1402030e0302020101010114050200000d8102170203171405180b0604330e020101010201010214050cff020300000cf94200050601f70100050601f30100050601ed020100000ceb02010900450101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1423component_01Block29 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1423,1,false⟩,⟨1487,1,false⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1423component_01Block26 (.cons rankEight1155Head1423component_01Block27 (.cons rankEight1155Head1423component_01Block28 (.nil))))
      11 796 0xf3b010e0405011918270101020a00050a0107111701130500050101011a02001133010e8d020100000e87020100000dff023b0606170211070e0a09060207181503150412050dfd020327000d0689010bd12ba909861597aabc99f709d0b69baed90787e3beddfd039ae7b3e4f301f6be85bcc501818e9b9fdb3ad7f58eb5239b9388d30bdeb182f109c3b7acfd098ef9b3bd0396bd8eff0384fde6bf01f3f1bc996eede19751a5e9b324f9f5dd1695f9eb0bcec5f505a3d9fb0395b5fd018791ff0181a9bf68fbf322fed122f8cf14ff9709c5b906ffdd03979301f4a57aa53a9521ad220bd10197001a01b7018b01010000000bd52bad0986159ecee39c9309d3ddfec6fd078a9aa189b1039bf4d4ecff01f792e68e990181bacdef873aec8c8fc923a7a0efdf0be2b5cff509c6dad4b109928ad4f10397c8f1bb038683c6fb01f4c5aabd6f93f0b351c1e3bf2586d091169dc9d70bd2c58905a5c2a70396c1b10187c0bb0181d5fb699fff238ad522f8cf1586b309c8dd07829103989f01f4f97aa53aa921ad220bd5019d001901d6010e85010100001304191722020404052704050c02010301030102141b000702fa010dfd02000bdb2bb3098615a9c59ddfbd09d8d9d3abb3078decb4cabf039dc8c6b99101f891f788d70181fd99e6893b8aaed1a723b9b5cab10be8bcc3bb09cbcfcfbf0996e4c6ff03999ac5950387cc97d501f5c38ff36fcd879d51ebdad12599d7df16a981b90bd8c3e705a89ee9039892bf01888695018298d569d691239cdb22f8cf15919d09cdd30785df0399f101f5f77aa53ac721ad220bdb019b001a01bb01fc010200000ded02000be72bbf098615bfb292e69109e2d0fcf49f079590dbccdb03a0f0a9d1b501fa9098fdd3018382b1d48d3bc6f3d4e323dddeffd50bf4caaac709d5b9c5db09a098ab9b039cbdecc9038addb98901f7bedadf01a6bde9c552bfc8f525bfe6fb16bff0fd0be4c1a305add7ed039bb4db018991c901839e896ac2b523c0e722f8cf15a6f109d7bf078cfb039d9501f7f37aa53b8321ad220be70bcf0b8f0983038101e701a5694d372321150f0b07050301130dec010201be00150101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1423component_01Block30 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1423,1,true⟩,⟨1483,1,true⟩],1545,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 2403 0xdc102000c8d2be1098609fed1b2af8907a9d5a4f7ed03aa9b90e58301ffdd8a89b50185f9f2feeb3cf1cbc5a524c493dce30c96dbf4a109f19496ed09bdfca8c903a5dc87cf0394d48dc301fd8484c950000601de01ac81c326aba3cd1780aefb0c86a4e50f000501de01a4cfed018c9acf0186c4c36d99a724b38d22eccb15ebbb0eaaab07a3e903a7c701fe917fb93cc121ad210c8d2c001a01de01c0010200000302020f22120f0604052d031104031400050a9d011a161914182f1b1b2b05272118010e0f000b0a8b01912be509860a81f883d2bd07ac8b9ca2f103aba8819bbf0280b1cdc3d90186a696a9c73d85dbcd8924d09dae9f0c9adf8fb509f4b6adf109c18dc9fd03a6e7b9fb0395d9edff01fdd7d5fd4b000601b201c7f1ff26b7f9d11787fc970c8aa2c90f000501b201a5daf1018cc8fb0186f0ff6dbdb324bf9122eccb15f2d70eaaab07a69d03a8d301fee57fb93cd521ad210c912c001a01b201bb0100060a8501972beb09860a86f1fdc7cb07afdc8fa3b703acfba9ed990281b0b2db8f0186e8cba9d13da3f3d8df24e2abe8b90ca0e3f89309f9a9d0b709c5e7bc8b03a8b8c5bd0397a2bed901fed5908b4b000501b50154f1dad926cafad71793b0810c909f9f10000501b501a7abb7018d8ebd0187b3d96df3c524d19722eccb15fdc10eaaab07a9eb03aaa501ffe37fb93cf322e1210c972c001a01b501b301000505c601ab02000c9f2bf309860a8dbfa08eb307b4c7fdf9bf03af958ada910282d9b9cfd70187c191ff893dcc93e8a724fabf8bb10ca8eaaebb09ffedfebf09cc89fef303aacfaa950399adffd101fffcb2f34f000601b201a9bbd126e4a6df17a2cab90c989ae70f000501b201a9c1bf018deb9501888cd16ebbdd24e99f22eccb168bf90eaaab07aed303acbd02818b7fb93d9b22e1210c9f2c001a01b201aa01000602e501a32bf709860a90e5f1b1e707b6fdf5a4c303b0a1fb90cd0283adfd89fb0187edb5a9e53de0a3f08b2586c8dced0cacedc9cf0a839095c309cf9ba0a703abdadcc1039ab3e08d0280d084a74b000601b301c5ac8d26f0fce317aa97d50c9c98cb0f000501b301aaccc3018e99c10188b98d6edfe924f5a322eccb1693950eaaab07b18703adc90281df7fb93daf22e1210ca32c001a01b301a501010000010700810d9d02000cab2bff098607bbe9e3facb03b2bbdbfdc50284d783fec30188c5fbff9d3e88c3ffd3259edbffe50cb4f3fff70a89d4c3cb09d5bde38f03adf1c199039cbfa1850281f7a78f53000501ac0155fd8d85278aa8eb17b9b28d0ca4949310000501ac01ace2cb018ef699018992856fa881258dab22eccb16a1cd0a8fa306fc8f03afe120000601ac01d722e1200cab06001a01ac019c0100050c8c010caf2c83098607be9fdba5cf03b3c8ccb4810285abc7b8e70188f29fa9f93e9cd487b725aae5d1a10cb8f79b8b0a8cf6dacf09d8cf84c303aefcf3c5039dc581c10282caf8c346000601af0198fdc12796feef17c0ffa90ca891f70f000501af01adedcf018fa4c50189bec16fcc8d2599af22eccb16a8e90a92c706fc8f03b0ed20000501af013deb22e1200caf07001a01af0197010100000d8902000cbd2c91098607c6dcbcfc9d03b7b5d5f2d30287d3b3c4e5018a8d9affbb3ee38ca2d525d587aeb30cc782ba910a98aeab9d09e3cbb9b903b2e4e3df03a19993930284efd5b94f000501de0156fac79327c3abfd17dbcdcb0cb68a9510000501de01b1d49d0190c6df018ada9370cab725c3bd22eccb16c28b0a9e8506fc8f03b4d720000601de01b122e1200cbd06001a01de01880102000001010101151220015e140201020130070c02030114000000120302144b0210021a02010312020201102e000a0986010cc12c95098607c992b4a7a103b8c2c6a98f0288a7f6ff89018ab9beaa973ef79caab925e190ffef0ccb85d5a50a9bd0c2a109e6dcdaed03b3f0968b03a29ef3cf0285c3a6ed46000601a60196b7cf27d0828117e39ae70cba87f90f000501a601b2dfa10190f58b018b86cf70eec325cfc122eccb16c9a70aa1a906fc8f03b5e320000601a601c522e1200cc106001901a6010d8302000601a601c72c9b098603ba95eefae90289a6dc96bf018afbf3aaa13f95b4b68f25f39fba890cd18abe830aa0c3e4e709ebb6ccfb03b5c1a1cd03a3e7c4a90286c0e0fb3f000601a601c0a0a927e3838717eeced10cc084cf0f000601a601afe70191bacd018bc9a971a4d525e1c722eccb16d49116000801a601b501000601a601e322e11f0cc706001a01a601fd01010000000cc92c9d098603badca796870289d0fdf3d1018b9284ffcf3f9fbcba8125f9a4a2e70cd38c8bcd0aa294f0a909ecff9dd503b686fae303a4aab4c70286eac9d546000601a901ce98c727e9ae8917f2b59f0cc283c10f000501a901b4f5a90191d1e3018bdfc771b6db25e7c922eccb16d7df17000701a901b7fb02000501a9013eed22e11f0cc907001a01a901fb010100000cf702000ccd2ca1098603bbe997ccc3028aa5c1adf5018bbea8aaab3fb3ccc1e52685adf4a30cd78fa6e10aa5b787ad09f090bf8903b792ad8f03a5b095830287be9b8949000501a30157ea898327f6848d17fa82bb0cc681a510000501a301b680ad0192808f018c8c8371dae725f3cd22eccb16defb17000701a301b98702000601a3018122e11f0ccd06001a01a301f601000501a301f102000cd32ca70986028ba4a6c5ab018c80ddaab53fd1e4cdbb2697bcaebd0cdd948fbf0aaaaaa9f309f4eab19703b8e3b8d103a6f8e5dd0288bbd5973d000601a30193f1dd288985931885b6a50ccbfdfb0f000501a301b7d0f30192c5d1018ccedd7290f92685d322eccb16e9e517000701a301bad902000601a3019f22e11e0cd306001a01a301f001000501a301ef02000cd52ca90986028bcec8a2bd018c96eeffe33fdbecd1ad269dc1979b0cdf95dd890aabfbb5b509f6b381f103b9a991e703a7bbd5fb0288e5bdf101a684c09958a1e9fb288fb09518899cf30ccdfced0785cfc303b896b50192dce7018ce4fb72a2ff268bd522eccb16edb36e0007019801bb9f020006019801a922e11e0cd506001a019801ee010200000ce902000cdb2caf0986018cd9a3ffed3ffa84dd8326afcfd1b50ce59ac5e70ab0eed7fb09fb8cf3ff03bafa9da903a984a6d50289e2f7ff78e793d14dbdeae128a2b19b1590eec90b88ead705e0abcd0382b4af0193a2a972d991269ddb22eccb16f89d0eaaab06fc8f03bcf101f3a77fb93fc722e11c0cdb0bcb0b8f0983038101e701a5694d372321150f0b07050301130ce80102019b00390101000100
      (by decide) ⟨772, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1423component_01Block31 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1423,1,true⟩,⟨1483,2,true⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 162 0xde30200050601d90100050601c90100050601c10100052201bd020204020101021801021518620a080403112b060714050200000db51d00050601ab0100050601a701000506019d010005060199010005060189020100000d850219010119181c05060202020219130401090301020206010118050200000cff2700050601fd0100050601f90100050601f10100050601ef020100000ce902010900450101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1423component_01Block32 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1423,2,true⟩,⟨1483,1,true⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 159 0xde30200050601d90100050601c90100050601c10100052c01bd02010301020207000801010118410601163a080103010101126004041e050200000db51800050601ab0100050601a701000506019d010005060199010005060189020100000d8502110601300a020c0b0b3b0d0101010e050200000cff1d00050601fd0100050601f90100050601f30100050601ef020100000ce902010900450101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1423component_01Block33 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1423,1,true⟩,⟨1483,1,false⟩],1485,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1423component_01Block30 (.cons rankEight1155Head1423component_01Block31 (.nil)))
      18 1446 0xe9502000506019301000506018d020100000e85020100000df302121f0b0d0e08020902040202020101012f0e050303011605022700140bfc010e9502000bcf2ba30986158cb481d6cd09cbbac6caa3078491ab9cef039993c298e101f5bef4c2870180cbcfa8d93ab9d2ccd72388feae810bd8aa8fab09bec2b1ef098db0e2e30394ebbba50384baf6a101f2f3d6e36eb4caad50fbf2a124e6ee8f168ac2890bc8c79705a0fdb90393e4ef0186cca5018193a168e9ed22f8cf22eccb14fbc909c3e706fec30396cd01f3fb7aa53a8b21ad220bcf019b001a01b7019401020000000bd12ba50986159084f4d79309cd8def9bfd0785aca6f2b10399d9fab3ff01f5e9969f990180e1e0fe873ac3dad0c9238f8396df0bdaabdcf509c093bdb1098ef9b3bd0395b194bb0384fde6bf01f39dbfbd6ec7cbb35189eabf24ed9991168ea8d70bcac68905a1f1a70394aab10186e3bb0181a9bf68fbf322fed122eccb14ff9709c5b906ffdd03979301f4a57aa53a9521ad220bd1019d001a01b7019101000604d701d52ba909861597a6dad89f09d0b4c0bfb10787e29e9db5039ae6eaeabb01f6bdd9d9bd01818e84a8e33ad7ead8ad239b8ce89b0bdeaef88909c3b5d4b509928ad4f10396bcc6e7038683c6fb01f3f190f16eedcdbf51a5dafb24f9ef951695f5f30bcec3ed05a3d9830395b5b5018791e70181d5fb699fff238ad522eccb1586b309c8dd07829103989f01f4f97aa53aa921ad220bd50196001a01ba018b010100000e8302000bdb2baf098615a299b3d9f109d5aebab4bf078bb3919dfb039cba93bc9501f7bcbef0f30181d0b9a8ed3af682e48323ad9ba2b50be4b3e0e709c8a8f6fb0996e4c6ff03988dd2a90387cc97d501f4eecaff6fa6d0d151cfc3d5258cf09b16a1a9dd0bd4c0c305a6b4cd039785fb0187d7a9018298d569d691239cdb22eccb15919d09cdd30785df0399f101f5f77aa53ac721ad220bdb01a0001901e6010e8201020000010202190b0d18050e021b2401050102010101011400000044651817011407040e0102010c2b000a05e1010be72bbb098615b7fee5dd9509dfa2ae9edb0792d4f79f87039fe0e4dfc901f9ba899fdf0182d5a3a9813bb2b2fbaf23d1b896e90bf0bdb2a309d28fbc8709a098ab9b039bafe9ad038addb98901f6e9bf9b52000601b801a3958925b2f2a716b891b10be0b9ef05abebe1039aa7870188e2ad01839e896ac2b523c0e722eccb15a6f109d7bf078cfb039d9501f7f37aa53b8321ad220be740001a01b801f101000601b801f32bc7098615cde497e0b909e996a288f70799f6dda09303a387b682fd01fbb7d3cecb0183da8da9953beee392db23f5d58b9d0bfcc783df09dbf6819309a9cc8fb7039ed280b1038deedabd01f8e4b3b751000501b80152f6e6bd25d8f4b316cef9850becb39b10000501b8019dc8930189edb10184a3bd6baed923e4f322eccb15bcc509e1ab06fc8f03a0b901f3a77aa53bbf21ad220bf32c001a01b801e101000501b8010bfb2bcf098615dca7e3e2d109efe3c4cfdf079ee2cbf69b03a5a196eff501fce0dac3930184b2d3fecd3c9783a2a3248de8ae950c84cdba8709e2baaf9b09afeed29f03a0e8e589038ffa9bb501fa8bd69f52000501b20153aec7b525f2a0bb16de93bd0bf4aee310000501b2019fde9b018aca890184fcb56bf6f123fcfb22eccb15cafd0eaaab0798ff03a2d101fb977fb93be721ad220bfb2c001a01b201d701000501b2010c872bdb098609f9d7b8b9fb07a684b1f7a703a8c7e893a901fedea4f1ff0185b7bdfee13cd3b3b9cf24b285a2c90c90d78bc309eca0f4a709b9a2b6bb03a48afc8d03938bbce901fc86cabb01a684c099548298e92698a2c716f4fb910c80a88f0785cfc303a2ffa7018bd58d018681e96ce39524a18722eccb15e0d10eaaab07a09b03a5f501fd937fb93ca321ad210c870bcb0b8f0983038101e701a5694d372321150f0b07050301130dc7010101af00210101000100
      (by decide) ⟨742, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1423component_01Block34 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1423,1,true⟩,⟨1481,1,true⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      28 2281 0xc912be309860a809adea28f07aae8f8aa8b03aade9fb685028085acba8301868efef3dd3cfb96e39324c9f488a50c98d1adb709f2dbb38b09c18dc9fd03a69ebbd90395d9edff01fdabf0cf4d000601b501b9a5c526b1a8ab1783fecd0c8897d30f000501b501a5928b018cb0d90186f0ff6dbdb324bf9122e6c915f2d70eaaab07a69d03a8d301fee57fa33cd522db210c912c001a01b501bd010100000db702000c972be909860a8593eadfc907aeb99b8aad03acb1a3cac3028183fbdff50186d1a8b8ab3d99a9d3e524dbffb2a30c9ed590e109f7cde9ad09c5e7bc8b03a7efa38f0397a2bed901fea9958955000501d70154e3878326c4a68d178fb0bb0c8e93a510000501d701a6e2ad018cf68f0187b3d96df3c524d19722e6c915fdc10eaaab07a9eb03aaa501ffe37fa33cf322db210c972c001a01d701b60102000004010101160218230402021000050bcb012704140202020101010900090bd4010dad02000c9f2bf109860a8bdffbb1c107b3a49ee08503aecad3e5eb0282ace5bd8d0187a9dfe9933dc1c2e9fd24f48ebfcb0ca6da959909fe91878509cc89fef303aa85d7d70399adffd101ffd09b8150000601b5019adeab26ddcde5179ec8a30c968dbd0f000501b501a8f885018dd2d701888cd16ebbdd24e99f22e6c9168bf90eaaab07aed303acbd02818b7fa33d9b22db210c9f2c001a01b501ac01000501b501a902000ca32bf509860a8f8683dabd07b5d9e0caf103afd7abf3bf0283819aabd90187d5fbc1c73dd5cfb589258096869f0caadcd7b50a81b2d5f109cf9ba0a703ab90f1fb039ab3e08d0280a3ddfd4f000601af01b6c9ff26eaa1d117a694970c9a8ac90f000501af01aa82f1018e80fb0188b98d6edfe924f5a322e6c91693950eaaab07b18703adc90281df7fa33daf22db210ca32c001a01af01a801000501af019f02000cab2bfd098607bac4e4a0c903b1f0dc8ee70284aa8488f10188aeb2f2af3dfde8cba12598a593c70cb2e1dbed0a87f5f3c909d5bde38f03ada7a6c3039cbfa1850281cae3f549000501af0155eea1a72783c9a917b5abff0ca284e110000501af01ac98c9018eddc3018992856fa881258dab22e6c916a1cd0a8fa306faf503afe120000601af01d722db200cab06001a01af019e01000501af019b02000caf2c81098607bcfaa68bb503b2fdb49cbb0284feb8f7bd0188dacecae33e91f596ad25a4acda9b0cb6e49e890a8b97c2b509d8cf84c303aeb2c0e7039dc581c102829ea6f149000601af018a8cfb27909d9517bcf7f30ca681ed0f000501af01ada3b5018f8be70189bec16fcc8d2599af22e6c916a8e90a92c706faf503b0ed20000501af013deb22db200caf07001a01af019a01000501af018b02000cbd2c8f098607c5b5ccc1af03b6e9e8cca10287a5f1fac70189f5afc0993ed8a19d9725cec791c10cc4ed85eb0a96cd96af09e3cbb9b903b299dce503a19993930284c2d1a349000501af0156ebc5e127bcc2cf17d7c1c90cb3f7d710000501af01b189af0190ade5018ada9370cab725c3bd22e6c916c28b0a9e8506faf503b4d720000601af01b122db200cbd06001a01af018a010200000d8702000cc12c93098607c7eb8eac9b03b7f6c0d9f50287faa6e993018aa1cb98cd3eecade8a325daced8950cc8efc8870a99eee59b09e6dcdaed03b3a4f78903a29ef3cf028596949f4f000601d20187b1b527c996bb17df8dbd0cb7f4e30f000501d201b2949b0190dc89018b86cf70eec325cfc122e6c916c9a70aa1a906faf503b5e320000601d201c522db200cc106001901d2010d860102000015130834120118180e0604020c00000004010629022b0302300408040102010202011229000b038401c72c99098603b9c9c4eeb30288f8f68f85018ae3f4dd9b3f8ac0d8f525ecda82930ccef3abb10a9ee19bbd09ebb6ccfb03b4f5debf03a3e7c4a9028693b8d93f000601a601b192f327dc949d17eabfab0cbdf0b50f000501a601b3e4bd0191a1bf018bc9a971a4d525e1c722e6c916d4910aa69f1a000501a601b501000601a601e322db1f0cc706001a01a601ff010006038401c92c9b098603ba8ff0f59d0289a390c6ab018afa82c9b53f94c6febb25f2dde5bd0cd0f4ccbf0aa0b282f309ecff9dd503b5bbabd103a4aab4c70286bd9a973f000601de01bf88dd27e2be9317eea5a50cbfeefb0f000501de01b4a9f30191b8d1018bdfc771b6db25e7c922e6c916d7df0aa7f106faf503b7fb20000501de013eed22db1f0cc907001a01de01fd0101000015041d050b081813051816020f050401100000001603010101010106063c110102010101011810031302030302011a34000a0585010ccd2c9f098603bb9cc982f10289f7c5b4f7018ba69ea1e93fa8d3c9c725fee5ac910cd4f78edb0aa3d3d1df09f090bf8903b6c6c5f503a5b09583028790dd9340000501a00157daf4b127ef91ff17f5f1990cc3ec8710000501a001b5b4df0191e6f5018c8c8371dae725f3cd22e6c916defb17000701a001b98702000601a0018122db1f0ccd06001a01a001f901000601a001d32ca50986028af694dae9018be8c7e6b73fc6e6ba992690f0d68f0cdafaf2850aa8c6888109f4eab19703b897adab03a6f8e5dd02888e81cd39000601a00184d5ef28828fe11881a3870cc9e7d90f000601a00185810192acab018ccedd7290f92685d322e6c916e9e516000701a001bad902000601a0019f22db1e0cd306001a01a001f301010000000cd52ca70986028ba0af928f018bfed5d2d13fd0ecdfdf2696f4b9b90cdcfc93930aaa96efb709f6b381f103b8dcfabd03a7bbd5fb0288b7e38b01a5e7ebc35892cbd92888b9d7188589810ccbe69f0784b3f103b7cab70192c3bd018ce4fb72a2ff268bd522e6c916edb3710007019801bb9f020006019801a922db1e0cd506001a019801f1010100000ceb02000cdb2cad0986018cc0ff979f3feeffd0b126a8ffe3b70ce2fff6bd0aaf89a5d909fb8cf3ff03baade1f303a984a6d50289b587c578d2a6ab4db0badb289bb7b9158d9bd30b86f68d05dfacbf0381f1d5019388f372d991269ddb22e6c916f89d0eaaab06faf503bcf101f2fd7fa33fc722db1c0cdb0bc90b8f0983038101e701a5694d372321150f0b07050301130cea0102019b00350101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1423component_01Block35 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1423,1,true⟩,⟨1481,2,true⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 200 0xde50200052401db021304010101150201181503110729070903010202060216050200000dcb1f00050601c50100050601bf0100050601b70100051f01af020718060f18610b080501300111080e050dad020300000da91a00050601a101000506019b01000506018b010005060187020100000d81020717192d0315030c0504030d0b010e1700052801ff0100052801fb02150602073018110202031809080202030907140006010101021a050200000cf50900050601f3020100000ced02010900450101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1423component_01Block36 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1423,2,true⟩,⟨1481,1,true⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 195 0xde50200051e01db0210010b14122902041e1906030707010110050200000dcb1900050601c50100050601bf0100050601b70100052501af020202031104031404180d0402020340030202010114050dad020300000da92000050601a101000506019b01000506018d010005060187020100000d8102140506191008180d040501190d04100b041900072001ff0100052001fb021d1a19280102010101010c0b1d0f0102030112050200000cf51b00050601f3020100000ced02010900450101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1423component_01Block37 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1423,1,true⟩,⟨1481,1,false⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1423component_01Block34 (.cons rankEight1155Head1423component_01Block35 (.nil)))
      21 1766 0xe9f02000506019902020006039a010101000504ce010100000e87020100000df702010d000d01010b0abd01cb2b9d09861581c1a8d4fb09c6c0ccd5950780c0b89ca90397c099c78701f4c08faad10180899aa8cf3a9bbac18122f6eff3e70bd2a5a6cd09b9cf8fa9098a9fc1af03939aafe30383b595e501f1f69cd56dfbc79b50d289c724d3ed8915ff8e9f0bc2cac1059ea1ef039294a9018686e30180e6e568c5e122eccb22e6c914f4ad09c0c306fc8f0395c101f3a77aa539f721ad220bcb0196001a01b7019d01010000000bcf2ba109861588e1ee95bf09c9e6d4fe910782f5fa87950398ccf1d4db01f594c4999d0180b5b681833aafc78c8d2382f7babb0bd6a7e8e909bcf0de95098db0e2e30394a5ca870384baf6a101f2c9dfd16ea1c2df50edf59b24e0c0f51686da930bc6c7cd05a089a303939f950186b587018193a168e9ed22f8cf22e6c914fbc909c3e706fec30396cd01f3fb7aa53a8b21ad220bcf019d001a01ba0197010100000e9502000bd12ba30986158cb290f5e109cbb9d992cf078490dafccb0399939ddbc501f5beded0c30180cbc3ed9d3ab9cdb1d32388fb9de50bd8a989f709bec1c5cb098ef9b3bd0394eb97990384fde6bf01f2f3c18f6eb4c0c150fbeb8524e6eaeb168ac08d0bc8c69305a0fcfd0393e4cb0186cc990181a9bf68fbf322fed122e6c914ff9709c5b906ffdd03979301f4a57aa53a9521ad220bd101a0001a01ba0194010200000e8f02000bd52ba709861593d2d6b6a509cedfe1bbcb0786c69ce7b7039a9ff5e99901f69393bf8f0180f7dfc5d13acdd9fcdf239582e4b90bdcabcc9309c1e394b709928ad4f10395f6b1bd038683c6fb01f3c7848b6edabc855197d6d924f3bed716928c810bccc39f05a2e4b10394efb70186fabd0181d5fb699fff238ad522e6c91586b309c8dd07829103989f01f4f97aa53aa921ad220bd501a0001a01b7018e01000508fd010bdb2bad0986159ec3bed78b09d3d8edf985078a96bfc7d9039bf2f9fdd701f791e2e5810181ba898a9f3aebecedb123a78e8eb70be2afafbd09c6d5cad90996e4c6ff0397c798f30387cc97d501f4c4a8c56f93b5ab51c1b8972586bcb9169dbdef0bd2bef105a5bfbf0396bfd90187bff3018298d569d691239cdb22e6c915919d09cdd30785df0399f101f5f77aa53ac721ad220bdb0197001901bb010e8502000504dc01f502000be72bb9098615b4a58f98d709ddcb86f3f90791b785889d039f9982a6d301f98f81b0e50182bedc93bb3ba892ced523cba4e2b30beeb6f69109d0bab79d09a098ab9b039ae8e7df038addb98901f6bef1b955000601bb0194fb9325acb7fd16b4a1cb0bdeb69505aaf5db0399e09d0188cadf01839e896ac2b523c0e722e6c915a6f109d7bf078cfb039d9501f7f37aa53b8321ad220be740001a01bb01f401000504d601e502000bf32bc5098615ca86dfdaa309e7bd9feeed0798d7cac8e103a2bf8acfcf01fb8c9ffcc90183c3af9cd73be4b8aff923efbbb6af0bfabebce509da9fa3e109a9cc8fb7039e8ab6cb038deedabd01f8b9baad55000501e60152e8be8f25d2b3c116cb85a70beaadb910000501e6019d80e10189d5cb0184a3bd6baed923e4f322e6c915bcc50eaaab07949703a0b901f9ef7fa33bbf21ad220bf32c001a01e601e4010200000c0307031748010b080401180c01060610000000231e0a210c0601020101131b02031601102a000a04a9010bfb2bcd098615d8c7eadbab09ee89b0c0e5079dc2ce9eb903a4d8baeaf701fcb589d9e101849be6cdbf3c8cd1c6912487cac3d70c82c3c19d09e0e2c1b909afeed29f03a0a0eb93038ffa9bb501f9e0c0a552000601b501a095b725ebdb9916da9d8f0bf2a7d10f000501b5019f96b9018ab2930184fcb56bf6f123fcfb22e6c915cafd0eaaab0798ff03a2d101fb977fa33be721ad220bfb2c001a01b501d9010100000dcb02000c872bd9098609f7fbc9bbd907a4e393defd03a7fec393f301feb2a8a5c50185a0b9d6db3cc8f7a7b524abe197d30c8ecb87f109eac7adfd09b9a2b6bb03a3c2b9ff03938bbce901fbdb899955000501b50153f3d8b32691d6dd16f180eb0bfe9ef510000501b501a2b6fd018bbcff018681e96ce39524a18722e6c915e0d10eaaab07a09b03a5f501fd937fa33ca321ad210c872c001a01b501ca010200000dc302000c8d2bdf098609fcf4d5f99307a8b3b6bf9f03a9d1c7a8b101ffb0f7cbb70185e2e39ba93ce78a988724bdecc1d10c94ceeb9b09efb9e49f09bdfca8c903a593a1b50394d48dc301fcd8add301a5e7ebc3549db9f126a4d4bf16fcb2d90c849ac70784b3f103a4879f018c82b50186c4c36d99a724b38d22e6c915ebbb0eaaab07a3e903a7c701fe917fa33cc121ad210c8d0bc90b8f0983038101e701a5694d372321150f0b07050301130dc2010201b800270101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1423component_01Block38 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1423,1,false⟩],1483,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1423component_01Block29 (.cons rankEight1155Head1423component_01Block25 (.cons rankEight1155Head1423component_01Block22 (.cons rankEight1155Head1423component_01Block23 (.cons rankEight1155Head1423component_01Block24 (.cons rankEight1155Head1423component_01Block33 (.cons rankEight1155Head1423component_01Block32 (.nil))))))))
      19 797 0xe9502000506019301000506018d02010300093001f3020d041e010c37021f0d07080107090e050213000c01011f140185020100000dfb0208000b069c010e8302000bd52baf098615a2a2e7be8d09d5b2ddcae3078bb6a2bfaf039cbbc9eea101f7bdaca8c70181d0f2d2993af69ceb9723adaaf3c10be4b8fbeb09c8ad94af09928ad4f103988f86e5038683c6fb01f4efb7a36fa781ed51cfe7e1258d80cf16a1b3c90bd4c5d705a6b6f9039787af0187d7e50181d5fb699fff238ad522fed11586b309c8dd07829103989f01f4f97aa53aa921ad220bd5019b001901be010e8201020000010700810dfb02000bdb2bb5098615ad9b92e2a309daaf9fe6ed078f8986a0e1039e8fdff7cf01f8bcd394c9018293ca84d73b94c4c7f923bfc2deaf0beac0f4e509cda2fbe10996e4c6ff0399e0fecb0387cc97d501f5edb2ad6fe0a2c351f9e68f25a08bc116aceda70bdac5b905a993f70398d8e101889dcb018298d569d691239cdb22fed115919d09cdd30785df0399f101f5f77aa53ac721ad220bdb01a5001a01b801fa01020000000be72bc1098615c38be9aacf09e4a8a49f810796aecde3c503a1b88c8aab01fabba0eccd018398f8e9d33bd19481bd23e3f2b48b0bf6d0e6d909d78ecac509a098ab9b039d84ee97038addb98901f7e9a8c158000501e40152cde2eb25c6a1a516c3e0e30be6c4fd05aecdf3039bfbc50189a99701839e896ac2b523c0e722fed115a6f109d7bf078cfb039d9501f7f37aa53b8321ad220be741001a01e401e9010100001504052026020a0902032e0101060d06100000000d0a02021815210f0201131d17020e28000a01bf010bf32bcd098615d8fcbff2fb09eea1a8d795079dd495a6a903a4e0b89d8701fcb9eec4d101849ea7cecf3c8de3bb812488a289e70c82e0d8cd09e0fa99a909a9cc8fb703a0a8dde3038deedabd01f9e59ed501a6dabe9b53a1dfc725ecb78916dad49f0bf2c4c10789a2b9039f9ea9018ab4e30184a3bd6baed923e4f322fed115bcc509e1ab06ffdd03a0b901f4a57aa53bbf21ad220bf30bd10b8f0983038101e701a5694d372321150f0b07050301130dd9010101b5001d0101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1423component_01Block39 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1423,1,true⟩,⟨1471,1,true⟩],1531,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 2754 0xde902000bfb2bc3098615c5e88db6ed09e5c6cbf6830797a2d9e7cf03a1eceed28101fadaf5cae70183a9c3d7f93bd8d8f9b723e8b5afa10bf891e58b09d8ab9ccf09afeed29f039db989c5038ffa9bb501f888d2c356000501bf0152d89bc125cb80ef16c6cda90be883f710000501bf019cafcf0189bac50184fcb56bf6f123fcfb22c8bf15cafd0eaaab0798ff03a2d101fb977eb53be722bd220bfb2c001a01bf01e801000905df01d902000c872bcf098615dbb6f6b08109efb09ec4af079ebcfce5ab03a5908a96e501fcd6b9a7a30184ada48ebd3c94caccb3248cace1850c848ef5d709e287ceab09b9a2b6bb03a0d7efb903938bbce901fa81c2ef55000601b501ab96a525f0dbcb16dd9dad0bf3f0f30f000501b5019fcdab018ac4b9018681e96ce39524a18722c8bf15e0d10eaaab07a09b03a5f501fd937eb53ca322bd220c872c001a01b501d80100050dfd01d102000c8d2bd5098609f4a587ebc507a28a8ea49903a6e1d7f99701fdd49b95c10184ef94a9df3cb2c3b5f1249ea8b9f70c8a8dbdfd09e6f5e79909bdfca8c903a2a7a2b30394d48dc301fafdfb854f000601b201d4d3d72683c8f916e8c5af0bf9e7b10f000501b201a19c99018b89b30186c4c36d99a724b38d22c8bf15ebbb0eaaab07a3e903a7c701fe917eb53cc122bd210c8d2c001a01b201d001000604a401912bd9098609f7c8a3b0a907a4bdc4ce8d03a7edb6bae301fea88789d501859b89e6cb3cc6bed1c524aaa5cac30c8e8cc3c109ea94cd8d09c18dc9fd03a3b1c4af0395d9edff01fbd0f5e94b000501b90153f0a7a3269091ed16f08adb0bfde18510000501b901a2a68d018bb7af0186f0ff6dbdb324bf9122c8bf15f2d70eaaab07a69d03a8d301fee57eb53cd522bd210c912c001a01b901cb01000904a401c502000c972bdf098609fcbd8cd7bf07a88ad68cfb03a9bf849d9501ffa5e8f7f30185dcfa81ed3ce4b7bb8324bca1a3b50c948b8be709ef82e5fb09c5e7bc8b03a580f7a90397a2bed901fccdadff4f000601b90199e4d526a2ff9b16fbb2dd0c83d7c30f000501b901a3f4fb018bfca90187b3d96df3c524d19722c8bf15fdc10eaaab07a9eb03aaa501ffe37eb53cf322bd210c972c001a01b901c4010203000702eb01bb02000c9f2be709860a8383c3e18707acf1c2e0e303abd6c1a0ad0280cdc0e09b0186b4e4fbc53d8cadf2ab24d49bc4cd0c9c8996ef09f5c0b1e309cc89fef303a795bba10399adffd101fdf3a3c74f000601b201d18bed26bc9183178abdb50c8bcaeb0f000501b201a688e3018cd8a101888cd16ebbdd24e99f22c8bf168bf90a85b706f4f303acbd20000601b2019b22bd210c9f06001a01b201ba01000602eb01a32beb09860a86a6dfa5eb07afa4f98ad703ace29fe1f90281a1acd4af0186e0dab8b13da0a98dff24e098d5990ca0889cb309f8df97d709cf9ba0a703a89fdd9d039ab3e08d01fec69eab4b000501b90154ecdfb926c8d9f7179282e10c8fc4bf10000501b901a792d7018d869d0188b98d6edfe924f5a322c8bf1693950a88db06f4f303adc920000601b901af22bd210ca306001a01b901b501010000010700810dad02000cab2bf309860a8ced96afb307b48be5debf03aef9dce5910282c984bcd70187b8c5b2893dc89fc5a724f892f6b10ca886a7bb09ff9ce3bf09d5bde38f03aab4a195039cbfa18501ffec93f359000601b201a486d126e1ebdf17a18db90c97b7e70f000501b201a9a6bf018de295018992856fa881258dab22c8bf16a1cd0a8fa306f4f303afe120000601b201d722bd210cab06001a01b201ac01020000000caf2bf709860a9090b1f49707b6bf9c88b303b085bba6dd02839cf0b0eb0187e4baeef53ddc9ae0fb25849086fd0cac85acff0a82bbc9b309d8cf84c303abbec391039dc581c10280bf8ed752000501ac0155bfda9d26eeb4d317a8d2e50c9bb1bb10000501ac01aab0b3018e90910189bec16fcc8d2599af22c8bf16a8e90a92c706f4f303b0ed20000501ac013deb22bd210caf07001a01ac01a701000601ac01bd2c85098607bef39a9b8903b3eec68ca70285c2aa87b10188fe9683ef3ea28a81e125ae8681870cba8280ad0a8de7ae8909e3cbb9b903afa2ba8303a19993930282e1bcb545000601ac01a0bee7279ab3e917c385bf0ca99ba10f000501ac01ae9389018fb183018ada9370cab725c3bd22c8bf16c28b0a9e8506f4f303b4d720000601ac01b122bd200cbd06001a01ac0197010006078901c12c89098607c1a6d0c4fd03b4faa4cdf302869695fbc50189aa8bc0db3eb6859db525ba8391d30cbe8185f10a918693fd09e6dcdaed03b0acdbff03a29ef3cf0283b4b79945000601af01bc92b327a6fcdd17cacaeb0cad94f50f000501af01af9cfd018fdeff018b86cf70eec325cfc122c8bf16c9a70aa1a906f4f303b5e320000601af01c522bd200cc106001a01af0193010100000d8d02000cc72c8f098607c4f3e283eb03b6cbf2b0a5028793f7e9e30189ebfbdbfd3ed3fe86f325cbfeeac50cc3ffce970a95f4aceb09ebb6ccfb03b1fc8ef903a3e7c4a90284b0efaf4f000601af01e5cfe527b9ea8b17d5f2ed0cb38bb30f000501af01b0ebeb0190a3f9018bc9a971a4d525e1c722c8bf16d4910aa69f1a000501af01b501000601af01e322bd200cc706001a01af018c01000501af018b02000cc92c91098607c68dbd98e503b791e1d18b0287bdede3ed018a81f6bab33eddfbd4dd25d1fdb2eb0cc5ff90f90a97c3dfe509ecff9dd503b2c19ff703a4aab4c70284daace149000501a90156f3b9cb27c08ec517d9d5c30cb5889d10000501a901b1b0e50190baf7018bdfc771b6db25e7c922c8bf16d7df0aa7f106f4f303b7fb20000501a9013eed22bd200cc907001a01a9018a010200000d8702000ccd2c95098603b89dc092d7028891d9d881018aadebf79f3ef1f6f0b125ddfac3b70cc9fe96bd0a9ae2c5d909f090bf8903b3cbc1f303a5b095830285ada7c549000601d6018f8d9727ccd7b917e19aef0cb981f10f000501d601b2bad90190e8f3018c8c8371dae725f3cd22c8bf16defb0aab9506f4f303b98720000601d6018122bd1f0ccd06001901d6010d8601020000150249130101020105220401010613010101120000000102010101015f011305061002041302102d000a03f3010cd32c9b098603b9ef8df58902898fbbc69f018aefdc92c13f8fefd9ef25eff69ca90ccffcdee30a9fd0dec709f4eab19703b59af4ed03a6f8e5dd0286a9dfdb40000601a601b8cac927dfc4e717ecc2f10cbef8af0f000601a60189c70191aded018ccedd7290f92685d322c8bf16e9e50ab08b06f4f303bad91f000601a6019f22bd1f0cd306001a01a601ff01000601a601d52c9d098603bab4fd95ef0289b9b1c0a9018b85d6f0f73f99eda7d925f5f4e4cf0cd1fca1c50aa1a091c109f6b381f103b5e085eb03a7bbd5fb0286d39d8d3f000601a001c6b4af27e5e9a117f0a5c70cc0f5990f000501a001b4cec10191c4eb018ce4fb72a2ff268bd522c8bf16edb30ab1dd06f4f303bb9f20000601a001a922bd1f0cd506001a01a001fd01000501a0010cdb2ca30986028ab793aec7018bc7c78c993fb7e691972687f0bdc10cd7fae9eb0aa68eaaaf09fb8cf3ff03b7afb8e503a984a6d50287cfd5a301a4d8c49557eff1e127f8d6cf17fbcdc90cc6ebd706fea9d703b69daf019289e5018da7d572d991269ddb22c8bf16f89d0ab6d306f4f303bcf101f1ab7eb53fc722bd1e0cdb0bbf0b8f0983038101e701a5694d372321150f0b07050301130cf70101019d003f0101000100
      (by decide) ⟨765, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1423component_01Block40 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1423,1,true⟩,⟨1471,2,true⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 130 0xdf50200050601e90100050601d90100050601d30100050601cd0100050601c50100050601bb0100050601b70100050601ad0100050601a901000506019901000506019501000506018d01000506018b010005060187020100000d8102291a01111f2913010304010101020e050200000cff020100000cf902012500450101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1423component_01Block41 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1423,2,true⟩,⟨1471,1,true⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 130 0xdf50200050601e90100050601d90100050601d30100050601cd0100050601c50100050601bb0100050601b70100050601ad0100050601a901000506019901000506019501000506018d01000506018b010005060187020100000d81021502021221230c01170116010a100e050200000cff020100000cf902012500450101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1423component_01Block42 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1423,1,true⟩,⟨1471,1,false⟩],1473,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1423component_01Block39 (.cons rankEight1155Head1423component_01Block40 (.nil)))
      17 1443 0xeb10200050601af0100051f01a90204011603590144031305040348190e050ea7020300000ea51a000506019f010005060197020100000e85020109001b0bf6010bc92b91098614ebdfd893af09bcceb3daa106f99ff2dbe503949a919e8b01f2c2f0deed7f84c79fb339df94dfdd22d2d99feb0bc69ddff909afeaa2e50988d6f0d5038ff8e0f70382f2a5c701effbd3e16d89d4cf4ffec6cb24adf1c515e8aac30bb6d39d0598ebd3038ef3e50184fbf70180d0c768b3db22e6c922c8bf14f0df09bef106faf50394fb01f2fd7aa539ed21ad220bc90196001a01b901af01000505fb01ad02000bcb2b93098614eface9d29d09bea081bcd306fab9cdf0df0394e080bef101f2ece6d8f77f9ac1fde939e992adc722d8d7e8910bc89da2db09b1b9d5df098a9fc1af0390bdf1f50383b595e501f0a591936d9cc1fd508cb0b124b495ff15ec8d990bb8d0870599dec9038fb8df018592f50180e6e568c5e122eccb22c8bf14f4ad09c0c306fc8f0395c101f3a77aa539f721ad220bcb0199001a01d101ac01020000170318181602041101021818140103011016000708dc010ea702000bcf2b97098614f6c78ccff909c1c39d81b706fced849ad30395ebdf80bd01f3c0d2cd8b7fc6b7bad539fd8dc99b22e4d4f8dd0bcc9ca89f09b4d8bbd3098db0e2e30391c893f10384baf6a101f0f88bf76dc29cd950a883fd24c0def315f3d2c50bbcc9db059bc4b50390c2d30185c0f1018193a168e9ed22f8cf22c8bf14fbc909c3e706fec30396cd01f3fb7aa53a8b21ad220bcf019a001a01b601a601000604ab01d12b99098614fa949e8ee709c394eae3e906fe86dfafcd0396b1cea1a301f3eac8c7957fdcb2998b3a878b978522ead3c1830bce9beb8109b6a7eecd098ef9b3bd03928da4ef0384fde6bf01f1a1c9a96dd58a8750b5ede324c783ad15f7b59b0bbec6c5059cb7ab039187cd0185d7ef0181a9bf68fbf322fed122c8bf14ff9709c5b906ffdd03979301f4a57aa53a9521ad220bd10195001a01bb01a30101000001070081000bd52b9d09861581aec18cc309c6b886a8cd0780ba95d9c10397bdace2ef01f4beb4bba9018088a7d5f73a9b86b2d922f6d0d1cf0bd29af0c509b9c6d4c109928ad4f1039397c6eb038683c6fb01f1f4c48d6dfae4e350d1c1af24d3cca115fefac70bc2c099059e9d97039291c1018685eb0181d5fb699fff238ad522c8bf1586b309c8dd07829103989f01f4f97aa53aa921ad220bd501a1001a01ba019d010100000e9502000bdb2ba30986158c95f5c98d09cbacefcfe3078487a798af03998efac5a101f5bc96a9c70180ca97f1993ab8ff9c972388ccaac10bd899b8eb09beb4edaf0996e4c6ff0394e6f9e50387cc97d501f2f0fca36eb3aced50fafee124e6b9cf168aa2c90bc8b6d705a0f5f90393e0af0186cae5018298d569d691239cdb22c8bf15919d09cdd30785df0399f101f5f77aa53ac721ad220bdb01a0001a01b8019401000502f3010be72baf098615a1e4dec2a109d596c29e8f078ba1ca968b039cb2968a8501f7b7da86830181cdf8a7dd3af4f0ef9323acc3dca50be496c9b709c8919f8b09a098ab9b039885dfd9038addb98901f4e9eccf52000501bb0151cdf9c5258c94ab16a0f2cd0bd4a3d310000501bb0196fe8b0187d4d901839e896ac2b523c0e722c8bf15a6f109d7bf078cfb039d9501f7f37eb53b8321ad220be72c001901bb010e83010100000df302000bf32bbb098615b7b3c7bbb509df8094ecbb0792bbed93e7039fd5b1cee901f9b39de2bf0182d1d8dea13bb0e2c28f23d0bb8e890bf093da8309d1edd0e709a9cc8fb7039ba4c5cd038deedabd01f6e2dcfb01a4d8c49552a0f4a925b1ef8716b7c2d10be090cf06fea9d7039a9be70188decd0184a3bd6baed923e4f322c8bf15bcc50eaaab07949703a0b901f9ef7eb53bbf21ad220bf30bbf0b8f0983038101e701a5694d372321150f0b07050301130df2010201bf00210101000100
      (by decide) ⟨736, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1423component_01Block43 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1423,1,true⟩,⟨1459,1,true⟩],1543,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 2758 0xc872bc3098615c4e0d6fa8d09e58984cee30796f5c7d3af03a1d8ac9aa101facecddcc70183a38a9e993bd5e1df9723e6d49fc10bf7c6dfeb09d7eea8af09b9a2b6bb039da4e2e503938bbce901f7fcbba353000601b801d493e125c994cf16c5bfc90be7b9d70f000501b8019c9baf0189b3e5018681e96ce39524a18722a4b315e0d10eaaab07a09b03a5f501fd937db13ca32299220c872c001a01b801e901000604a5018d2bc9098615cfbce6f1cf09e9f8dda881079abef7d0c503a3a89f8dab01fbcbaca1cd0183e4b5d4d33bf3bba6bd23f8bd978b0bfdbf87d909dcd7b7c509bdfca8c9039ef2bd970394d48dc301f8f7f1c151000501bb0152fda5eb25dbeea516d0dbe30beda9fd10000501bb019de8c50189f8970186c4c36d99a724b38d22a4b315ebbb0eaaab07a3e903a7c701fe917db13cc12299220c8d2c001a01bb01e1010005049f01dd02000c912bcd098615d6cfc6ebfb09ed98c38e95079cefecf9a903a4b2ebda8701fc9ec0cfd101848ffda3cf3c87a1d6812484ade6e70c81b9f7cd09dff2eca909c18dc9fd039ffbcee30395d9edff01f9ca95d555000601b20198dcc725e8aa8916d8999f0bf19fc10f000501b2019ef1a9018aa5e30186f0ff6dbdb324bf9122a4b315f2d70eaaab07a69d03a8d301fee57db13cd52299220c912c001a01b201dc0100060cf601972bd3098609f2889be7b307a0b99cf6bf03a682decd9101fd9b9f94d70184d1a8da893ca4fb9da7249696deb10c87b29fbb09e4dbfbbf09c5e7bc8b03a1c9a9950397a2bed901fac5cbf34b000601b201c1eed125fb83df16e3b5b90bf78fe70f000501b201a0bebf018aea950187b3d96df3c524d19722a4b315fdc109feef06edd703aaa520000501b2013cf32299210c9707001a01b201d501000605d2019f2bdb098609f8c7e7b3db07a59b87c88703a897f7e6c901fec1c7f0df0185a8b7f8813cccc7fcaf24adf7fde90c8fa7ffa309eb92e58709cc89fef303a3dbccad0399adffd101fbea949b4b000501b50153f8dc892693fba716f2b0b10bfefaef10000501b501a2d087018bc5ad01888cd16ebbdd24e99f22a4b3168bf90a85b706edd703acbd20000601b5019b2299210c9f06001a01b501cb0100050e9001c702000ca32bdf098609fbe7cd99ef07a7cbfcf0eb03a9a2c4b3a501ff94dc9ee30185d3ffc6fd3ce0aeabf324b9e8cdc50c93a2ef9709eeae99eb09cf9ba0a703a4e4ddf9039ab3e08d01fcbcb8af4f000601b5019492e526a0b78b16f9eded0c82f0b30f000501b501a3d8eb018bf2f90188b98d6edfe924f5a322a4b31693950a88db06edd703adc920000601b501af2299210ca306001a01b501c601000507ae01bd02000cab2be709860a82a798e69707acade7c2b303abb7ddccdd0280bb84faeb0186ab8ee4f53d87fb8afb24d1c9ecfd0c9b98ceff09f4e583b309d5bde38f03a6f78191039cbfa18501fde180d74f000601b601cb809d26b9aed31788e8e50c8adbbb0f000501b601a5eab3018cce91018992856fa881258dab22a4b316a1cd0a8fa306edd703afe120000601b601d72299210cab06001a01b601bc010203000604c601000caf2beb09860a85c6feccab07aededceb9703acc2aa99b902818e99a8ef0186d6d6b3f13d9be1babf24ddbabcd90c9f93bef309f880b89709d8cf84c303a88092dd039dc581c101feb3a4eb4d000501ac0154e6b6f926c5eab71790a6a10c8ed0ff10000501ac01a6f397018cfbdd0189bec16fcc8d2599af22a4b316a8e90a92c706edd703b0ed20000501ac013deb2299210caf07001a01ac01b7010006079e01bd2bf9098607b789f7b9f503b0a7b6a5fb0283b1a0c9fd0187ef9188a33de187e0ed258784d3db0cad81c6c90a83a0b0f509e3cbb9b903abe090a703a19993930280d3a3b145000601e401c6b6bb26f1bbd517aabdb30c9cacad0f000501e401aad1f5018e9ba7018ada9370cab725c3bd22a4b316c28b0a9e8506edd703b4d720000601e401b12299200cbd06001a01e401a7010100001f01011b0f0602011811030103180c0c0f040501140000002001010119060c1e0a060102010201012b18010202011634000a0ada010cc12bfd098607b9baece2d903b1b282f2d7028484b4f88101889ad8d79f3df4ee90b12592f5a3b70cb0fcb6bd0a86bbe5d909e6dcdaed03ace9a1f303a29ef3cf0281a5c7c546000501b30155e1ed9726fdf7b917b1faef0ca0a1f110000501b301abdad9018ec8f3018b86cf70eec325cfc122a4b316c9a70aa1a906edd703b5e320000601b301c52299200cc106001a01b301a301010000010700810d9d02000cc72c83098607bd849cdfef03b381f5e5e102858193bd870188dc848dd93e92c7d7d725a4de9b810cb6f4deab0a8ba4f4ef09ebb6ccfb03aeb6fca503a3e7c4a90282a0fde353000601af018affa12790d18f17bd97890ca692970f000601af01a7ef018f8da5018bc9a971a4d525e1c722a4b316d4910aa69f19000501af01b501000601af01e32299200cc706001a01af019c010200000d9b02000cc92c85098607be9cd7b4a103b3c79c8c8f0285aaddd4890188f1e7f5973e9cbaefb925aad6c2ef0cb8f296a50a8cf2cfa109ecff9dd503aefbc58b03a4aab4c70282ca8fed4f000601ac0198dacf2796ef8117c0f5e70ca88cf90f000501ac01adeca1018fa48b018bdfc771b6db25e7c922a4b316d7df0aa7f106edd703b7fb20000501ac013eed2299200cc907001a01ac019a01000506c5010ccd2c89098607c0cdccdd8503b4d1e8d8eb0285fdf2828d01899dafc4933eb0a19efd25b6c792cb0cbced86990a908e848509f090bf8903b084d6d703a5b0958302839cb48146000601ac01b491ab27a3aae517c8b3a30cac82bd0f000501ac01aef585018fd1d7018c8c8371dae725f3cd22a4b316defb0aab9506edd703b98720000601ac01812299200ccd06001a01ac019501000601ac01d32c8f098607c496fcda9b03b6a1dbcbf50286fad0c7930189dedafacd3ecdfae6a325c8b08a950cc2e5ae870a94f7939b09f4eab19703b1d2b18903a6f8e5dd028497ea9f45000601a601dda3b527b684bb17d3cfbd0cb1f2e30f000501a601b0c29b01909689018ccedd7290f92685d322a4b316e9e50ab08b06edd703bad920000601a6019f2299200cd306001a01a6018f01010000000cd52c91098603b6e781f2a30287a49ade950189f4bee28b3ed7edfe8525cea8b2830cc4e2e6810a96c4edcd09f6b381f103b296f9ef03a7bbd5fb0284c0fca946000501a90156eafee327bca2ad17d7ae9b0cb3edc510000501a901b186cd0190acef018ce4fb72a2ff268bd522a4b316edb30ab1dd06edd703bb9f20000601a901a922991f0cd506001a01a9018d010100000d8702000cdb2c97098603b8b6f4e5ad0288a0f9a39b018ab5ea98c53ef5c7c5ab25e091a9cd0ccadb8def0a9badfce309fb8cf3ff03b3e4d4a103a984a6d50285bcb2c701a3acc891579490ed27cefc8317e2cab50cb9ddeb06f783eb03b2d3e30190f1a1018da7d572d991269ddb22a4b316f89d0ab6d306edd703bcf101830006019e01c722991f0cdb060019019e010d86010200000cfd02000ce52ca109860289f0ec96a5018ba2dd9dfb3fa787bc9525fdeaf0f30cd4cea5d10aa3b2c0dd0a82f887c103b6bbc09f03abd2d7eb02878a8cf977cab4b74c9daa9927ee91bd14e58bc10af1f3df05d8f09b02fc93f70191e39f73b3af26bbe522a4b3178aa30abeed06edd703bfcf01efaf7db13ff922991d0ce50bb30b8f0983038101e701a5694d372321150f0b07050301130cfc010201a2003f0101000100
      (by decide) ⟨771, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1423component_01Block44 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1423,1,true⟩,⟨1459,2,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 134 0xdfb0200050601eb0100050601e30100050601df0100050601d70100050601cd0100050601c70100050601bf0100050601b90100050601a90100052001a502080501180111072e0118110806030602070112050200000d9d1b000506019b01000506019701000506019101000506018f020100000d89020100000cfd02010f00450101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1423component_01Block45 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1423,1,true⟩,⟨1459,1,true⟩],1461,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1423component_01Block43 (.nil))
      20 1747 0xed302000bbf2afb0986229c99a7cac314c48f97dff509aaccdc9ffb06ec8587f5a7038e99c9b5a901eef5df9fff7d938190e138f1af87cf2290e984c90bb0a381c3099e80f2a70980ebdd93038a80a68d0380a3f4b101ecb3b0bb6bbaa1d54ee6bae923e8e0c715beed910ba0f68f058efbc10388fda70182ff8d7fe1b167d9bd22c8bf22a4b314ded909b6d706f4f303929d01f1ab7aa539bb21ad230bbf019f001a01b901d201000505e201c302000bc92b85098614d5fe87d1e309b2dc9adfad06f1ffad9ba10390f488f58f01f0c5d293897dfff4969739a2eefeb922aec2cbef0bba9699a509a685b6a10988d6f0d5038cd7928b0382f2a5c701ee818aed6c97e2834fab83cf2487f68115d1c6e70baadbf90593b5b7038bd3a10183f18b0180d0c768b3db22e6c922a4b314f0df09bef106faf50394fb01f2fd7aa539ed21ad220bc90199001a01b601c201020000000bcb2b87098614d9c7b7cef909b4ac8dd2b706f397e7efd30391b9af9bbd01f0ef9caa8b7e95d7fdd539ace2969b22b4baf3dd0bbc93d19f09a7d390d3098a9fc1af038d9bdaf10383b595e501eeaa9cf76caabbd94fb8defd248e93f315d5a5c50bacd6db0594a7b5038c97d3018487f10180e6e568c5e122eccb22a4b314f4ad09c0c306fc8f0395c101f3a77aa539f721ad220bcb019c001a01b601bf010006069a01cf2b8b098614e0da97c9a509b7cbf3b8cb06f5c8dd98b70392c3fbe89901f1c2b0d88f7ec19fccd139c0c8c5df22c0abc3b90bc08ec19309aaeec5b7098db0e2e3038ea4ecbd0384baf6a101eefcc18b6ccfef854fd495d9249acfd715dce3810bb0cc9f05968bb1038da0b70184b5bd018193a168e9ed22f8cf22a4b314fbc909c3e706fec30396cd01f3fb7db13a8b21ad220bcf0195001a01bd01b9010103000607d7010eb702000bd12b8d098614e4a3c7c6bb09b99be6abd506f6e197ece9039389a28ec701f1ebfaef917ed783b48f39cabbddc122c6a3eba70bc28bf98d09acbc9fe9098ef9b3bd038ee9b5a30384fde6bf01efa5d3956ce2c8db4fe1f18724a0edc915e0c1df0bb2c7810596fdaf038de4e90184cca30181a9bf68fbf322fed122a4b314ff9709c5b906ffdd03979301f4a57db13a9521ad220bd1019a001a01b901b6010200000eb102000bd52b91098614ebb6a7c0e709bcbbcc91e906f9928d95cd039493eedba301f2bf8f9d957f82cb838b39dea28d8522d294bb830bc686e98109afd7d4cd09928ad4f1038ff2c6ef038683c6fb01eff7f7a96d87fc874ffda7e324ada9ad15e7ff9b0bb6bcc50598e1ab038eedcd0184f9ef0181d5fb699fff238ad522a4b31586b309c8dd07829103989f01f4f97db13aa921ad220bd5019f001a01ee01b001020000110301030101130415041602090604020201300b06040301180000001a0a1815031814020101170f0602150103021234000a05ec010bdb2b97098614f692b7b8a909c1aba4eb8706fcdbbd92e30395e3e1cead01f3bbede29b7fc3f6b9c539fbfbd4ab22e3fdb2cd0bcbff90ef09b4c0e3e30996e4c6ff0391c0a1a10387cc97d501f0f3adc76dc0898950a6b9ed24c0838315f39bb50bbcaceb059bb7a50390bae30185bea1018298d569d691239cdb22a4b315919d09cdd30785df0399f101f5f77db13ac721ad220bdb0196001a01b801a701000504af010be72ba30986158bcad7a7ad09cb8ad69dc30783ee9d8d8f039983c7b4c101f5b5aaeca70180c6cda6b93ab7aee2f72387cfa1e10bd7efe0cb09be93828f09a098ab9b0394dbd685038addb98901f2ea9a8352000501bb0150f8de8124e5b6af1689d3e90bc88db710000501bb0193d58f0186c78501839e896ac2b523c0e722a4b315a6f109d7bf078cfb039d9501f7f37db13b832299220be72c001a01bb0195010100000e8502000bf32baf098615a182f796b109d4ea87cfff078b80fd87bb039ca3ad9ad501f7aee7f6b30181c9a493ad3af2e1f1c323aba190f50be3e0b0a709c7e5a0bb09a9cc8fb70397f78ae9038deedabd01f4e186bf5b000501bc0151cb8295258ae9db16a08c9d0bd3ee8310000501bc0196efbb0187cfe90184a3bd6baed923e4f322a4b315bcc50eaaab07949703a0b901f9ef7db13bbf2299220bf32c001901bc010e840102000001070081000bfb2bb7098615afa8b78b8909dba9d39ca7078fe2e7d983039eb8c6b48d01f8d590d2bb0182a0b3b1a53b9aaed0cb23c382b0ad0bebd6908f09ce9c8a8309afeed29f039a89ae81038ffa9bb501f685cee701a3acc8915281efcd25a3e1a316af87950bdbd98b06f783eb039981830188ab810184fcb56bf6f123fcfb22a4b315cafd0eaaab0798ff03a2d101fb977db13be72299220bfb0bb30b8f0983038101e701a5694d372321150f0b07050301130df9010101c000270101000100
      (by decide) ⟨730, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1423component_01Block46 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1423,2,true⟩,⟨1459,1,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 136 0xdfb0200050601eb0100050601e30100050601df0100050601d70100050601cd0100050601c70100050601bf0100050601b90100050601a90100052201a5020d0404031305182305010301010101041317011a14050200000d9d1d000506019b01000506019701000506019101000506018f020100000d89020100000cfd02010f00450101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1423component_01Block47 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1423,1,false⟩,⟨1459,1,false⟩],1461,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1423component_01Block45 (.cons rankEight1155Head1423component_01Block44 (.cons rankEight1155Head1423component_01Block46 (.nil))))
      20 140 0x19018101b9010005018e0101290612046341040310070210050eb7020312000b6c01120713050b0b021001030a00056301010313030400326c010ed50200050601c50100050601c10100050601bb0100050601b70100050601b10100052201a9020200050f012e100a30130203020a07020101010114050200000e97020100000e8702011e00250101000100
      (by decide) ⟨730, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1423component_01Block48 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1423,1,true⟩,⟨1453,1,true⟩],1559,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      27 2341 0x1070081000c972bcd098609ecede3afad079cd0c0aba103a4a4cbe58f01fc95faa38901848bc086973c859d8eb9248391bbef0c8185e9a509dfc8c6a109c5e7bc8b039fedc28b0397a2bed901f9c1daed51000601ea0195f3cf25e7868116d7b6e70bf0ebf90f000501ea019ee3a1018aa18b0187b3d96df3c524d1972292ad15fdc109feef06ea8903aaa520000501ea013cf32287210c9707001a01ea01dd0101000013040101014d050106040219160f0204051600050bea010a060302010110170a18110102010101012f0b06030203011819000b0391019f2bd5098609f3a9f99d8507a1afe9fbd903a6b8d389d701fdbbcbb9810184e2a1b69f3cacd581b1249ae69ab70c88f7b3bd09e5fbfed909cc89fef303a1fed4f30399adffd101fae5ccc54b000601b501ccc49725fff0b916e6a9ef0bf8d2f10f000501b501a0f3d9018afbf301888cd16ebbdd24e99f2292ad168bf90a85b706ea8903acbd20000601b5019b2287210c9f06001a01b501d3010005039101cf02000ca32bd9098609f6c88493f107a3dfbee3f503a7c2d6dbfb01fe8eb483fd01858dd28ea33cc0b0faed24a6d0c9db0c8cf098c909e995daf509cf9ba0a703a3879ea7039ab3e08d01fbb7c5b14f000501dc0153e7ecbb268ca5d516ede3b30bfcc6ad10000501dc01a1fbf5018ba9a70188b98d6edfe924f5a32292ad1693950a88db06ea8903adc920000601dc01af2287210ca306001a01dc01ce010200000c010202321861182606030118010e000000171f1816150401170113031203060e26000b08d301ab2be1098609fd849a81c907a8bee8b4ad03a9d6de80c301ffb48599f50185e4b3beab3ce7e8ede524bea5a8a30c94e1e2e109efc993ad09d5bde38f03a598b18f039cbfa18501fcdbb7894b000601b5019ebd8326a5908d16fcd6bb0c84ada50f000501b501a48cad018c848f018992856fa881258dab2292ad16a1cd0a8fa306ea8903afe120000601b501d72287210cab06001a01b501c5010005048d01c102000caf2be509860a80a2a4f8b507aaeebd9cc903aae0e1d2e7028086ede4f101868fe496af3cfbc4e7a124ca8fd7c70c98dac7ed09f2e2efc909d8cf84c303a6a0fac3039dc581c101fdadaff54f000501ac0154b9e5a726b1c5a917848fff0c88a0e110000501ac01a594c9018cb1c30189bec16fcc8d2599af2292ad16a8e90a92c706ea8903b0ed20000501ac013deb2287210caf07001a01ac01c00100050cb6010cbd2bf3098607b395a689ab03aec3eeb2e50282a8dbeba30187a7cecabd3dc0c6d0b324f3c3fd850ca6c1a9d709fdfcf2ab09e3cbb9b903a9fefbb903a199939301ffcc96ef46000601ac0199b2a526dcffcb179e99ad0c95f4f30f000501ac01a8f1ab018dd0b9018ada9370cab725c3bd2292ad16c28b0a9e8506ea8903b4d720000601ac01b12287200cbd06001a01ac01af01000605ec01c12bf7098607b5c4faf1c703afcdf285890282fbc4b69f0187d2ffa2c13dd4a2c9ef24ffaeaca90caaba8ee30a8196cec709e6dcdaed03ab87c4ed03a29ef3cf02809e8fdb45000601af01b4dac926e9b4e717a5d2f10c99e8af0f000501af01a9f9c7018dfded018b86cf70eec325cfc12292ad16c9a70aa1a906ea8903b5e320000601af01c52287200cc106001a01af01ab010005079801a502000cc72bfd098607b98cba8df103b19cf7c0bf0283f7e1a6d901889488a6c73df1ecc08925918df39f0cb0afa6b50a85fd98f109ebb6ccfb03acd4b2fb03a3e7c4a902819984fd49000601b301ddd6ff26fc84d117b0e9970c9fd5c90f000501b301abc5f1018ec1fb018bc9a971a4d525e1c72292ad16d4910aa69f1a000501b301b501000601b301e32287200cc706001a01b301a4010009078d01a302000cc92bff098607baa4a4c1ff03b1e1f9a9d10284a195cc970188a9e0d2c93dfbdabce72597838af10cb2abd8fb0a87ca86ff09ecff9dd503ad98d7d503a4aab4c70281c281b349000501de0155ebab9127829f9f17b4c5f90ca1cfa710000501de01ac89ff018ed8d5018bdfc771b6db25e7c92292ad16d7df0aa7f106ea8903b7fb20000501de013eed2287200cc907001a01de01a2010200000230020d090201601529070201060708030112000000060301010123070579100719180d03030402122e000a06d1010ccd2c83098607bcd3f9aa9b03b2ebfcfbf50284f3fe97930188d591aacd3e8fb6b6a325a2edba950cb6a4be870a8ae3e39b09f090bf8903aea1a18903a5b09583028293fa9f46000601ac0186d3b5278ed4bb17bbffbd0ca5c2e30f000501ac01ad929b018f8689018c8c8371dae725f3cd2292ad16defb0aab9506ea8903b98720000601ac01812287200ccd06001a01ac019d01000601ac01d32c89098607c09bb8c6c503b4bb82b7ab0285f09b87cd0189969aaed33ead80acbd25b4cd818b0cbc99d5d90a8fcaadc509f4eab19703afee8f9703a6f8e5dd02838eefc145000601ac01afcfeb27a1a4a517c795e30cabaffd0f000501ac01aedec5018fca97018ccedd7290f92685d32292ad16e9e50ab08b06ea8903bad920000601ac019f2287200cd306001a01ac019701010000000cd52c8b098607c1b3a2fad303b58084a0bd028699cfad8b0189abf2dad53eb6eea99b25bac298dd0cbe96889f0a91979bd309f6b381f103b0b2b3f103a7bbd5fb0283b7ebf701a2d6ca8f56bda3fd27a7bef317caf2c50cada9db06f3b0f503afa2d3018fe0f1018ce4fb72a2ff268bd52292ad16edb30ab1dd06ea8903bb9f0186000601a401a92287200cd506001a01a40195010100000d8f02000cdb2c91098603b6cf89dbf3028795ec9dc50189ecfbdedb3ed4b89fb525cca1dfd30cc48b9ff10a95fde5fd09fb8cf3ff03b1ffa1ff03a984a6d50284b2e19976aeac974d000501a201ba8edd03000901a201d1b8fb03000501a20190a4ff72d991269ddb2292ad16f89d0ab6d306ea8903bcf118000601a201c722871e0cdb06001a01a2018e01020000010700810d8502000ce52c9b09860288e4f1d8fb018ad9b5bae53f85de8f8b25e9ebd5ed0ccdf99ccf0a9dfe8cc30a82f887c103b4d4d9c103abd2d7eb0285ffcfa7778bbba94bf59a8727d993e314da92df0aec968105d5f0c502facbe9019196c173b3af26bbe52292ad178aa30abeed06ea8903bfcf01eeb17cef3ff922871d0ce50bad0b8f0983038101e701a5694d372321150f0b07050301130d84010201a500330101000100
      (by decide) ⟨779, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1423component_01Block49 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1423,1,true⟩,⟨1453,2,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 174 0xe850200050601f50100050601ed0100050601e70100050601df0100052001d5020b020d1701182c02010111020401180d0b1300072001d10100052001c7020f02030101013d1708020201150c08041b01121500053a01c10100050601b10100050601ad0100050601a50100050601a301000522019f02110102020318180810040506023202030d04070114050200000d991d0005060197010005060191020100000d8502010900450101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1423component_01Block50 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1423,1,true⟩,⟨1453,1,true⟩],1455,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1423component_01Block48 (.nil))
      28 2397 0xef102000bb32ae9098621e6ccd7f4f914a3fae7f9af099bfdd294a106e1a8f7fde50389a9f0dc8b01ebffc3d0ed7bcefeedb33898a2b1dd21dbae9deb0b9eba89f9098fc5c4e508f7b7f8f703859796f702fd92d2fd01e9c18de16a91facf4deb84cb23b0d3c5159d98c30b8fa59d0586f9d3038495e50181b1f77edbfd66ed9922a4b32292ad14c98509aceb06edd7038ef901efaf7aa538ff21ad230bb3019f001a01be01f001000501be01dd02000bbf2af50986228a97d0909d14b9a7e3a3ab09a5d7f2f8e506e8b7f6b6b9038cc7fbd2f701edf7fdb1e17cd190f5bf38d3b69e9121feedabd70baaa4b99d099992d9b90980ebdd930388b0f3930380a3f4b101ebb6f8a56b81d9cb4ebcfdb723d5f39915b3c58f0b9affd1058ca2df0387aeb90182ba937fe1b167d9bd22c8bf2292ad14ded909b6d706f4f303929d01f1ab7aa539bb21ad230bbf019e001a01b901dc010200000ecd02000bc92aff098614cb8d9fb0fd09ade38ea1f306eeaf8abaff038fa184e0d101efc782ed977dbdcad1c93984dc8de7229cb7a1f10bb492b5fb09a192ffff0988d6f0d5038b86aad50382f2a5c701ed83e6b36bdee8dd4f81a29123f4f89f15c694f90ba4e0a70590daa9038a82ff0183abd50180d0c768b3db22e6c92292ad14f0df09bef106faf50394fb01f2fd7cef39ed21ad220bc9019f001a01ba01cc0102000001070081000bcb2b81098614ced4decda709afb293dda906efc6f4ef8d038fe686c9e301eff0b792d57dd3a2fdcb398eca8ac522a2acb9c30bb68ee8c109a2dfee8d098a9fc1af038bcacfaf0383b595e501edace2e96bf1b8c74f8ef6a323fb92ed15c9f1db0ba6da850591cbeb038ac78d0183c2af0180e6e568c5e122eccb2292ad14f4ad09c0c306fc8f0395c101f3a77cef39f721ad220bcb01a0001a01b601c90100050ed6010bcf2b85098614d5e3dd85fb09b2d09ed49506f1f6c9d7a90390f08a9c8701f0c39fddd17dfed3d5cf39a2a6848122ae96e8e70bba87cdcd09a5f9caa9098db0e2e3038cd398e30384baf6a101edfedbd56c96d89b4faa9ec72487c88915d1ab9f0baacdc10593aeef038bcfa90183efe3018193a168e9ed22f8cf2292ad14fbc909c3e706fec30396cd01f3fb7cef3a8b21ad220bcf0196001a01b901c301000502ef01c102000bd12b87098614d9ab9ca2a509b49fa48fcb06f38eb48bb70391b58c859901f0ecd4838f7e94ac81d139ac9480df22b48c80b90bbc84809309a7c6b8b7098ef9b3bd038d97bdbd0384fde6bf01eea7d88b6ca9a8854fb7f2d9248de2d715d588810bacc79f0594a0b1038c93b7018486bd0181a9bf68fbf322fed12292ad14ff9709c5b906ffdd03979301f4a57cef3a9521ad220bd10199001a01b601c001000604c601d52b8b098614e0ba9adaf909b7bdaf86b706f5be88f3d30392bf8fd7bd01f1bfbcce8b7ebfdcd9d539bfeffa9b22bff6afdd0bbffce59f09aae094d309928ad4f1038ea086f1038683c6fb01eef9d0f76ccec7d94fd39afd249a97f315dcc1c50bb0badb059683b5038d9bd30184b3f10181d5fb699fff238ad52292ad1586b309c8dd07829103989f01f4f97cef3aa921ad220bd50195001a01b901b901000504c801b102000bdb2b91098614eb90d8aff709bcaabfb8d906f985c88ffd03948e9592f301f2bbd9bec57f80e5dddb39ddb9f0b522d1d5f6d30bc5f1fcf109afc6defd0996e4c6ff038fecf4ff0387cc97d501eff4c6996d86b7974ffc97b324ace7dd15e7d7eb0bb6a7f50598d7fb038ee7fd0184f7ff018298d569d691239cdb2292ad15919d09cdd30785df0399f101f5f77cef3ac72287220bdb0199001a01d701b001020000190216100d180902040202020101011816021405141a000708e1010e9f02000be72b9d09861580bdd3d9f309c684e09d9d078094c6c8d10397aca089df01f4b4939fb9018082f7e5e73a98cddce922f59584bf0bd1dcac9509b993f3d109a098ab9b039386d19b038addb98901f1eab0dd56000501b80150ce909f24d287b115fe84b70bc282a910000501b8019280d10186809b01839e896ac2b523c0e72292ad15a6f109d7bf078cfb039d9501f7f37cef3b832287220be72c001a01b8019e01000505e9010bf32ba909861595eacf83ef09cfdf8181e10787a3c581a5039acaab80cb01f6accd80ad01818589edf33ad3e1c99d2398d492ab0bddc6dbb909c2e188a509a9cc8fb70396a0adb7038deedabd01f3e09ba152000601bb01a0898b24f7a7851694b1830bcddcdd0f000501bb019599a5018788b70184a3bd6baed923e4f32292ad15bcc50eaaab07949703a0b901f9ef7cef3bbf2287220bf32c001a01bb018d010100000e8302000bfb2bb1098615a488cbf59709d69b96efb9078c82eed1dd039cdeb2a59301f7d29e96a50181dbeb9dfb3afb99bc9523b0a8f0f30be5b8a5d109c994c0dd09afeed29f0398b1c09f038ffa9bb501f5848cf95b000501bb0151d6d9d3259091bd16a3a48b0bd5c3d510000501bb0197a9dd0187e39f0184fcb56bf6f123fcfb2292ad15cafd0eaaab0798ff03a2d101fb977cef3be72287220bfb2c001901bb010e8202000501bb01f302000c872bbd098615b9b5c79f9309dff5b7d3fd079391ed8ab1039ffcbd9bff01f9cad7f7990182ddfda6873bb6ada8c923d3e7fedf0bf1a2d4f509d2e1d5b109b9a2b6bb039bcb9cbb03938bbce901f6f9f7bd55000601bb01a8d2bf25b5b19116b9d0d70be19e890f000501bb019ac2b10188ebbb018681e96ce39524a1872292ad15e0d10eaaab07a09b03a5f501fd937cef3ca32287220c872c001a01bb01f2010200000deb02000c8d2bc3098615c48c84f49109e4e2c8869f0796d9aca6db03a1cbc2d7b501fac6f4e7d301839f86aa8d3bd3f79ee323e5c7c5d50bf797ecc709d7c89fdb09bdfca8c9039d988ac90394d48dc301f7f4ecdf5b000601b801d1cef525c880fb16c4e6fd0be78ba30f000501b8019c8edb0189afc90186c4c36d99a724b38d2292ad15ebbb09f6d506ea8903a7c720000601b801c12287220c8d06001a01b801ea01020000000c912bc7098615cb9b83ace509e880d2fd8b079989818ef703a2d5c6a9d901fb99ddb2cf0183cab782913be7d3989f23f1b1f4f90bfb90d1d309dae1fbf709c18dc9fd039ea0d3fd0395d9edff01f8c6e5cb01a2d6ca8f52ecf79925d4b69716cca0c10beafedf06f3b0f5039d96f70189dcfd0186f0ff6dbdb324bf912292ad15f2d709f9f906ea8903a8d301eeb17cef3cd52287220c910bad0b8f0983038101e701a5694d372321150f0b07050301130de5010101bb00370101000100
      (by decide) ⟨727, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1423component_01Block51 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1423,2,true⟩,⟨1453,1,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 166 0xe850200050601f50100050601ed0100050601e70100050601df0100051c01d50219020215361106011804130109100e1100052001d10100052001c7020407182b05110302010118150212051100093801c10100050601b10100050601ad0100050601a70100050601a301000520019f020606250b010c23012504100205040201010112050200000d991b0005060197010005060191020100000d8502010900450101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1423component_01Block52 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1423,1,true⟩,⟨1453,1,false⟩],1455,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1423component_01Block50 (.cons rankEight1155Head1423component_01Block49 (.nil)))
      21 89 0xef30200050601df0100050601cf0100050601cb0100050601c50100050601c10100050601bb0100050601b3020100000ea10215080402201114190101011206160101180112050e9f020300000e8f02012600270101000100
      (by decide) ⟨727, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1423component_01Block53 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1423,1,false⟩],1455,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1423component_01Block47 (.cons rankEight1155Head1423component_01Block38 (.cons rankEight1155Head1423component_01Block37 (.cons rankEight1155Head1423component_01Block36 (.cons rankEight1155Head1423component_01Block42 (.cons rankEight1155Head1423component_01Block41 (.nil)))))))
      19 106 0xeb10200050601af0100052501a902190207110f0a230202020202031828040201010114050ea7020300000ea502012200092c019701000526018501001e3e010e9f020005060199010005060195010005060191020100000e87020100000df702010f00230101000100
      (by decide) ⟨727, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1423component_01Block54 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1423,1,true⟩,⟨1451,1,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 2876 0xbfb2baf098615a0a8d2edf109d4c182e0bf078ae2f0f9fb039c95d6a09501f7a6cdacf30181c4fdeced3af0e7e08323aa8b86b50be3aeace709c7bcd2fb09afeed29f0397e9c6a9038ffa9bb501f4d8f6ff53000501b80151c8a7d52589cc9b169faddd0bd3bcc310000501b80196e1fb0187cba90184fcb56bf6f123fcfb228cab15cafd0eaaab0798ff03a2d101fb977cd93be72281220bfb2c001901b8010e8502000601b801872bbb098615b5d1ecd69509de99c8d5db0791f0cef287039fb3989cc901f99edbaadf0182c6f8fe813babf196af23cdc3f3e90bef96d1a309d1888f8709b9a2b6bb039b82daad03938bbce901f6ceb69b51000601b8019a928925aee5a716b5d6b10bdf94ef0f000501b80199fa870188d3ad018681e96ce39524a187228cab15e0d10eaaab07a09b03a5f501fd937cd93ca32281220c872c001a01b801f50100060795018d2bc1098615c0a6b9caa709e385ebd0a90795b7bdee8d03a181f99ae301fa9ae2a9d5018387f6c6cb3bc9b5f1c523dfa0aac30bf58ae3c109d5eded8d09bdfca8c9039ccfa4af0394d48dc301f7c995e951000601bb01c387a325c1b1ed16c0eadb0be581850f000501bb019bc68d018997af0186c4c36d99a724b38d228cab15ebbb09f6d506e8ef03a7c720000601bb01c12281220c8d06001a01bb01ed01000508c101e902000c912bc5098615c7b497c2b309e6a3adccdd0797e6dd969103a28be4c49f01faedbca8f90183b39fcca73bdd8eaea923eb88ceff0bf982efd509d987819109c18dc9fd039dd7d5db0395d9edff01f89b809d55000501bb0152deaadf25cde4f116c8a2f70be8f3e910000501bb019cce910189c4db0186f0ff6dbdb324bf91228cab15f2d709f9f906e8ef03a8d320000601bb01d52281220c9106001a01bb01e801000501bb01e102000c972bcb098615d288e4b6c509eb8fd0c7ab079badcc929703a3dac5c2b901fbe9c3a7ef0183f49d94f13bfad389bf23fce585d90bfef781f309ddecdf9709c5e7bc8b039fa49fdd0397a2bed901f995dfeb55000601b501879ff925e0b1b716d3b7a10beedfff0f000501b5019e9a97018a88dd0187b3d96df3c524d197228cab15fdc109feef06e8ef03aaa520000501b5013cf32281220c9707001a01b501e001000506fa01d702000c9f2bd3098609f1cad4c09307a08c8ae29f03a5ee9c95b101fd8ef7a6b70184caefa0a93ca28483872494b5ced10c86e79a9b09e49f879f09cc89fef303a1b582b50399adffd101fab9b4d34f000601b201bde6f125f997bf16e2a7d90bf6c5c70f000501b201a0aa9f018ae3b501888cd16ebbdd24e99f228cab168bf90a85b706e8ef03acbd20000601b2019b2281210c9f06001a01b201d601000606f401a32bd7098609f4e896bcc707a2bbaa8aa303a6f887beed01fde1d1a5db0184f698a6853cb5dcbfeb24a09df38d0c8adfa6af09e7b89ba309cf9ba0a703a2bdb3e1039ab3e08d01fb8b9f874b000501b20153d98aad2685cac316e9dff50bfab8ab10000501b201a1b2a3018b90e10188b98d6edfe924f5a3228cab1693950a88db06e8ef03adc920000601b201af2281210ca306001a01b201d101000601b201ab2bdf098609fba39ab5af07a799e8daab03a98bde91e501ff8785a4a30185cceab1bd3cdd8db9b324b7eebc850c92cfbed709edeac3ab09d5bde38f03a4ce96b9039cbfa18501fcaef3ef4b000601b2018fd1a5269eb0cb16f8d0ad0c829df30f000501b201a3c2ab018bebb9018992856fa881258dab228cab16a1cd0a8fa306e8ef03afe120000601b201d72281210cab06001a01b201c701000605bc01af2be3098609fec0dcb1e307a9c98882af03aa95c9bba101ffd9dfa3c70185f893b7993cf0e5f69724c3d6e0c10c96c7caeb09f183d7af09d8cf84c303a5d6c7e5039dc581c101fd80dea34b000501af0154aaf4e126aae3cf178088c90c8690d710000501af01a4caaf018c98e50189bec16fcc8d2599af228cab16a8e90a92c706e8ef03b0ed20000501af013deb2281210caf07001a01af01c30100050ae501b302000cbd2bf1098607b1eeb5cebd03adf8818cb30281fb9aa18501878fe38b9b3db5dbcaf524ed83e0930ca4abf5b109fc9bddbd09e3cbb9b903a9b3f4bf03a199939301ff9f92d949000601af018ab0f326d6969d179a8dab0c93e2b50f000501af01a8a6bd018db7bf018ada9370cab725c3bd228cab16c28b0a9e8506e8ef03b4d720000601af01b12281200cbd06001a01af01b201000505ba01af02000cc12bf5098607b49dd4f6c103af81ecb5ef0282cdf4a0a90187bb8c90f73dc9b487d924f8ec84cf0ca8a481c509ffb4f1c109e6dcdaed03aabca5eb03a29ef3cf01fff0fd8d49000601ac01a5d4af26e2c9a117a1c5c70c97d5990f000501ac01a9aec1018de4eb018b86cf70eec325cfc1228cab16c9a70aa1a906e8ef03b5e320000601ac01c52281200cc106001a01ac01ae01000605ba01c72bfb098607b7e4c3f2c703b0d0cdb4890283c9fb9f9f0187fc89d9c13de6f8e2ef258ac8bba90cae9893e30a849acfc709ebb6ccfb03ac88efed03a3e7c4a90280ebdcdb45000601ac01cec9c926f595e717acd9f10c9dc1af0f000501ac01aafac7018ea8ed018bc9a971a4d525e1c7228cab16d4910aa69f1a000501ac01b501000601ac01e32281200cc706001a01ac01a701000605ba01c92bfd098607b8fc93c6c903b195c388e70283f3a89ef1018891de9caf3df0e581a12590bccdc70cb09499ed0a85e799c909ecff9dd503accd88c303a4aab4c7028194d1f545000601b301dc9ba726fbafa917b0b5ff0c9fbae10f000501b301abbec9018ebfc3018bdfc771b6db25e7c9228cab16d7df0aa7f106e8ef03b7fb20000501b3013eed2281200cc907001a01b301a501010000010700810da102000ccd2c81098607bbabb2eecd03b29faeb2a30284c6829e950188bd87a28b3e84bdbe85259ca4f2830cb48ca6810a8980adcd09f090bf8903add5b9ef03a5b095830281e6bca953000501af0155f7bee32787e2ad17b7ee9b0ca3adc510000501af01acc6cd018eecef018c8c8371dae725f3cd228cab16defb0aab9506e8ef03b98720000601af01812281200ccd06001a01af01a0010200000d9b02000cd32c87098607bef2a1ead303b3ee8fb0bd0285c2899d8b0188fe84ead53ea282999b25ae81a8dd0cba80b89f0a8de68bd309f4eab19703afa283f103a6f8e5dd0282e19bf74f000601ac01a0b3fd279aaef317c382c50ca999db0f000601ac0192d3018fb0f1018ccedd7290f92685d3228cab16e9e50ab08b06e8ef03bad91f000601ac019f2281200cd306001a01ac019a01000503eb010cd52c89098607c089f1bed503b4b385859b0285ebb69cdd018993d9adc33eabeeb7cd25b3f5bafb0cbbfcbea90a8fb2d5d509f6b381f103afe69cc703a7bbd5fb02838a919101a2b9f5b956ae85db27a0c8b517c6ded30cab938d06f295a303aed6d5018fc7c7018ce4fb72a2ff268bd5228cab16edb30ab1dd06e8ef03bb9f0180000601a101a92281200cd506001a01a1019701010000000cdb2c8f098603b681e683b50286e7bd9bd30189d4d6f68d3ec9b392e325c5d1f1d50cc1f0d0c70a9498b3db09fb8cf3ff03b1b2e6c903a984a6d5028484f0df7699bef14a0005019e01b394fb030009019e01d0b9ed030006019e018bc972d991269ddb228cab16f89d0ab6d306e8ef03bcf1170006019e01c722811e0cdb06001a019e0191010100000d8702000ce52c9909860288b69e99ed018ac0fdc4b33efad0aadd25e396cceb0ccbdceef90a9c97a5e50a82f887c103b487e1f703abd2d7eb0285d1bae176f6bdcf4be7ea8127d294c514d6bfe90aeaa1b705d4f0d302fa898f0190fcf773b3af26bbe5228cab178aa30abeed06e8ef03bfcf01ee877cd93ff922811d0ce50bab0b8f0983038101e701a5694d372321150f0b07050301130d86010201a100450101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1423component_01Block55 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1423,1,true⟩,⟨1451,2,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 129 0xe870200050601f70100050601ef0100050601e90100050601e30100050601d90100050601d30100050601c90100050601c50100050601b50100050601af0100050601a90100050601a70100051b01a302120507170108070603010a050da1020300000d9b160005060199010005060193020100000d8902010900450101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1423component_01Block56 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1423,1,true⟩,⟨1451,1,true⟩],1453,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1423component_01Block54 (.nil))
      21 1920 0xeff02000bad2ae1098621cef087e2e11495dceb88870995c1bca6c906dcc9ceadad038795e9b7c301ead9f2baf57af89dbdab37f0eabee521c3d9bfa30b96c8bfe10989928cad08f2de86e9038386848f02fbca82a301e89d9c8969c7bba74db4b4832397e98d158ea5bb0b87bea50583b3cb038285ad0180d78f7e99a366b7872292ad228cab14be9b09a7f506ea89038da701eeb17aa538e121ad230bad019f001a01be01fe01000506a501f502000bb32ae7098621e0d2b2ceff14a0b1b7fc99099aaddfa19706e090bda9b30388e4cab5dd01ebd5f9b9eb7bb99b85f5388eaf99fb21d5b5f5fd0b9cbcd1ff098df7eab308f7b7f8f70384d2ce9102fd92d2fd01e997fbd769ffa0f94ddda99d23aab5d31599b9e50b8daabb058687d50383d1b301819b917edbfd66ed9922a4b3228cab14c98509aceb06edd7038ef901efaf7aa538ff21ad230bb3019e001a01c201f4010203000601f2010ee102000bbf2af3098622849788a7bb14b5dad1e4bd09a486a596b306e79e9ba1bf038c828cb29101edce87b7d77cbb96978938c9b8d0a721f8eee3b10ba8a4f6bb0997c3a6bf0980ebdd930387ebe2950380a3f4b101eb8dbaf36aeeec9d4eaf93d123cfcedf15afe2b90b9982e7058bafe90386e9bf0182a3957fe1b167d9bd22c8bf228cab14ded909b6d706f4f303929d01f1ab7aa539bb21ad230bbf019f001a01ec01e00102000013053018090601010202033d0601020101011200000018082f020e0401020201181305020c070202122e00070bca01010700810000000bc92afd098614c7bcfcd0db09ac908a8db506ed94a9c5c9038edad8d9e701ef9ce8b5f17da7bce5af38fad5e8a12296b3bec70bb29194ed099fc298c90988d6f0d5038ac0ddc30382f2a5c701ecda84f56bcbeafb4ef3aca723eecea915c2aeff0ba2e1e1058fe6cf0389bdc9018394c30180d0c768b3db22e6c9228cab14f0df09bef106faf50394fb01f2fd7cd939ed21ad220bc9019d001a01b901cf010005079401cd02000bcb2aff098614cb83ebcce109addeeb8bcf06eeabf999cb038f9fceaec501efc695b5c37dbd91a89d3984c286d3229ca7d0e50bb48d9af709a18ee2cb098a9fc1af038b84f6990383b595e501ed82fa8f6bdeb7c14f80fe8523f4e7eb15c68b8d0ba4db930590d7fd038a81cb0183ab990180e6e568c5e122eccb228cab14f4ad09c0c306fc8f0395c101f3a77cd939f721ad220bcb0199001a01b901cc010005079501c702000bcf2b83098614d291c9c4ed09b0fcad888306f0db98c1cf0390a9b9d88101f098efb4e77de8baadf939989ac3b722a88ff5a10bb885a78b09a4a7f6cf098db0e2e3038c8da7c50384baf6a101edd4e4c36c83d0cd4f9ca1c124819aef15cdc3a90ba8cdf70592bad9038b89cf0183d8c5018193a168e9ed22f8cf228cab14fbc909c3e706fec30396cd01f3fb7cd93a8b21ad220bcf0199001a01b601c60100050797010bd12b85098614d5d8b8c0f309b2cb8e869d06f1f2e895d10390eeafacdf01f0c29cb4b97dfe8ef0e739a286e1e922ae8487bf0bba81ad9509a5f4c0d1098ef9b3bd038cd1c09b0384fde6bf01edfdd9dd6c969d934fa9f39f2487b4b115d19fb70baac7a90593ac87038bcdd10183ef9b0181a9bf68fbf322fed1228cab14ff9709c5b906ffdd03979301f4a57cd93a9521ad220bd10196001a01b601c301000601b601d52b89098614dce696b8ff09b5e8d082d106f4a287bdd50391f89ad69b01f194f6b3dd7ea9b7f6c339b5df9ecd22b9ecabfb0bbdf9b9a909a98dd4d509928ad4f1038dd9f1c7038683c6fb01eecfc4916cbbb69f4fc596db2493e7b515d8d7d30baeba8d05958ee3038cd5d501849cc70181d5fb699fff238ad5228cab1586b309c8dd07829103989f01f4f97cd93aa92281220bd50195001a01b601bd01010000000bdb2b8f098614e7bae3ad9109bad4f2fd9f06f7e8f6b9db0393c6fbd4b501f290fdb2d37eeab5bf8d39d3a3f9e322cbc8e2d50bc3edcbc709adf3b2db0996e4c6ff038fa6bbc90387cc97d501efcaa3df6cf39bf14fee8bf524a6b3fb15e3ebfd0bb4a6a30597e2ed038ea1db0184e0c9018298d569d691239cdb228cab15919d09cdd30785df0399f101f5f77cd93ac72281220bdb019c001a01ba01b3010100000ea302000be72b9b098614fce3fd95b509c4adb8f2bb06fef6d4b1e70396e4bdd0e901f4898bb0bf7fecb0d0a13a8eadb08f22ef81d0890bcfd5f08309b7beeee709a098ab9b0392bfcfcd038addb98901f1bfe2fb5a000501bb0150bff6a924cbcd8715fa94d10bbffecf10000501bb0191b9e70185e8cd01839e896ac2b523c0e7228cab15a6f109d7bf078cfb039d9501f7f37cd93b832281220be72c001a01bb01a2010200000e9102000bf32ba7098615928d96fdd909ce85fee7d7078684b2a9f3039a81ffcd9d01f68199aeab0180eeabe1b53ac9b6e6bb2392babdbd0bdbbe94bf09c18aaaf309a9cc8fb70395d8e3d1038deedabd01f3b5a29701a2b9f5b95191e0dd24f0e6931690bda50bcbd6fb06f295a30394d1f30186f0d10184a3bd6baed923e4f3228cab15bcc50eaaab07949703a0b901f9ef7cd93bbf2281220bf30bab0b8f0983038101e701a5694d372321150f0b07050301130e90010201be00270101000100
      (by decide) ⟨726, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1423component_01Block57 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1423,2,true⟩,⟨1451,1,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 135 0xe870200050601f70100050601ef0100050601e90100050601e30100050601d90100050601d30100050601c90100050601c50100050601b50100050601af0100050601a90100050601a70100052101a3020402020c0d151b58190501191414050410050da1020300000d9b1c0005060199010005060193020100000d8902010900450101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1423component_01Block58 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1423,1,true⟩,⟨1451,1,false⟩],1453,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1423component_01Block56 (.cons rankEight1155Head1423component_01Block55 (.nil)))
      22 94 0xf810200050601f50100050601e10100052201d1022603011e161a170122040304030c01070201010114050200000ecf1d00050601c90100050601c50100050601bf0100050601b50100050601a3020100000e9302010900290101000100
      (by decide) ⟨726, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1423component_01Block59 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1423,1,false⟩,⟨1451,1,false⟩],1453,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1423component_01Block58 (.cons rankEight1155Head1423component_01Block57 (.nil)))
      22 96 0xf810200050601f70100050601e10100052401d10202040101020311071206602905021701210a0202010116050200000ecf1f00050601c90100050601c50100050601bf0100050601b50100050601a3020100000e9302010900290101000100
      (by decide) ⟨726, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1423component_01Block60 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1423,1,true⟩,⟨1447,1,true⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 2494 0xdef02000c912bc1098615bfe6bfedcf09e2e8e2ec810795a295a4c503a0f8a0f9ab01fa94fa95cd018384f0e0d33bc884dabd23deb6838b0bf4e7abd909d5d18bc509c18dc9fd039cc5d9970395d9edff01f7c3b5c156000601bb01c191eb25c0c2a516c0a7e30be4ddfd0f000501bb019bbcc5018994970186f0ff6dbdb324bf912280a715f2d709f9f906e6bb03a8d320000601bb01d521f5220c9106001a01bb01ee01000501bb01e702000c972bc7098615cab7aba08909e7d3aaf7a70798e7e3e08303a2c6b8fd8d01fb90d5b1bb0183c5d7b2a53be5beffcb23f08c99ad0bfad9b38f09dab5918309c5e7bc8b039e91db810397a2bed901f8bde9e755000501b50152e9f8cd25d388a316cbb8950beac88b10000501b5019d88830189d8810187b3d96df3c524d1972280a715fdc109feef06e6bb03aaa520000501b5013cf321f5220c9707001a01b501e60100050a9801dd02000c9f2bcf098609ee8c8b86af079dc4ccafab03a4d9aeace501fcb5cf81a301849c8af4bd3c8ce286b32487d4b7850c82c6e7d709e0e598ab09cc89fef303a0a1ddb90399adffd101f9e184ef4f000601b201a0aca525ebe5cb16daa3ad0bf2aaf30f000501b2019f97ab018ab2b901888cd16ebbdd24e99f2280a7168bf90a85b706e6bb03acbd20000601b2019b21f5210c9f06001a01b201dc010006068401a32bd3098609f1a8bb8df3079ff380d6ff03a5e2e984d101fd888be9970184c7a4d5c93ca0b3c9e72493b8c5f10c86bdc1fb09e3fd9bff09cf9ba0a703a1a9ded5039ab3e08d01fab2d2b34b000601e401bbc69125f8949f16e1d8f90bf69ca70f000501e401a09eff018adfd50188b98d6edfe924f5a32280a71693950a88db06e6bb03adc920000601e401af21f5210ca306001a01e401d7010100000401011818720c080707131903120202100000000204020102010202152e65140201011818142b000e0bbf01ab2bdb098609f7e19b9cfb07a4cfe9a6a703a7f5deb4a901fead85b8ff01859dd897e13cc7d6d0cf24ab80e3c90c8eaaf6c309eaada3a709d5bde38f03a3b9e18d039cbfa18501fbd5edbb4b000501b50153f1f9e92690f1c716f0c4910bfdff8f10000501b501a2aea7018bba8d018992856fa881258dab2280a716a1cd0a8fa306e6bb03afe120000601b501d721f5210cab06001a01b501cd0100050bb901c902000caf2bdf098609fafdcba4bf07a6fe9dcdfb03a8ff998c9501feffc2a0f30185c8f1f8ed3cdba8948324b6e4f2b50c92a1d0e709edc5a6fb09d8cf84c303a4c1e2a9039dc581c101fca7baff4f000601b9018d93d5269da09b16f7f9dd0c81f0c30f000501b901a3b5fb018be7a90189bec16fcc8d2599af2280a716a8e90a92c706e6bb03b0ed20000501b9013deb21f5210caf07001a01b901c8010203000702e501b902000cbd2bed09860a86a0f3beed07afa0d4d8e103ace0a6bfcf0281a0978cc90186e08c8cd73da085bff924e083a6af0ca0818ce509f8d9b3e109e3cbb9b903a89de6cb03a199939301fec58aad4f000501ac0154ecae8f26c8c3c11791f5a70c8fbdb910000501ac01a790e1018d85cb018ada9370cab725c3bd2280a716c28b0a9e8506e6bb03b4d720000601ac01b121f5210cbd06001a01ac01b801000605bd01c12bf1098607b1cf8980b503ade9e197bb0281f2d3f4bd01878ba5ede33db3d783ad24ebe7b59b0ca3f7e78909fbf1b7b509e6dcdaed03a9a5e7e703a29ef3cf01ff96d7f145000601b30187c7fb26d4f2951799aaf30c93aeed0f000501b301a898b5018db2e7018b86cf70eec325cfc12280a716c9a70aa1a906e6bb03b5e320000601b301c521f5200cc106001a01b301b301010000010700810dad02000cc72bf7098607b594d7bbf303afb7f99b9d0282eeaf90ab0187cc8cbfb53dd191a8bb24fdbdcbbd0ca9e9eebf0a80d5bcf309ebb6ccfb03aaf1e9d103a3e7c4a90280918c9753000601af01b0aedd26e7b89317a4bba50c9998fb0f000501af01a9e3f3018df6d1018bc9a971a4d525e1c72280a716d4910aa69f1a000501af01b501000601af01e321f5200cc706001a01af01ac01000501af01ab02000cc92bf9098607b6abf1cfdd03affcd6c793028397cdc4a50187e1d9affb3ddafa8a952583afd2f30cabe59bd10a82a1bedd09ecff9dd503abb5ea9f03a4aab4c70280b9f2f949000601af01bdfbd326edcfbd17a8968b0c9b91d50f000501af01aaa7dd018e8d9f018bdfc771b6db25e7c92280a716d7df0aa7f106e6bb03b7fb20000501af013eed21f5200cc907001a01af01aa01000505e101a702000ccd2bfd098607b8daa5f7b103b186919eff0283ea8aac9901888cf391873deecbcdc9258f93e1df0cafdbf5f50a85b9c2b109f090bf8903acbdebbb03a5b0958302818bc0bd49000501ac0155d995bf26f9fe9117afcbd70c9f838910000501ac01abafb1018ebabb018c8c8371dae725f3cd2280a716defb0aab9506e6bb03b98720000601ac018121f5200ccd06001a01ac01a601000505d6010cd32c83098607bc9ff4b2ef03b2d4a9a2e10284e5e5c8870188cdd9e2d93e8c85f2d725a0e9f8810cb5cdfdab0a8a9dc7ef09f4eab19703ae89eda503a6f8e5dd028285f4e346000601e20181fca1278cc48f17badc890ca4ed970f000501e201acfaef018efea5018ccedd7290f92685d32280a716e9e50ab08b06e6bb03bad920000601e2019f21f5200cd306001a01e2019f01010000050104021a0143144c0201010118182a06061102140000001102010201011840030414190201010c050302031432000a03fb010cd52c85098607bdb78ec6d903b39986ced702858f83fc810188e3a6d39f3e95eed4b125a6dbffb70cb7c9aabd0a8be9c9d909f6b381f103aecdedf303a7bbd5fb0282aedbc501a280cc8d568fc9972792dbb917beb6ef0ca6e5f106efddff03adbed9018f94f3018ce4fb72a2ff268bd52280a716edb30ab1dd06e6bb03bb9f0180000601a401a921f5200cd506001a01a4019d010100000d9702000cdb2c8b098603b4e79ed2b902868adf97ef0189a48da4f13eb3a8f9bf25b8b295d90cbdbbb1f30a90cdcf9709fb8cf3ff03b099efdd03a984a6d50283a98feb75efe4a54d000501a401a5a1b703000901a401cebbd103000501a4018fd8dd72d991269ddb2280a716f89d0ab6d306e6bb03bcf118000601a401c721f51e0cdb06001a01a40196010200000d8d02000ce52c95098603b7bef1ae870287d8f79bd1018a908dd7cf3ee4b4e28125d5ecbae70cc7a493cd0a98c9d8a90a82f887c103b2edf2e303abd2d7eb0284f591d576ccc29b4bcd89f527c4968914cf99fd0ae6b8a305d2f0ef02f983db0190c9e373b3af26bbe52280a7178aa30abeed06e6bb03bfcf01edb37cad3ff921f51e0ce50ba70b8f0983038101e701a5694d372321150f0b07050301130d8c010201a700390101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1423component_01Block61 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1423,1,true⟩,⟨1447,2,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 201 0xe8d0200052401fd02010101012c010418090602042c070903010202060101161900053601f50100050601ef0100050601e90100050601dd0100050601d90100051e01cf02100f02021917191501012e1004040202101300055d01cb0100050601b90100050601b50100052501af021f2807010c080101010118090805010a0602070114050dad020300000dab2000050601a70100050601a101000520019f0202050102041b15030c060501541d1f04111c12050200000d99020100000d8d02012300450101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1423component_01Block62 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1423,1,true⟩,⟨1447,1,true⟩],1449,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1423component_01Block60 (.nil))
      30 2589 0xbab2adb098621bd8ddcf6c3148b889e93f50990d599abfb06d982dfb1a70385c788b9a901e9ddebbbff7ab79ff4e137d3a5e3cf21b1fd88c90b90d4adc30984acaea708f195b68f0381b9ba8d02fb87928501e7a2bcbb698fd5d54d8bbee923859cc7158391910b81d28f0580dfc10380b9a70180938d7e838566a581228cab2280a714bacd09a6a306e8ef038ce101ee877aa538d721ad230bab019c001a01bb018901000601bb01ad2add098621c381dfd9d5148ecdeccfb30992a3b1afdd06da99f9c59103868be5e59f01ea8789eff97accece5a737dd8ec5a921b7ef8fff0b92cfdad50985f8b09108f2de86e90381fdbadb02fbca82a301e7cba39d69a29bd34d998bdf238bb3f11586ebf70b83cae90581d0c70380fd910180a9db7e99a366b7872292ad2280a714be9b09a7f506ea89038da701eeb17aa538e121ad230bad019a001901bb010f85020006068001b32ae3098621d4dde8838b14999ed881ed09978df9bb8306dddfc880cf0387d9fde98101eb82e58be77b8dd3b6f937fac8eab721c9c5a6a10b98c1e28b098adcb5cf08f7b7f8f70383c9bcc502fd92d2fd01e8c5d7c369d9edcd4dc1f2c1239df9ef1591fca90b89b4f70584a3d90382c8cf0180edc57edbfd66ed9922a4b32280a714c98509aceb06edd7038ef901efaf7aa538ff21ad230bb3019a001a01be01fb01000508ef01e702000bbf2aef098621f895f8d5f714aec0aee6e109a0e389d1cf06e4eae4f7cb038af6adf0c501ecfa9bc3c37c8fa0da9d38b5bdb4d321ecf1d2e50ba4a5f0f70994a4c0cb0980ebdd930386e1c0990380a3f4b101eabac08f6ac991c14e93c08523c385eb15a89d8d0b9589930589c9fd0385dfcb0181f5997fe1b167d9bd22c8bf2280a714ded909b6d706f4f303929d01f1ab7cad39bb21ad230bbf019e001a01cd01e60102000010182025171901010c010c010c1200070dae010ed702000bc92af9098614c09cb7909709a8ea81e4b906eadee7dadd038dce80cc9301eec8b3c7a57cfba18cfb38e6c99d95228aabf7f30bae8ed2d1099ca0c9dd0988d6f0d50389b5c39f0382f2a5c701ec86c1f96ba5efb74ed7c0d323e1fabd15bae38b0b9ee4d5058dff9b0388b2dd0182e69f0180d0c768b3db22e6c92280a714f0df09bef106faf50394fb01f2fd7cad39ed21ad220bc9019a001a01ba01d6010203000802f001cb2afb098614c3e285cbd509aab899e89b06ebf681eec7038e92ddf88901eef1d1fb9f7d90edfdc138f0b1feef22909dffa90bb089ffe3099deccbc7098a9fc1af0389f9c3ed0383b595e501ecafa8db6bb8b5b54ee58dc923e891e715bebdf10ba0ddaf058ef0a10388f6c70182fced0180e6e568c5e122eccb2280a714f4ad09c0c306fc8f0395c101f3a77cad39f721f5220bcb0195001a01b601d301000608d501cf2aff098614caeda2c2d109add4c9efdf06eea4b6969b038f9c98cff501efc48ee3937dbc87decd398483c2a3229c828e950bb480da8709a184cf9b098db0e2e3038b81c5890384baf6a101ed80f69f6bddc1b14f80a7b523f4c0bb15c5f3bd0ba4cee30590d2ad0389fe9b0183aa89018193a168e9ed22f8cf2280a714fbc909c3e706fec30396cd01f3fb7cad3a8b21f5220bcf0195001a01ba01cd01000a01ba01d12b81098614ceb2f0fe8f09afa2e1f3c106efbbd0aa85038fe0f5fbeb01efedad978d7dd1d4cf93398deca3fd22a1f495cb0bb5fc879909a2d0d185098ef9b3bd038bc5c5d70384fde6bf01eda9dd816bf087af4f8df4ab23fad7e515c9cea30ba6c7bd0591c3b3038ac2850183c0d70181a9bf68fbf322fed12280a714ff9709c5b906ffdd03979301f4a57cad3a9521f5220bd10195001a01ba01c9010005079d01070081000bd52b85098614d5be8df58b09b2bf91fb8506f1ea84d1d90390eab0d3d701f0bfe9ff817dfceeb09f39a1bde7b122add8a4b70bb9f2e1bd09a5e8d4d909928ad4f1038ccdc6f3038683c6fb01edfbaac56c9593ab4fa98e97248786b915d183ef0baab8f10593a5bf038bc9d90183edf30181d5fb699fff238ad52280a71586b309c8dd07829103989f01f4f97cad3aa921f5220bd5019a001a01b901c3010100000ebb02000bdb2b8b098614e08ef9a7c509b7a9da86ab06f5afd38d970392b8c8d7b901f1bbc59aef7ebdd581f139bef88cbf22bfaebad90bbfe4e8f309aaccda970996e4c6ff038e99c8dd0387cc97d501eef5deeb6ccce5a54fd1f4f92499ccb715dc94a10bb0a2ff0595f8d1038d95970184b1dd018298d569d691239cdb2280a715919d09cdd30785df0399f101f5f77cad3ac721f5220bdb019f001a01ba01ba010200000ea902000be72b97098614f5b0d08cb909c0feea9cf706fcbaf084930395d4f8defd01f3b2fbd2cb7fbfa2a59539f9ecd6db22e2dae79d0bcbc8f7df09b494e59309a098ab9b0391b1ccb1038addb98901f0eac7b75a000601b801a3c2bd24bed8b315f2b5850bbbf79b0f000501b80190ac930185b9b101839e896ac2b523c0e72280a715a6f109d7bf078cfb039d9501f7f37cad3b8321f5220be72c001a01b801a801020000000bf32ba30986158ad2a6f1ad09cad3fab3c30783c68cfb8f0398f1a8e6c101f5aab28aa70180c0efc8b93ab4e1a0f723868793e10bd7ad86cb09bddcf08f09a9cc8fb70394c9d085038deedabd01f2dfb08358000501b80150f5908124e3e4af1688d5e90bc7cbb710000501b80193c38f0186c1850184a3bd6baed923e4f32280a715bcc50eaaab07949703a0b901f9ef7cad3bbf21f5220bf32c001a01b8019701000503a0010bfb2bab09861598e8e0dfa509d18cdac2cb0788a2f5cab7039b849e969901f6cfabda8f018197a38ad13adc84a7df239dcfb1b90bdf9abb9309c48cf7b709afeed29f0396d9d2bd038ffa9bb501f482cb8b52000601e801abc3d924fcc1d71697c1810bcfae9f0f000501e80195d2b701879bbd0184fcb56bf6f123fcfb2280a715cafd0eaaab0798ff03a2d101fb977cad3be721f5220bfb2c001901e8010e8b010100000101011719280102020333090502020101021200000011030514042d1303042707020f010703102d000a02f7010c872bb7098615ae8ab7c49909dae1ead997078fae92c1b3039ea0ce9ddd01f8c6e291eb018298f0adf53b96f8f1fb23c0fbddfd0beafec9ff09cdd582b309b9a2b6bb0399f1d69103938bbce901f5f7b3d752000501b80151fd919d25a1cdd316ade1e50bdb82bb10000501b80198e9b30188a391018681e96ce39524a1872280a715e0d109f1df06e6bb03a5f520000601b801a321f5220c8706001a01b801fb01000501b8010c8d2bbd098615b8dba2f6d309dfccb2e4bd0792f3e0fcf1039feee6a1bf01f9c2bdadd90182d9d6ffc73bb4b3978923d2d1f49f0bf0f0d1b509d2b987f109bdfca8c9039bbdd7fb0394d48dc301f6f1e7fd01a280cc8d52a5f7ff25b493d116b8f2970be0ecc906efddff039ab4f10188e6fb0186c4c36d99a724b38d2280a715ebbb09f6d506e6bb03a7c701edb37cad3cc121f5220c8d0ba70b8f0983038101e701a5694d372321150f0b07050301130df3010101b500370101000100
      (by decide) ⟨724, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1423component_01Block63 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1423,2,true⟩,⟨1447,1,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 185 0xe8d0200052001fd026a020b0118180b0d14040c0c150309070801121500053401f50100050601ef0100050601e90100050601df0100050601d90100051c01cf020b010b48150301291002020407010e1100055301cb0100050601b90100050601b50100051d01af020304144501060a1f170701010c050dad020300000dad1800050601a70100050601a10100051e019f02472804010101010d0b0c0a03020e010810050200000d99020100000d8d02012100450101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1423component_01Block64 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1423,1,true⟩,⟨1447,1,false⟩],1449,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1423component_01Block62 (.cons rankEight1155Head1423component_01Block61 (.nil)))
      24 105 0xf8b020100000f870800050601fd0100050601e90100052701d9020105040005010101301204620a08010301012a041a0216050ed7020300000ed51900050601cf0100050601cb0100050601c50100050601bd0100050601ab020100000e99020109002d0101000100
      (by decide) ⟨724, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1423component_01Block65 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1423,1,false⟩,⟨1447,1,false⟩],1449,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1423component_01Block64 (.cons rankEight1155Head1423component_01Block63 (.nil)))
      24 104 0xf8b020100000f870800050601fd0100050601e90100052701d9020401010116022e120a00060101010b23030f04020416050ed7020300000ed51200050601cf0100050601cb0100050601c50100050601bd0100050601ab020100000e99020109002d0101000100
      (by decide) ⟨724, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1423component_01Block66 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1423,1,true⟩,⟨1439,1,true⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 2321 0xdf302000c972bbf098615bb94b8f39109e0dadfd79f0793dc92fbdb03a09e9ff2b501f9def9c4d30182e8cbed8d3bbb96ebe323d6dac0d50bf29e95c709d3c5f4db09c5e7bc8b039becd1c90397a2bed901f78dfddf56000601b501afa9f525b8b5fb16bbb9fd0be298a30f000501b5019ae3db0188f6c90187b3d96df3c524d19721e89f15fdc109feef06e1d303aaa520000501b5013cf321dd220c9707001a01b501f20100050e9301e902000c9f2bc7098609e78ef892e70798b5cfc9c303a2afd2dbcd01fb82feb6fb0183bec29ce53be29e8d8b23ee9287ed0bfa8682cf09d9f1bac309cc89fef3039dfb93c10399adffd101f8b0a5a74f000501b20152e5b78d25d181e316ca9ad50be9f5cb10000501b2019cf1c30189d0c101888cd16ebbdd24e99f21e89f168bf90a85b706e1d303acbd20000601b2019b21dd210c9f06001a01b201e801000604c501a32bcb098609eaa984b0cb079ae2adf0b703a3b8ac909901fbd580f08f0183e9bdb4d13bf5e1dddf23f9edebb90bfdf9f99309dd879db709cf9ba0a7039f82b4bd039ab3e08d01f981b98b4b000601de0180bdd925dda7d716d1cb810bede49f0f000501de019df8b70189fdbd0188b98d6edfe924f5a321e89f1693950a88db06e1d303adc920000601de01af21dd210ca306001a01de01e30101000015042709042803010301010c0c1c1401100000000303022e01011761080b0202103a0e28000b0cd801ab2bd3098609f0dd9cec93079fbbeabe9f03a5c9def9b101fcf985e2b70184bfb3e4a93c9ce8ff872491a5b2d10c85e1e69b09e3b2e39f09d5bde38f03a190f6b5039cbfa18501faa3e0d34b000601b501b6caf125f5f3bf16e0abd90bf5c1c70f000501b501a0869f018ad7b5018992856fa881258dab21e89f16a1cd0a8fa306e1d303afe120000601b501d721dd210cab06001a01b501d901000508a401d502000caf2bd7098609f3f7a989f707a1e8c8e59303a6d2b8adfd01fdcb889bcb0184eaaefc953cb0accfdb249d81969d0c89d5dcdf09e6c8c69309d8cf84c303a29897b1039dc581c101faf4f4b74f000501b20153d1d1bd268299b316e7dc850bf9b09b10000501b201a18d93018b84b10189bec16fcc8d2599af21e89f16a8e90a92c706e1d303b0ed20000501b2013deb21dd210caf07001a01b201d4010006049701bd2be5098609ff92d3f29507aa8592eda903aab0f1a68701ffea90e3d1018680de8fcf3cf4d9aa8124c682b2e70c97abbbcd09f1d4e0a909e3cbb9b903a5f1cae303a199939301fd90f9d54b000601b201b0a8c726ad9e891781c59f0c86f3c10f000501b201a4e5a9018ca1e3018ada9370cab725c3bd21e89f16c28b0a9e8506e1d303b4d720000601b201b121dd210cbd06001a01b201c3010006049101c12be909860a82ace08ff907acb1f1949d03abb9cadad30280bc939ce50186abd9a7bb3d889cfad524d1de96b30c9b9fb29109f4eac39d09e6dcdaed03a6f8ebdf03a29ef3cf01fde28db94b000601b301cbaf9326b9c3fd1788f5cb0c8ae2950f000501b301a5ec9d018ccedf018b86cf70eec325cfc121e89f16c9a70aa1a906e1d303b5e320000601b301c521dd210cc106001a01b301bf01000909d501b902000cc72bef098607aff4fececb03ad86d0e9c50281b796f2c30186ec928b9d3da5c2b3d324e3a7ebe50ca18da3f709f9cb97cb09ebb6ccfb03a8c3dd9903a3e7c4a901fedbeb8f49000501ac0154f3f98526cbfceb1793fe8d0c90c89310000601ac01b6cb018d9299018bc9a971a4d525e1c721e89f16d4910aa69f19000501ac01b501000601ac01e321dd200cc706001a01ac01b801020000000cc92bf1098607b18bade28503adcafdc3eb0281e0988f8d018781cfd7933dafa49bfd24e995ddcb0ca3879f9909fb96898509ecff9dd503a987add703a4aab4c701ff84b5814c000601ac0181bcab26d28fe51797d6a30c92bfbd0f000501ac01a7fa85018da8d7018bdfc771b6db25e7c921e89f16d7df0aa7f106e1d303b7fb20000501ac013eed21dd200cc907001a01ac01b501000605d501cd2bf5098607b3b88c88f903aed3d6f8b70282b29ac8a10187accaeeff3dc2e7ecd124f4f1c1970ca6fb95dd09feabebf909f090bf8903aa8eced303a5b0958301ffd5c8e501a18df9b5559cc2f726deb5d9179f86cf0c96ae9106eaefb703a980f9018dd5d3018c8c8371dae725f3cd21e89f16defb0aab9506e1d303b9877f000601aa018121dd200ccd06001a01aa01b1010100000dab02000cd32bfb098607b6fb99c3a703b0a0dd87a90283ad9e9dff0187ed83d2e13de08da5cf2586bb96c90cace987c30a838cc0a709f4eab19703abd9c08d03a6f8e5dd0280cfa6bb74d2cbd553000501aa01f0eec703000901aa01c6fdc103000601aa01998d7290f92685d321e89f16e9e50ab08b06e1d303bad917000601aa019f21dd1f0cd306001a01aa01aa010200000da902000cd52bfd098607b891c8d6e103b0e589e1cf0283d69fbac9018882c19ed73de9ef8df9258ca988af0caee382e50a84d7b1e109f6b381f103ac9d90cb03a7bbd5fb0280f7f0ad74e584c34b97c9dd26f781c15b000901d501c7edf703000601d501afcb72a2ff268bd521e89f16edb30ab1dd06e1d303bb9f17000601d501a921dd1f0cd506001a01d501a801020000060f0201111f1804083c0d0803010e00000015020b0f4201020101062604010408090202122a000a02f0010cdb2c83098607bbd4d6918f03b2b28ff0c10284d1a390a70188c2fa82b93e8794c6f7259df2dde10cb4d0f4cb0a89b8868f09fb8cf3ff03ade8828503a984a6d50281f1ce83759caf8d4a000501a10189baaf03000901a101cabf9903000501a1018ef38572d991269ddb21e89f16f89d0ab6d306e1d303bcf118000601a101c721dd1f0cdb06001a01a101a101010000000ce52c8d098603b587efb3ff02869ea99f990189aeadfe873eb7fdd0c925bb9896df0cbeb2dcf50a91aebdb10a82f887c103b0ba94bb03abd2d7eb0283bcbfbd75f8cbb34b97c9dd27a8999114c0cea50adee5fb05cef1a702f6f8f3018fe3bb73b3af26bbe521e89f178aa30abeed06e1d303bfcf01ec8b7bd53ff921dd1e0ce50b9f0b8f0983038101e701a5694d372321150f0b07050301130d9701010000010700810d83022a010201010f22080301010101210504040412050cff020301c500390101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1423component_01Block67 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1423,1,true⟩,⟨1439,1,true⟩],1455,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1423component_01Block66 (.nil))
      28 2505 0x5118f010bb32adb098621bcf4d2eba3148af9988d950990ceadeedb06d8fdddaf870385c4e4cfc901e9dcbcafdf7ab6c4998137d2fc8baf21b1e486e90b90cc82a30984a5cc8708f7b7f8f70381b799ad02fd92d2fd01e7a18f9b698f86f54d8b8589238582a7158381b10b81c9ef0580dbe10380b787018092ad7edbfd66ed9922a4b321e89f14c98509aceb06edd7038ef901efaf7bd538ff21ad230bb3019b001901be010f8902000504eb01f502000bbf2ae7098621e093d9b2ef14a08be8eba9099a9cd2c88706e083f8a3e30388def0edad01ebd2c3db9b7bb7b5e0c5388dc6fdab21d4f7b1cd0b9ca7e5ef098de6f4e30980ebdd930384ccfca10380a3f4b101e994cac769fddc894ddc98ed23a9f483159992b50b8d95eb0585fea50383cbe3018199a17fe1b167d9bd22c8bf21e89f14ded909b6d706f4f303929d01f1ab7bd539bb21dd230bbf019e001a01bf01f4010200000ee502000bc92af1098621fdc2f4999914b1dbac8f8f09a29df192c106e5f3e48585038bb4d0b0eb01ed9fc9ea8d7ca2e9dc9338beb086fd21f29ceacb0ba689ce990995ddac850988d6f0d503879f8ed70382f2a5c701eadfbc816ad9f8af4e9fe9ab23c8d2e515abcba30b96eabd058ab0b303869d85018289d70180d0c768b3db22e6c921e89f14f0df09bef106faf50394fb01f2fd7bd539ed21dd230bc901a5001a01ee01e401020000100202020330180b03030403131a020b0b02010114000000010201010101151b1403015f10073219102e000b03a701cb2af309862283b2dffabb14b59eb9c9bd09a3eaf7a1b306e78a9398bf038bf8fd8b9101edc8cb86d77cb8a7a88938c891efa721f88adcb10ba883c9bb0997a89dbf098a9fc1af0387e2df950383b595e501eb8885f36aecb19d4eadacd123cee5df15afa3b90b98e1e7058ba0e90386e0bf0182a0950180e6e568c5e122eccb21e89f14f4ad09c0c306fc8f0395c101f3a77bd539f721dd230bcb019b001a01b901e101000509aa01db02000bcf2af7098614bca4d4be9909a78583bf9706e9b6f1bfb3038d81d6bfdd01ee9acdbfeb7ce3a2bff538dbd5bffb2283e6bffd0babf7bfff099abe80b3098db0e2e30388ea80910384baf6a101ebd999d76b91a2f94ec8b39d23db8bd315b6d3e50b9cd0bb058d81d50387e7b30182cd91018193a168e9ed22f8cf21e89f14fbc909c3e706fec30396cd01f3fb7bd53a8b21dd220bcf0199001a01e801da0102000017170c3703010301012e020214030e0000001603020e46060102010130010c052500070101011602000b01e401d12af9098614bfe7e1f8c709a8d289ce8906eacda0d2ed038dc6839a8301eec3cedcb57cf8e08beb38e5b7a8a52289d4b1e30badf1bba1099c88f1ed098ef9b3bd0389add0cf0384fde6bf01ec81e3c96ba3dbe74ed5f6c323e19ecd15baabfb0b9ec7e5058df28b0388aaed0182e3cf0181a9bf68fbf322fed121e89f14ff9709c5b906ffdd03979301f4a57bd53a9521dd220bd10195001a01e401d70101000011040401163d030702011602131e0e0000002e0119100818160101181502011401010201122a000a0bd0010bd52afd098614c6edfceda309abec95ebed06ecf9fef9e1038ecedccecf01ef95d195c97da3dba3d738f8faf8f92295b095af0bb1e5b1e5099f9ed4e109928ad4f1038ab4f1cb038683c6fb01ecd2f7ad6bc8cdc34ef0fd8f23edc4c115c1dca70ba2b6b9058fd2f70389b1e1018390cb0181d5fb699fff238ad521e89f1586b309c8dd07829103989f01f4f97bd53aa921dd220bd50196001a01b701d101000601b701db2b83098614d1b7a59cad09b0d3a898c306f0bd8cb48f03909be2ddc101f090d4eba77de49487b93996a0b1f722a6f9eae10bb7d3a3cb09a3ffa98f0996e4c6ff038bffe3850387cc97d501edccd58350000601b70199c78123fffdaf15cce4e90ba89cb70f000501b7018afc8f0183d485018298d569d691239cdb21e89f15919d09cdd30785df0399f101f5f77bd53ac721dd220bdb2c001a01b701c701000601b701e72b8f098614e6c9f5fac109baa1ccf1ef06f7c3a7a8eb0393b5eefba501f286dc96e37ee585cefd39d0eba3f322ca8d95c50bc3af879709adc0d1eb09a098ab9b038f95c5f9038addb98901efc090af50000501b7014feadae524a4ef8b15e2f5ed0bb3e8b310000501b7018e90eb0184daf901839e896ac2b523c0e721e89f15a6f109d7bf078cfb039d9501f7f37bd53b8321dd220be72c001a01b701b501000504ae010bf32b9b098614fbdcc6d8d509c3eff1cb9b06fec9c29dc70396cffb998901f3fce3c29f7fe5f796c13a8bb695ef22eda0c0a90bcf8aeae309b781fac709a9cc8fb70392aba8ed038deedabd01f1b3cbdb51000601bb01bbeec924c9e0e715f986f10bbfb4af0f000501bb0191a5c70185e1ed0184a3bd6baed923e4f321e89f15bcc509e1ab07949703a0b901f9ef7bd53bbf21dd220bf32c001a01bb01a3010100000e9902000bfb2ba309861589e8fcc28d09caa48a86e30783a2feebaf0398e1ae82a101f5a0e8b4c70180bbedc6993ab2bdb7972384d887c10bd6f2d7eb09bdadc0af09afeed29f0394b9eae5038ffa9bb501f2d5f3a35b000501bc0150f1fbe124e2accf1687e7c90bc791d710000501bc0193b3af0186bbe50184fcb56bf6f123fcfb21e89f15cafd0eaaab0798ff03a2d101fb977bd53be721dd220bfb2c001a01bc0198010203000602f401000c872baf0986159efbcda0a109d3f2aee08f078aa999e08b039bfbbaa08501f796efe0830181bcdf8ddd3aed88a99323a7ebb2a50be2cebbb709c6eee98b09b9a2b6bb0397cfcdd903938bbce901f4c9aecf53000601b801c38fc525879eab169df8cd0bd2ddd30f000501b80196c88b0187c2d9018681e96ce39524a18721e89f15e0d109f1df06e1d303a5f520000601b801a321dd220c8706001901b8010e8701010000000c8d2bb5098615a9c4f5cfab09d8d9c18ce5078deca79ab9039dc8c0aef701f891f3b5e10181fd97f1bf3b8aade29123b9b587d70be8bcad9d09cbcfbdb909bdfca8c903999abf930394d48dc301f5c38ca559000501bf0151ebd9b72599d79916a9818f0bd8c3d110000501bf019892b9018886930186c4c36d99a724b38d21e89f15ebbb09f6d506e1d303a7c720000601bf01c121dd220c8d06001a01bf01ff01010000010700810dfb02000c912bb9098615b0cb90c48709dbf3cdaac907909985c1ad039ed199e3c301f8e3f5eef50182a89389ab3b9df1b2e523c590eba30becb0a3e109cee5a0ad09c18dc9fd039aa1e08f0395d9edff01f694a08901a18df9b55286e08325a5fd8d16b0b1bb0bdcb2a506eaefb7039999ad0188b38f0186f0ff6dbdb324bf9121e89f15f2d709f9f906e1d303a8d301ec8b7bd53cd521dd220c910b9f0b8f0983038101e701a5694d372321150f0b07050301130dfa010201c200350101000100
      (by decide) ⟨727, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1423component_01Block68 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1423,1,true⟩,⟨1439,2,true⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 183 0xe89020100000e810800052501fd021401022b0617010407060202320a02060202030114050dfb020300000df52000050601e90100050601e50100052401db02010604000501010114040e0702011830481813080e08161000054a01d50100050601c50100050601c10100050601b90100050601b70100050601b30100050601ad0100050601a90100052001a30217071918090802020101052506010d06020412050200000d99020100000d8302012300450101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1423component_01Block69 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1423,2,true⟩,⟨1439,1,true⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 169 0xe89020100000e810800051d01fd020c010118157b1715012507080c050dfb020300000df51800050601e90100050601e50100052001db022f04180f020201010101012a090a03010602121500054801d50100050601c50100050601c10100050601b90100050601b70100050601b30100050601ad0100050601a90100051e01a30215040317190b0a070904042f010c0f0110050200000d99020100000d8302012100450101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1423component_01Block70 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1423,1,true⟩,⟨1439,1,false⟩],1441,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1423component_01Block67 (.cons rankEight1155Head1423component_01Block68 (.nil)))
      28 729 0xfa1020e0304011a1104333c08020101010e050f9f020300000f991b0005060195020100000f8b0700050601f70100050601e50100052001e3021508020214072604040b08020231011404021400062001dd0100053e01d90215020101124108020119010f090507090301121500051e01d30208071503161a09020303020202190e1602030105010116050200000ec91f00050601b70100050601a5020100000e9b020109002601010e04d70114030202020f0a180e1b0403141a011702011213000704b6010f9f02000ba72acf09862199d5cca3d713f5e6c7af810987808995af06d1f7c2baab0382aad8b1e501e7e6b584a379b5d2d1bd3798b199b3218ed0dc850b84f09ed708fae4a3ab08ee8494db02fea1b6b902fa81b1c901e5add3ef68a0b1e14cb9f1a522e090cb14ecf0ad0af5fdf304fbb99d02fda2ab7f8bb97dd6c96680f52280a721e89f14b3b109a2ff06e6bb038bd501edb37aa538c321ad230ba7019e001a01ba019e01020000000bab2ad3098621a5b5a3e69b13fcece2a3dd098a9a95b39306d4a4a0e19f0383b3b1e6b101e8b8b7bdb779e0cde9a937abf4ea87219aacbfd10b88e4959b08fdfa869f08f195b68f02ffa8d7b502fb87928501e5fee7d368c5a3bd4cd4f7f122ecb6bf14f4a0d90af9ecc704fd9a8902fea99f7fb8b57e838566a581228cab21e89f14bacd09a6a306e8ef038ce101ee877aa538d721ad230bab01a0001a01ba019701000501ba010bad2ad5098621aba58fc7bd1480afefde8b098be79bc28506d5bacff4d90383f7dec0d701e8e1b8da8179f68bb59f37b5d6d2b121a09ab1b70b8ade90bd08ffc4f7d908f2de86e902ffeca7f302fbca82a301e6a7b1c568d7dcab4ce2bb9722f2c9b914f7f8ef0afbe3f104fe8abf02feecd97fcef37e99a366b7872292ad21e89f14be9b09a7f506ea89038da701eeb17bd538e121ad230bad0b9f0b8f0983038101e701a5694d372321150f0b07050301130f93010101b7000d0101000100
      (by decide) ⟨720, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1423component_01Block71 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1423,1,false⟩,⟨1439,1,false⟩],1441,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1423component_01Block70 (.cons rankEight1155Head1423component_01Block69 (.nil)))
      28 191 0xfa102040204020201021503460255040711010402480a0705020118050f9f020300000f99250005060195020100000f8b0700050601f70100050601e70100052601e302110300050a01180e220b0204020202010a24010116010101181300052201dd0100054001d9021902190a08060a1d04021b170a06010302020101141700051e01d3020f0401051207170112060b020406192801030201010116050200000ec91f00050601b70100050601a5020100000e9b02010900350101000100
      (by decide) ⟨720, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1423component_01Block72 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1423,1,true⟩,⟨1433,1,true⟩],1561,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 2313 0x1701012f18010f0201040101320d04020311000516012801020518181805100201160117010118011213000a13d8010c9f2bc1098615bddf95f7bf09e1f189fc910794cab1fd9503a0d0adfedb01f9fd81ff9d0182f8abdb833bc2ab928d23db80a4bb0bf3d5b6e909d4dad49509cc89fef3039c9e9c870399adffd101f7abddd152000601b501b99f9b25bcf6f516be94930be3cdcd0f000501b5019b95950189878701888cd16ebbdd24e99f21d699168bf90a85b706de8503acbd20000601b5019b21cb220c9f06001a01b501f1010005078701ed02000ca32bc5098609e589bbaacd0796f5efe3c103a1d8beb8ef01faced8d5a90183a38ffbf73bd5e4acd923e6d5e7cf0bf7c7a2c509d7eedec109cf9ba0a7039da4f4eb039ab3e08d01f7fcc68d4f000501b50152d497af25c996a116c5c0c70be7ba9910000501b5019c9bc10189b3eb0188b98d6edfe924f5a321d6991693950a88db06de8503adc920000601b501af21cb210ca306001a01b501ec010005078701e302000cab2bcd098609ebba9e87c5079bccebb09903a3e8dfad9701fbf28681c10183f8d8bddf3bfcd6e1f123fe80edf70bffaaf9fd09de96f39909d5bde38f039fb2a6b3039cbfa18501f99e97854f000601b2018a87d725e1d4f916d499af0bef93b10f000501b2019ea899018a8db3018992856fa881258dab21d69916a1cd0a8fa306de8503afe120000601b201d721cb210cab06001a01b201e201000602eb01af2bd1098609eed2cfb681079df8a996c503a4f0efe7ab01fcc3dcd7cd0184a3bcded33c908ffcbd2489d6b18b0c839ce5d909e1aafdc509d8cf84c303a0b8ff97039dc581c101f9eeffc14b000501b90153a4ffeb25edf4a516dbc5e30bf2fffd10000501b9019faec5018aba970189bec16fcc8d2599af21d69916a8e90a92c706de8503b0ed20000501b9013deb21cb210caf07001a01b901dd01010300070de001cd02000cbd2bdf098609f9e7fc98d307a690c1bcdf03a8cda9b2f101fee1cc84f70185b99bd1e93cd49899c724b2c1dc910c90eb9edb09ecb1a1df09e3cbb9b903a490b5f503a199939301fc89ed934f000601b20183a4b12698e1ff16f5a1990c80bc870f000501b201a384df018bd6f5018ada9370cab725c3bd21d69916c28b0a9e8506de8503b4d720000601b201b121cb210cbd06001a01b201cc01000609ee01c12be3098609fd80adc78f07a8bbffa38b03a9d5b9ed8501ffb3a2db830185e3fff2dd3ce7d1b49324be979fa50c94dd8ab709efc5ac8b09e6dcdaed03a5978ed903a29ef3cf01fcdad5cf4b000601b5019e9cc526a581ab16fccdcd0c84a8d30f000501b501a48b8b018c83d9018b86cf70eec325cfc121d69916c9a70aa1a906de8503b5e320000601b501c521cb210cc106001a01b501c701000505e801c102000cc72be909860a81e4f7cce907abfd9bfccd03aba1d2c4a30280ade4dc950186a496a48b3d84e79c8524cfd7c4830c9ac7ec8109f4a3bbcd09ebb6ccfb03a6e193ef03a3e7c4a901fdd3f2a94f000601af01c6d0e326b7b0ad1787d09b0c8a8bc50f000501af01a5d4cd018cc6ef018bc9a971a4d525e1c721d69916d4910aa69f1a000501af01b501000601af01e321cb210cc706001a01af01c001000505dd01bf02000cc92beb098607ad92faefe303abe5dae1ad0280d6d0879b0186b9c8b4c53d8ec3e9ab24d5c2a5cd0c9cc0e1ef09f5edc0e309ecff9dd503a7a4c0a103a4aab4c701fdfca6c701a0b7fbb354d48ced26bdc083178ba6b50c8c81eb06e79cc103a697e3018cdda1018bdfc771b6db25e7c921d69916d7df0aa7f106de8503b7fb0183000501dd013eed21cb200cc907001a01dd01be010200001818171215010402031815030d02040401011200000002321814010101010611011602070c020202122e000501010607e1010000000ccd2bef098607afbeb8d68f03acedeb9bc10281a8a6dda70186e4acd5b93da1fd83f724e197e8e10ca0b2cdcb09f981cb8f09f090bf8903a8ab998503a5b0958301fecd8f8373dd9e8d4d000501a701c9dfaf03000901a701c1b29903000601a7018a8571dae725f3cd21d69916defb0aab9506de8503b98717000601a7018121cb1f0ccd06001a01a701b901010000000cd32bf5098607b2ffd5afd103aeba83f2df0282a2e8deb90187a4c386e73dbf92ebe924f2d88dbf0ca69daf9509fddfdad109f4eab19703a9f59e9b03a6f8e5dd01ffc6abdd7494ab9350000501aa01dc8eb103000a01aa01828702000601aa01cd9b7290f92685d321d69916e9e50ab08b06de8503bad917000601aa019f21cb1f0cd306001a01aa01b301000503f501b102000cd52bf7098607b495b4a2e703aefe8c8fe90282cbd489bf0187b9f597a13dc8efb98f24f8c2ef890ca896a58309ffa9dfe709f6b381f103aab8cacd03a7bbd5fb01ffeedffb74a6da954d000501aa01e29e8703000901aa01c4f28103000501aa018de3cd72a2ff268bd521d69916edb30ab1dd06de8503bb9f18000601aa01a921cb1f0cd506001a01aa01b0010200000dab02000cdb2bfd098607b7d6d0fca903b0caa4e7870283c6968ad10187fa8bc8cf3de685a181258a8393e70cae8186cd0a8487efa909fb8cf3ff03ac82cfe303a984a6d50280e7fcd574dde79b4aefb9cb26f4cd895b000901a101c7c1ef03000501a1018ea6e372d991269ddb21d69916f89d0ab6d306de8503bcf118000601a101c721cb1f0cdb06001a01a101aa01020000000ce52c87098603b39ecdf8b9028592aee1ef0188e5869af13e96d4a3bf25a798fbd90cb7ddd3f30a8bfa89970a82f887c103aed3addd03abd2d7eb0282b281eb75b9d2a54a0005019801939bb7030009019801cbf1d10300050198018f96dd73b3af26bbe521d699178aa30abeed06de8503bfcf1800050198013ff921cb1e0ce507001a0198019f010100000d8b02000cf92c9b0986018abafbbfb53ef7f2a8bb25e1c4cbbd0ccb96eebf0a9bdebcf30a92ceaec503b3f4e9d103b0efba970285c68c9776f1a8b94aefb9cb27d0b89314b5d5c30ad9889d05d4d19502f5b0e50190f6d174e7eb26f7f921d69917aeaf0acfa106de8503c58b01eb8d7b9340dd21cb1c0cf90b990b8f0983038101e701a5694d372321150f0b07050301130d8a01020000010700810d85020801010101040b111f0d140b02040e050d83020301b800390101000100
      (by decide) ⟨780, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1423component_01Block73 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1423,1,true⟩,⟨1433,1,true⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1423component_01Block72 (.nil))
      27 2209 0x511b1010bcb2aed098621f19ea0f7dd14aaabe0c7eb099ef0fdaca506e3b9a097f9038aa5d4b9b701ecc9e5efa17bf5f2a7ff38a9f9e3d121e5fca2970ba1fee0dd0992b4faf9098a9fc1af038691d3d30383b595e501ea8acbe56ab3ae8b4e83c3f723bbe4d915a3efcf0b92e5910588c59f03858ff90181dad30180e6e568c5e122eccb21d69914f4ad09c0c306fc8f0395c101f3a77b9339f721cb230bcb019c001a01bf01eb01000504db01e502000bcf2af1098621fcf7d5f7b914b1ae99faef09a289aedae106e5e4ddfea5038bade4f3cb01ed9bbcc5ad7ca0d6c8f338bdb2fe9d21f1d1e5ab0ba5f0ccb90995c985a5098db0e2e3038798acb70384baf6a101eadbb4a16ad88c8f4e9ebc8b23c8848515ab9c830b96d1dd058aa593038696a5018287b7018193a168e9ed22f8cf21d69914fbc909c3e706fec30396cd01f3fb7b933a8b21cb230bcf019f001a01e601e40102000004011e2b0906020202031518020d010105030102140000000303022d180d090202011e120c0d0e2c000b039601d12af3098614b4efb6d4b109a3d5c7b1ff06e6fabcf1bb038bf1ed90d501edc4a7f0b37cb688d9ad38c78fcbc321f7bcc6f50ba7e9c2a70997938abb098ef9b3bd0387dbd8e90384fde6bf01eb83e8bf6aeabb914eabf89523ce93db15aef29d0b98c883058b958d0386d9bb01829de90181a9bf68fbf322fed121d69914ff9709c5b906ffdd03979301f4a57b933a9521cb220bd10195001a01b601e1010006039701d52af7098614bbf1f087b509a6edf8e0bb06e9a5fad7e7038cf9fdcae901ee95fec6bf7ce0ecfaa138dac8e68f2283928a890babdbae83099aa794e709928ad4f10388e2b1cd038683c6fb01ebd4d0fb6b8f99954ec6f0a923dab38715b69ed10b9cb4cf058cf5810387dfe70182cacd0181d5fb699fff238ad521d6991586b309c8dd07829103989f01f4f97b933aa921cb220bd50195001a01e101db01000504cf01020101191203751b0315110a0c010c100000003a0106221d020131020114020c20000a07c9010bdb2afd098614c6b5c693fb09abd2c2e69506ece797b1a9038ec696a28701ef90c0c7d17da183abcf38f7dece812294d2aee70bb1c68fcd099f85a4a90996e4c6ff038aacb6e30387cc97d501eccdedd551000501b7014eefa4c723ece28915c1a19f0ba297c110000501b70189a9a901838de3018298d569d691239cdb21d69915919d09cdd30785df0399f101f5f77b933ac721cb220bdb2c001a01b701d101000601b701e72b89098614dbbcf2ad8709b59bd6f1c906f3e9d0e4ad0391dec7d0c301f185c4c9f57ea1b08eab39b28a9de522b7d2f8a30bbd9bd2e109a8c1c3ad09a098ab9b038dc0c18f038addb98901eec0a78950000501b7014fc08d832491c08d15d7a6bb0baddda510000501b7018cbcad0184948f01839e896ac2b523c0e721d69915a6f109d7bf078cfb039d9501f7f37b933b8321cb220be72c001a01b701bf0100050693010bf32b95098614f0c49ec69309bee4eafcfd06faec8a97b10394f6f8feff01f2fac8cc997fa1dcf18739ecb5edc922dad3c1df0bc8f195f509b1fde2b109a9cc8fb70390d4cbbb038deedabd01f0b2e0bd51000601ba0190f5bf24b69e9115edabd70bb9a3890f000501ba018fcfb101859abb0184a3bd6baed923e4f321d69915bcc509e1ab07949703a0b901f9ef7b933bbf21cb220bf32c001a01ba01ad010100000ea302000bfb2b9d098614fec991ac9b09c595cdd9f506ffc385e48903978799f3a701f49df5f8b17ff7a5b2ef3a93a8a2e122f1fec8870bd0d4edad09b8a5f78909afeed29f0392e1fd83038ffa9bb501f1d4b1b55a000501b80150c6e5e724cedce915fc84bf0bc0fca110000501b80191dc890185f4830184fcb56bf6f123fcfb21d69915cafd09e7f306de8503a2d120000501b8013be721cb220bfb07001a01b801a201020000000c872ba909861593d0bdc5a709cedee1e5a90786c5bf978d039a9fcba1e301f692f9fad50180f7d295cb3acdd3f2c52394ff91c30bdcaab0c109c1e2968d09b9a2b6bb0395f687af03938bbce901f3c6eae958000601ea0197cea324f3baed169289db0bccc2850f000501ea0194ef8d0186faaf018681e96ce39524a18721d69915e0d109f1df06de8503a5f520000601ea01a321cb220c8706001a01ea01910101000004020103020a0005039e01051416170374013f0c01140000001104024a1601010f0603181002010501101f000a04e8010c8d2baf0986159e9493d1ed09d3c3abeb83078a86dbf0cf039bebe3f98101f78dbbfbe70181b7e8c6f93aeae9dab723a6bfb6a10be295928b09c6c0a5cf09bdfca8c90397c08cc50394d48dc301f4c087c352000601b801c082c12585e9ef169d8ca90bd2a4f70f000501b80196b8cf0187bdc50186c4c36d99a724b38d21d69915ebbb09f6d506de8503a7c720000601b801c121cb220c8d06001a01b8018901000503a9010c912bb3098615a596cd84f109d6dbdd99bf078cb299d6fb039cf3f4b39501f7df92d1f30181e2cce7ed3afea2f58323b294f9b50be686fde709c9d4affb09c18dc9fd0398c6e5a90395d9edff01f590efff52000501f10151dafad52592899b16a4b8dd0bd691c310000501f10197befb0187eaa90186f0ff6dbdb324bf9121d69915f2d709f9f906de8503a8d320000601f101d521cb220c9106001901f1010e8301010000050101020101010501971b02020202011806100f0a0101160000001e1818120605120127070606050103061032000701c301010700810000000c972bb9098615afdaa391b709dbc0a79f99078ff3b6b0bd039ec08d8ab301f8d9d4d3850182a2e3999b3b9bb8dcf523c3d59e930bebf1dfb109ceb2bfbd09c5e7bc8b039a90eabf0397a2bed901f68a8cd901a0b7fbb35283aef325a4b89d16afbbab0bdbf4b506e79cc1039988bd0188adbf0187b3d96df3c524d19721d69915fdc109feef06de8503aaa501eb8d7b933cf321cb220c970b990b8f0983038101e701a5694d372321150f0b07050301130dfb010101bc002d0101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1423component_01Block74 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1423,1,true⟩,⟨1433,2,true⟩],1545,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 186 0xe8b02131e1612050202010e0a180210070e050200000e851800053601fd020203010201152d1b031811050101090301040701141700051401f302022f01032108071c140c010c0c0f00054401ed0100050601e30100050601df0100050601cd0100050601c90100050601c30100050601bf0100052001bb020602010303180e0901175f240e170e04070112050200000db51b00050601b30100050601ab0100050601a101000506018b020100000d8502010900450101000100
      (by decide) ⟨772, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1423component_01Block75 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1423,1,true⟩,⟨1433,2,false⟩],1435,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1423component_01Block74 (.nil))
      31 175 0xfbb0200050601ab0100050601a50100052701a10208020202190c0c18090602010401010e04062904030116050f9f020300000f97020100000f812800050601f10100050601ed0100050601e70100052201e302130601240c12060e050202011818090401030701141700052401dd0100052401d30213061039090602010302011602180b0101040202030116050200000ec11f00050601af0100050601a3020100000e93020109003b0101000100
      (by decide) ⟨717, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1423component_01Block76 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1423,2,true⟩,⟨1433,1,true⟩],1545,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 190 0xe8b0246011305011829050101180b06090211030112050200000e851c00053801fd021504050119122e04020101290601040507060102141700051601f30224021815761d04140909030102010e1100054201ed0100050601e30100050601df0100050601cd0100050601c90100050601c30100050601bf0100051e01bb020e07041b0c0c0f09181106120601091010050200000db51900050601b30100050601ab0100050601a101000506018b020100000d8502010900450101000100
      (by decide) ⟨772, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1423component_01Block77 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1423,2,false⟩,⟨1433,1,false⟩],1435,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1423component_01Block76 (.nil))
      31 165 0xfbb0200050601ab0100050601a50100052901a10204020301030101010118110601120549290103020111360218050f9f020300000f97020100000f812a00050601f10100050601ed0100050601e70100051a01e302110203015a031c11100404080c0f00052001dd0100052001d302080d02020101170228180402011614040c1012050200000ec11b00050601af0100050601a3020100000e93020109003b0101000100
      (by decide) ⟨717, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1423component_01Block78 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1423,1,false⟩],1435,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1423component_01Block71 (.cons rankEight1155Head1423component_01Block65 (.cons rankEight1155Head1423component_01Block59 (.cons rankEight1155Head1423component_01Block53 (.cons rankEight1155Head1423component_01Block52 (.cons rankEight1155Head1423component_01Block51 (.nil)))))))
      28 87 0xef30200050601df0100050601cf0100050601cb0100050601c50100050601c10100050601bb0100050601b3020100000ea1020e041f0b08040110190501310a08060110050e9f020300000e8f02012400350101000100
      (by decide) ⟨717, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1423component_01Block79 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1423,1,true⟩,⟨1429,1,true⟩],1573,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 2125 0xde902000cab2bc9098609e7f89eef91079982ebfc9503a2d2dfcfdb01fb9886969d0183c9c6a4833be79ff98d23f19395bb0bfb86b1e909dad9d39509d5bde38f039e9df187039cbfa18501f8c590d150000501b20152ecb09b25d495f516cc8d930beaf4cd10000501b2019d94950189dc87018992856fa881258dab21ca9516a1cd0a8fa306dbd103afe120000601b201d721bf210cab06001a01b201e801000607c101af2bcd098609eb8fbea8dd079badbee29103a3dabfb89f01fbe9bfd4f90183f49ba0a73bfad29aa923fce4c2ff0bfef6ebd509ddeccd9109d8cf84c3039fa499db039dc581c101f995dc9d4b000601b901879edf25e0b0f116d3b6f70beedfe90f000501b9019e9a91018a88db0189bec16fcc8d2599af21ca9516a8e90a92c706dbd103b0ed20000501b9013deb21bf210caf07001a01b901e3010103000704d601d302000cbd2bdb098609f6a0ecb2a707a3c2e0c78303a7b5cee68d01fe86c8f0bb018589c4d3a53cbec28ecb24a5c1a2ad0c8cc0b68f09e8eef88309e3cbb9b903a2faa88103a199939301fbafe4e74f000501e80153e5a1cd268b8fa316ed89950bfc978b10000501e801a1ef83018ba581018ada9370cab725c3bd21ca9516c28b0a9e8506dbd103b4d720000601e801b121bf210cbd06001a01e801d2010200000604012c0518750911100c0114010e00000002020202021c00050101014601611101040101181008150101021a11000a0deb010cc12bdf098609f9b88bebf307a5edb3acff03a8bdaeced101fed882af970185b499cfc93cd1f4afe724b192cff10c90b0effb09ec81f1ff09e6dcdaed03a480d0d503a29ef3cf01fc80b0b34c000601b5018090912697aa9f16f4b2f90c8082a70f000501b501a2f4ff018bd1d5018b86cf70eec325cfc121ca9516c9a70aa1a906dbd103b5e320000601b501c521bf210cc106001a01b501cd010100000dc702000cc72be5098609fe9afb82a507a9adafc5f903aa88feabb701ffd298cda10185f49989ff3ceeffe1d124c2ccd4970c9699c6dd09f0dea8f909ebb6ccfb03a5ca8dd303a3e7c4a901fcf9a1e555000601b901a8b5f726a9d2d916ffb1cf0c85e3910f000501b901a4bdf9018c94d3018bc9a971a4d525e1c721ca9516d4910aa69f1a000501b901b501000601b901e321bf210cc706001a01b901c601020000010700810dc502000cc92be7098609ffe6cadf8b07aac2d8f8f703aaccee9fd901fffaf5accf018689c3c8913cf8d8f29f24c8b5aaf90c9891e3d309f2a7e5f709ecff9dd503a68da1fd03a4aab4c701fda1c7cb019ffed28754b5ed9926afe097178386c10c87d8df06e4e59d03a580f7018caafd018bdfc771b6db25e7c921ca9516d7df0aa7f106dbd103b7fb0193000501a7013eed21bf210cc907001a01a701c4010006049501cd2beb098607acedabdef303abd4ce889d0280ccaeebab0186b498c4b53d8c8b93bb24d486d8bd0c9c829dbf09f5badff309f090bf8903a793cad103a5b0958301fdf2939773b3f1b949000501c401bbfb9303000901c401bfb69503000501c4018cd7d171dae725f3cd21ca9516defb0aab9506dbd103b98718000601c4018121bf1f0ccd06001a01c401bf01010000121001011719181601190f03031403010301121800070888010db902000cd32bf1098607b0ada7f7ed03ada09de5830281c6c589b50186f497feeb3da996c5a524e5c0dce30ca1eaf4a109fa9796ed09f4eab19703a8dd87cf03a6f8e5dd01feeb84c973eaeae74e000501aa01cea3cd03000a01aa01858b02000601aa019acf7290f92685d321ca9516e9e50ab08b06dbd103bad917000601aa019f21bf1f0cd306001a01aa01b8010200000db702000cd52bf3098607b1c2d1aaeb03ade48dd9a50281efa1e8e3018789c2bcfd3db2efd5f324eba9b3c50ca3e3919709fbe0d3eb09f6b381f103a9a09bf903a7bbd5fb01ff93aaaf73fd93a153000501a701d4b18b03000901a701c2f4dd03000601a701b0f972a2ff268bd521ca9516edb30ab1dd06dbd103bb9f17000601a701a921bf1f0cd506001a01a701b601020000000cdb2bf9098607b582cdc3e503afafddb68b0282e9b886ed0187c9c1f7b33dcffb87dd24fce3b7eb0ca9cbe7f90a80bd8ae509fb8cf3ff03aae9d8f703a984a6d502808c9be174b48ccf4ad4d9bf26e6d9c558000901a701c5c3d303000501a7018df3f772d991269ddb21ca9516f89d0ab6d306dbd103bcf118000601a701c721bf1f0cdb06001a01a701af01000601a701e52c83098607baed9cc2db03b2838cfbb50284b587e3d30188b496ae8d3e80b8dae32599eee9d50cb3a4f8c70a88acbbdb0a82f887c103adb9bec903abd2d7eb0281d5d8df758fd6f1490005019b01859cfb030009019b01c9f1ed030005019b018ee3c973b3af26bbe521ca95178aa30abeed06dbd103bfcf180005019b013ff921bf1f0ce507001a019b01a5010006019b01f92c9709860287cca79d9f018a89bf9bc13ee1b480ef25d485cda90cc6d799e30a988b9dc70a92ceaec503b2d989ed03b0efba970284e8d2db76c6ebb53d0005018f01c2a3e7030009018f01d2cea1030005018f0190c2ed74e7eb26f7f921ca9517aeaf0acfa106dbd103c58b180006018f01dd21bf1d0cf906001a018f018f01010000000cff2c9d09863efebfb2d925e5bfd1cf0cccbff0c50a9ce7d4c10a97a8a0d303b4a2c6eb03b2b88af10285e1c48d76fde4e34ad4d9bf27d4cca114aeafd70ad59f8905d59d9702f4abb1019185eb759dfd2789ff21ca9517b9990ad49706dbd103c6dd01eab97ae740fb21bf1b0cff0b950b8f0983038101e701a5694d372321150f0b07050301130d89010100001103010218010513180f020203010111010618030f010501180000000911011303023010020102020118120501040a02030102031801c9003c0101000100
      (by decide) ⟨786, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1423component_01Block80 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1423,1,true⟩,⟨1429,1,true⟩],1461,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1423component_01Block79 (.nil))
      33 2799 0xf8702000bbf2add098621c290f2a785148e8a91b183099284cddc8d06da83b0bb81038681c4c9af01ea80f5f8e97ac9d088b737dbd2f89921b6fec88f0b92aa98850985d9f6810980ebdd930381f3a7ab0380a3f4b101e7c597cd699fb9a34d9787ef238abde11586a5870b83a5d90581bfd70380f3810180a6ab7fe1b167d9bd22c8bf21ca9514ded909b6d706f4f303929d01f1ab7ae739bb21bf230bbf019f001901bc010f860200050db4010bc92ae7098621dfa5fda1d3149fc9feade50999fedcac8b06dfedffb9f70388d4f48ed901ebccc5d5cf7bb4a4bf91388c90cb9f21d489f9f90b9c83a8d3098dc9a6f70988d6f0d50384c38cfd0382f2a5c701e98ed4cb69fb83c54dda9c9923a981971598cdc10b8cf1df0585edf10383c1f7018195fd0180d0c768b3db22e6c921ca9514f0df09bef106faf50394fb01f2fd7ae739ed21bf230bc9019c001a01d701f5010100000205020117011813651601012b1a02021016000711f4010ef302000bcb2ae9098621e590cca0c914a389fac6df099bcaac88f106e183a8ecf5038998e482fb01ebf5a2b4fd7bc9cefda33895e9dbed21d9f2d0db0b9dfbc5c9098f92e3f5098a9fc1af038586a1a70383b595e501e9b6fab16a8dabff4de7d3bb23af8ed5159ca2b30b8ee7ad0586ddc3038484f50181aca70180e6e568c5e122eccb21ca9514f4ad09c0c306fc8f0395c101f3a77ae739f721bf230bcb01a0001a01c0010513aa0101070081000bcf2aed098621f0e5ea9eb514aa89f2f8d3099ee1cbc2bd06e3adfbd2f1038aa0c3ebbf01ecc6dbf3d97bf4a3f9c738a99bfd8921e5c3fe9f0ba1ebffb50992a5ddf1098db0e2e303868cc9fb0384baf6a101ea87c5fd6ab1fcf34e82c1ff23bba9d115a3cc970b92d2c90588bce703858af10181d8fb018193a168e9ed22f8cf21ca9514fbc909c3e706fec30396cd01f3fb7ae73a8b21bf230bcf01a1001a01bf01eb0100050bd101e902000bd12aef098621f6d0b99dab14adc9ef91cd09a0ad9b9fa306e4c3a585ef038ae4b3dfe101ecefb8d3877c89ceb7d938b2f58dd721ebacd5810ba3e49cab0993ef9aef098ef9b3bd0386cfdea50384fde6bf01eaafebe36ac4a5ad4e8ff9a123c1b78f15a7a1890b94c8970589acb90385cdef0181efa50181a9bf68fbf322fed121ca9514ff9709c5b906ffdd03979301f4a57ae73a9521bf230bd1019f001a01ba01e801000501ba01e302000bd52af3098614b4c9e7c3c109a3c4bad8ef06e6edf7ebeb038bec93c8a501edc0f291e37cb4a3b3fd38c6a7aef321f6fe82c50ba7d4d69709978294eb09928ad4f10387d686f9038683c6fb01eb80b7af54000601ba01aae7e523cdd28b15aecaed0b98b3b30f000501ba0186d3eb01829bf90181d5fb699fff238ad521ca951586b309c8dd07829103989f01f4f97ae73aa921bf220bd52c001a01ba01e201000501ba01d902000bdb2af9098614bf89dc8eaf09a8a7a9efa106eaadf484e5038db7e3a58b01eebb88afed7cf4a2eeb338e3b2e0dd2288b886eb0badbdacf9099bdecbe50996e4c6ff03899fc3f70387cc97d501ebf9a8e154000501ba014ed38dcb23dffac515b9c9c30b9e949d10000501ba01889ce50182def7018298d569d691239cdb21ca9515919d09cdd30785df0399f101f5f77ae73ac721bf220bdb2c001a01ba01d801000501ba01c702000be72b85098614d489c5a48b09b1ed889c8506f1adecb6d90390cf82ded701f0afb4ec817df4a1e39f399dc9c4b122abac8fb70bb98edabd09a597b9d909a098ab9b038cb2bdf3038addb98901edeb8bc554000601ba01a3d9972484cbb915cfc6ef0ba9d5f10f000501ba018baed90183e4f301839e896ac2b523c0e721ca9515a6f109d7bf078cfb039d9501f7f37ae73b8321bf220be72c001a01ba01c601000501ba01b502000bf32b91098614e989aeb9e709bbb2e6c8e906f8ade4e8cd0393e6a298a301f2a3e1a8957ef4a0d88b39d7e0a88522cea098830bc4e0888109aed0a7cd09a9cc8fb7038fc5b7ef038deedabd01efdceea954000501ba014ff4a4e324a99cad15e5c49b0bb597c510000501ba018ec0cd0184eaef0184a3bd6baed923e4f321ca9515bcc509e1ab07949703a0b901f9ef7ae73bbf21bf220bf32c001a01ba01b401000505e501a902000bfb2b99098614f7899f9dcf09c1e1a5bc8106fd838ab4c50395f5e1e9ab01f3c6d4a5cd7fc9cad0d339fec4eabd22e5c2f38b0bccc0fbd909b4f69bc509afeed29f0391d28997038ffa9bb501f0fe85c154000601b801aa81eb24c1d2a515f497e30bbcedfd0f000501b80190ccc50185c4970184fcb56bf6f123fcfb21ca9515cafd09e7f306dbd103a2d120000501b8013be721bf220bfb07001a01b801a80100050989010c872ba50986158c8988b3ab09cba783e8e507848382e6b903998d81a2f701f5bb80e1e10180c9c9c5bf3ab8dbce912388b6fbd70bd892a99d09beaf89b909b9a2b6bb0394e5839303938bbce901f2efe8a552000501b80150facdb724e6a399168a958f0bc8afd110000501b80193deb90186ca93018681e96ce39524a18721ca9515e0d109f1df06dbd103a5f520000601b801a321bf220c8706001a01b8019701010000000c8d2bab09861596c8fcfe9909d089f2ff970787c2feffb3039ad8d0ffdd01f6b596ffeb018189c8fff53ad5e6fffb2399f0fffd0bddfaffff09c38bc0b309bdfca8c90396aec0910394d48dc301f3e8d9d758000601bb01a2f39d24f8cbd3169593e50bce90bb0f000501bb0195a7b301878d910186c4c36d99a724b38d21ca9515ebbb09f6d506dbd103a7c720000601bb01c121bf220c8d06001a01bb018f010100000e8b02000c912baf0986159dc8f5b08d09d3a192b8e30789edd1e5af039be0b0e8a101f786d0bec70181b49dfc993ae999a19723a5c2adc10be1ebb9eb09c69ebaaf09c18dc9fd0397b4e8e50395d9edff01f4b9a5a35b000601bb01bde1e12584e6cf169cbdc90bd1fbd70f000501bb0196adaf0187b9e50186f0ff6dbdb324bf9121ca9515f2d709f9f906dbd103a8d320000601bb01d521bf220c9106001a01bb018a010200000e8302000c972bb5098615a888e9fafb09d88481cf95078dadcdfea9039dac80c58701f880e6dcd10181f49db6cf3b86a4d38123b6fcb1e70be7d490cd09cafaf1a909c5e7bc8b0398fea5e30397a2bed901f5b296d55b000501e80151e687c725978f8916a7bc9f0bd7dcc110000501e80197f6a90187fce30187b3d96df3c524d19721ca9515fdc109feef06dbd103aaa520000501e8013cf321bf220c9707001901e8010e820102000011040201183506060403120625020406100000001a0202010202011818100206142f05160201122d000a02fa010c9f2bbd098615b688dadee309deb2c0c2ad079282f3caa1039fbbc0968f01f9a3d9da890182c9c7af973bad8995b923ce9f8cef0befb584a509d1a0e5a109cc89fef3039b8af78b0399adffd101f6d3aded52000601bb019be4cf25afc58116b68fe70bdfb2f90f000501bb019a82a10188d68b01888cd16ebbdd24e99f21ca95168bf90a85b706dbd103acbd20000601bb019b21bf220c9f06001a01bb01f7010100000df302000ca32bc1098615bd88d390d709e1c9dffbf90794adc6b09d03a0c39ffed301f9f59398e50182f49cabbb3bc0bbb6d523d9f0bab30bf3a5be9109d4b3df9d09cf9ba0a7039c919fdf039ab3e08d01f7a3f9b9019ffed28752b6d39325bbdffd16bdb9cb0be39e9506e4e59d039b889d018982df0188b98d6edfe924f5a321ca951693950a88db06dbd103adc901eab97ae73daf21bf220ca30b950b8f0983038101e701a5694d372321150f0b07050301130df2010201be003d0101000100
      (by decide) ⟨730, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1423component_01Block81 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1423,1,true⟩,⟨1429,2,true⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 202 0xe01000501a7010e830200052401f90213061918180e05020101010f1c0201010c0206020103161900053401f50100050601e90100050601e50100050601d30100052201cf0205010117120715571d060118090c030d091300052e010200000dc90500050601c50100050601c10100052501bb02020201012a0718110202022e0f0710000501010114050db9020300000db90b00050601b10100050601a701000506019101000506018b020100000d870202210f0416030908061005290b010e05021900450101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1423component_01Block82 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1423,1,true⟩,⟨1429,2,false⟩],1431,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1423component_01Block81 (.nil))
      35 133 0xfcd0200050601c30100050601b30100050601ab0100050601a901000506019d020100000f890700050601f70100051f01f502080403114b1205054601123334010e050ef3020300000eed1a00050601eb0100050601e30100050601db0100050601c70100050601b50100050601ab010005060199020100000e9102010900430101000100
      (by decide) ⟨715, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1423component_01Block83 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1423,2,true⟩,⟨1429,1,true⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 192 0xe0100050199010e830200052001f90204051a18150249240c180a0e090109020202121500052e01f50100050601e90100050601e50100050601d30100051c01cf0204013e080301640d070a250a0f010e050200000dc91700050601c50100050601c10100052101bb021207182c0f060501052702030c07020410050db9020300000db91c00050601b10100050601a701000506019101000506018b020100000d870207020406011503440413054501015a0b05101205021d00450101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1423component_01Block84 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1423,2,false⟩,⟨1429,1,false⟩],1431,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1423component_01Block83 (.nil))
      35 133 0xfcd0200050601c30100050601b30100050601ab0100050601a901000506019d020100000f890700050601f70100051f01f502130b010148130202131c011701020e050ef3020300000eed1a00050601eb0100050601e50100050601db0100050601c70100050601b50100050601ab010005060199020100000e9102010900430101000100
      (by decide) ⟨715, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1423component_01Block85 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1423,1,true⟩,⟨1427,1,true⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 2261 0xca32bbf098615b99c9583e109dfe9f2a4cf079389b1d6cb039ff8d0e1c501f9c8b0bac30182dce2c39d3bb5e6fbd323d3bde3e50bf194cbf709d2d69fcb09cf9ba0a7039bc7b599039ab3e08d01f6f7d38f53000601b201a7f18525b584eb16b9b68d0be190930f000501b2019abecb0188ea990188b98d6edfe924f5a321c4931693950a88db06dab703adc920000601b201af21b9220ca306001a01b201f5010006078001ab2bc7098609e6979fa2f70797ddeca29303a287dfe0fd01faeb86a0cb0183b1fd97953bdcc4c4db23eadca99d0bf8f48ddf09d8fb839309d5bde38f039dd3d6b1039cbfa18501f898cdb74b000601b501ddc4bd25cdb6b316c887850be8e59b0f000501b5019cca930189c3b1018992856fa881258dab21c49316a1cd0a8fa306dab703afe120000601b501d721b9210cab06001a01b501eb01000502e701e702000caf2bcb098609e9adf5e28b079a8889c7f703a38fa7a0d901fbbcb193cf0183dccac1913beff3a99f23f6abcbf90bfce3eed309dc8db4f709d8cf84c3039ed9e6fd039dc581c101f8e98acb4f000501b20152f8ae9925d9cf9716cfafc10beccfdf10000501b2019dcff70189effd0189bec16fcc8d2599af21c49316a8e90a92c706dab703b0ed20000501b2013deb21b9210caf07001a01b201e601000602e701bd2bd9098609f4bda4bf9107a29bf08c9503a6e9e1bfdb01fdd987a69d0184f1d994833cb3d7898d249f8185bb0c8aab81e909e78de39509e3cbb9b903a2afa18703a199939301fb82e0d14b000601b501d6a09b2684a5f516e8fd930bfa84cd0f000501b501a1a495018b8c87018ada9370cab725c3bd21c49316c28b0a9e8506dab703b4d720000601b501b121b9210cbd06001a01b501d5010005049401d102000cc12bdd098609f7d3fafea507a4c68db1f903a7f1a8ffb701feaab299a101859ca6bdff3cc785edd124aad0a8970c8e9ae2dd09eaa094f909e6dcdaed03a3b5b1d303a29ef3cf01fbd39de54f000501b20153f189f72690bed916f0a5cf0bfdef9110000501b201a2a9f9018bb8d3018b86cf70eec325cfc121c49316c9a70aa1a906dab703b5e320000601b201c521b9210cc106001a01b201d001000608df01c72be3098609fcb5fcdd8307a885b9aacf03a9bcd49f8101ffa4b2c5e70185dc9abcf93ce48c84b724bc879ca10c9482b48b09eefbdfcf09ebb6ccfb03a4fecac503a3e7c4a901fccbf9c3019fe1fdb15499a8c126a2e3ef16fba2a90c83cef706e3c9cb03a3f2cf018bfbc5018bc9a971a4d525e1c721c49316d4910aa69f7f000501ad01b501000601ad01e321b9210cc706001a01ad01c901010000000cc92be5098609fe81a7fccd07a99ac7fdc103aa80b7feef01ffcd87ffa90185f1c191f73cede3b6d924c1eeedcf0c95faa4c509f0c4f8c109ecff9dd503a5c1d2eb03a4aab4c701fcf4988d72fad0e356000501aa01a8f0a103000901aa01bcd99703000601aa0191eb71b6db25e7c921c49316d7df0aa7f106dab703b7fb17000501aa013eed21b9200cc907001a01aa01c701000504d601c302000ccd2be9098607abc4e5a3a503ab87ffbecb02809eb2f2ad01869c8ebbf33d81929b9d24cdbe90ab0c99ea85b909f3d7aaa509f090bf8903a6c7e3b703a5b0958301fdc4d5a1739f9b8f4d000501d501b5898503000901d501beb89303000501d5018cbeb771dae725f3cd21c49316defb0aab9506dab703b98718000601d5018121b91f0ccd06001a01d501c2010200001b0317311104021418050d0803010e000000070f0102183005131106170101020a070528000d01d701d32bef098607af84919bfb03acd3aade95028198b39ef30186dc82baed3d9e98b28324def584b50c9fd1d6e709f8b2f4fb09f4eab19703a890fca903a6f8e5dd01febdb0ff73d68ad149000501d701c7ae9b03000a01d70186cd02000601d70181a97290f92685d321c49316e9e50ab08b06dab703bad917000601d7019f21b91f0cd306001a01d701bb010100000a04020216031e23010201201f0b0101100000000402010201020217170118015d1a2d100c01122c000a06cd010cd52bf1098607b0999feeed03ad978ebe830281c188d8b50186f1a98feb3da7efe4a524e4dcd5e30ca1c9c7a109f9fc8ded09f6b381f103a8d484cf03a7bbd5fb01fee5cfc973e8afe74a000501aa01cdbacd03000901aa01c1f68b03000601aa0197cf72a2ff268bd521c49316edb30ab1dd06dab703bb9f17000601aa01a921b91f0cd506001a01aa01b901000502d101b302000cdb2bf7098607b3d8cbe7c303aee2b9ddcd0282bb8984fb0187b19d8ee53dc4f5fb8b24f693c9ed0ca7b198cf09fed7d8c309fb8cf3ff03aa9d9dc103a984a6d501ffdeaba7749f9fa94d000501a701dfdfe303000901a701c4c4c503000501a7018ddac172d991269ddb21c49316f89d0ab6d306dab703bcf118000601a701c721b91f0cdb06001a01a701b201020000000ce52c81098607b9c29585fd03b1b5acbcf3028486b4a4c501889bdeb7db3df5aaf6b5259399e0d30cb188caf10a86c5d4fd0a82f887c103acecc6ff03abd2d7eb0281a7c49974fad9974ac7a9b926fe9ddd580009019e01c8f1fb030005019e018ec9ff73b3af26bbe521c493178aa30abeed06dab703bfcf180005019e013ff921b91f0ce507001a019e01a7010100000d9302000cf92c95098602879d8ae3d90189f0e189c73ed694ed8925cda68e9f0cc4b7afb50a96a1cdf10a92ceaec503b28b99fb03b0efba970284b9f5fd76b1ccf3470005019801bb99d1030009019801d1cce7030006019801a8fb74e7eb26f7f921c49317aeaf0acfa106dab703c58b170006019801dd21b91d0cf906001a019801920100050198018d02000cff2c9b0986018ab0d588c13ef39b83ef25dedd82a90cca9f80e30a9afd98c70a97a8a0d303b3d4b2ed03b2b88af10285b2d1db76e8bcb54ac7a9b927cdbee714aadce10ad3aabf05d49ba102f3e8d70190ebed759dfd2789ff21c49317b9990ad49706dab703c6dd01ea8f7ad140fb21b91c0cff0b930b8f0983038101e701a5694d372321150f0b07050301130d8c010200000d89020e030c041a010201010d04130204040410050201ad00390101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1423component_01Block86 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1423,1,true⟩,⟨1427,1,true⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1423component_01Block85 (.nil))
      28 2310 0xef702000bcb2ae7098621df89e1f4ff149fb987c6990999f783b79706dfe8ad97b30388d2abe7dd01ebcb80d7eb7bb3bda7f5388be1d7fb21d3ede7fd0b9bf9f7ff098dc1d8b3098a9fc1af0384c0c8910383b595e501e98d91d769faaaf94dd9db9d23a8e3d31598bbe50b8ce8bb0585e9d50383bfb3018195910180e6e568c5e122eccb21c49314f4ad09c0c306fc8f0395c101f3a77ad139f721b9230bcb01a0001a01bc01f601000602ff01cf2aeb098621eadcf4b1f314a6b7dfb7c5099d8dd9f6ab06e292cabd970389d9f3a7b901ec9cabcaef7bde8ad1f1389f90bcbf21dfbd8ad90b9fe9d8f30990d48a97098db0e2e30385c6d8dd0384baf6a101e9ddceeb6a9ef5a54df4c4f923b4fcb7159fe4a10b90d2ff0587c8d10384c5970181c1dd018193a168e9ed22f8cf21c49314fbc909c3e706fec30396cd01f3fb7ad13a8b21b9230bcf019b001a01c301ef010103000604b4010eed02000bd12aed098621f0c6bdd0ad14a9f78bb09b099ed98595f506e3a7d99089038a9dd787a701ecc58184b17bf3b1a6ef38a8e7eee121e5a4dc870ba1e1c9ad09929da389098ef9b3bd038689e1830384fde6bf01ea85edb56ab19abb4e81f9e723bb88e915a3b8bf0b92c8a10588b88f038588890181d8830181a9bf68fbf322fed121c49314ff9709c5b906ffdd03979301f4a57ad13a9521b9230bd101a0001a01b701ec01000507cd010bd52af1098614b0f5e3a1c709a1efdbd58906e5d1f6b5ed038ba59ec78301ed96abf7b57c9dfed0eb38bc96d3a521f0f3fee30ba5d1aaa10995afd4ed09928ad4f103878ff1cf038683c6fb01ead6aac951000601ba019ce3c323c7a1cd15aae0fb0b96b2e50f000501ba01868ded018284cf0181d5fb699fff238ad521c4931586b309c8dd07829103989f01f4f97ad13aa921b9220bd52c001a01ba01e501000504dc01dd02000bdb2af7098614bbb3e78bc909a6d1ddb3e706e991a2aec3038cf0c9e6cd01ee90aca3fb7cddf2cfe538d99cea8b2282aaf2ed0babb8fbcf099a8b9fc30996e4c6ff0388d98ac10387cc97d501ebcf86a754000501bb014ec5828d23d9c6e315b5ddd50b9c92cb10000501bb0187d6c30182c7c1018298d569d691239cdb21c49315919d09cdd30785df0399f101f5f77ad13ac721b9220bdb2c001a01bb01dc0102000001070081000be72b83098614d0afeedfcd09b095e0f1a306f08ffa9fef039087a0a5e101f084acfd877ddddacdd93993a997d722a598db810bb7889eab09a3c2b4ef09a098ab9b038bebbca5038addb98901edc0bde35b000601e70195bfa123fe918f15cbd7890ba7d2970f000501e7018ae7ef0183cda501839e896ac2b523c0e721c49315a6f109d7bf078cfb039d9501f7f37ad13b8321b9220be72c001a01e701c90101000001012d031365130201121b050d010902100000001c032e070315031004160318030908020201122c000a0acc010bf32b8f098614e5abf6b3d109b9d9e4aedf06f78ed2919b03939df6e4f501f1f8add6937eddc2cbcd39cdb5c5a322c886c3950bc2d7c18709acf9ca9b09a9cc8fb7038efdee89038deedabd01efb1f59f51000501ba014fe5fcb524a2dbbb15e1d0bd0bb391e310000501ba018df99b0184d3890184a3bd6baed923e4f321c49315bcc509e1ab06dab703a0b920000601ba01bf21b9220bf306001a01ba01b7010100000ead02000bfb2b97098614f3a9a696a909c08791ad8706fbe38cdce30395ad85e4ad01f39b83bc9b7fb2dd9fc539f4938eab22dfa588cd0bcab782ef09b39eade309afeed29f03918a8fa1038ffa9bb501f0d2efc75a000601b8019bcfed24bb8d8315f0a1b50bbae6eb0f000501b8019084e30185aca10184fcb56bf6f123fcfb21c49315cafd09e7f306dab703a2d120000501b8013be721b9220bfb07001a01b801ac010006038d01872ba309861588a5adeaad09c9cb94eac30782e1e4ce8f0398c3dca3c101f58f8495a70180b2c59db93aae9fbbf7238292f0e10bd686a5cb09bcd5c38f09b9a2b6bb03949cc18503938bbce901f2c4a78351000501d50150ec8d8124dfd7af16869ae90bc6a6b710000501d50193968f0186b285018681e96ce39524a18721c49315e0d109f1df06dab703a5f520000601d501a321b9220c8706001a01d5019b010100001203010105141105230204020202192d03031218000704c7010e9302000c8d2ba909861592e3b1d4af09cead96c9a10786a190c6e5039a8f87c38b01f68984c1ed0180f2b99cb33acba5d2dd2393c9e4eb0bdbedf6f909c1b18de509bdfca8c90395e5d9f70394d48dc301f3bd82e156000601b80194abcb24f1fcc5169197c30bcc869d0f000501b80194dee50186f4f70186c4c36d99a724b38d21c49315ebbb09f6d506dab703a7c720000601b801c121b9220c8d06001a01b8019201000504c7010c912bad09861599e289c5db09d1c3ed88b50788cbadecc9039b96cf82e701f6daafb4f101819d86c6af3aded4b7a1239f9987c70bdfddd7ed09c4c3bfc909c18dc9fd0396ebeac30395d9edff01f48dbff552000601b801af95a724fe95a91698bfff0bcff0e10f000501b80195e4c90187a1c30186f0ff6dbdb324bf9121c49315f2d709f9f906dab703a8d320000601b801d521b9220c9106001a01b8018d01010000000c972bb3098615a4a08dafdd09d6a5eee793078c8ad9e59f039ce1faa2b101f7d4afe1b70181dcfac5a93afbdace8723b0cffbd10be5c5a99b09c99f8a9f09c5e7bc8b0398b583b50397a2bed901f5869bd358000501d70151d7b3f12590babf16a3bcd90bd5d0c710000501d70197ad9f0187e4b50187b3d96df3c524d19721c49315fdc109feef06dab703aaa520000501d7013cf321b9220c9707001901d7010e85010100001d071632040b03010301011810080c0304040101141b000701c0010dfb02000c9f2bbb098615b29dbd92b509dcd39be5bb0790df94b0e7039ef189a1e901f8f785c7bf0182b29599a13ba2b8978f23c7eec1890beda4eb8309cfc3ede709cc89fef3039ac1a4cd0399adffd101f6a795fb019fe1fdb1528d87a925a8ec8716b28dd10bdda5cf06e3c9cb0399b8e70188bdcd01888cd16ebbdd24e99f21c493168bf90a85b706dab703acbd01ea8f7ad13d9b21b9220c9f0b930b8f0983038101e701a5694d372321150f0b07050301130dfa010201b900310101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1423component_01Block87 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1423,1,true⟩,⟨1427,2,true⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 177 0xe8f020100000e870800052101fd0208030201012e136b0d062c09080b010110050dfb020300000df71c00050601ed0100050601e90100050601d70100050601d30100050601cb0100050601c90100050601c50100053c01bd020807181301040e0a482706010101300d0804121500051c01bb02160201011507220a11061914030c01010602030114050200000db51d00050601a901000506019501000506018d020100000d8902010900450101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1423component_01Block88 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1423,1,true⟩,⟨1427,2,false⟩],1429,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1423component_01Block87 (.nil))
      36 252 0xfd90200051a01d102031324480e040310010703010c0f00051e01c70100051e01b70210071b0e05052d020f080218020f07011200062401af0100050601050193010fa102013114150202022e0101010d0402020410050200000f8d0217010f1c1e09080b100416010115030110050f8b020300000efb021402011a12041a110712060e0a0d08010201124900054001f70100050601f10100050601ed0100050601e70100050601dd0100050601cb0100052201b90211091206181305140101010129060e040302010214050200000ead1d000506019d020100000e950211030301210f170a080713051501011a10050e9302031e00450101000100
      (by decide) ⟨714, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1423component_01Block89 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1423,2,true⟩,⟨1427,1,true⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 170 0xe8f020100000e870800052101fd021904012c1e0b0202020202151d01140510050dfb020300000df71c00050601ed0100050601e90100050601d70100050601d30100050601cb0100050601c90100050601c50100053601bd020405012d01031106720619130e0107081200061801bb021f3d0c040d061913020201090205070210050200000db51900050601a901000506019501000506018d020100000d8902010900450101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1423component_01Block90 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1423,2,false⟩,⟨1427,1,false⟩],1429,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1423component_01Block89 (.nil))
      36 275 0xfd90200052201d1020702020117191a300a0705020908010102020101141700052601c70100052601b7021208030101170218220a020101121a010302090204040301181b00052a01af0100050601050197010fa1021a12041a11040318110106090103030101020101010216050200000f8d0219190a0806180d0405021614050b0304050312050f8b020300000efb0243010201015906190a0701040b0404040301125100053c01f70100050601f10100050601ed0100050601e70100050601dd0100050601cb0100051e01b9020d0a01183c0a01012e0105050604020410050200000ead19000506019d020100000e950219061108300a03040201010101010a1a0c1912050e9302032000450101000100
      (by decide) ⟨714, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1423component_01Block91 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1423,1,false⟩,⟨1427,1,false⟩],1429,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1423component_01Block90 (.cons rankEight1155Head1423component_01Block88 (.cons rankEight1155Head1423component_01Block86 (.nil))))
      23 5062 0xfd70240030a02012f01201f120a050fd302030f1a070f1110090101020102010e050fcf020e010e111f11040e0d040a050fcd3300050cbc011110401d0101010a0f05110210050fc9021002010b16170402021a000502da010708080112050fc30201010a070e021038261202060116000506c0010fbb020c020101031c02100a01020e000505c1010f010005149e0116050fb5040006109d01110120100e02220902030937080101060116050f9f0214020228060a0402020b13010c050f9d0207040201010b06100d02430b0102020e0f010f0214050f8d02130a0414090201010a2106010c050f8b021601011e1956000516f801060100051ab0010510b601f9022d030e020a06100904020110020e0704020412050ef3020120090749051b06010a06012500050ec1010a0402020d010a054109000508f901200f0200050ed601e1020203000542010d0100050ed9010f11090105020600050ebf0119060a0502490103020b140c06010e050ed50210010905020d050e09070f0110090602102400050ecd010101000511b501010648110505000516d301021c0314050ecf0201021c04011238110501010a0609100104031a00050ec7010101020b030904030a420d04010101100e070405010216050ec50201012901040202052300080aac01211112050eb70600060398012109014b0400050fa4010f010f020400050ebf010f021e0c06050600050eae010e0209071110050e9f020907100f400604020201120f0105030102021c00050cb30193021c07100a06092106100d02114e0f00050fd5010e8902000510da010a080d0f0205000607f901210902020414050dfd02020312081b0402020306080210030204060212050dfb02020c010a0626000502e0014e0101200f020600050ed1014f010a0f050215040800050fd8010110020304050005019201f10211101003020700080d9d010b060d010312050ddf0201010c000611ce01055f01090b010f03100114050dd9020c000601f1011e520f0f010b0709060210050dd302110101211302040103020a0106090501010821000607cc010dcd0214010101011d0112030204040203080b040f07021700050ecd010b0609060110100302040115011201020301070114050dbb02121a00050ef40101050123020406030e18050101020e00050ed101030100050189010a671a1501010c050dad0201060d030e024f030c010b1806090e050da3020f02021e1323000712bf0122010200050bb5010706dd010da1020300051fcb01050dab01220d01350400060d800128160f0201011a050d9d02020c010e1102100b021d08030404030110050d851f0005059e01050de401020e01010907381008000705b5010a060d030801070120050d8302060d11101a020201010904030f010207040412050cff020202020f010c103f111719080c050cf90217270c01010110010e3e000502c7010e050ce5020209020309071d0c0005029c01140b130110050cdb020610010a06020805010b13000511bc01110100050ebb01071a05010d1c15020d0201010c050cd3020d020240130903040302040403010e2000050ec5010202230d020c02020109101006010110050cc90209170e020f1900050a9401030d03050404030802070a00050ecb010f010005038c010b161d010b050704070d030112050cc10249050715060d01020d031e01011e00080ecd010210031e07030107000611d70116020406020500050ecd011001101d030a050119070904031907202d01010214050cab020b130d170a051a07030204080c050ca30219020203100f01120e100b0202030102040401013e00050ea3019f0209050f0310100902020c11040209070110050c97020904131009040309070f01090402010a060112050c91020202201c32000502a701030704010109070700050e9f018d02010204010640191c04400f0a05061000050be101870204020400050d9f0106010906013f1e030906010805020216050bfb13000530010c1005010a0738130202100e0b010e000710e101f30209020202010d130f030703020101100d01011400080bfd011a050be702040f1503090738110202100c0408040810050bdb02491b000644012d080406110504040305040b0007028301d5020a0404000505b901100d08030005088f010a06010300050781010801081a050bd102040900050aa9010d03050204000701d9011302040f0605000501ac01cf020a040c04020120050402020101110f030102030116000601b2011a050bcb040006019401051b01041003380400050da3010a050f080404041a050bc902040d00060d9e0110050200050efa010605bc011501000507b5010bbf0211020202100e0f0603040d000609e4011010030114050bb302040101110d021103020402020309040201180106011e00060ec701050789010f0113020405011109070701020d000605fb0118050bab020d0202200c0a0b00070ed4010e030907090302010216050ba70d000705ad01060d010c0202560301030108000507bf010115040202020220050b9f022019041211091004020a26101e0c1a000603fe010b9902019d000001030f201a0906040301190e03041006051800050ff301040d030104332a3101010c0503020102100000130008169201cf0212030122100a05090005049a010801070110050fcd0204221e10021906010a20102619080e050fc90201011e1002391713100707010c050fc3020e020110100e0904020102021706010d020212050fbb020b0201120f110a1807010b0407010e050fb5021701120e10070402030f010a03030803020412050f9f021e03020e100b020101110e01030601047e00060a83010f9d02000601f601106905010f021f0b08060910050f8d020c061e14090102010f02120d01010e050f8b020a3006020a010101030c020906010d0410050ef9020239000509c6010f020f4b0302010b16050404030114050ef3020201122901040209040201210c050eed02010203020b1003020e3f0a170e0a020710050ee1020402030e020208085704010210180502010112050ed702500005069d01020c02090403490402010e021009020f000501a101d5020103000644010d03301025040402010d1f1408050416050ed102010a0f06030b4309061f020d03010e050ecf020b050a070d050e090302012107010302020212050e3c000a09a60111080106510905010119170114050ec5020c010e03330d39370b0203010c050eb7020f011e1507051002090702032e000502cf010112050ea702012102130301030d000506c401010d020102050103020416050e9f0203100d020602020217000553010e0906110112050e93020e0121020e05030101020201011504040302051d000513d30118050e89022009010610020e0504050101100e0101070301021900050b8e01050dfd020d020a06012502020c000606d001030d0b0e080114050dfb0204010f020129070f2e03101c14020b0410050df7020921000502cb01020d100a01063f0e130d120212050df102160f03220304050b0106191c000508a4010ddf02120401110a16030204170e020e01010110050dd902100a091b00081e01020c0f0201020c020114050dd3020e0101100f0b04150005038b010504d5010904030300076c01cd02110d031a0603020301030201100102070702070814050dc5021b000504fc010f030e09073810020209000504f001140704030118050dbb0202020203102907300905020e022907090103030114050db90213020201120e130202022d000504d4010a050e02010504070118050dad024b021c0403020e0302040401020e120a030412050da30210091a0101042b000505f601060f01090910050da102011f1301020402021002110207080e050d9d02281f1f00056b0104120404020108020710050d85020403020e100f01440504022a06020e050d83020b1228032500060388010302080404000502ba01ff0204162b060f2c02030f1f041902040e050cf902090202011d020110120b01070414030110050ce5020c010109160b10250301020406020e050cdb020307010202010d030e0c060e0101300110050cd502115300050281010e0201100d020e23100110050cd30211072017040202010906010d0201090104012100053401cd021105010e02012703010202110906010512000602f90116050cc9024904020b16020d0e020110090501010b021600064501c7020a04030f010a160704021305040e01010202030114050cc1021104021e010e11050e0504042700054701bd0202020c01051110070a000503880111090f0502010114050caf02110402010d020325040212010d081a0005048b0106019401ab020702021201100a054e0c070d03110e050ca3020a050101192402010f0a06030601040410050c9f020202030a2607020202021f0101090501010112050c97020442000701900110104c02010101100216030b000502f2010c91020a0402010f0e031008010d000701e201070201030005018701041a050c8d020a020211220801030101010e030504040b010402010116050c870201050109200708280005019e010d01020d0101110114050bfb02050101120b1c02020101012008031b000604ab0114050bf30211020201010e020a1f0e0007018e010f0a07050404020218050be7020a04030d030f16040601091c04080e050bdb1f00067f01110b0201124907090709070803020414050bd5020d0601100d0201100504070d0206040624000501a1010416050bd10229061110090c04070f01050404030701031700050b0116050bcf02040600061801190202035906100118050412050bcb020301021300050387010d020a040c470906010e1f0414050bc90202021300053e01102a04020109040329040101010925120807021a050bbf0201020406012015040502190712010201030403300907190818050bb302112f0803023a00065101010e11010105040202030116050bad02393007090202021e1013290403010e050bab02090202030f110f04020404031009070b020412050ba7020302010e2204024100050a0102160404080202010102010318050b9f02019700000fc502000b9f2abb098620def796d78313d2c7c0e7b508f6fdcc80bb06c697eaf7e702fcff99aae901e4cca8e6bf77deeadaa136b6df868f20d485ea890af1acce8308eaf7b4e708e7e1d1f302f8fd91cd02f7f5f0d101e297f0fb66e7f9954bb2d0a922a2d38714c7fed10ae2d4cf04f2d58102f7ffe77daacd7cfdd165b8dd21e89f21c49314a4f9099cb706e1d30389bd01ec8b7ad1389b21ad230b9f01b3001a01f201c4010200000602020201180e070201187502010e1f05111700050101011800000011020215161d1401021915011105010102011218000b04e501a72ac3098620f69dbbd0eb13e0c4f0ca8d08fdaaf8fee306caeca5c3af02ff8ea8aaa101e5eefeccc778b485ae9936ddbccf9720eba4afc10af98c8feb08f19c98af08ee8494db02fb89b2e502fa81b1c901e3b8eba367b18ded4be8a3e122bb84cf14d6cfc90aeaa9d704f692f902fa8baf7e83e57dd6c96680f52280a721c49314b3b109a2ff06e6bb038bd501edb37ad138c321b9230ba70199001a01ba01b501000508a3010bab2ac709862181f0ce8ddf13e7c3c8bbb90980c1cfbdf706cd96c2e993038095efe9fd01e6c0a9bfcb78ded2d89536f0ebb3db20f6f3d29d0afcfbf0df08f4aeca9308f195b68f02fc8fc3b102fb87928501e489a8b767d5d8994c838dbd22c79db314ddf8850aee949b04f7f1f502fb91937eb0b17e838566a581228cab21c49314bacd09a6a306e8ef038ce101ee877ad138d721b9230bab019a001a01bd01ad010100000fab02000bad2ac909862187da97ac9913eb82f4b48f09828cfaddc106ceabd1bc850380d9d3c9eb01e6e8fef98d78f3f9ad9336fac2e5fd20fcdba3cb0afef3e19908f5f7e38508f2de86e902fcd2cbd702fbca82a301e4b1c78167e7fdaf4c90c2ab22cda9e514e1cca30af089bd04f8e1b302fbd4857ec6d77e99a366b7872292ad21c49314be9b09a7f506ea89038da701eeb17ad138e121b9230bad01a3001a01ee01aa01020000140101024815011901130503090304020301120000001e010202013018031101032606040c020602022e000d03bc01b32acf0986219996f387c713f5c0f89e910986eefcbc9f06d1eafdb4db0382a4fee9b501e7e2ffa5d379b3edac8d3797c8fce3218e9297d50b84dbb2c708fad3addb08f7b7f8f702fe9be4c902fd92d2fd01e5aaa2df689eecf14cb8e0f522dfcefb14ecc8fd0af5e9a304fbafed02fd9cdb7f89c97edbfd66ed9922a4b321c49314c98509aceb06edd7038ef901efaf7ad138ff21b9230bb30199001a01d2019f0101000002190e22140315030f1c03040c12000701ec010f8b02000bbf2adb098621bc90aabea3148abcfff2950990b2fff9db06d8e9d5a6870385bbd5a8c901e9d6fffedf7ab3d5aa8137d1d5aaaf21b0ffffe90b90aad5a309848ac3870980ebdd930381ae96ad0380a3f4b101e79bda9b698ccbf54d899e89238499a71582c2b10b81a8ef0580cce10380ae8701808fad7fe1b167d9bd22c8bf21c49314ded909b6d706f4f303929d01f1ab7ad139bb21b9230bbf019f001901ec010f8a010200000e01182f1303011b14060a0903010e000000040201020101011812011d6c060302010e192101142d000a01c3010bc92ae5098621d9a098d6c5149bf9dbcdc30998abd897cd06ded39ec4c103888ec887ef01eba2ab9ea97b9e96d2f738828aa5d921ce8696cf0b9a8287c5098bf8bfc10988d6f0d50383fdbfeb0382f2a5c701e8e4f38d69e885e34dcca6af23a2d7a11594e7c70b8af3990584fa970382fcc10180feeb0180d0c768b3db22e6c921c49314f0df09bef106faf50394fb01f2fd7ad139ed21b9230bc90b930b8f0983038101e701a5694d372321150f0b07050301130ef9010101b900250101000100
      (by decide) ⟨714, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1423component_01Block92 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1423,1,false⟩],1425,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1423component_01Block91 (.cons rankEight1155Head1423component_01Block78 (.cons rankEight1155Head1423component_01Block77 (.cons rankEight1155Head1423component_01Block75 (.cons rankEight1155Head1423component_01Block73 (.cons rankEight1155Head1423component_01Block84 (.cons rankEight1155Head1423component_01Block82 (.cons rankEight1155Head1423component_01Block80 (.nil)))))))))
      22 3815 0x10700810fcb06000503d901101a0607170b06020c050fc9020b02122d0201030e0d03090105020e050fc31f00057f010d030208460d030700055c01100112050fbb0202010a04310a040c05130a050fb502126b0f21040f130d0c0601010c050f9f020b17020c0c0102230f020a050f9d0214040e100d0101010e0b04030943000503d40112050f8d020a040111020e0e020a0610090402010203040402010116050f8b0216100e020208022700050bda0101060503010406000502dc01f9020102100a061008000505bf010a1004031110050ef30202030d01020d0309014f05121009060210050eed021320000502ed010a080e090601190104010108030d00055c0118050ee1020402020109070e0209070f00051e010e0c060d01020116050ed7020b010101010b0501020d010e0249020202012009040416050ed5021302050b13041504220402030105010210050ed102160806101902420006360108050103000508bc0114050ecf02010600070699010609090d39110600055c01100f0e010318050ecb02071e0a0d000902aa010e0d0b01010712050ec502180e070b1009020202100b030d03030110050eb7021030020701040111020805010503012f0005400114050ea7020d02130d010c0b040d000505b0010e0210090812050e9f02130203100d0d061100060b0111090501040008098e01011a050e93020407000506960107120e3f0603010202021e10030114050e89020b030a05010d02010d50020326090e050dfd2500090186010d03220d010a06300d02011c1408070218050dfb021d170a0b04040c070d0b1f000605c00110050df7020401010b06290709072d0101111816020206080114050df1021e091501400f01011d0c01070c050ddf020a020101190402010d0338150201021c0209060214050dd9020b022313020401020201110e01010357000501ee010601fc011a050dd30214020101100f0113020404150b0307010116000707f10118050dcd0202121a060109072a060d020b0659050310050dc502031805140204070d1302060502020e050dbb02160101020e100a090204040102100e053d00077501b9020b0501090624020406010d03020e0904030112050dad02060a10070e01013f10011a060207040410050da3021f0a071003020435000506c7010b14020201020406010116050da1020c020d060905150204060109061a070110050d9d02100b07010204070e02050402020302010203010814050d85023d000505f0010f011009074906000502f6010a0f07020601060218050d8302130e00055601020c020a061201020202020213100502020202041a050cff02020d0b150a0e0301020310180501010210050cf9020b030e0f0d0d043500051d010501000501b401070114050ce5020908000504b901061118030006028f01110f1212050cdb020208010201010a050230021e0805020210050cd5020b0b010e01022d021b0610010c050cd3020a010301010e030f030b12011e130e050ccd020a040338450005190103020b01010e0410050cc9021102020101112008040201010d0c04030801021f000601cc01c7020501010f2803010900057e0110040803000503b30114050cc1020a0600051d010b061b030005770115040703020500066201bd02071004000501b5010f311504040310020b0508060114050caf11000701d8010a073d0309070504070110050cab020a040101010d020a140a0301020210130102040814050ca32700051c011a040201170406000501f1011105010504060216050c9f020c000801b50109054225040202020a370902020416050c97021103020110011f081b00066b01020e0b020e02030116050c91020512100f01090103031009060901021c000564010c8d0204010f2309040c070904010101050301130006590116050c8702060a1412010906110d0101060301070110050bfb02090401010a070d031906100a040201052a00070296010118050bf3020a070d0c07190402010f030b02090302030112050be7020601290c020223000601f8010f0c02020a0812050bdb0204030f1011190712000501ef012f2f130110050bd50202020b000501d0010a070f010f01381104020e03100805030118050bd1020f02020203100d02010f0604030101010b0b04040201090601011a050bcf02040202030904030d520a3f0005019c0109040315030102020418050bcb02041211151200053501100303020202020b06010214050bc90202020203090b0c100504040201190f01060212050bbf022901061009070f010503010302010110090501010703010203011a050bb3020101020101021210010f4307171b5400053601ad0219030201110f01130202020101020201100d020604021800050101011c050bab02121a370902020101011f2a04021c020410050ba702040101020c120212390d0405010e0318080112050b9f02019500000fc138000507c901bd098620e4e782b8a513d68acea1e308f8cad28fad06c7ae9a8ba102fdc3c6858f01e4f5aa838977f4a8a69736c0c0eeb920d9f3dbef0af3a6c9a508ecc2a6a140000607c901f9c0e28b04000607c901e2c0baed66fab2834bc093cf22a8e68114cbd6e70ae4cbf904f3c5b702f8c3a17dc18b23000a07c901ca9502001007c901e701000707c9011a01ba01c001000807c901c5098620fc91beb3fd13e48abf85cb08fef99182c506cc83bfd79902ffd385d69701e6989d80c178c9d29edf36e7a5b0f120f196b6f70afb87bcfd08f2e89a9940000607c901fbcdb3b304000607c901e3e1d28567c3d3eb4bf5f0d722c19bf914daaaaf0aeca2b104f783ff02facf997e9ab323000a07c901ca9502000f07c9017ae738c321bf230ba709001a01bd01b101000507c901ab02000bab050006068c01e6dcb1e913eb8ab7b7bf098290b0bc9106ceae92bd950380dae5bedb01e6e9d6bf9d78f4a79b8336fad7d28d20fce7e4bb0afef7f6e908f5fb94953b000607c901fcd3dc8704000607c901e4b29dd167e8a4df4c90df9b22cdb6f514e1d4930af08dcd04f8e3a302fbd5957ec78723000a07c901ca9502000f07c9017ae738d721bf230bab09001a01bd01aa01000509a401a701000507e701cb0986218dd1abb0df13eecab3d0b90983dc8098f706cfc3bbf09303819ed5b2fd01e792b39ecb7989d1d9953784b0e2db2182d0bb9d0b80f093df08f7c4d19340000607e701fd96f0b104000607e701e4dac3b767facd994c9e96bd22d3c4b314e5a9850af2839b04f9d2f502fc98937eddb123000a07e701ca9502000f07e7017ae738e121bf230bad09001a01be01a60102000001070081000bb32ad10986219f9198adc113f98aa89ba70988beefafa906d383b8898d0382eaa58fe301e88cc9bcd579c9d193cb37a1bc94c521948abfc30b86d8eac108fca1888d4d000607e601fee0adaf04000607e601e5d3b4e968b1c6c74cc6bca322e5eced14f0a7db0af7e48504fca1eb02fde18d7fa0af23000a07e601ca9502000f07e6017ae738ff21bf230bb30b950b001801d7019b010103001501010804d201b902000b9f2ac1098620f0c6d9fae913dd90e996bf08fbe4dead9106c9daf8b29502fecc9fb9db01e5c7acbc9d789fa3be8336d484bf8d20e5cfbfbb0af79abfe908efd8899508e7e1d1f302fac8838702f7f5f0d101e391ced1679fa3df4bdb9a9b22b58bf514d387930ae8bacd04f5a6a302f9ca957dee877cfdd165b8dd21e89f21d69914a4f9099cb706e1d30389bd01ec8b7aa5389b21ad230b9f019d001a01ba01b8010006068f01a72ac909862187f9c3faa113eb95dbfcc7098295c18a8906ceb1f3feed0380dcc0ae8301e6ead9e8b578f4ebffeb36faf6f4a520fcfac5e30afefe97a108f6809ded08ee8494db02fcd5b4cf02fa81b1c901e4b39fc967e8dfe74c918ac322cdcacd14e1dffb0af093e504f8e68b02fbd6ed7ec7cf7dd6c96680f52280a721d69914b3b109a2ff06e6bb038bd501edb37b9338c321ad230ba70199001a01bd01a9010100000fa302000bab2acd09862193d2f8f9fd13f29895afcb0985adf2b8c506d0ddb1e5990381e4d0e89701e7bcb0bec1799fd0a0df378eb08ef12188d088f70b82f082fd08f994a89908f195b68f02fddc8db302fb87928501e5848885688dbdeb4cac82d722d9e9f914e98caf0af480b104fac5ff02fcdd997ef4b37e838566a581228cab21d69914bacd09a6a306e8ef038ce101ee877b9338d721ad230bab01a3001a01db01a2010200001b04022f1a020c030301030115130403010112010501161c000705f9010f9f02000bad2acf09862199bfd3b9eb13f5d9b2898d0986fa8b8fe306d1f390d8af0382a8d985a101e7e59be9c779b582b19937988cdc97218ebaeac10b84e8f8eb08fadeadaf08f2de86e902fe9fb9e502fbca82a301e5acbca3689feced4cb9bee122dff9cf14ece2c90af5f6d704fbb5f902fda0af7f8ae57e99a366b7872292ad21d69914be9b09a7f506ea89038da701eeb17b9338e121ad230bad019e001a01bd019e010200000f9502000bb32ad5098621ab85e2f9b514809d8895d3098bded595bd06d5b4adb1f10383f4f1dcbf01e8dfddead979f598e2c737b5a2c489219ffb8f9f0b8ad3dab508ffbcbcf108f7b7f8f702ffe9befb02fd92d2fd01e6a5d8fd68d6f9f34ce1f2ff22f2a8d114f7e5970afbd9c904fe85e702fee9f17fcdfb7edbfd66ed9922a4b321d69914c98509aceb06edd7038ef901efaf7b9338ff21cb230bb301a3001901bb010f9402000502fa010bbf2ae1098621ce9281f8c91495a4b4aedf0995a7e9a0f106dcb6e6e4f503878da38afb01ead4e1ecfd7af5c5c5a337efce93ed21c2fbd8db0b96a99dc90988f8dbf50980ebdd930382fdc9a70380a3f4b101e89892b169c593ff4db2dbbb239786d5158deab30b879fad0583a5c30381fcf50180d4a77fe1b167d9bd22c8bf21d69914ded909b6d706f4f303929d01f1ab7b9339bb21cb230bbf019b001a01bf01ff010100000eef02000bc92aeb098621ebb1c6b7ef14a6eac3eea9099da4e4d58706e2a3c1a4e30389e1cc9cad01eca0fac49b7be0c097c538a09d96ab21e091c0cd0ba085eaef0990eaf5e30988d6f0d50385cea7a10382f2a5c701e9e297c76aa0ff894df687ed23b5d58315a099b50b90eeeb0587d5a50384cce30181c4a10180d0c768b3db22e6c921d69914f0df09bef106faf50394fb01f2fd7b9339ed21cb230bc90b990b8f0983038101e701a5694d372321150f0b07050301130eee010201c200290101000100
      (by decide) ⟨712, rfl⟩ (by decide +kernel)
end

theorem rankEight1155Head1423component_01_closed : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1423,1,false⟩],1425,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  rankEight1155Head1423component_01Block92

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H3_R1_H3_R1.H2 := by
  change rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1423,1,false)] 1425 3 (10^21)
  exact box_closedBelow_iff_raw.mp rankEight1155Head1423component_01_closed
