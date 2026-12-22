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
  private theorem fangEightIntervalAt1427component_01Block0 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1427,1,false⟩],1561,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      10 362 0x1714010100000cb7020107000b02c301bf02000ca32ccf09860292e8fda993018ffa84d8cd41b7bca8a327a1a498950d8b8c88870acbe786b709d2d69fcb03c3f7d7bd039bc7b599028f94ce8b01b0b0f29d5ab1c4d9298af0d718d3aa810cf4e59f07bde7af03c2e1b70196a0bd0188ea996edfe924f5a324e99f1693950a88db06dab703adc9770006019401af21b91e0ca306001a019401be01020000000cab2cd7098641e28fc8ab27baefdecd0d93cff4ef0ad2dae49f09d8fb839303c69ea1b5039dd3d6b10290c5add301b1a3ee955aecb9f129a5d4bf18e3b2d90cfd9ac707c2d7d703c5879f019782b50189c3b16fa881258dab24e99f16a1cd0a8fa306dab703afe101ea8f7ad13dd721b91c0cab0c9f0b930983038101e701a5694d372321150f0b07050301130cb50101019700080101110a01b3020103000627010cb1020d030f29020800050101010f0c020305020201010202010118050caf02031400110101000100
      (by decide) ⟨780, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1427component_01Block1 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1427,1,false⟩,⟨1553,1,false⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      14 836 0xd4b01cf0276010117011503101302040202030d0b1815030114050ccd02031c000c3201173301db0100050601d30100050601cd0201030005049f010100000cc1020107001706d7010c972cb5098607df85bcbe8103c2bcd5d6af028ea4b3b3e9018dc9f6adb740ad9ec39926ceabf58f0cefb9a7850ab5b6e89509c99f8a9f03bcbcf8870398b583b5028ad7e1d101af84b8a958f2cb9b28b48af5189fa0930cd9c1cd07b6bef303bba9950193e3870187e4b56df3c524d19724bf9115fdc109feef06dab703aaa50180000501a6013cf321b9200c9707001a01a601d901010000000c9f2cbd098603c4e4c780f7028fd5f7b3e1018ea6f5b3bf40d7c1809126e7da99d70cf7f3b39d0abca2d3ad09cfc3ede703bee0f18f039ac1a4cd028c86f78901aff7b4a159acfd8328ced08d18af96bb0ce1eda507bbaf9b03bdccad0194c48f0188bdcd6ebbdd24e99f24bf91168bf90a85b706dab703acbd0180000601ad019b21b91f0c9f06001a01ad01d1010103000702d001cd02000ca32cc1098603c5f8bfd69b0290aed9b3dd018ed5b4f6c340ecd29ecd26f4b1abfb0cfc90b9a90abfd8c8f909d2d69fcb03bff2edd3039bc7b599028cdec1e501b0b0f29d59ca95f728dbf2d918b791cf0ce6839107bde7af03beddf90194f4d30188ea996edfe924f5a324bf911693950a88db06dab703adc97d000601a301af21b91f0ca306001a01a301cc010200000cc502000cab2cc909860291e09db3d5018fb2b3fccb4196f4dbc5278ddfd0c30d84cac5c10ac6c4b49109d8fb839303c296e6db039dd3d6b1028e8dd79d01b1a3ee955a84c7df28f6b7f118c787f70ceeaee907c2d7d703c181910195d5db0189c3b16fa881258dab24bf9116a1cd0a8fa306dab703afe17d000601a101d721b91e0cab06001a01a101c401020000010700810cc102000caf2ccd0986018fe0f3bfcf41ac85fa81279ab6e2e70d88e7cbcd0ac9faa9dd09dc8db4f703c3a8e39f039ed9e6fd028ee5a1f901b1ddac915aa1e0d32983dabd18cf838b0cf2c4d507c58feb03c292dd0196869f0189effd6fcc8d2599af24bf9116a8e90a92c706dab703b0ed01ea8f7ad13deb21b91d0caf0c910b930983038101e701a5694d372321150f0b07050301130cc0010201a400190101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1427component_01Block2 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1427,1,true⟩,⟨1549,1,false⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      15 1042 0xce50200050601df0100052801d702050102010102010101110402120414040101551d0401010148011a050200000cd32300050601c9020103000507a5010101001801010705e001e502000c912cab098607d8d7e4e8fb03bfcae88195028cc6beb3f3018cd5d7c5ed3ff8b3b78326aed287b50ce4f0d7e70aacf0829709c4c3bfc903b9d080dd0396ebeac30288fce6eb01aeae9baf58a9ccf92892f4b7188baca10ccf8aff07b2ead503b8bd970192e9dd0187a1c36dbdb324bf9124b38d15f2d709f9f906dab703a8d30183000601af01d521b9200c9106001a01af01e401000505d401df02000c972cb1098607dcbedeeebd03c1a893ecb3028dcba5c185018d9b9feb9b409882eaf526c1cec0930ceb9a95b10ab1ff9a8109c99f8a9f03bbaab3ab0398b583b50289ffebcd01af84b8a958d5a3ef28a6e1e11897a1870cd5a9d907b6bef303ba97810193b2ab0187e4b56df3c524d19724b38d15fdc109feef06dab703aaa50183000501d8013cf321b9200c9707001a01d801de010200000f04052b041414020201010923041a021000000002030101010101301601015f11030202011b141a142e000a059d010c9f2cb9098603c3cfa3d0db028efcaefd9d018df8809d8340c297b08d26daf4b6bb0cf3d1bce90ab8e8e4b909cfc3ede703bdcdcc93039ac1a4cd028baec7a501aff7b4a1598fc2b728c19e9918a7928f0cddd2d107bbaf9b03bcb9b9019493930188bdcd6ebbdd24e99f24b38d168bf90a85b706dab703acbd7a000601a6019b21b91f0c9f06001a01a601d501010000000ca32cbd098603c4e2ebc2ef028fd4f3dba9018ea6b0b5f740d7a1d2d926e7c7b1cf0cf7ed90c50abc9dc9d509d2d69fcb03bedf98c7039bc7b599028c85f59101b0b0f29d59acd1db28cebcb518af8ad30ce1e78d07bde7af03bdcad50194c3c70188ea996edfe924f5a324b38d1693950a88db06dab703adc90180000601a701af21b91f0ca306001a01a701d101010000010700810cc902000cab2cc50986029185fd97c1018f8390e7df4181b697f12780eda7f70d80a4b7fd0ac387948d09d8fb839303c182b1af039dd3d6b1028db4d0e901b1a3ee9559e6f0a328e8f8ed18befbdb0cea908507c2d7d703bfed8d0195a4af0189c3b16fa881258dab24b38d16a1cd0a8fa306dab703afe10181000601a301d721b91e0cab06001a01a301c8010200000cc502000caf2cc909860291dec1f5cd018fb1c180d34196c0babd278dc0a38b0d84c08bd90ac6bbf9a909dc8db4f703c293fde3039ed9e6fd028e8bfed501b1ddac915a83ffc728f6978918c6f49f0ceea4c107c58feb03c0fea90195d4e30189effd6fcc8d2599af24b38d16a8e90a92c706dab703b0ed01ea8f7ad13deb21b91e0caf0c8d0b930983038101e701a5694d372321150f0b07050301130cc4010201a6001b0101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1427component_01Block3 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1427,1,false⟩],1549,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1427component_01Block1 (.cons fangEightIntervalAt1427component_01Block0 (.cons fangEightIntervalAt1427component_01Block2 (.nil))))
      16 571 0xce50200050601df0100051801d7022a031f0a2335060808010a050200000cd3020115000541011e0119071001181106011815020c020402020101010116050cc9020300000cc52000102c012e1e01050601c7020103000502e8010101000e0485010ccb02000c9f2cc3098603c6c4bc89a10290dca485c7018eeda5959940f7bfb89726faf2eec10cfea6a4eb0ac1b9b9db09cfc3ede703c0bde8c9039ac1a4cd028d8bbedf01aff7b4a159d994f528e2dafb18bb9cfd0ce895a307bbaf9b03bfa8db01958dc90188bdcd6ebbdd24e99f24d197168bf90a85b706dab703acbd7e000601ad019b21b91f0c9f06001a01ad01ca01020000010700810cc702000ca32cc7098603c7d8fdf39d0291b5b1f8ab018f9bfbd7b5418cdb90bb2787d0a3bd0d82c5b6bf0ac4f187ef09d2d69fcb03c1d0ada5039bc7b599028de3b4e301b0b0f29d59f6bca128f0848f18c39c890cecad9707bde7af03c0baef0195bea50188ea996edfe924f5a324d1971693950a88db06dab703adc90187000601a301af21b91f0ca306001a01a301c6010200000cbf02000cab2ccf09860292e7cdddf3018ff9a8dbed41b792c18327a18b8db50d8b83d9e70acbe0a49709d8fb839303c3f5b6dd039dd3d6b1028f93a0eb01b1a3ee955ab18af9298ad6b718d39aa10cf4dcff07c2d7d703c2df9701969fdd0189c3b16fa881258dab24d19716a1cd0a8fa306dab703afe101ea8f7ad13dd721b91e0cab0c970b930983038101e701a5694d372321150f0b07050301130cbe010201a6001b0101000100
      (by decide) ⟨774, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1427component_01Block4 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1427,1,true⟩,⟨1543,1,false⟩],1545,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      17 1126 0xcf10200050601ed0100050601e50100050601dd0100050601d90100050601d1020100000ccd0208002009c2010c8d2ca1098607d2ac99b58d03bcd9f4a3e3028ae992c8d5018be1df87cb3fc3d9e0c5268f82d3c30cdaabc6c10aa4ac859109c1b18de503b6e481db0395e5d9f70287a2b49d01adf4ddb357e0e6df27f1e8f117f7bef70cc4d7e907b0b2c103b5d2910191f0db0186f4f76d99a724b38d24a18715ebbb09f6d506dab703a7c70180000601ac01c121b9200c8d06001a01ac01ef01000605b401912ca5098607d4efc9e99103bdecf3819f028bc1abb3f9018c8ff8a1a73fd8d9c9a9269bcfabff0cdec58ed50aa7df91e509c4c3bfc903b7f585f70396ebeac30287f9b6e101aeae9baf57fde7cb27ff80c517ffb3c30cc8ea9d07b2ead503b6e2e50192a0f70187a1c36dbdb324bf9124a18715f2d709f9f906dab703a8d37f000601b301d521b9200c9106001a01b301eb01010000010700810ce502000c972cab098607d8d4d2b79703bfc9b18db9028cc5d0d4ef018cd59e87f13ff899a6bf26aec2b0d90ce4ebbaf30aacebe4e309c99f8a9f03b9cecca10398b583b50288fbfac701af84b8a958a9a8ed2892e483188ba2b50ccf85eb07b6bef303b8bbe30192e9a10187e4b56df3c524d19724a18715fdc109feef06dab703aaa5018d000501af013cf321b9200c9707001a01af01e4010200000cdd02000c9f2cb3098607dddbb39f9f03c1efaec8b1028df682abb7018db1d0bba940a298f88726c7dbe1d10ced9ecb9b0ab3d1fe8b09cfc3ede703bbf0d4d9039ac1a4cd028aa9ffcf01aff7b4a158e3aac528ad93ab189b8bcd0cd7aad307bbaf9b03badd8b0193c9d90188bdcd6ebbdd24e99f24a187168bf90a85b706dab703acbd0189000601a6019b21b9200c9f06001a01a601dc01020000000ca32cb7098603c382ada5ed028ece9b96db018ddfe9d58540b798e0eb26d4a8ba8d0cf1b893af0ab7858adf09d2d69fcb03bd81d8f5039bc7b599028b81829301b0b0f29d5980abb128baaaff18a380990cdbbd8707bde7af03bbeddf0193f9f50188ea996edfe924f5a324a1871693950a88db06dab703adc901ea8f7ad13daf21b91f0ca3018c001a01a601d701000601a601ab2cbf098603c5a8aae0e5028ffecceda3018ebc9c88bd40e198b2b326edc1eb850cf9eba3d70abdeba48709d8fb839303bfa3e1ad039dd3d6b1028caf879b01b1a3ee9559baad8928d4daa718b2e9b10ce3e1ef07c2d7d703be8f870194daad0189c3b16fa881258dab24a18716a1cd70000701a001afe102000601a001d721b91f0cab06001a01a001cf01000501a0010caf2cc309860290d6e5d8c7018eeab5a29940f6989b9726fa8ec3c10cfe84ebeb0ac19eb0db09dc8db4f703c0b4e5c9039ed9e6fd028d8689df01b1ddac9159d7adf528e1f1fb18baddfd0ce7f4a307c58feb03bf9fdb01958ac90189effd6fcc8d2599af24a18716a8e90eafbf07a09b03b0ed01fd937ad13deb21b91e0caf0c870b930983038101e701a5694d372321150f0b07050301130ccb0101019d001f0101000100
      (by decide) ⟨772, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1427component_01Block5 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1427,1,true⟩,⟨1531,1,true⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      23 1533 0x10700810d8502000c872c8f09860aa6cdadfdbf07c6fcffcafb03b7c4b9ff950287dca2e5f3018a91edd3ed3ee59ac98325d6a9c5b50cc7b8c1e70a95868c9709bcd5c38f03b1d7aedd03949cc18502849ae8eb01ad9ec0b956dea2f927b6beb717d3f2a10cb284ff07acdea303b0c797019097dd0186b2856ce39524a18723fcfb15e0d10185000701ac01a5f502000601ac01a321b9210c8706001901ac010d8402000604c5018d2c95098607cadea5aa8903b99f9ccda70288dfc4aeb1018ad6cebcef3f84baf8e125e989e2870ccdd8cbad0a9a8dd5bd09c1b18de503b3af9cbf0395e5d9f702859caad901adf4ddb35789b8f327ca8e9d17dfd5ab0cb89ab507b0b2c103b29ebd0190dfbf0186f4f76d99a724b38d23fcfb15ebbb76000701ea01a7c702000601ea01c121b9200c8d06001a01ea01fd0101000002010301020101190408060301010172120604011801181503011a0000000202011813030224060201010101080f180d0503020339000c04bb01912c99098607cd9f93e9bd03bab18981b30289b785b485018b84b9d89b3f99a5edf525f5c9f5930cd1edfcb10a9dbdb18109c4c3bfc903b4bf90ab0396ebeac30285f2d6cd01aeae9baf57a69cef27d798e117e7c2870cbca8d907b2ead503b3ae8101918fab0187a1c36dbdb324bf9123fcfb15f2d776000701af01a8d302000601af01d521b9200c9106001a01af01f901000504bb01f302000c972c9f098607d180b9c8cb03bc8bebcfc5028abaa6fcc3018bc99ac19d3fb8c69dd32688aa91e50cd88e85f70aa2c4faa709c99f8a9f03b696fe8d0398b583b50286f498bb01af84b8a957d1b2e927eae8c717f3a5910cc2be8f07b6bef303b585a70191d78d0187e4b56df3c524d19723fcfb15fdc17a000701ac01aaa502000501ac013cf321b9200c9707001a01ac01f201020000000c9f2ca7098607d68296c7b303beafc4b7dd028be9a987eb018ca4f0f7f53fe29c87fb26a1aab7fd0ce0b8e7ff0aa9a4b1af09cfc3ede703b8b6e5e5039ac1a4cd0288a0f0a301aff7b4a1588afae12884fdcf1882fec90ccadad707bbaf9b03b7a4af0192b6e50188bdcd6ebbdd24e99f23fcfb168bf97d000701e001acbd02000601e0019b21b9200c9f06001a01e001e90101000004180515026d1b0404190621030105011000000017020102022e02180c060102020a0a041801150201011630000b04b001a32cab098607d8c38586e703bfc1b0ebe9028cc0ea8dbf018cd2dc93a13ff786fd8f26adeacb890ce4ce99830aacd48cf309d2d69fcb03b9c6d9d1039bc7b5990288f79c9701b0b0f29d58a7dedd28928893188aeba50ccee8fb07bde7af03b8b3f30192e6d10188ea996edfe924f5a323fcfb16939576000701a901adc902000601a901af21b9200ca306001a01a901e5010100000cdd02000cab2cb3098603c1e589d481028defec98e7018daeb2c9f940a0dce7b726c6eaf1a10cecf8fb8b0ab3b3c3fb09d8fb839303bbe6c1a9039dd3d6b1028aa3f3ff01b1a3ee9558e1a6d528ac9d9b189ac4dd0cd785c307c2d7d703bad2fb0193c6a90189c3b16fa881258dab23fcfb16a1cd7a000701a901afe102000601a901d721b91f0cab06001a01a901dc010200000cd902000caf2cb7098603c2f6f6888d028ec7ad9ebb018ddc9de5a540b5c7dccb26d3ab84ad0cf18eac8f0ab6e39fbf09dc8db4f703bcf6b595039ed9e6fd028afa9ff301b1ddac9158fe8ad128b9a7df18a2b1b90cdb93e707c58feb03bbe2bf0193f6950189effd6fcc8d2599af23fcfb16a8e97a000701cc01b0ed02000501cc013deb21b91f0caf07001a01cc01d801020000065c0618011303010e0101030102020210000000130417010113050c0a027304012b050a03060501142e000a01a1010cbd2cc50986018efcd584ff40febdf6d126ff8bc7970cffd997dd0ac2ca9fed09e78de39503c0ee8acf03a2afa187028da8b9c901b3a6c58359e2e8c328e78ccd18bdedfb0ce9c5e507a5b5e703bfd8ed01959dcf018b8c8770cab725c3bd23fcfb16c28b0eafbf0798ff03b4d701fb977ad13eb121b91d0cbd0bfb0b930983038101e701a5694d372321150f0b07050301130cc90101019700250101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1427component_01Block6 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1427,1,true⟩,⟨1531,1,false⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1427component_01Block5 (.nil))
      21 124 0xd850200050601ff0100052001fb0208110e3c0801010105141105011601010101121500052201f30100050601eb0100051c01e7020a07181f11120617190a0b0201010e050200000cdd1700050601d9020100000ccb02030203010101011106090d1a015418050301010110210d0901021a05022500270101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1427component_01Block7 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1427,1,false⟩],1531,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1427component_01Block3 (.cons fangEightIntervalAt1427component_01Block4 (.cons fangEightIntervalAt1427component_01Block6 (.nil))))
      22 208 0xd87021b024b0b02010304010118010d0901010f140005630116050d8504000501c101ff0100052001fb020102040403181817014825030107063d02041400062601f30100050601eb010008760107060210300b0204060117190d0305020212050214000f7b01cb0215040202010101082829041b160101090701050101011605021b002869010cf10200050601ed0100052501e70204010101161a011503581207020203171812070114050ce5020300000cdd2000050601d90100050601d1020100000ccd02010900270101000100
      (by decide) ⟨765, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1427component_01Block8 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1427,1,true⟩,⟨1523,1,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      24 1798 0x6040101011818131c0117011104020d0b02121300070a8d010d9d02000bfb2bfb09860a95c1d3f08b07bab8d78df703b1eb9bfad90284a6ddc9cf0188acd5cb913dfd83ff9f2597e8e5f90cb2cdccd30a8497c2c309b39eade303ac87ebc103918a8fa10280eb8da701abf286c555ceaf8d26f589e317acd2d50c9dbdcb05c7cac503aaf9c3018ea8c10185aca16bf6f123fcfb23e4f315cafd09e7f307949703a2d1018a000501b5013be721b9210bfb07001a01b5019c010200000d8f02000c872c8709860a9fdbb5ccd707c1f69ee2f303b59ebcc49d0286abf18fab0189b5bba0b53ebb9af7bb25bd9094bd0cbf85b1bf0a8e9ff2ef09bcd5c38f03afb5a6a503949cc1850282ece3e301ad9ec0b956a4a1a1279c8f8f17c489890ca9e0976a000501b201aea5ef018fb7a50186b2856ce39524a18723e4f315e0d109f1df07949703a5f520000601b201a321b9210c8706001a01b2018e01000602e5018d2c8d09860aa4e8a6bafd07c5d582cdb103b6f88ce8ff0287aebaf2990189f9ee8b873edaa6b3c925cfe3ebdf0cc5a1a3f50a93a48b8509c1b18de503b18c83d70395e5d9f70283edcf8101adf4ddb356cf9aab27afd1e517cfe4a30caff1bd60000501b301affc85018ffed70186f4f76d99a724b38d23e4f315ebbb17000701b301a7c702000601b301c121b9210c8d06001a01b3018701000808c5010d8302000c912c91098607c8949abf8503b88997d6eb028885c1b48d018aa7bad2933eef83b0fd25dc9bd0cb0cc9b3f0990a96d1c5e909c4c3bfc903b29b97a30396ebeac30284c3c19501aeae9baf56ebeb8727bcd3c917d7cbdf0cb3fd815f000501ac01b18ae90190aea30187a1c36dbdb324bf9123e4f315f2d717000701ac01a8d302000601ac01d521b9200c9106001901ac010d8201020000000c972c97098607cbf2fea9c303b9e2e7fbcd0289888b96fb018aebedbce53f8e8eed8b25eeefa7ed0ccfcfe2cf0a9bd5ddff09c99f8a9f03b3f1f4d50398b583b50285c4acb301af84b8a95796e49127d0969f17e3a6f90cba8ea762000501af01b2e0ff0190f5d50187e4b56df3c524d19723e4f315fdc117000701af01aaa502000501af013cf321b9200c9707001a01af01fb010100000cf302000c9f2c9f098607d0f1ae8ceb03bc84fdd7a5028ab6989ae3018bc786cafd3fb7c8e7f32687def1c50cd7f4fb970aa2b0d3c709cfc3ede703b6909bed039ac1a4cd0286f090db01aff7b4a157d085c927ea99e717f2f5f10cc2a5af64000501af01b4fec70191d4ed0188bdcd6ebbdd24e99f23e4f3168bf917000701af01acbd02000601af019b21b9200c9f06001a01af01f201000505df01ef02000ca32ca3098607d3b0c5febf03bd9688c591028b8d9edcd7018bf4d392893fcca5e5a7269496d6b10cdc87c7bb0aa5de8eab09d2d69fcb03b79fafb9039bc7b5990287c682ef01b0b0f29d57ecd6a527f79bcb17faddad0cc6b0f35e000501e201b68dab019284b90188ea996edfe924f5a323e4f316939517000701e201adc902000601e201af21b9200ca306001a01e201ee010200000a0d1404012b17010301010c0c250403010412000000030501020101010117250a02541a040302380c0302011632000a05a5010cab2cab098607d8aef5e1e703bfb89ea0e9028cbbabe0bf018ccfeca0a13ff5dfe08f26ad86a0890ce4ace0830aacb983f309d8fb839303b9bdd6d1039dd3d6b10288f1e79701b1a3ee9558a5f7dd28919f93188aaca50ccec7fb5b000501a601b8aaf30192e3d10189c3b16fa881258dab23e4f316a1cd17000701a601afe102000601a601d721b9200cab06001a01a601e501010000000caf2caf098603c0c9a98ed5028d92b2a2b3018cfdb8e7ad408abcddc326b9be84f50ce8bfaca70aafe6bed709dc8db4f703baccea9d039ed9e6fd0289c7d9ab01b1ddac9158c2c8b9289ea0f7189293e10cd2d3bf5b000501a701b9b9d70193939d0189effd6fcc8d2599af23e4f316a8e917000702c501b0ed01f9ef7ad13deb21b91f0caf0e001a01a801e1010103000602c6010cd302000cbd2cbd0986028fc3898989018e9d84e09740d38294b926e581a5ef0cf780b7a50abbc5ccb509e78de39503bec1eee703a2afa187028bf4a8f101b3a6c58359a6e2fb28cbe79518adbdf30ce0fbed530005019e01bdadb50194b9e7018b8c8770cab725c3bd23e4f316c28b0eafbf07c0d903b4d70286810182f13eb121b91e0cbd2d001a019e01d2010200000ccf02000cc12cc10986018ecad1a7a340e7df91ed26f1b98adb0cfb9383c90abef3879909eaa094f903bfd182b303a3b5b1d3028cca9b8501b3e082ff59c3b3d728d8e8f918b5a5af0ce587b107a0c5bf03bebc990194e9b3018bb8d370eec325cfc123e4f316c9a70eafbf07949703b5e301f9ef0182f13ec521b91d0cc10bf30b930983038101e701a5694d372321150f0b07050301130cce010200000107008101a7002b0101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1427component_01Block9 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1427,2,false⟩,⟨1523,1,false⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      26 171 0xd9f02041b160101157402021b181501030e050d9d020300000d8f1b0005060189020100000d85022908062a0e031f1817020a050d831600054b01fd0100050601f50100050601ef0100052401e702130501011404182304010102010101013a070104030116050200000ce31f00051b01d50211431a170a0d020219010a050cd3020300000cd1020100000ccb022017121816030101010101280910060101011205023200310101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1427component_01Block10 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1427,1,true⟩,⟨1511,1,true⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 2218 0xbf32be709860a84c1b180b707adfcdfd5d303ac95e5d5bd0280f3bd808b0186c8d6e7d53d95b38c9b24d9d1eddd0c9df0cf9f09f3b49ccf09acf9ca9b03a6bc89c5038efdee8901fdbdd2c301a9d2d0d954bf9bc126b480ef1785cda90c8983f705bea4d903a5afcf018cbac50184d3896baed923e4f323c0e715bcc509e1ab07949703a0b901f9ef7ad13bbf21b9210bf30193001a01b601b5010103000610ca01000bfb2bef09860a8ba1849b9f07b2f68bcfdb03aeb5d6deb50282a09ab8d30187a393f98d3dbec39fe324f2a8acd50ca68db9c709fa88aff709b39eade303a8d88ffd03918a8fa101fee889cb01abf286c554f8839926cdea9717958cc10c9192df62000501dc01a7caf7018d98fd0185aca16bf6f123fcfb23c0e715cafd09e7f3078cfb03a2d120000501dc013be721b9210bfb07001a01dc01ab0101000007041405152406040203171819120005120103151632140101021503180b0d010e0f000a1093010c872bfb09860a95b0c183bb07baac8dc6e703b1e5c0abe90284a3a6cdbf0188aaefd3a13dfc9bbd8f2597aa8b890cb2b8d9830a8486ccf309bcd5c38f03ac8299d103949cc1850280e7dc9701ad9ec0b955cd9edd26f4c89317acaba50c9da8fb61000501b501aaf3f3018ea6d10186b2856ce39524a18723c0e715e0d109f1df078cfb03a5f520000601b501a321b9210c8706001a01b5019d01000502e7019702000c8d2c8109860a9ab89fb7c907be878ec2ad03b3bdb592c30285a4ecd7f50188eeddc0ab3e9b87cbe525a9eafaa30cb8cea8e10a8985dbb109c1b18de503add79ebb0395e5d9f70281e7c5bd01adf4ddb355f7ecbf2787f79117b7fad70ca3b48964000501b201acc8b1018eedbb0186f4f76d99a724b38d23c0e715ebbb09f6d5078cfb03a7c720000601b201c121b9210c8d06001a01b2019601000602e101912c8509860a9de88984fd07c0c3e4bfb103b4cdadd6ff0285fb9bb49901899bfc89873eafcfd5c925b69699df0cbcdcddf50a8cafe58509c4c3bfc903aee5a1d70396ebeac30282bce18101aeae9baf5694a0ab2794ebe517bfdaa30ca7bbbd60000501af01add685018f9cd70187a1c36dbdb324bf9123c0e715f2d709f9f9078cfb03a8d320000601af01d521b9210c9106001a01af0191010100000d8b02000c972c8b098607c49ee5baf703b6a5a2bdd90286fce1becf0189dfe9f6913ecebbe49f25c8d788f90cc2f2add30a91aef3c309c99f8a9f03b0baa6c10398b583b50283bccaa701af84b8a956beee8d27a89ae317cba9d50cadc6cb64000501ac01afaac3018fe3c10187e4b56df3c524d19723c0e715fdc109feef078cfb03aaa520000501ac013cf321b9200c9707001a01ac018a01000602dc019f2c93098607c99891b4ff03b8c593c6d10288a9bef797018abaa787c93ef7cbf7e725e1adc7f10ccb8f97fb0a988386eb09cfc3ede703b2d6acf9039ac1a4cd0284e781af01aff7b4a156f7d5e527c2848b17dae8ed0cb5d5b35a000501af01b1c5eb0190c1f90188bdcd6ebbdd24e99f23c0e7168bf90a85b7078cfb03acbd01f7f37ad13d9b21b9200c9f2c001901b0010d81020005048a01fd02000ca32c97098607cbd4e7b28303b9d58c8b8d0288ffedd3bb018ae7c5d0a53f8c9481cb25edd8e7ad0ccf9dcd8f0a9bad90bf09d2d69fcb03b3e4b095039bc7b5990285bc9cf301b0b0f29d579489d127cef8df17e2c8b90cb9dce75e000501ad01b2d3bf0190f1950188ea996edfe924f5a323c0e71693950eafbf07b18703adc90281df0181ed3daf21b9200ca32d001a01ad01fc01000507e8010cab2c9f098607d0ce93ac8b03bbf4fd9485028aaccb8c83018bc282e1dd3fb5a495932686afa6a50cd7bab7b70aa281a3e709d8fb839303b680b6cd039dd3d6b10286e6d3fb01b1a3ee9557ccf1a927e8e28717f287d10cc1ebcf5b000501ad01b4eee70191cfcd0189c3b16fa881258dab23c0e716a1cd0eafbf07b5ef03afe10283870181ed3dd721b9200cab2d001a01ad01f301010000000caf2ca3098607d38ae9a98f03bd84f5d8c1028b82f9e8a7018befa1aab93fc9ec9ef72692dac5e10cdbc8eccb0aa5abadbb09dc8db4f703b78eb9e9039ed9e6fd0287bbefbf01b1ddac9157e9a59527f5d6db17f9e79d0cc5f38361000501aa01b5fcbb0191fee90189effd6fcc8d2599af23c0e716a8e90eafbf07b8a303b0ed0283db0181ed3deb21b9200caf2d001a01aa01ef010100000ce102000cbd2cb1098603c0fcdbc893028db19daba5018d8dcca8fb4091e8c19526bdf1f3f30ce9fba6d10ab0fecfa109e78de39503baffc58b03a2afa1870289e68fed01b3a6c58358ccdacf28a2ef811894f5e70cd48cf95e000501a401b9eca10193a48b018b8c8770cab725c3bd23c0e716c28b17000701a401b4d702000701a401b121b91f0cbd06001a01a401e001000501a401dd02000cc12cb50986028e87cc87c9018dbaeaf1d740a6b0caf926ca9d93af0cee89dbe50ab4a8d8f509eaa094f903bc8dc8a703a3b5b1d3028abbabb101b3e082ff58e98ebb28afe3d5189cd5b30cd894ad520005019e01baf9f50193d3a7018bb8d370eec325cfc123c0e716c9a7170007019e01b5e3020007019e01c521b91e0cc106001a019e01dc010200000cd702000cc72cbb0986018dfed8dee140c59cd9cf26dcde82c90cf49fabc30ab9a7e7b309eefbdfcf03bde2cd9103a4fecac5028bbb94d701b4b69ff95993dc9d28c392d318a8a4e50cde9fbb52000501a201bcceb301949a91018bfbc571a4d525e1c723c0e716d49117000801a201b501000701a201e323b51d0cc706001a01a201d601020000010700810cd502000cc92cbd0986018e95a8838f40cfc0dec126e2f3d2a70cf6a6c68d0abafcec9d09f0c4f8c103bea9cedf03a5c1d2eb028be5e2b901b4d2fef759a1f69328c9ccfd18ac94cb0ce0a39507999d8303bd959d0194b1df018c91eb71b6db25e7c923c0e716d7df0eafbf078cfb03b7fb01f7f30181ed3eed23b51d0cc90be70b930983038101e701a5694d372321150f0b07050301130cd4010201a500370101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1427component_01Block11 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1427,1,true⟩,⟨1511,1,false⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1427component_01Block10 (.nil))
      30 110 0xdb70200050601ad01000520019f0203030201190b1b160902192407020101010112050200000d971b000506019301000506018b020100000d830700050601fd0100050601f50100050601f10100050601e10100050601dd0100050601d7020100000cd502010900390101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1427component_01Block12 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1427,1,false⟩,⟨1511,1,false⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1427component_01Block11 (.nil))
      30 112 0xdb70200050601ad01000522019f020402021a0104140f16020202020201440201010114050200000d971d000506019301000506018b020100000d830700050601ff0100050601f50100050601f10100050601e10100050601dd0100050601d7020100000cd502010900390101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1427component_01Block13 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1427,1,true⟩,⟨1499,1,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      31 2268 0x2040202020318301002061305181504100000001005180938010202021810031801020101011227000a13af010bfb2be309860a8180b4c6b307abb3c091bf03ab8091c291028099d7a7d7018699d2a7893d8082c0a724cce7f3b10c99cda6bb09eff99dab09b39eade303a5a8b4b903918a8fa101fce585ef01abf286c554a1d7a526a6cacb16fdc6ad0c84e7f361000501b901a49cab018c89b90185aca16bf6f123fcfb239cdb15cafd09e7f30785df03a2d120000501b9013be721b9210bfb07001a01b901bb01000902ec01ad02000c872bef09860a8b85ccba9f07b2e1fcaadb03aeacc493b502829adc8bd30187a0a4868d3dbd9c82e324f1c481d50ca5ec80c709f9eda6f709bcd5c38f03a8cf8cfd03949cc18501fee2d4cb4f000501b20154f69c9926cd81971794cdc10c90f1df10000501b201a7c1f7018d95fd0186b2856ce39524a187239cdb15e0d109f1df0785df03a5f501f5f77ad13ca321b9210c872c001a01b301ac01000602ed018d2bf509860a908898b49507b6b99ab7a903b082ddbc8702839b9ebdd10187e3ccf5cf3ddbe8e4812583f288e70cabfbadcd09fee7abdd09c1b18de503aaa2b99f0395e5d9f701ffe1bbf94b000601ba01a0bed326e09cbd17a0918b0c96f6d50f000501ba01a994dd018ddc9f0186f4f76d99a724b38d239cdb15ebbb0eafbf07a3e903a7c701fe910180e93cc121b9210c8d2d001a01ba01a501000905ca01a102000c912bf909860a93b4cb85b907b8f3aebfdd03b191c3d7930283f0f5b4a5018890bdbffb3df09bfa95259090e2f30cb085cbd10a828e84a109c4c3bfc903abafac8b0396ebeac30280b680ed4f000601b301bcd5cf26ed848117a7e8e70c9af9f90f000501b301aaa1a1018e8b8b0187a1c36dbdb324bf91239cdb15f2d70eafbf07a69d03a8d301fee50180e93cd521b9210c912d001a01b301a001000602e301972bff09860a98b796ffaf07bccaccccab03b2e7dcffe50284f1b7e6a30188d3e6afbd3e8ee8dbb325a2beea850cb694f8d70a8788898709c99f8a9f03ad82d8ad0398b583b50281b4e89b4b000501b00155e6f88927809fa717b3acb10ca0feef10000501b001abf487018ed1ad0187e4b56df3c524d197239cdb15fdc10eafbf07a9eb03aaa501ffe30180e93cf321b9210c972d001a01b00199010100000d9102000c9f2c87098607c1bef4dd9303b585a9b5fd02869ce5d3cb0189adc7c4953eb7cf87db25bafc9e9d0cbea9b4df0a8dd5ba8f09cfc3ede703af9cbe85039ac1a4cd0282ddf2834f000601ad019fa6812799eeaf17c2dbe90ca985b70f000501ad01ae8d8f018faf850188bdcd6ebbdd24e99f239cdb168bf90eafbf07aed303acbd02818b0180e93d9b21b9200c9f2d001a01ad019001020000000ca32c8b098607c3f988e5c703b6948fd1890286f2bcca9f0189dab88ec13ecc829def25c79af8a90cc2b3d2e30a90fc92d309d2d69fcb03b0a9b0f1039bc7b5990283b2b6f74c000601b401bbbcfd27a6d5f317cab3c50cad88db0f000501b401af99d3018fddf10188ea996edfe924f5a3239cdb1693950eafbf07b18703adc90281df0180e93daf21b9200ca32d001a01b4018b010103000601b4010d8302000cab2c93098607c8edb0f6af03b8b1dc87a102889deab7c7018ab499a3993ef4e8ca9725dfd8acc10ccac88eeb0a97c9c3db09d8fb839303b2c396c9039dd3d6b10284dbc0df4a000501b40156f3eaf527c0a4fb17d9e2fd0cb58fa310000501b401b1b2db0190bbc90189c3b16fa881258dab239cdb16a1cd0eafbf07b5ef03afe10283870180e93dd721b9200cab2d001901b4010d82020009048801ff02000caf2c97098607cba7c4fee303b9c0c2a2ad0288f3c1ae9b018ae189edc53f899be0ab25ebf786cd0cced2acef0a9af09c9f09dc8db4f703b3d089b5039ed9e6fd0285b085d349000601aa019081f127cd8cbf17e1bad90cb992c70f000501aa01b2bf9f0190eab50189effd6fcc8d2599af239cdb16a8e90eafbf07b8a303b0ed0283db0180e93deb2391200caf2d001a01aa01fe01000501aa01ef02000cbd2ca5098603bdb4a88197028b9fb1cdc1018bfe93f1df3fd0ceedf12696e2c1f70cdcf695fd0aa6b7d28d09e78de39503b7bd9baf03a2afa1870287d7f6e943000501aa0157f2d2a327f9f6ed17fcaddb0cc79e8510000501aa01b6ab8d01928eaf018b8c8770cab725c3bd239cdb16c28b17000701aa01b4d702000701aa01b123911f0cbd06001a01aa01ee01000502d201eb02000cc12ca9098603bec38e9ca3028bf588c495018cab84bc8b3fe582848526a3819c830ce180b4810aa9deaad109eaa094f903b8ca8e9b03a3b5b1d30288acbbdd43000601a8018ee99f2886deb1188485b70ccba1a90f000501a801b7b7d10192bd9b018bb8d370eec325cfc1239cdb16c9a717000701a801b5e302000701a801c523911f0cc106001a01a801ea01020000010700810ce502000cc72caf0986028cf5caf693018ceeadabcd4083cee5a326b5afa3950ce78fe1870aaed8afb709eefbdfcf03ba9dbabd03a4fecac50289aba38b47000601a401b98bd92899f9d7188fc9810cd1a69f0f000601a4018ab7019383bd018bfbc571a4d525e1c7239cdb16d49116000801a401b501000701a401e323911e0cc706001a01a401e401000501a401e302000cc92cb10986028da0b6b1bd018d84e5d0e3408de8b0ad26bbbed09b0ce994f0890ab0abdbd909f0c4f8c103bae3f3f303a5c1d2eb0289d5c5c53d0006019e01c7979728a0adb91893b4ef0cd3a7f10f0005019e01b9d0d901939af3018c91eb71b6db25e7c9239cdb16d7df170007019e01b7fb020006019e013eed23911e0cc907001a019e01e2010005019e01df02000ccd2cb50986018db1d69b8f40a29bc6c126c7ddaaa70ced9f8e8d0ab3d2b49d09f3d7aaa503bbf0e6df03a6c7e3b7028aaa8ab901a8a696e558e3ae9328ad94fd189b8ccb0cd7ab950791f4c703badd9d0193c9df018cbeb771dae725f3cd239cdb16defb0eafbf0785df03b98701f5f70180e93f8123911d0ccd0bdb0b930983038101e701a5694d372321150f0b07050301130cde010200000cd9024a0101010101052b010e01110f060301070112050201b5003b0101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1427component_01Block14 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1427,1,true⟩,⟨1499,2,false⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 152 0xdd70200053e01c70208020113040211040a056c11060129140b01121500051e01bd020b06020501191818110401021613040309060202020416050200000dad1f00050601a70100050601a101000506019b01000506019101000506018d020100000d830700050601ff0100050601f10100050601eb0100050601e50100050601e30100050601df020100000cd902010900430101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1427component_01Block15 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1427,2,false⟩,⟨1499,1,false⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 146 0xdd70200053801c7021204070102171918180a1f07090a02020101121500051801bd021b192f0114020112041406010401100410050200000dad1900050601a70100050601a101000506019b01000506019101000506018d020100000d830700050601ff0100050601f10100050601eb0100050601e50100050601e30100050601df020100000cd902010900430101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1427component_01Block16 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1427,1,true⟩,⟨1493,1,true⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      26 1970 0xda902000c912bf309860a8e9aec85d707b58b93bff303afb3ced79d0282ebe2b4ab0187cade9bb53dd0c28cbb24fd8e87bd0ca9da82bf09fcfd93ef09c4c3bfc903a9d4b1a50396ebeac301ffb2d0e350000601d00190f0a126d9908f179bf0890c94d9970f000501d001a8c6ef018dc2a50187a1c36dbdb324bf91238ad515f2d70eafbf07a69d03a8d301fee50180a73cd521b9210c912d001a01d001a8010200002328091809060202020101011e120c0705011218000705f3010da102000c972bf909860a939aeee2c107b8e0c0958503b188faa0eb0283ebe2fa8d01888de4cc933deeff96fd258fb2dacb0cafe69e990a81f4d3e909c99f8a9f03aba6f1a30398b583b50280b0f79550000601b301bafd8726eca1c917a7addf0c9adb810f000501b301aa98e9018e88a30187e4b56df3c524d197238ad515fdc10eafbf07a9eb03aaa501ffe30180a73cf321b9210c972d001a01b301a00100060796019f2c8109860a99f09d88f907bdd2a6b19d03b3a5b4add3028596b981e50188e797e2bb3e97d0cfd525a7e3c9b30cb7f6c3910a88bed3e109cfc3ede703adbfc6cb039ac1a4cd0281d9aaad4b000501ad0155f38e8f2785e3c117b6d5a70ca2ddb910000501ad01acb0e1018ee5cb0188bdcd6ebbdd24e99f238ad5168bf90eafbf07aed303acbd02818b0180a73d9b21b9210c9f2d001a01ad019701000601ad01a32c85098607c08b99bfa903b4b3d1b4870285ebe485d1018993f1adcf3eabf9ac8125b3fc80e70cbbfed5cd0a8be3d3dd09d2d69fcb03aecbf19f039bc7b5990282adc3f945000601ad018f96d32792c4bd17bea98b0ca6ded50f000501ad01adbcdd018f949f0188ea996edfe924f5a3238ad51693950eafbf07b18703adc90281df0180a73daf22ff200ca32d001a01ad019301000605dd01ab2c8d098607c4fcffdbc103b6d08bc0ef028796ba8da90189eda4c3f73ed4cae4d925ccacefcf0cc48efac50a92add3d509d8fb839303b0e4c6c7039dd3d6b10283d5f79145000601df01c7a7db27ac86b517cdd0d30caee18d0f000501df01afd4d5018ff1c70189c3b16fa881258dab238ad516a1cd0eafbf07b5ef03afe10283870180a73dd722ff200cab2d001a01df018901010000040513051514100604020c0f16010d0d10000000060305181813030171031d1601060e0201010101142e000b06f401af2c91098607c7b5f2e9cd03b7dea8c7a30287ebe59195018a99fe8f8b3ee8f3c18525d8c5a7830cc8978d810a95d2d3d109dc8db4f703b1f0f19b039ed9e6fd0284aa90dd45000501aa0156e3b09f27b8e7b117d5a4b70cb2e2a910000501aa01b0e0d10190a09b0189effd6fcc8d2599af238ad516a8e90eafbf07b8a303b0ed0283db0180a73deb22ff200caf2d001901aa010d85020005088301f702000cbd2c9f098603bbd08e9dd9028a96bbdecf018bb6b7d6913fb082849f26839ae8f90cd6b3cdd30aa19493c309e78de39503b5dc86c103a2afa1870286d0eaa743000601a701c5ce8d27e5bae317f089d50cc0e6cb0f000501a701b4cac30191c3c1018b8c8770cab725c3bd238ad516c28b17000701a701b4d702000701a701b122ff1f0cbd06001a01a701f601020000000cc12ca3098603bcdeaba48d028aebe6e2bb018be391a1a53fc4aae0cb268fb3a0ad0cdabbe08f0aa4b993bf09eaa094f903b6e8b19503a3b5b1d30287a583f346000501a70157e1d6d127f29bdf17f7ddb90cc4e7e710000501a701b5d6bf0191f295018bb8d370eec325cfc1238ad516c9a717000701a701b5e302000701a701c522ff1f0cc106001a01a701f101000601a701c72ca9098603beb3d6eddb028bebe7a89d018ca697d2833fe2e7eb8d26a1d7f3bb0ce0c7fbe90aa9b0d3b909eefbdfcf03b8baf19303a4fecac50288a3aaa53f000601a1018be3b72885ad9918839b8f0ccae9d10f000601a101a8b90192b893018bfbc571a4d525e1c7238ad516d49116000801a101b501000701a101e322ff1f0cc706001a01a101eb01000602f001c92cab0986028c96bcea93018cbcc4b7cd3fecfc99a326a7e48f950ce2cc85870aab8393b709f0c4f8c103b98186bd03a5c1d2eb0288cdb78b39000601cf0199e7d9288bddd7188785810cccea9f0f000501cf01b7eeb70192cfbd018c91eb71b6db25e7c9238ad516d7df17000701cf01b7fb02000601cf013eed22ff1e0cc907001a01cf01e90101000015041c010a0e051201110301032b051910000000020303012c0417611701012407150306102a000a02da010ccd2caf0986028cebe7edff018ce99e82e14081a4f5cf26b3fcc6c90ce6d497c30aaea893b309f3d7aaa503ba8db19103a6c7e3b70289a1d0d73a0006019b01b5f09d2898bed3188ed8e50cd0ebbb0f0005019b01b8fab30192fe91018cbeb771dae725f3cd238ad516defb170007019b01b987020007019b018122ff1e0ccd06001a019b01e501010000000cd32cb50986018daca4b3bf409fe2809126c6a199d70cece0b39d0ab39fd3ad09f8b2f4fb03bbdff18f03a890fca9028a9ff78901a7cff9eb58dffd8328abd08d189a96bb0cd6eda5078ea0a903baccad0193c48f018d81a97290f92685d3238ad516e9e50eafbf07829103bad901f4f90180a73f9f22ff1d0cd30bd50b930983038101e701a5694d372321150f0b07050301130cdf010100000cdd022b02031b150e0121090402020c050cdb020301b500310101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1427component_01Block17 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1427,1,true⟩,⟨1493,2,true⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 220 0xddf0200052401cf0213020101011514280602040201150118010a0402020816050200000dc51f00050601b50100052101af02150105300129070b0d0f090c0802010210050dad1600052301a90100052301a302040101192f080c020101012f10020202030112050da1020300000d991e000506019501000506018b020100000d87026906021e120b2501031b180c0c010e1700053401f70100050601f30100050601ed0100050601eb0100052201e7020605081f0c24130202190411030b01060102030114050200000ce1020100000cdf02012500450101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1427component_01Block18 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1427,2,true⟩,⟨1493,1,true⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 222 0xddf0200051e01cf021202020318410610090a0b0201090f0110050200000dc51900050601b50100052301af02291e01061213050b0204071813010114070112050dad1800052301a90100052301a30219040a0547020301020101010101141c180112050da1020300000d991e000506019501000506018b020100000d8702160201010b0d181814310305060503020202121b00053601f70100050601f30100050601ed0100050601eb0100052401e7020b0204020202180e0b17011001030101010d3506010116050200000ce1020100000cdf02012700450101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1427component_01Block19 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1427,1,false⟩],1495,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1427component_01Block12 (.cons fangEightIntervalAt1427component_01Block7 (.cons fangEightIntervalAt1427component_01Block9 (.cons fangEightIntervalAt1427component_01Block8 (.cons fangEightIntervalAt1427component_01Block15 (.cons fangEightIntervalAt1427component_01Block14 (.cons fangEightIntervalAt1427component_01Block13 (.nil))))))))
      32 536 0xbe72bcf098615ddb293b6b109f0a2b7afff079f90dbe7bb03a5b692bad501fceda4d6b30184b99fb3ad3c9a82d1c3248fceb0f50c859a90a709dfb7e2d709a3c2b4ef039fe7f69d038bebbca501f9beadab71b3cee55394e4b925e6c4f716d78fe10bf0d7bf05b39c91039eddd7018a9f9d0183cda56ac2b523c0e7239cdb15a6f109d7bf078cfb039d9501f7f37ad13b8321b9220be70198001a01ee01d5010100002f011305180b0604030c091b0d08030110000000630d02010202010e0a182702030101021701180c070302011832000a01bf010bf32bdb098615f3bdc8828509faa7cfa3eb07a6bf9880d703a8e2c58bf901feeea9baaf0185bff192b13cd79c93ff24b4aabf990c91b8eab309e9abeca309acf9ca9b03a38ecee1038efdee8901fbbbfc8701aaff8acd53e9a9ad268cfbc316ee96f50bfce1ab0791f4c703a283a3018babe10184d3896baed923e4f3239cdb15bcc509e1ab07949703a0b901f9ef7ad13bbf21b9220bf30bdb0b930983038101e701a5694d372321150f0b07050301130dc50101b4000f018c010d9f02080201011f0f02751b01181501021501020112050d9d020300000d8f1f0005060189020100000d830700050601fd0100050601f50100050601ef0100052201e7022d061921020402010102020114010711030d080414050200000ce3020100000cd502010f1a0715035c18014602040c050cd3020300000ccf02013c003f0101000100
      (by decide) ⟨747, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1427component_01Block20 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1427,1,true⟩,⟨1489,1,true⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 2428 0x1b0101091a370402130618070e040e0000000504020102051815140760183c0b01011023000b039d01872be509860a82b795fd9d07acb9c3a8d103abbd87a9df0280be9dffb90186ace585e73d88dcbce924d284a4bf0c9bac8c9509f1adc7a509bcd5c38f03a5e4c2b703949cc18501fd898ea14b000601b501adda8b26ac86851780ea830c86c3dd0f000501b501a4d8a5018c9db70186b2856ce39524a18722fed115e0d10eafbf07a09b03a5f501fd937ffb3ca321b9210c872c001a01b501b9010005039d01b302000c8d2beb09860a87b5bd9bff07b08dcf83bb03ad91e9ded50281bdf2d2b30186efd4b7ad3da78f8dc324e4a2d4f50ca1b69ca709f6a3aed709c1b18de503a7b6ba9d0395e5d9f701fe8789ab4f000601e801d7d8b926bf90f7178ca3e10c8cc3bf0f000501e801a6a9d7018ce39d0186f4f76d99a724b38d22fed115ebbb0eafbf07a3e903a7c701fe917ffb3cc121b9210c8d2c001a01e801b20102000015020202033016070a0404013b060201010412000000190101010101161406180a06030401181311040305011632000a11c2010c912bef09860a8adf8285eb07b2c5d6ead703ae9fd681f902829380b4af01879c9ed8b13dbbb0edff24f0b6f5990ca5bcfcb309f9c79ea309c4c3bfc903a8c2b4e10396ebeac301fedb86874c000501b50154f3d7ad26cbedc31793f4f50c90c3ab10000501b501a7b5a3018d91e10187a1c36dbdb324bf9122fed115f2d70eafbf07a69d03a8d301fee57ffb3cd521b9210c912c001a01b501ad010100000da702000c972bf509860a8fdda9a4cd07b699e2c5c103aff4b8b6ef028392d587a90187df8e89f73dd9e3bed92582d5a5cf0cabc78cc509febd85d509c99f8a9f03aa94acc70398b583b501ffd9819155000601b9019dd5db26def8b5179faed30c96c38d0f000501b901a986d5018dd7c70187e4b56df3c524d19722fed115fdc10eafbf07a9eb03aaa501ffe37ffb3cf321b9210c972c001a01b901a60100080c96010d9d02000c9f2bfd09860a96b0b2f8a507bb89f293f903b29090fdb70284bcf0cba10188b8a2cbff3e82a6ffd1259afde6970cb3d4ccdd0a8584e4ed09cfc3ede703acaca1cf039ac1a4cd028180fac950000601b501d5d3c326f8b1cd17aed0fb0c9ec2e50f000501b501ab9ded018eb4cf0188bdcd6ebbdd24e99f22fed1168bf90eafbf07aed303acbd02818b7ffb3d9b22f3210c9f2c001a01b5019c01000501b5019902000ca32c8109860a99d9f7e29107bdc1f9fb9503b39dfda0db028591fead9d0188e4eced833e96c8e08d25a79286bb0cb7dbace90a88a8d4b909d2d69fcb03adb89c93039bc7b5990281d4f7a54f000501af0155f1d2b727858e9917b6a28f0ca2c2d110000501af01aca9b9018ee3930188ea996edfe924f5a322fed11693950eafbf07b18703adc90281df7ffb3daf22f3210ca32c001a01af019801000501af018f02000cab2c89098607c2b289c9cd03b5b9d5e7a30286bc99f1950189be81af8b3ebf8ca18525bfbac7830cbfe8ed810a8ef0b3d109d8fb839303afd0919b039dd3d6b10282fcf0dd49000601af01a9d09f279ec7b117c5c4b70caac2a90f000501af01aec0d1018fc09b0189c3b16fa881258dab22fed116a1cd0eafbf07b5ef03afe10283877ffb3dd722f3200cab2c001a01af018e010200000d8b02000caf2c8d098607c4ea91b0e903b6c7c28ac7028791a7d3910189eacbd08f3ed3ae81c125cbcee7a70cc3efcd8d0a9294a39d09dc8db4f703b0dc8bdf039ed9e6fd0283d0edb94f000501ac0156c5cf9327aba3fd17cd95cb0caec29510000501ac01afcc9d018feedf0189effd6fcc8d2599af22fed116a8e90eafbf07b8a303b0ed0283db7ffb3deb22f3200caf2c001901ac010d8a0200050988010cbd2c9b098607cdaeacda8b03bab7fd86850289bb97ea83018b86cfc3dd3f9aa4939325f695d8a50cd2879db70a9dd1e9e709e78de39503b4c5f8cd03a2afa1870285f6e1fb46000601a901a7cba927d7e88717e7f1d10cbcc1cf0f000501a901b3b4e7019191cd018b8c8770cab725c3bd22fed116c28b0a9e8506ffdd03b4d720000601a901b122f3200cbd06001a01a901fb010100000cf702000cc12c9f098603bbc5e9a9a9028a90a5cbff018bb399e4e13faec5f3cf2682a9f8c90cd68dfdc30aa0f5d9b309eaa094f903b5d1f39103a3b5b1d30286caded749000601a901c3ca9d27e4c4d317efc2e50cc0c1bb0f000501a901b4c0b30191c091018bb8d370eec325cfc122fed116c9a70aa1a906ffdd03b5e320000601a901c522f31f0cc106001a01a901f601000501a901f102000cc72ca5098603bd9acbde9f028b8ffa9ef9018bf68996a73fccf8c4a92694c8a8ff0cdc988dd50aa5ebc0e509eefbdfcf03b7a3eaf703a4fecac50287c8d9e143000601a901edc8cb27f7cfc517fafcc30cc6c19d0f000601a90191e5019285f7018bfbc571a4d525e1c722fed116d49116000801a901b501000601a901e322f31f0cc706001a01a901f001000501a901ef02000cc92ca7098603bde1c1eff1028bbac18ff7018c8caea6e93fd789b4c7269ad2b9910cde9bbddb0aa7bdb8cb09f0c4f8c103b7e9e89903a5c1d2eb0287f2d88f43000501a30157fbc88527fdfdeb17fee58d0cc8c19310000501a301b6d7cb01929d99018c91eb71b6db25e7c922fed116d7df17000701a301b7fb02000501a3013eed22f31f0cc907001a01a301ee01000502c401eb02000ccd2cab0986028c8fcef1f3018cb8f8c7ed3febab958326a6e6d9b50ce2a29de70aaae1a89709f3d7aaa503b8f5e2dd03a6c7e3b70288c6d4eb3d000601a10197c6f9288adab71886b6a10cccc0ff0f000501a101b7e3970192cbdd018cbeb771dae725f3cd22fed116defb17000701a101b98702000601a1018122f31e0ccd06001a01a101ea01020000010700810ce502000cd32cb10986018cfbe7f9b34089dde5dd26b98589eb0ce8acadf90aafd78fc909f8b2f4fb03bac7dac303a890fca90289c4cff5410006019d01c1c5a7289de5a91891efff0cd2c0e10f0006019d01b4c9019391c3018d81a97290f92685d322fed116e9e5160007019d01bad9020006019d019f22f31d0cd306001a019d01e4010200000ce302000cd52cb30986018d928d89f54093eed5fb26bf8f99fd0ceaafddff0ab1a987af09f9fc8ded03bb8dd7e503a8d484cf0289eecea301a796bbef58cfc4e128a493cf1895d8c90cd4c0d7078be89503b9faaf0193a8e5018d97cf72a2ff268bd522fed116edb30eafbf06ffdd03bb9f01f4a57ffb3fa922f31d0cd50bd10b930983038101e701a5694d372321150f0b07050301130ce2010201a000390101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1427component_01Block21 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1427,1,true⟩,⟨1489,2,true⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 190 0xde50200052201d5021b020202031701122d0204031118070c05060101141700051e01cb0100051e01bb021203140601182906120616030d0902011200061e01b30100051e01af020d060201030928151b01310c0802010210050200000da71900051f019f021402010115040a071807150201490e050d9d020300000d991a0005060191020100000d8b0700050601fd0100050601f90100050601f10100050601ef0100050601eb0100050601e5020100000ce302010900450101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1427component_01Block22 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1427,2,true⟩,⟨1489,1,true⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 193 0xde50200051e01d502120302020619170116320e0312020408101300052001cb0100052001bb020c114b0f0301020102110622060301020103121500051c01b30100051c01af020402031106181207711d100c16010e050200000da717000525019f02180818150323020407180d04030b04020402020414050d9d020300000d99200005060191020100000d8b0700050601fd0100050601f90100050601f10100050601ef0100050601eb0100050601e5020100000ce302010900450101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1427component_01Block23 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1427,1,false⟩],1491,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1427component_01Block19 (.cons fangEightIntervalAt1427component_01Block16 (.cons fangEightIntervalAt1427component_01Block17 (.cons fangEightIntervalAt1427component_01Block18 (.nil)))))
      20 1096 0xd0a010101000707e501ef02000bdb2bbd098615bca184c4f309e19ad3c29d07948b81c1d103a0b3c6c0df01f9ebddc0b90182efa4e4e73bbe9cade923d8c49bbf0bf2ec899509d0c9d4a5099a8b9fc3039aedf1b70388d98ac101f6c1f7a17086d98f5295fd8b25acf38516b4c5830bdec8dd05aafe930399e5a50188ccb70182c7c169d691239cdb238ad515919d09cdd30785df0399f101f5f77ad13ac721b9220bdb019a001a01bb01ee0102000001070081000be72bc9098615d2a190c3df09eb9ad8fbf1079bb5daebf503a3de9dd3fb01fbebdecbfd0183f5b1c6a33bfb96c2ed23fd8dc1db0bff84c0c909dab8d49909a3c2b4ef039e92f1b3038bebbca501f8bec48570f9c1eb52ea96d725d395f916cbc0af0beaccb105b0b9ff039d89990189d8b30183cda56ac2b523c0e7238ad515a6f109d7bf078cfb039d9501f7f37ad13b8321b9220be701a1001a01e801dd0101000018081b190303010301250c0d06060e0000001606031b0101180a0e0e04030101013c05030203142c000a05fd010bf32bd5098615e8a19cc2cb09f59adeb5c507a2e0b4969903a788f4e79701fdebdfd7c10184fbbea7df3cb890d7f124a1d6e7f70c8b9cf7fd09e4a7d48d09acf9ca9b03a1b7f1af038efdee8901fabb90e952000601b801beb0a325f9b8ed16e2bbdb0bf6d0850f000501b801a0ad8d018ae4af0184d3896baed923e4f3238ad515bcc509e1ab07949703a0b901f9ef7ad13bbf21b9220bf32c001a01b801cd01010000000bfb2bdd098615f6f6cf979309fbf08cdbfd07a7d29ab2b103a9a5aef3ff01ff96b5df990185d4f1be873ce0e290c924ba87d6df0c93ad9cf509eaf1d48509b39eade303a3d0c6d703918a8fa101fbe3c48158000501b50153f6c1ab2692fae516f1e3a30bfed2bd10000501b501a2c585018bc1d70185aca16bf6f123fcfb238ad515cafd09e7f307829103a2d101f4f97ad13be721b9220bfb2c001a01b601c3010100000db502000c872be909860a85f09295d107aefcf3dcd503acd086879b028196b6eadd0186dafe9fc33d9ddca5cd24ded0fcfb0c9fc5d4a909f4e0d3f909bcd5c38f03a6f5c6d303949cc18501fde090e555000601d001cadaf726b99dd91788decf0c8ad6910f000501d001a5e8f9018ccdd30186b2856ce39524a187238ad515e0d10eafbf07a09b03a5f501fd930180a73ca321b9210c872d001a01d001b40102000064080c15330b0604082a010c0603010101011218000701bb010dad02000c8d2bef09860a8af094f2bb07b2d2a0b1e703aea5b1d0e9028296b7b0bf01879e84d0a13dbc99b08f24f0f5d0890ca5d1f08309f9d893f309c1b18de503a8c886d10395e5d9f701fedeb79701a7cff9eb54f4e7dd26ccaf9317949ca50c90d7fb078ea0a903a7baf3018d93d10186f4f76d99a724b38d238ad515ebbb0eafbf07a3e903a7c701fe910180a73cc121b9210c8d0bd50b930983038101e701a5694d372321150f0b07050301130dac010201b400210101000100
      (by decide) ⟨745, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1427component_01Block24 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1427,1,true⟩,⟨1487,1,true⟩],1523,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 2717 0xbf32bcf098615dd84f1839109f08dedc79f079f81d0abdb03a5afa4c2b501fce995f4d30184b78bbd8d3c99859be3248f8390d50c858185c709dfa3bbf709acf9ca9b039fe193fd038efdee8901f9baa5cb53000601b80193b79925e5f69716d6e0c10bf0bedf0f000501b8019ed6f7018a9cfd0184d3896baed923e4f322f8cf15bcc509e1ab07949703a0b901f9ef7ad13bbf21b9220bf32c001a01b801d50100050b9f010bfb2bd7098615ebd2ddf9e909f6dfe4f1c707a3f0f4d3a303a7cacca5ed01fe939496db01859090d5853cc1c1e0eb24a7a7ba8d0c8d8d93af09e5ea8adf09b39eade303a1f8d8f503918a8fa101fae2829352000501b50153cbabb125ffaaff16e680990bf8bd8710000501b501a0eddf018af9f50185aca16bf6f123fcfb22f8cf15cafd0eafbf0798ff03a2d101fb977fe53be721b9220bfb2c001a01b501cb010005078601bd02000c872be309860a80dad7f18307ab97eb8ecf03aaf3c7fb8102809291c9e7018695d8b8f93cfe9cc8b724cbddf8a10c999fa88b09efd480fb09bcd5c38f03a59c80a903949cc18501fcddccff4f000601b5019f99d526a5ba9b16fcefdd0c84bac30f000501b501a48ffb018c85a90186b2856ce39524a18722f8cf15e0d10eafbf07a09b03a5f501fd937fe53ca321b9210c872c001a01b501bc01000501b501b502000c8d2be909860a85d891b0e107aeeba6aca503acc885e5cb028191d0a3ad0186d8bcaaf33d9cc9fc9d24ddf997ab0c9fa8b2b909f4c8fc8909c1b18de503a6edd4830395e5d9f701fddbb2b54f000601b501c990e726b8c1e91788a7bf0c8ab9a10f000501b501a5e189018ccb830186f4f76d99a724b38d22f8cf15ebbb0eafbf07a3e903a7c701fe917fe53cc121b9210c8d2c001a01b501b401000501b501b102000c912bed09860a89818d85f507b1a2f8c08903add5d9d7a70281e6cfb4b1018784fef6ef3db0e89ee124ea8bac870ca3aeb9ad09f7eca3bd09c4c3bfc903a7f9b6bf0396ebeac301feafa0d94f000501b50154e58af326c59c9d178ff7ab0c8eb8b510000501b501a6ecbd018cf9bf0187a1c36dbdb324bf9122f8cf15f2d70eafbf07a69d03a8d301fee57fe53cd521b9210c912c001a01b501b0010200000da902000c972bf309860a8dfec6c5d307b4f6b3dddf03afaa97c1f10282e68e8df70187c7e2e8e93dcf95d2c724fca6cb910ca9b7c3db09fce19ecb09c99f8a9f03a9cb8a990398b583b501ffad868f55000601b2018f828526d8a3eb179baf8d0c94b7930f000501b201a8bdcb018dbf990187e4b56df3c524d19722f8cf15fdc10eafbf07a9eb03aaa501ffe37fe53cf322ed210c972c001a01b201a801000602e7019f2bfb09860a94d0bdeffb07b9e5d885a703b1c5bfa5a90284908cafff0188a0e880e13df7d297cf2594caf4c90cb1c3d1c30a83a7edb309cfc3ede703abe2cf91039ac1a4cd0280d4e2d74b000601b501c6f69d26f1d8d317aacee50c9cb5bb0f000501b501aad4b3018e9c910188bdcd6ebbdd24e99f22f8cf168bf90eafbf07aed303acbd02818b7fe53d9b22ed210c9f2c001a01b5019f010100000d9b02000ca32bff09860a97f9b9c58f07bc9daa998b03b2d39397850284e58bc1830188cdaaccdd3e8bf0ba9325a0dd89a50cb5c9d8b70a86cb94e709d2d69fcb03aceeb1cd039bc7b5990281a8d0fb55000501ac0155e2f0a926feb38717b29ed10ca0b4cf10000501ac01abdfe7018ecacd0188ea996edfe924f5a322f8cf1693950eafbf07b18703adc90281df7fe53daf22ed210ca32c001a01ac019a0100050c91010cab2c87098607c18ccec0d303b4eebafabd02868f89e38b0189a6afe4d53eb4acff9b25b981b2dd0cbdd5e69f0a8d91e3cf09d8fb839303af85f6c5039dd3d6b10282d0adc346000601ac019ae4c12797e7ef17c1bea90ca8b2f70f000501ac01adf6cf018fa7c50189c3b16fa881258dab22f8cf16a1cd0eafbf07b5ef03afe10283877fe53dd722ed200cab2c001a01ac019101000601ac01af2c8b098607c3c4a0d4b703b5fc8eec990286e488f48f0189d2f2b0d13ec8cba1df25c593c7b90cc1dbed930a90b58b8309dc8db4f703b091d981039ed9e6fd0283a49be745000501ac0156b6decd27a4c2a317c98e950cacb28b10000501ac01af8283018fd6810189effd6fcc8d2599af22f8cf16a8e90a92c706fec303b0ed20000501ac013deb22ed200caf07001901ac010d8d01010000000cbd2c99098607cc878099d503b9ebf4ba9b02898dc5efdd018aeedbbac33f8fb59acd25efd38ffb0ccff185a90a9bf0d4f909e78de39503b3faf1d303a2afa1870285c9dde54d000601d40198c9f727d0fed917e3e5cf0cbaaf910f000501d401b2e9f90190f8d3018b8c8770cab725c3bd22f8cf16c28b0a9e8506fec303b4d720000601d401b122ed200cbd06001a01d401fd0101000073052b0103270104040f0a0c0c190e0000000102010201010611181301040173052b0519122a000a07e6010cc12c9d098603baf9c8abf70289e2c580e1018b9b9e86bf3fa3d3bd9125fbe5a4d70cd3f78c9d0a9f93fcad09eaa094f903b586d48f03a3b5b1d302869dcc8940000601a901b4c48327ddd98d17ebb5bb0cbeaea50f000501a901b3f5ad0191a78f018bb8d370eec325cfc122f8cf16c9a70aa1a906fec303b5e320000601a901c522ed1f0cc106001a01a901f9010100000cf302000cc72ca3098603bcce8696c1028ae283daa7018bde81f8b93fc280f0f7268e80c3e10cda8096cb0aa488f7bb09eefbdfcf03b6d8a7e903a4fecac502879bb1bf49000601a901debb9527f0e0db17f6ed9d0cc4ad830f000501a901b5c6bb0191ece9018bfbc571a4d525e1c722f8cf16d4910aa69f1a000501a901b501000601a901e322ed1f0cc706001a01a901f201000501a901f102000cc92ca5098603bd94f08faf028b8cc3a2e9018bf4a39eb73fcc908299269489ce8f0cdc839a850aa5dacb9509f0c4f8c103b79e998703a5c1d2eb0287c5a8d143000501a30157ecb89b27f78df517fad5930cc6accd10000501a301b68c9501928487018c91eb71b6db25e7c922f8cf16d7df0aa7f106fec303b7fb20000501a3013eed22ed1f0cc907001a01a301f001000501a301ed02000ccd2ca90986028be1c2b3ed018ca0e5eab33fe0aea4dd26a09be2eb0ce089a0f90aa8fdf2c909f3d7aaa503b8a9fbc303a6c7e3b702889996f53d000601a30188b2a72883e8a91882a4ff0ccaabe10f000501a301b797c90192b2c3018cbeb771dae725f3cd22f8cf16defb17000701a301b98702000601a3018122ed1e0ccd06001a01a301ec010200000ce702000cd32caf0986028ce1818db3018ce3c9dcad3ffedbd8c326b2b781f50ce692aba70aadf2edd709f8b2f4fb03b9fbcf9d03a890fca9028996fcab43000601a101b2a9b92896eff7188ddce10cd0aabf0f000501a101b8e8d70192f89d018d81a97290f92685d322f8cf16e9e517000701a101bad902000601a1019f22ed1e0cd306001a01a101e601020000010700810ce502000cd52cb10986018cf9eb82ab4088eae9e526b8c08ca30ce895aee10aafc4c1b109f9fc8ded03bac1c0bb03a8d484cf0289c0f3bd01a6f9dcf158c0a6bf289d9d911891c4d70cd2aa89078acc8b03b9aeb101938fbb018d97cf72a2ff268bd522f8cf16edb30eafbf06fec303bb9f01f3fb7fe53fa922ed1d0cd50bcf0b930983038101e701a5694d372321150f0b07050301130ce4010201a4003f0101000100
      (by decide) ⟨761, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1427component_01Block25 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1427,1,true⟩,⟨1487,2,true⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 132 0xde70200050601d70100050601cd0100050601bd0100050601b70100050601b10100050601ab0100050601a101000506019b010005060193020100000d8f0700050601ff0100051e01fb0208073018040507010202270c0809070110050200000cf51900050601f30100050601ed0100050601e7020100000ce502010900450101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1427component_01Block26 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1427,2,true⟩,⟨1487,1,true⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 136 0xde70200050601d70100050601cd0100050601bd0100050601b70100050601b10100050601ab0100050601a101000506019d010005060193020100000d8f0700050601ff0100052201fb020204050101130544020119110303010b0204040414050200000cf51d00050601f30100050601ed0100050601e7020100000ce502010900450101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1427component_01Block27 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1427,1,false⟩],1489,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1427component_01Block23 (.cons fangEightIntervalAt1427component_01Block20 (.cons fangEightIntervalAt1427component_01Block21 (.cons fangEightIntervalAt1427component_01Block22 (.nil)))))
      16 927 0x1414010dfd020100000df502010a000a04e301010700810dfd02000bd52bb3098615a9f6a59b9909d8eff9d297078dfce1deb3039dcffdf0dd01f896b1f6eb0181ffc4e8f53b8bb6c6fb23ba8790fd0be8d7daff09c8ad94af0995afd4ed03988f86e503878ff1cf01f4efb7a36fa781ed51cfe7e1258d80cf16a1b3c90bd4c5d705a6b6f9039787af0187d7e5018284cf699fff238ad522fed11586b309c8dd07829103989f01f4f97ad13aa921b9220bd5019f001a01b701fc0100050697010bdb2bb9098615b4f2c8abd709ddeea0f0f90791d0edb99d039fa4e0a5d301f99686c9e50182c2b49abb3ba9e997d523cca5c1b30beee1eb9109cda2fbe1099a8b9fc30399e0fecb0388d98ac101f5edb2ad6fe0a2c351f9e68f25a08bc116aceda70bdac5b905a993f70398d8e101889dcb0182c7c169d691239cdb22fed115919d09cdd30785df0399f101f5f77ad13ac721b9220bdb0197001a01b701f301010000000be72bc5098615caeb8eccd309e7eaefaebd0798f984eef103a2cea58fbf01fb95afefd90183c892fdc73be6ceb98923f0e2a29f0bfaf68bb509d78ecac509a3c2b4ef039d84ee97038bebbca501f7e9a8c170d2e3ef52cde2eb25c6a1a516c3e0e30be6c4fd05aecdf3039bfbc50189a9970183cda56ac2b523c0e722fed115a6f109d7bf078cfb039d9501f7f37ad13b8321b9220be7019d001a01ee01e301010000100404191818090801030101011815030f04020101021600000001052100060101010a250118690a1a0331120b000a02fa010bf32bd1098615e0e3d4edcf09f1e7bdec8107a0a19ca4c503a5f7e9f9ab01fd94d995cd0184cdf1e0d33ca3b3dabd24959f838b0c878aabd909e0fa99a909acf9ca9b03a0a8dde3038efdee8901f9e59ed552000601bb01a1dfc725ecb78916dad49f0bf2c4c10f000501bb019f9ea9018ab4e30184d3896baed923e4f322fed115bcc509e1ab07949703a0b901f9ef7ad13bbf21b9220bf32c001a01bb01d3010100000dc902000bfb2bd9098615efb483d8f709f8bac7bfd907a591abf2fd03a893c2bff301febef4d9c50185a786a2db3ccbf79bb524adc7c3d30c8f97ebf109e7c1f8c109b39eade303a2c0d2eb03918a8fa101fb8d988d01a796bbef53d9ddaf2685f0a116e9f6c70bfac499078be89503a1b5c1018b91eb0185aca16bf6f123fcfb22fed115cafd09e7f306ffdd03a2d101f4a57ad13be721b9220bfb0bd10b930983038101e701a5694d372321150f0b07050301130dc8010201be001b0101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1427component_01Block28 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1427,1,true⟩,⟨1483,1,true⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 2854 0xbe72bbf098615bfda8bda8109e2e390faaf07959e83f3ab03a0f6b0a8e501fa93e9e5a3018384a590bd3bc7e2aab323dea1b3850bf4e0bbd709d28fbc8709a3c2b4ef039bafe9ad038bebbca501f6e9bf9b7098d6f552a3958925b2f2a716b891b10be0b9ef05abebe1039aa7870188e2ad0183cda56ac2b523c0e722eccb15a6f109d7bf078cfb039d9501f7f37ad13b8321b9220be70198001a01b801eb01000601b801f32bcb098615d5c7a9ae9509ecdaccfddb079cc2b8ba8703a49e99d4c901fc928fb2df018489bef6813c84a89eaf2482cbabe90c80eeb9a309dbf6819309acf9ca9b039ed280b1038efdee8901f8e4b3b751000501b80152f6e6bd25d8f4b316cef9850becb39b10000501b8019dc8930189edb10184d3896baed923e4f322eccb15bcc509e1ab07949703a0b901f9ef7fb93bbf21b9220bf32c001a01b801db01000501b8010bfb2bd3098615e49092bbcd09f3aa9fd5a307a1b08693ef03a6b8dff1e101fdbbd391870184e2a5b9d93cacd6ebd7249ae7a7810c88f7e2ab09e2baaf9b09b39eade303a0e8e58903918a8fa101fa8bd69f52000501b20153aec7b525f2a0bb16de93bd0bf4aee310000501b2019fde9b018aca890185aca16bf6f123fcfb22eccb15cafd0eafbf0798ff03a2d101fb977fb93be721b9220bfb2c001a01b201d10100060fa701872bdf098609fda1dbd8cf07a8d4badacb03a9e0c99dc501ffb9f8dec30185e7bf9f9d3ce99cdfd324bf919fe50c9585dff709eca0f4a709bcd5c38f03a48afc8d03949cc18501fc86cabb4b000601b9018298e92698a2c716f4fb910c80a88f0f000501b901a2ffa7018bd58d0186b2856ce39524a18722eccb15e0d10eafbf07a09b03a5f501fd937fb93ca321b9210c872c001a01b901c1010103000709e901bb02000c8d2be509860a829db9daa507aca6d4fdf903abb4bdf3b70280b98bc5a10186aa8c91ff3d87bfd9d124d1a69c970c9b8cdedd09f19496ed09c1b18de503a5dc87cf0395e5d9f701fd8484c94f000601b201ac81c326aba3cd1780aefb0c86a4e50f000501b201a4cfed018c9acf0186f4f76d99a724b38d22eccb15ebbb0eafbf07a3e903a7c701fe917fb93cc121b9210c8d2c001a01b201ba0100060b9601912be909860a85c5a3868907aeddbbeaed03acc1e1828302818dedb4b50186d6bfb3eb3d9bd780a524ddb499e30c9f91b3a109f4b6adf109c4c3bfc903a6e7b9fb0396ebeac301fdd7d5fd4b000601b501c7f1ff26b7f9d11787fc970c8aa2c90f000501b501a5daf1018cc8fb0187a1c36dbdb324bf9122eccb15f2d70eafbf07a69d03a8d301fee57fb93cd522e1210c912c001a01b501b501000504a001af02000c972bef09860a8ac18187df07b2afd68e9b03ae95d5d7f502828d809b930187998ca6cd3db9f9faa324efc996950ca598b28709f9a9d0b709c99f8a9f03a8b8c5bd0398b583b501fed5908b4f000501b50154f1dad926cafad71793b0810c909f9f10000501b501a7abb7018d8ebd0187e4b56df3c524d19722eccb15fdc10eafbf07a9eb03aaa501ffe37fb93cf322e1210c972c001a01b501ae010005049a01a502000c9f2bf709860a9190d3dfa707b79da3e88303b0b09bf58d0283b6c3f9bb0187f1f2eaa53de2a8c7cb2587e591ad0cada1db8f09ffedfebf09cfc3ede703aacfaa95039ac1a4cd01fffcb2f34f000601b601a9bbd126e4a6df17a2cab90c989ae70f000501b601a9c1bf018deb950188bdcd6ebbdd24e99f22eccb168bf90eafbf07aed303acbd02818b7fb93d9b22e1210c9f2c001a01b601a4010008049401000ca32bfb09860a94b8bd8b8b07b9d48ad4f703b1bdbf83d902848ba5e8cf01889ea68c913df6bfee9f2593f38ef90cb1a6afd30a839095c309d2d69fcb03abdadcc1039bc7b5990280d084a74d000601af01c5ac8d26f0fce317aa97d50c9c98cb0f000501af01aaccc3018e99c10188ea996edfe924f5a322eccb1693950eafbf07b18703adc90281df7fb93daf22e1210ca32c001a01af019f010100000d9702000cab2c83098607bec1d8aedf03b3d885a0f10285b4e9c6f70188f78ccfe93e9eeebbc725ac8f8a910cb9afd8db0a89d4c3cb09d8fb839303adf1c199039dd3d6b10281f7a78f4f000501af0155fd8d85278aa8eb17b9b28d0ca4949310000501af01ace2cb018ef6990189c3b16fa881258dab22eccb16a1cd0a8fa306fc8f03afe120000601af01d722e1200cab06001a01af0196010200000d9302000caf2c87098607c0f8bf9bd303b4e5a8afbd028689cbb68b0189a3bff1d53eb385e29b25b89d87dd0cbdb4ad9f0a8cf6dacf09dc8db4f703aefcf3c5039ed9e6fd0282caf8c34f000601b30198fdc12796feef17c0ffa90ca891f70f000501b301adedcf018fa4c50189effd6fcc8d2599af22eccb16a8e90a92c706fc8f03b0ed20000501b3013deb22e1200caf07001a01b3019201000801b3010d8302000cbd2c95098607c9b8a798e903b8d3e3a2c70288b2a1fb91018abef3a88f3ef9d7a9c125e2cdffa70ccbc4d58d0a98aeab9d09e78de39503b2e4e3df03a2afa1870284efd5b94a000501b30156fac79327c3abfd17dbcdcb0cb68a9510000501b301b1d49d0190c6df018b8c8770cab725c3bd22eccb16c28b0a9e8506fc8f03b4d720000601b301b122e1200cbd06001901b3010d8201020000010700810cff02000cc12c99098607cbef8e85dd03b9e186b19302898783eaa5018aeba6c9fb3f8deed09525eedbfcf30ccfc9a9d10a9bd0c2a109eaa094f903b3f0968b03a3b5b1d30285c3a6ed54000601a60196b7cf27d0828117e39ae70cba87f90f000501a601b2dfa10190f58b018bb8d370eec325cfc122eccb16c9a70aa1a906fc8f03b5e320000601a601c522e1200cc106001a01a601fe01020000000cc72c9f098603bbb4fb8785028a8696d183018badf3bcdd3fac91ca932680f0f9a50cd5d0a8b70aa0c3e4e709eefbdfcf03b5c1a1cd03a4fecac50286c0e0fb46000601a601c0a0a927e3838717eeced10cc084cf0f000601a601afe70191bacd018bfbc571a4d525e1c722eccb16d4910aa69f19000501a601b501000601a601e322e11f0cc706001a01a601f701000601a601c92ca1098603bbfbccceab028ab0c7c8cd018bc48d8dd33fb69d9dbd2686f7f88b0cd7d2d2d90aa294f0a909f0c4f8c103b686fae303a5c1d2eb0286eac9d53f000601a601ce98c727e9ae8917f2b59f0cc283c10f000501a601b4f5a90191d1e3018c91eb71b6db25e7c922eccb16d7df0aa7f106fc8f03b7fb20000501a6013eed22e11f0cc907001a01a601f501000601a601cd2ca5098603bd88efdcf7028b85a9b7e1018bf0c0afbf3fcab4c491269385f5d70cdbd7a79d0aa5b787ad09f3d7aaa503b792ad8f03a6c7e3b70287be9b893f000501a00157ea898327f6848d17fa82bb0cc681a510000501a001b680ad0192808f018cbeb771dae725f3cd22eccb16defb0aab9506fc8f03b98720000601a0018122e11f0ccd06001a01a001f101000601a001d32cab0986028c84bc9ebf018cb38da2a13fe8d7be8f26a59af2890ce1dea6830aaaaaa9f309f8b2f4fb03b8e3b8d103a890fca90288bbd59739000601a00193f1dd288985931885b6a50ccbfdfb0f000501a001b7d0f30192c5d1018d81a97290f92685d322eccb16e9e50ab08b06fc8f03bad920000601a0019f22e11e0cd306001a01a001eb01000501a0010cd52cad0986028caeed9689018cc9a6f3973ff2e391b926aba1f0ef0ce3e0d0a50aabfbb5b509f9fc8ded03b9a991e703a8d484cf0288e5bdf101a6c09ef558a1e9fb288fb09518899cf30ccdfced078893f703b896b50192dce7018d97cf72a2ff268bd522eccb16edb30eafbf06fc8f03bb9f01f3a77fb93fa922e11e0cd50bcb0b930983038101e701a5694d372321150f0b07050301130ce90101019d00450101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1427component_01Block29 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1427,1,true⟩,⟨1483,2,true⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 114 0xded0200050601dd0100050601d30100050601c30100050601bb0100050601b70100050601af0100050601a50100050601a1010005060197010005060193020100000d830700050601ff0100050601f90100050601f70100050601f30100050601ed020100000ceb02010900450101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1427component_01Block30 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1427,2,true⟩,⟨1483,1,true⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 114 0xded0200050601dd0100050601d30100050601c30100050601bb0100050601b70100050601af0100050601a50100050601a1010005060199010005060193020100000d830700050601ff0100050601f90100050601f70100050601f30100050601ed020100000ceb02010900450101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1427component_01Block31 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1427,1,false⟩,⟨1483,1,false⟩],1485,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1427component_01Block28 (.cons fangEightIntervalAt1427component_01Block29 (.cons fangEightIntervalAt1427component_01Block30 (.nil))))
      11 753 0x133b01ff021601311613050112010611040101071310050dfd020318001026010e8f02000506018d020100000e87020100000dfd02010f001105f4010bcf2ba709861593ffd0b1d909cef498f3d70786d59ae5f3039aa6ddd19d01f6979ecaab0180f9f1c5b53aced6c2bb2395cdc1bd0bdcc4c0bf09bec2b1ef0990d48a970394ebbba50385c6d8dd01f2f3d6e36eb4caad50fbf2a124e6ee8f168ac2890bc8c79705a0fdb90393e4ef0186cca50181c1dd68e9ed22f8cf22eccb14fbc909c3e706fec30396cd01f3fb7ad13a8b21b9220bcf0197001a01ba018d010100000e8b02000bd12ba909861597d1ead58709d0c88dc9c90787f0ce9cad039aedaf98c301f6c1cfc1f50181908b96ab3ad8e295e5239bd4c0a30bdec6eae109c093bdb109929da3890395b194bb038689e18301f39dbfbd6ec7cbb35189eabf24ed9991168ea8d70bcac68905a1f1a70394aab10186e3bb0181d88368fbf322fed122eccb14ff9709c5b906ffdd03979301f4a57ad13a9521b9220bd101a0001a01b7018a01000502f5010bd52bad0986159ef69f9be309d3eff6f5ad078aa7b589a1039bfad2a78f01f796b1b1890181bcbeb8973aecf9bcb923a7e2bdef0be2cbbfa509c3b5d4b50995afd4ed0396bcc6e703878ff1cf01f3f190f16eedcdbf51a5dafb24f9ef951695f5f30bcec3ed05a3d9830395b5b5018791e7018284cf699fff238ad522eccb1586b309c8dd07829103989f01f4f97ad13aa921b9220bd50197001901be010e8501010000010700810dfd02000bdb2bb3098615a9ecee85ed09d8ebd4f783078df9cfaccf039dcec6fd8101f895c497e70181ff8baaf93b8b9cb6b723b9f7baa10be8d2be8b09c8a8f6fb099a8b9fc303988dd2a90388d98ac101f4eecaff6fa6d0d151cfc3d5258cf09b16a1a9dd0bd4c0c305a6b4cd039785fb0187d7a90182c7c169d691239cdb22eccb15919d09cdd30785df0399f101f5f77ad13ac721b9220bdb0bcb0b930983038101e701a5694d372321150f0b07050301130dfc010201c200130101000100
      (by decide) ⟨742, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1427component_01Block32 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1427,1,true⟩,⟨1481,1,true⟩],1545,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 2426 0xdbd02000c8d2be309860a80c08def8707ab84aca6e303aaead9faad02808ce9969b018692f485c53cfcfac8ab24cafcdecd0c98fef4ef09efb9e49f09c1b18de503a593a1b50395e5d9f701fcd8add350000601b9019db9f126a4d4bf16fcb2d90c849ac70f000501b901a4879f018c82b50186f4f76d99a724b38d22e6c915ebbb0eafbf07a3e903a7c701fe917fa33cc122db210c8d2c001a01b901bc010203000704a001b902000c912be709860a83e7ae869307adbaddc09f03abf7e4d7b10280e1bcb4b70186bf9fd2a93d918eb18724d788d0d10c9d82f09b09f2dbb38b09c4c3bfc903a69ebbd90396ebeac301fdabf0cf4f000601b501b9a5c526b1a8ab1783fecd0c8897d30f000501b501a5928b018cb0d90187a1c36dbdb324bf9122e6c915f2d70eafbf07a69d03a8d301fee57fa33cd522db210c912c001a01b501b8010200000db102000c972bed09860a88e29ea8e507b18ca7a6b903adcbb4e2f70281e0b9a1e1018781e185bf3dafac8e9124e99abbd70ca388e99d09f7cde9ad09c99f8a9f03a7efa38f0398b583b501fea9958955000501b20154e3878326c4a68d178fb0bb0c8e93a510000501b201a6e2ad018cf68f0187e4b56df3c524d19722e6c915fdc10eafbf07a9eb03aaa501ffe37fa33cf322db210c972c001a01b201b001000602eb019f2bf509860a8fb0ded6fd07b5f989d9b103afe5ca9cff028389dfde990187dab89f873dd7d3dfc92581b29fdf0cab90dff509fe91878509cfc3ede703aa85d7d7039ac1a4cd01ffd09b814b000601b9019adeab26ddcde5179ec8a30c968dbd0f000501b901a8f885018dd2d70188bdcd6ebbdd24e99f22e6c9168bf90eafbf07aed303acbd02818b7fa33d9b22db210c9f2c001a01b901a7010103000608c6010da302000ca32bf909860a92d7feee8907b8afbaf2ed03b0f2d4fa830283deb2fcb5018886e3ebeb3debe7c8a5258dbe91e30caf94dba10a81b2d5f109d2d69fcb03ab90f1fb039bc7b5990280a3ddfd50000601ac01b6c9ff26eaa1d117a694970c9a8ac90f000501ac01aa82f1018e80fb0188ea996edfe924f5a322e6c91693950eafbf07b18703adc90281df7fa33daf22db210ca32c001a01ac01a201000609e301ab2c81098607bd9c9da5e503b38ceab48b028587d9b8ed0188dfbb85b33e948f99dd25a5d5f5eb0cb79cd1f90a87f5f3c909d8fb839303ada7a6c3039dd3d6b10281cae3f545000501af0155eea1a72783c9a917b5abff0ca284e110000501af01ac98c9018eddc30189c3b16fa881258dab22e6c916a1cd0a8fa306faf503afe120000601af01d722db200cab06001a01af01990100050389019502000caf2c85098607bfd2cebfa103b499f5918f0285dcacd78901898be6d2973ea8a382b925b1e1e7ef0cbba0cda50a8b97c2b509dc8db4f703aeb2c0e7039ed9e6fd02829ea6f149000601da018a8cfb27909d9517bcf7f30ca681ed0f000501da01ada3b5018f8be70189effd6fcc8d2599af22e6c916a8e90a92c706faf503b0ed20000501da013deb22db200caf07001a01da0194010200000e0419150304721801240d0c0b020e000000030202011e112c05302b052b351518020101122a000b09d201bd2c93098607c890fad8b303b887dad6dd028884d080eb018aa6ff9ef53eeee8b0fb25dc8bb6fd0cc9aebcff0a96cd96af09e78de39503b299dce503a2afa1870284c2d1a345000501af0156ebc5e127bcc2cf17d7c1c90cb3f7d710000501af01b189af0190ade5018b8c8770cab725c3bd22e6c916c28b0a9e8506faf503b4d720000601af01b122db200cbd06001a01af0185010100000d8102000cc12c97098607cac7abf1ef03b994e5b3e10288d9a39f87018ad3aaebd93f82fc99d725e897a9810ccdb2b8ab0a99eee59b09eaa094f903b3a4f78903a3b5b1d3028596949f4f000601a90187b1b527c996bb17df8dbd0cb7f4e30f000501a901b2949b0190dc89018bb8d370eec325cfc122e6c916c9a70aa1a906faf503b5e320000601a901c522db200cc106001901a9010d8002000502d601fb02000cc72c9d098603bae8b5bfa70289d8a08cb1018b95ec9eef3fa199f6e125faa994870cd3b8b1ad0a9ee19bbd09eefbdfcf03b4f5debf03a4fecac5028693b8d943000601ad01b192f327dc949d17eabfab0cbdf0b50f000501ad01b3e4bd0191a1bf018bfbc571a4d525e1c722e6c916d4910aa69f1a000501ad01b501000601ad01e322db1f0cc706001a01ad01fa01020000010700810cf902000cc92c9f098603bbaefaede9028a82c9dbbf018bac8285a13faba3eb8f2680af8d890cd5baaf830aa0b282f309f0c4f8c103b5bbabd103a5c1d2eb0286bd9a974d000601a901bf88dd27e2be9317eea5a50cbfeefb0f000501a901b4a9f30191b8d1018c91eb71b6db25e7c922e6c916d7df0aa7f106faf503b7fb20000501a9013eed22db1f0cc907001a01a901f8010200000cf502000ccd2ca3098603bcbc85caed028ad79cf9db018bd8add2853fbfb7d3eb268cbaff8d0cd9beaaaf0aa3d3d1df09f3d7aaa503b6c6c5f503a6c7e3b7028790dd9349000501a00157daf4b127ef91ff17f5f1990cc3ec8710000501a001b5b4df0191e6f5018cbeb771dae725f3cd22e6c916defb0aab9506faf503b98720000601a0018122db1f0ccd06001a01a001f401020000000cd32ca90986028bd699e785018c9aef859b3fddd5b0f5269eccea930cdfc4a3b10aa8c6888109f8b2f4fb03b897adab03a890fca902888e81cd40000601a00184d5ef28828fe11881a3870cc9e7d90f000601a00185810192acab018d81a97290f92685d322e6c916e9e50ab08b06faf503bad91f000601a0019f22db1e0cd306001a01a001ed01000502ec010cd52cab0986028c80c3b693018cb184ebcd3fe7dfa5a326a4d2e3950ce1c6a1870aaa96efb709f9fc8ded03b8dcfabd03a8d484cf0288b7e38b3a000601cc0192cbd92888b9d7188589810ccbe69f0f000501cc01b7cab70192c3bd018d97cf72a2ff268bd522e6c916edb30ab1dd06faf503bb9f20000601cc01a922db1e0cd506001a01cc01eb010100003e010405181829020101031302020115020d09020101160000000e020301010101193506090101011816020117021434000a019b010cdb2cb109864085fd82ad26b6e4ce9b0ce7cc9a890aaf89a5d909fed7d8c303baade1f303aa9d9dc10289b587c501a6a3bff758bcad97289bb7b91890baef0cd1e1f10786f7ed03b99ad9019388f3018ddac172d991269ddb22e6c916f89d0eafbf06faf503bcf101f2fd7fa33fc722db1c0cdb0bc90b930983038101e701a5694d372321150f0b07050301130ce50101019100390101000100
      (by decide) ⟨772, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1427component_01Block33 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1427,1,true⟩,⟨1481,2,true⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 166 0xddf0200052201d5020712060610022d02013c01040e0007010101140200054801c50100050601bf0100050601b90100050601b30100050601a90100050601a301000506019b010005060195020100000d8702130a0717311302141f0a09010101010210050200000d831f00050601fb0100050601f90100050601f50100050601ef0100050601ed020100000ce70202010101182d0a0c290c0d0c0c05021700450101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1427component_01Block34 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1427,2,true⟩,⟨1481,1,true⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 176 0xddf0200052401d50204020202010611011104021602720430030907050202161900054801c50100050601bf0100050601b90100050601b30100050601a90100050601a301000506019b010005060197020100000d87020404143601110303010b0d0e0703180110050200000d831f00050601fb0100050601f90100050601f50100050601ef0100050601ed020100000ce702010127210b0204041a0111060109080501021205021d00450101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1427component_01Block35 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1427,1,true⟩,⟨1481,1,false⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1427component_01Block32 (.cons fangEightIntervalAt1427component_01Block33 (.nil)))
      20 1615 0xe9902000506019301000506018f010005060189020100000e81020100000df102010f00160dd0010e9702000bcb2ba1098615898981c7cf09c9f8baf28107838380c2c50398d2e8fbab01f5988be3cd0180b7a4d2d33ab0b3c8bd2383b8c58b0bd6bdc1d909b9cf8fa9098dc1d8b303939aafe30384c0c89101f1f69cd56dfbc79b50d289c724d3ed8915ff8e9f0bc2cac1059ea1ef039294a9018686e30181959168c5e122eccb22e6c914f4ad09c0c306fc8f0395c101f3a77ad139f721b9220bcb019b001a01ba0196010200000e9102000bcf2ba509861590ac95948309cd9fdb898d0785b9b1dc810399dff3d8af01f5ecdf81e90180e3d09fb73ac4c7b199238fc4b78f0bdac1bd8509bcf0de950990d48a970394a5ca870385c6d8dd01f2c9dfd16ea1c2df50edf59b24e0c0f51686da930bc6c7cd05a089a303939f950186b5870181c1dd68e9ed22f8cf22e6c914fbc909c3e706fec30396cd01f3fb7ad13a8b21b9220bcf01a0001a01b7019001000602f501d12ba709861593fddefa9d09cef3ab94d30786d4caa8df039aa6b986f101f69788d0f70180f9e685e93aced1a5c72395cab0910bdcc3badb09bec1c5cb09929da3890394eb9799038689e18301f2f3c18f6eb4c0c150fbeb8524e6eaeb168ac08d0bc8c69305a0fcfd0393e4cb0186cc990181d88368fbf322fed122e6c914ff9709c5b906ffdd03979301f4a57ad13a9521b9220bd10196001a01be018d01000807d8010e8902000bd52bab0986159ba0f2c6d109d29acbabdf07898afbc29b039bb3c3e3f501f6ebdbef930181a691d2cd3ae2e58ea323a1d6a2950be0c7b68709c1e394b70995afd4ed0395f6b1bd03878ff1cf01f3c7848b6edabc855197d6d924f3bed716928c810bccc39f05a2e4b10394efb70186fabd018284cf699fff238ad522e6c91586b309c8dd07829103989f01f4f97ad13aa921b9220bd5019b001901b7010e8802000507d3010bdb2bb1098615a695cff99f09d795bbceb1078cdcc5a8b5039d8793efbb01f7ead8dcbd0181e8d385e33b8182ebad23b3e88d9b0be6cdaf8909c6d5cad9099a8b9fc30397c798f30388d98ac101f4c4a8c56f93b5ab51c1b8972586bcb9169dbdef0bd2bef105a5bfbf0396bfd90187bff30182c7c169d691239cdb22e6c915919d09cdd30785df0399f101f5f77ad13ac721b9220bdb0197001a01ba01ff010100000def02000be72bbd098615bbff8adebb09e18b9c93d50793ffd8f4e903a0aeb486c701f9e8d2b7910182edd5ec8f3bbdbea5c123d88be3a70bf2d9a18d09d0bab79d09a3c2b4ef039ae8e7df038bebbca501f6bef1b97085a7f75294fb9325acb7fd16b4a1cb0bdeb69505aaf5db0399e09d0188cadf0183cda56ac2b523c0e722e6c915a6f109d7bf078cfb039d9501f7f37ad13b8321b9220be701a0001a01bf01ee010203000703a901df02000bf32bc9098615d1e8c5c3d709eb80fcd8f9079ba2ecc19d03a3d5d49dd301fbe6cc91e50183f2d8d2bb3bf9f9dfd523fcafb9b30bfee5939109da9fa3e109acf9ca9b039e8ab6cb038efdee8901f8b9baad55000501ea0152e8be8f25d2b3c116cb85a70beaadb910000501ea019d80e10189d5cb0184d3896baed923e4f322e6c915bcc509e1ab07949703a0b901f9ef7fa33bbf21b9220bf32c001a01ea01de01020000180d39030801060403010129040f010204061200000001030201183010050201320e020102010102122e000a02f8010bfb2bd1098615e0aeecdcbf09f1cfbd879107a08fcef49503a5efe9d7db01fd8ff2ce9d0184cbafec833ca2a1b18d2494c79dbb0c86ed89e909e0e2c1b909b39eade303a0a0eb9303918a8fa101f9e0c0a552000601b901a095b725ebdb9916da9d8f0bf2a7d10f000501b9019f96b9018ab2930185aca16bf6f123fcfb22e6c915cafd0eafbf0798ff03a2d101fb977fa33be721b9220bfb2c001a01b901d301010000010700810dc502000c872bdd098609fbc59dccb507a7b2e2c0c903a99789eee701ff8deca8f10185d0b2d2af3cdedceba124b8eaf3c70c92f8fbed09eac7adfd09bcd5c38f03a3c2b9ff03949cc18501fbdb899901a6a3bff753f3d8b32691d6dd16f180eb0bfe9ef50786f7ed03a2b6fd018bbcff0186b2856ce39524a18722e6c915e0d10eafbf07a09b03a5f501fd937fa33ca321b9210c870bc90b930983038101e701a5694d372321150f0b07050301130dc4010201bc00230101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1427component_01Block36 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1427,1,true⟩,⟨1471,1,true⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      28 2316 0xc06040101140530181305100205010d0b01120000001605010338151203020a220517020e25000b07b101912bdd098609fb91e586c507a78d85eb9903a985f7829701ff83c7b4c10185cb80eadf3cdca3a4f124b7aee2f70c92baa0fd09ea94cd8d09c4c3bfc903a3b1c4af0396ebeac301fbd0f5e94b000501b50153f0a7a3269091ed16f08adb0bfde18510000501b501a2a68d018bb7af0187a1c36dbdb324bf9122c8bf15f2d70eafbf07a69d03a8d301fee57eb53cd522bd210c912c001a01b501c5010005049c01bf02000c972be309860a8088b0ce8307aadbbd9fcf03aad8909a81028081d6c2e701868d88dff93cfaa6f1b724c9b0f7a10c98bafd8b09ef82e5fb09c99f8a9f03a580f7a90398b583b501fccdadff4f000601b50199e4d526a2ff9b16fbb2dd0c83d7c30f000501b501a3f4fb018bfca90187e4b56df3c524d19722c8bf15fdc10eafbf07a9eb03aaa501ffe37eb53cf322bd210c972c001a01b501be0100050bc201b502000c9f2beb09860a86d195adab07afc487909703acf0b1e4b90281a9ead5ef0186e593a6f13da2abd7bf24e1b3e7d90ca0bbf7f309f5c0b1e309cfc3ede703a795bba1039ac1a4cd01fdf3a3c74f000601b201d18bed26bc9183178abdb50c8bcaeb0f000501b201a688e3018cd8a10188bdcd6ebbdd24e99f22c8bf168bf90a85b706f4f303acbd20000601b2019b22bd210c9f06001a01b201b401000605f001a32bef09860a89f5c7dcff07b1f8ac88bb03adfcc2c9d50281fdf4dfb301879198caad3db6ae8ac324edb59ff50ca4bcb5a709f8df97d709d2d69fcb03a89fdd9d039bc7b59901fec69eab4b000501b50154ecdfb926c8d9f7179282e10c8fc4bf10000501b501a792d7018d869d0188ea996edfe924f5a322c8bf1693950a88db06f4f303adc920000601b501af22bd210ca306001a01b501af010005038f01a702000cab2bf709860a90beacbca707b6e0f5f98303b094e4948d0283a688f2bb0187e9a391a53ddeb2f0cb2585b890ad0cacbdb08f09ff9ce3bf09d8fb839303aab4a195039dd3d6b101ffec93f34f000601da01a486d126e1ebdf17a18db90c97b7e70f000501da01a9a6bf018de2950189c3b16fa881258dab22c8bf16a1cd0a8fa306f4f303afe120000601da01d722bd210cab06001a01da01a601000509f8010d0c142b04050f09180d04030103011000000016010116020e072f021a1c0d020102031024000a0ca1010caf2bfb098607b9959af1a703b1a0f4f9a90283fa92fbff018895a8b4e13df2b5a3cf2591b9c8c90cb0bdedc30a82bbc9b309dc8db4f703abbec391039ed9e6fd0280bf8ed746000501af0155bfda9d26eeb4d317a8d2e50c9bb1bb10000501af01aab0b3018e90910189effd6fcc8d2599af22c8bf16a8e90a92c706f4f303b0ed20000501af013deb22bd200caf07001a01af01a1010100000d9302000cbd2c89098607c1cc9c96a503b58bafdbcb0286a0b69dad0189afbaf0f33eb8bdd69d25bbbecdab0cbebfc4b90a8de7ae8909e78de39503afa2ba8303a2afa1870282e1bcb54f000601ac01a0bee7279ab3e917c385bf0ca99ba10f000501ac01ae9389018fb183018b8c8770cab725c3bd22c8bf16c28b0a9e8506f4f303b4d720000601ac01b122bd200cbd06001a01ac019201000509bf010cc12c8d098607c480c18ec903b697c0c0e70286f4c0a6f10189dbc094af3eccc089a125c7c085c70cc2c081ed0a918693fd09eaa094f903b0acdbff03a3b5b1d30283b4b79946000601ac01bc92b327a6fcdd17cacaeb0cad94f50f000501ac01af9cfd018fdeff018bb8d370eec325cfc122c8bf16c9a70aa1a906f4f303b5e320000601ac01c522bd200cc106001a01ac018d01010000000cc72c93098607c7cef8c2ff03b7e9d9d8d10287f2cfb597018a9dc889c93eeac3d5e725d9c299f10cc8c0ddfb0a95f4aceb09eefbdfcf03b1fc8ef903a4fecac50284b0efaf4c000601c501e5cfe527b9ea8b17d5f2ed0cb38bb30f000501c501b0ebeb0190a3f9018bfbc571a4d525e1c722c8bf16d4910aa69f1a000501c501b501000601c501e322bd200cc706001a01c50187010100002f01181d28090b010201010101010e14000706d6010d8502000cc92c95098607c8e98aff9103b8afe28b9f02889cd4b9f9018ab3cadba73ef4c4efa925dfc2f5ff0ccac0fcd50a97c3dfe509f0c4f8c103b2c19ff703a5c1d2eb0284daace14a000501a90156f3b9cb27c08ec517d9d5c30cb5889d10000501a901b1b0e50190baf7018c91eb71b6db25e7c922c8bf16d7df0aa7f106f4f303b7fb20000501a9013eed22bd200cc907001a01a90184010200000d8102000ccd2c99098603b9bbf2f0bb0288f0dec3bd018adfcffee33f88c7a2ad25ebc4ae9b0ccec1ba890a9ae2c5d909f3d7aaa503b3cbc1f303a6c7e3b70285ada7c549000601a9018f8d9727ccd7b917e19aef0cb981f10f000501a901b2bad90190e8f3018cbeb771dae725f3cd22c8bf16defb0aab9506f4f303b98720000601a9018122bd1f0ccd06001901a9010d8002000502d601fb02000cd32c9f098603bb8e8c88a50289eeedd1e3018ba1d7f3fd3fa6caeef325fdc6c2c50cd4c296970a9fd0dec709f8b2f4fb03b59af4ed03a890fca90286a9dfdb43000601ad01b8cac927dfc4e717ecc2f10cbef8af0f000601ad0189c70191aded018d81a97290f92685d322c8bf16e9e50ab08b06f4f303bad91f000601ad019f22bd1f0cd306001a01ad01fa01020000010700810cf902000cd52ca1098603bbd494baf3028a98f2d6c5018bb7dac5db3fb0cc88b52683c79ed30cd6c2b4f10aa1a091c109f9fc8ded03b5e085eb03a8d484cf0286d39d8d4d000601a301c6b4af27e5e9a117f0a5c70cc0f5990f000501a301b4cec10191c4eb018d97cf72a2ff268bd522c8bf16edb30ab1dd06f4f303bb9f20000601a301a922bd1f0cd506001a01a301f8010200000cf302000cdb2ca70986028b9781e4eb018bf9e2baf53fcecfd4fb2695c9b2fd0cdcc390ff0aa68eaaaf09fed7d8c303b7afb8e503aa9d9dc10287cfd5a301a593e58157eff1e127f8d6cf17fbcdc90cc6ebd70780ebbb03b69daf019289e5018ddac172d991269ddb22c8bf16f89d0ab6d306f4f303bcf101f1ab7eb53fc722bd1e0cdb0bbf0b930983038101e701a5694d372321150f0b07050301130cf2010201a600350101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1427component_01Block37 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1427,1,true⟩,⟨1471,2,true⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 179 0xdef0200050601e30100050601d30100050601cd0100052401c70214020101190e080218090602040101012a060d040602161900053201bf0100050601b50100050601b10100050601a70100052001a3021d1f1818090f2f010903010501010101010212050200000d931b000506018f010005060189020100000d870210092c0423070102032205021b02010210050d85020300000d812200050601fb0100050601f9020100000cf302010900450101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1427component_01Block38 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1427,1,true⟩,⟨1471,1,true⟩],1473,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1427component_01Block36 (.nil))
      22 1952 0xbc92b95098614f39fc6e2b309c082daacdd06fbdfecf6910395abc8e49f01f39a9288f97fb2a1eca739f3f88ea922df94eeff0bcab1cfd509afeaa2e5098bf8bfc1038ff8e0f70383fdbfeb01effbd3e16d89d4cf4ffec6cb24adf1c515e8aac30bb6d39d0598ebd3038ef3e50184fbf70180feeb68b3db22e6c922c8bf14f0df09bef106faf50394fb01f2fd7ad139ed21b9220bc90197001a01bd01a90100080cb6010ea702000bcb2b97098614f6edfe96e909c1d4f3c4c706fcf9ffb2a30395f1d196ed01f3c4978ddb7fc8a4be8539fdf9a7eb22e595cb8d0bccb1eeaf09b1b9d5df098dc1d8b30390bdf1f50384c0c89101f0a591936d9cc1fd508cb0b124b495ff15ec8d990bb8d0870599dec9038fb8df018592f50181959168c5e122eccb22c8bf14f4ad09c0c306fc8f0395c101f3a77ad139f721b9220bcb019a001a01ec01a6010200001502032606042102040202020318180a0302030102010102180000001b12031817012c04180b0d020e0305011032000b069901cf2b9b098614fe8aecffd509c4f9a5f49b06ffaea4aac70396fde1fc8901f498a1979f7ff4a9e1c13a91fbdaef22f19783a90bd0b2abe309b4d8bbd30990d48a970391c893f10385c6d8dd01f0f88bf76dc29cd950a883fd24c0def315f3d2c50bbcc9db059bc4b50390c2d30185c0f10181c1dd68e9ed22f8cf22c8bf14fbc909c3e706fec30396cd01f3fb7ad13a8b21b9220bcf0195001a01ba019f01000502f1019d02000bd12b9d09861581d9a4b48b09c6cbbf8c850780c8b6e6d90397c3eaaed701f4c2a69c8101808aacb39f3a9bfcf4b122f797dfb70bd2b2cabd09b6a7eecd09929da38903928da4ef038689e18301f1a1c9a96dd58a8750b5ede324c783ad15f7b59b0bbec6c5059cb7ab039187cd0185d7ef0181d88368fbf322fed122c8bf14ff9709c5b906ffdd03979301f4a57ad13a9521b9220bd1019a001a01b7019c010006069b01d52ba109861588f6939cf709c9eff1bbd90782fcdbdefd0398cffb93f301f596b0a5c50180b6b1d6db3aafffa7b523839997d30bd6b387f109b9c6d4c10995afd4ed039397c6eb03878ff1cf01f1f4c48d6dfae4e350d1c1af24d3cca115fefac70bc2c099059e9d97039291c1018685eb018284cf699fff238ad522c8bf1586b309c8dd07829103989f01f4f97ad13aa921b9220bd50196001a01ba0197010100000e8f02000bdb2ba709861593e1b9ba9909cee6bd83970786cb9393b3039aa294abdd01f694bfb3eb0180f8b9cbf53ace82f3fb23959babfd0bdcb3e3ff09beb4edaf099a8b9fc30394e6f9e50388d98ac101f2f0fca36eb3aced50fafee124e6b9cf168aa2c90bc8b6d705a0f5f90393e0af0186cae50182c7c169d691239cdb22c8bf15919d09cdd30785df0399f101f5f77ad13ac721b9220bdb01a0001901ef010e8e0102000011040202020101010b0c19180c0204040101300c0b021600000001011918161002270007010101120615021a1407000a07a5010be72bb3098615a9b885f4dd09d8d3d49293078de881fc9f039dc6c6dbb101f890ddd0b70181fcc9b6a93b8a8a8d8723b99fd4d10be8b59c9b09c8919f8b09a3c2b4ef039885dfd9038bebbca501f4e9eccf6fa4bd8151cdf9c5258c94ab16a0f2cd0bd4a3d305a6a7bd0396fe8b0187d4d90183cda56ac2b523c0e722c8bf15a6f109d7bf078cfb039d9501f7f37eb53b8321b9220be70197001a01bb01fd010100000ded02000bf32bbf098615bf8ed2afa109e2c0eba18f079584f0e58b03a0eaf98b8501fa8cfbed83018380d9a0dd3bc691a69323dda3fda50bf4b6d4b709d1edd0e709acf9ca9b039ba4c5cd038efdee8901f6e2dcfb5b000601b801a0f4a925b1ef8716b7c2d10be090cf0f000501b8019a9be70188decd0184d3896baed923e4f322c8bf15bcc509e1ab07949703a0b901f9ef7eb53bbf21b9220bf32c001a01b801ec01000504ac010bfb2bc7098615cdc8b080f909e989d080b70799edbad5d303a3839ad5bd01fbb590808b0183d8e3e7d53bee968c9b23f5a6eddd0bfcb7cf9f09d8ab9ccf09b39eade3039db989c503918a8fa101f888d2c352000501bf0152d89bc125cb80ef16c6cda90be883f710000501bf019cafcf0189bac50185aca16bf6f123fcfb22c8bf15cafd0eafbf0798ff03a2d101fb977eb53be722bd220bfb2c001a01bf01e101010000010700810dd302000c872bd3098615e39efcbbbd09f2f6e78fb307a18aa9bebf03a6a7cd859101fdb1ae9cd70184dcf3d2893caa9da5a72499ab96b10c88b987bb09e287ceab09bcd5c38f03a0d7efb903949cc18501fa81c2ef5f000601b501ab96a525f0dbcb16dd9dad0bf3f0f30f000501b5019fcdab018ac4b90186b2856ce39524a18722c8bf15e0d10eafbf07a09b03a5f501fd937eb53ca322bd220c872c001a01b501d2010200000dcb02000c8d2bd9098609f7edb2d6f107a4d8e0f2f503a7f9e69cfb01feafbdaafd01859efbc7a33cc8a0f1ed24abadaadb0c8eb9e3c909e6f5e79909c1b18de503a2a7a2b30395e5d9f701fafdfb8501a593e58153d4d3d72683c8f916e8c5af0bf9e7b10780ebbb03a19c99018b89b30186f4f76d99a724b38d22c8bf15ebbb0eafbf07a3e903a7c701fe917eb53cc122bd210c8d0bbf0b930983038101e701a5694d372321150f0b07050301130dca010201b800290101000100
      (by decide) ⟨736, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1427component_01Block39 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1427,2,true⟩,⟨1471,1,true⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 173 0xdef0200050601e30100050601d30100050601cd0100051e01c7021f2301081702010101290401010a0f01101300053401bf0100050601b70100050601b10100050601a70100052201a30203010101011e12180d040204012f01090805010214050200000d931d000506018f010005060189020100000d870212061207241d04022f01011107010e050d85020300000d832000050601fb0100050601f9020100000cf302010900450101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1427component_01Block40 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1427,1,false⟩],1473,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1427component_01Block31 (.cons fangEightIntervalAt1427component_01Block27 (.cons fangEightIntervalAt1427component_01Block24 (.cons fangEightIntervalAt1427component_01Block25 (.cons fangEightIntervalAt1427component_01Block26 (.cons fangEightIntervalAt1427component_01Block35 (.cons fangEightIntervalAt1427component_01Block34 (.nil))))))))
      16 816 0xe9902000506019301000506018f01000506018901000b2801f1020103000c01011b3101190402072406180f04020218280402041011001133010e87020100000e81020100000df9020f0b0218170116020906021f11071104030112050df7020327000d0686010bd12bad0986159efa828adb09d3f1d2b3b5078aa8d683c9039bfb9bbbe701f796dda3f10181bcd5b7af3aed83f6a123a7e8e0c70be2cdcaed09c3b7acfd09929da3890396bd8eff038689e18301f3f1bc996eede19751a5e9b324f9f5dd1695f9eb0bcec5f505a3d9fb0395b5fd018791ff0181d88368fbf322fed122f8cf14ff9709c5b906ffdd03979301f4a57ad13a9521b9220bd10197001901b7010e8501010000000bd52bb1098615a6a0f8c68709d79ace88c9078ce0a897ad039d88efadc301f7ebdcb4f50181e99883ab3b81a298e523b3faf5a30be6d3d1e109c6dad4b10995afd4ed0397c8f1bb03878ff1cf01f4c5aabd6f93f0b351c1e3bf2586d091169dc9d70bd2c58905a5c2a70396c1b10187c0bb018284cf699fff238ad522f8cf1586b309c8dd07829103989f01f4f97ad13aa921b9220bd5019e001a01d401ff010100001926040f1a040202010101011923060403011218000702f9010df702000bdb2bb7098615b19baa9f8909dc9887c8a70790b3e3b583039eddad988d01f8eb9b8ebb0182abfbf5a53b9fcfcccb23c69694ad0becdcdc8f09cbcfcfbf099a8b9fc303999ac5950388d98ac101f5c38ff36fcd879d51ebdad12599d7df16a981b90bd8c3e705a89ee9039892bf018886950182c7c169d691239cdb22f8cf15919d09cdd30785df0399f101f5f77ad13ac721b9220bdb019b001a01ba01f6010200000de702000be72bc3098615c7908dd18d09e692fac7e30797dad9f0af03a286a8eda101faea98c1c70183b1c3d9993bdcaab49723eaccd2c10bf8eef0eb09d5b9c5db09a3c2b4ef039cbdecc9038bebbca501f7bedadf70bfb4f152bfc8f525bfe6fb16bff0fd0be4c1a305add7ed039bb4db018991c90183cda56ac2b523c0e722f8cf15a6f109d7bf078cfb039d9501f7f37ad13b8321b9220be70bcf0b930983038101e701a5694d372321150f0b07050301130de6010201bd001f0101000100
      (by decide) ⟨736, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1427component_01Block41 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1427,1,true⟩,⟨1459,1,true⟩],1553,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      27 2362 0xdd702000c912bd1098609f0dea78781079fbccfebc503a5ca8d82ab01fcf9a1b4cd0184bfc2a1d33c9cefc9bd2491a9ac8b0c85e38ed909dff2eca909c4c3bfc9039ffbcee30396ebeac301f9ca95d550000601b20198dcc725e8aa8916d8999f0bf19fc10f000501b2019ef1a9018aa5e30187a1c36dbdb324bf9122a4b315f2d70eafbf07a69d03a8d301fee57db13cd52299210c912c001a01b201d60100060f8201972bd7098609f5cfe094a707a387a4b18303a79acadc8d01fdf6aceabb0185818599a53cbad3e8cb24a398d8ad0c8bddc88f09e4dbfbbf09c99f8a9f03a1c9a9950398b583b501fac5cbf34b000601e001c1eed125fb83df16e3b5b90bf78fe70f000501e001a0bebf018aea950187e4b56df3c524d19722a4b315fdc109feef06edd703aaa520000501e0013cf32299210c9707001a01e001cf01000707df012f011816011405060f030903060401010114000000260a1816022a0613052709010c22000b07e9019f2bdf098609fc91d6fbaf07a7eaeab8ab03a9b0c7d3e501ff9d91b2a30185d8b3e3bd3ce2aee7b324bb82be850c93d694d709eb92e58709cfc3ede703a3dbccad039ac1a4cd01fbea949b4b000501b50153f8dc892693fba716f2b0b10bfefaef10000501b501a2d087018bc5ad0188bdcd6ebbdd24e99f22a4b3168bf90a85b706edd703acbd20000601b5019b2299210c9f06001a01b501c501000507e301c102000ca32be3098609ffb2d2aef307aa9ccdbbff03aabbc68fd101fff0c3d6970186848b88c93cf69ca6e724c6f7b0f10c97d2bafb09eeae99eb09d2d69fcb03a4e4ddf9039bc7b59901fcbcb8af4f000601b5019492e526a0b78b16f9eded0c82f0b30f000501b501a3d8eb018bf2f90188ea996edfe924f5a322a4b31693950a88db06edd703adc920000601b501af2299210ca306001a01b501c001000501b501b702000cab2beb09860a85f4c995fb07af8093c3a703acd1c387a9028197a89dff0186dbb9d2e13d9df7a5cf24dee196c90c9fcb87c309f4e583b309d8fb839303a6f78191039dd3d6b101fde180d74f000601b501cb809d26b9aed31788e8e50c8adbbb0f000501b501a5eab3018cce910189c3b16fa881258dab22a4b316a1cd0a8fa306edd703afe120000601b501d72299210cab06001a01b501b601000506a801b302000caf2bef09860a8995c4c9bf07b1b1f6c6fb03addcc1c3950281eadac1f301878790f7ed3db1e4e58324ead689b50ca3c7ade709f880b89709dc8db4f703a88092dd039ed9e6fd01feb3a4eb4f000501e00154e6b6f926c5eab71790a6a10c8ed0ff10000501e001a6f397018cfbdd0189effd6fcc8d2599af22a4b316a8e90a92c706edd703b0ed20000501e0013deb2299210caf07001a01e001b201020000090930151504012804020c0301020406100000002301160218061111031d1302020e03030501122c000701e801010700810000000cbd2bfd098607b9e09193e103b1c2fc94cf02848ecabfc90188a082b9d73df7a482f92594af9baf0cb1bab3e50a83a0b0f509e78de39503abe090a703a2afa1870280d3a3b14d000601e401c6b6bb26f1bbd517aabdb30c9cacad0f000501e401aad1f5018e9ba7018b8c8770cab725c3bd22a4b316c28b0a9e8506edd703b4d720000601e401b12299200cbd06001a01e401a1010100000f040101011a0513210204020201010314021a13050116000000110101010506121810080513181502010c0a01021434000a09b2010cc12c81098607bc91f497b503b2cdfad0bb0284e1fce3bd0188cbd9dee33e8b91c2ad25a0a48e9b0cb5b6da890a86bbe5d909eaa094f903ace9a1f303a3b5b1d30281a5c7c546000501af0155e1ed9726fdf7b917b1faef0ca0a1f110000501af01abdad9018ec8f3018bb8d370eec325cfc122a4b316c9a70aa1a906edd703b5e320000601af01c52299200cc106001a01af019d010100000d9702000cc72c87098607bfdcc8dcf303b49eb8aa9d0285df8899ab01898d9cd6b53ea8f5e1bb25b293babd0cbbb193bf0a8ba4f4ef09eefbdfcf03aeb6fca503a4fecac50282a0fde34f000601af018affa12790d18f17bd97890ca692970f000601af01a7ef018f8da5018bfbc571a4d525e1c722a4b316d4910aa69f19000501af01b501000601af01e32299200cc706001a01af019601000501af019502000cc92c89098607c0f5ba9edd03b4e3f7c893028688e1aba50189a388a8fb3eb2ecc19525b88df3f30cbdafa6d10a8cf2cfa109f0c4f8c103aefbc58b03a5c1d2eb0282ca8fed49000601af0198dacf2796ef8117c0f5e70ca88cf90f000501af01adeca1018fa48b018c91eb71b6db25e7c922a4b316d7df0aa7f106edd703b7fb20000501af013eed2299200cc907001a01af0194010200000d9102000ccd2c8d098607c3a79da2b103b5eef683ff0286dc93cf990189cedfce873ec6da80c925c482e6df0cc1abccf50a908e848509f3d7aaa503b084d6d703a6c7e3b702839cb4814f000601a601b491ab27a3aae517c8b3a30cac82bd0f000501a601aef585018fd1d7018cbeb771dae725f3cd22a4b316defb0aab9506edd703b98720000601a601812299200ccd06001a01a6019001020000000cd32c93098603b7bfb3dde10287d99f8587018a90a2c5d93ee4be9fd725d5f293810cc7a686ab0a94f7939b09f8b2f4fb03b1d2b18903a890fca9028497ea9f46000601a601dda3b527b684bb17d3cfbd0cb1f2e30f000501a601b0c29b01909689018d81a97290f92685d322a4b316e9e50ab08b06edd703bad920000601a6019f22991f0cd306001a01a6018901000601a601d52c95098603b884f2fbd7028882f89781018aa68e989f3eeeb4ffb125dbecccb70cc9a499bd0a96c4edcd09f9fc8ded03b296f9ef03a8d484cf0284c0fca93f000501a60156eafee327bca2ad17d7ae9b0cb3edc510000501a601b186cd0190acef018d97cf72a2ff268bd522a4b316edb30ab1dd06edd703bb9f20000601a601a922991f0cd506001a01a6018701000501a6010cdb2c9b098603b9d5b0d5b902898083ccef018ae7d18ff13f8c999ebf25eddbf8d90ccf9ed2f30a9badfce309fed7d8c303b3e4d4a103aa9d9dc10285bcb2c701a3e7ab8d579490ed27cefc8317e2cab50cb9ddeb06f9c2ff03b2d3e30190f1a1018ddac172d991269ddb22a4b316f89d0ab6d306edd703bcf101efaf7db13fc722991f0cdb0bb30b930983038101e701a5694d372321150f0b07050301130d81010101a300330101000100
      (by decide) ⟨776, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1427component_01Block42 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1427,1,true⟩,⟨1459,2,true⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 176 0xdff0200050601f50100050601e50100050601dd0100050601d90100050601d10100052201c702020602020202180f07180101017134140202031500072e01c10100050601b90100050601b30100053c01a3021302040318230d1814041102020101010d040701141700051a019f021701032a170601181803060602030201010112050200000d991b000506019501000506019101000506018b010005060189020100000d8302010900450101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1427component_01Block43 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1427,1,true⟩,⟨1459,1,true⟩],1461,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1427component_01Block41 (.nil))
      24 2066 0x1f04270a180f03010102010a0c1901010c010504010216000000210c021603181813020201151605020c05030102142f000a11a8010bbf2aff098614cbc0e5a1e109adfac5a6cf06eec0a1e0cb038fa8ecb7c501efcbdad4c37dc084e99d3985eaf5d3229d8cf9e50bb4aefdf7099e80f2a709848ac387038a80a68d0381ae96ad01ecb3b0bb6bbaa1d54ee6bae923e8e0c715beed910ba0f68f058efbc10388fda70182ff8d01808fad67d9bd22c8bf22a4b314ded909b6d706f4f303929d01f1ab7ad139bb21b9220bbf0196001a01b901cb010005079701bd02000bc92b89098614ddb68bfd9709b68cf9e7b906f4bcd9a9dd039284a8cd9301f19c98aea57ead9f85fb39b7bcd49522baf198f30bbea5ddd109a685b6a1098bf8bfc1038cd7928b0383fdbfeb01ee818aed6c97e2834fab83cf2487f68115d1c6e70baadbf90593b5b7038bd3a10183f18b0180feeb68b3db22e6c922a4b314f0df09bef106faf50394fb01f2fd7ad139ed21b9220bc90199001a01b901bc01000501b901b902000bcb2b8b098614e180e0c2d509b7ddb7c19b06f5d5caebc70392c9e7eb8901f1c5f1c09f7ec38ad8c139c1b3b3ef22c0ebd2a90bc0a3f0e309a7d390d3098dc1d8b3038d9bdaf10384c0c89101eeaa9cf76caabbd94fb8defd248e93f315d5a5c50bacd6db0594a7b5038c97d3018487f10181959168c5e122eccb22a4b314f4ad09c0c306fc8f0395c101f3a77db139f721b9220bcb0199001a01b901b8010200000eb302000bcf2b8f098614e89689cdd109bafeb2f4df06f887adef9b0393d4e6a6f501f299a3e4937eeee1fdcd39d5a0f3a322cce0c5950bc4a0978709aaeec5b70990d48a97038ea4ecbd0385c6d8dd01eefcc18b6ccfef854fd495d9249acfd715dce3810bb0cc9f05968bb1038da0b70184b5bd0181c1dd68e9ed22f8cf22a4b314fbc909c3e706fec30396cd01f3fb7db13a8b21b9220bcf019f001a01b601b201000604a501d12b91098614ebe0de938f09bccef0cec106f9a09fb18503949aa5c4eb01f2c2fcf68d7f84cdd09339df97d2fd22d2dafecb0bc69eaa9909acbc9fe909929da389038ee9b5a3038689e18301efa5d3956ce2c8db4fe1f18724a0edc915e0c1df0bb2c7810596fdaf038de4e90184cca30181d88368fbf322fed122a4b314ff9709c5b906ffdd03979301f4a57db13a9521b9220bd10195001a01b601af010005079a010bd52b95098614f2f6879e8b09bfefec828506fbd282b4d90395a5a480d701f396af9a817fb0a4f59f39f38592b122decff1b70bca9ad0bd09afd7d4cd0995afd4ed038ff2c6ef03878ff1cf01eff7f7a96d87fc874ffda7e324ada9ad15e7ff9b0bb6bcc50598e1ab038eedcd0184f9ef018284cf699fff238ad522a4b31586b309c8dd07829103989f01f4f97db13aa921b9220bd50196001a01b901a9010100000ea102000bdb2b9b098614fdd684eec509c4e1a58fab06ff9cd6fa970396f5e1dab901f493bacfef7ff1e7ecf13a90e9b1bf22f0bf9dd90bd09589f309b4c0e3e3099a8b9fc30391c0a1a10388d98ac101f0f3adc76dc0898950a6b9ed24c0838315f39bb50bbcaceb059bb7a50390bae30185bea10182c7c169d691239cdb22a4b315919d09cdd30785df0399f101f5f77db13ac721b9220bdb019f001a01b801a001000602f301e72ba70986159396808fb909cec497a9f70786b2808593039a96dd8dfd01f68dd1bbcb0180f4eddc953accb1efdb23949df69d0bdc89fcdf09be93828f09a3c2b4ef0394dbd685038bebbca501f2ea9a8351000501bb0150f8de8124e5b6af1689d3e90bc88db710000501bb0193d58f0186c7850183cda56ac2b523c0e722a4b315a6f109d7bf078cfb039d9501f7f37db13b832299220be72c001901bb010e8f010100000dff02000bf32bb3098615a8d5fbb0ad09d8a789c4c3078dc7a9908f039db7d8c1c101f887e8a7a70181f7f3cbb93b87faadf723b7fccee10be7feefcb09c7e5a0bb09acf9ca9b0397f78ae9038efdee8901f4e186bf5c000501b80151cb8295258ae9db16a08c9d0bd3ee8310000501b80196efbb0187cfe90184d3896baed923e4f322a4b315bcc509e1ab07949703a0b901f9ef7db13bbf2299220bf32c001a01b801fe01020000000bfb2bbb098615b780cdc6a509dee980abcb0792aaef97b7039fcdd5b99901f9aeccef8f0182cfa295d13bafd5acdf23cfe6b4b90beff7bc9309ce9c8a8309b39eade3039a89ae8103918a8fa101f685cee758000601b80181efcd25a3e1a316af87950bdbd98b0f000501b8019981830188ab810185aca16bf6f123fcfb22a4b315cafd0eafbf0798ff03a2d101fb977db13be72299220bfb2c001a01b801f301000601b801872bc7098615ccc0c8e79909e8cbf2c6970799c098a2b303a2eed0ecdd01fba8e3daeb0183d2a884f53beb9deafb23f3c58cfd0bfbecaeff09d7eea8af09bcd5c38f039da4e2e503949cc18501f7fcbba351000601b801d493e125c994cf16c5bfc90be7b9d70f000501b8019c9baf0189b3e50186b2856ce39524a18722a4b315e0d10eafbf07a09b03a5f501fd937db13ca32299220c872c001a01b801e301000501b8010c8d2bcd098615d7a0c6b7d309edbdabd3bd079d8aece7f103a4bf8ec6bf01fca5ef90d9018493eafcc73c89828a892485b4b99f0c81e6e8b509dcd7b7c509c1b18de5039ef2bd970395e5d9f701f8f7f1c101a3e7ab8d52fda5eb25dbeea516d0dbe30beda9fd06f9c2ff039de8c50189f8970186f4f76d99a724b38d22a4b315ebbb0eafbf07a3e903a7c701fe917db13cc12299220c8d0bb30b930983038101e701a5694d372321150f0b07050301130ddb010101b5002f0101000100
      (by decide) ⟨730, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1427component_01Block44 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1427,2,true⟩,⟨1459,1,true⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 172 0xdff0200050601f50100050601e50100050601dd0100050601d90100050601d10100051801c70209041e300d0c061211200a0d00053201c10100050601b90100050601b30100054001a3020f04041a01300b0306010101011818090403010301010102181b00051a019f0213020314172c04020325041008020202010112050200000d991b000506019701000506019101000506018b010005060189020100000d8302010900450101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1427component_01Block45 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1427,1,false⟩,⟨1459,1,false⟩],1461,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1427component_01Block43 (.cons fangEightIntervalAt1427component_01Block42 (.cons fangEightIntervalAt1427component_01Block44 (.nil))))
      18 104 0xecd020204030201190a0e1107601230050a040404030117004b62010ecd02120616032c0409020402020201012a0501010d0c14050200000ebd1e00050601bb0100050601b50100050601b10100050601ab0100050601a3020100000e9102010900210101000100
      (by decide) ⟨730, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1427component_01Block46 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1427,1,true⟩,⟨1453,1,true⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 2471 0x40203181701101106030103010127091711000503b4010404010f061b05230201020219240a01010112000c039e01912bcb098615d2fd9ec39109ebc4c8879f079bd4b4ebdb03a3ec9882b501fbf48eb4d30183f9e2fd8d3bfd95dbe323fea6d0d50bffb7c5c709dae1fbf709c4c3bfc9039ea0d3fd0396ebeac301f8c6e5cb51000501b20152ecf79925d4b69716cca0c10beafedf10000501b2019d96f70189dcfd0187a1c36dbdb324bf912292ad15f2d709f9f906ea8903a8d320000601b201d52287220c9106001a01b201df0100060fd001972bd1098609f0b3b7f7b9079f9d97f9dd03a5bbe7fd9301fcf0d7fea50184bb83b5fb3c9aeaa49524908cc8f30c85aeedd109dfc8c6a109c99f8a9f039fedc28b0398b583b501f9c1daed4b000601e60195f3cf25e7868116d7b6e70bf0ebf90f000501e6019ee3a1018aa18b0187e4b56df3c524d1972292ad15fdc109feef06ea8903aaa520000501e6013cf32287210c9707001a01e601d7010100002102120502182b0301011805130d05030101010114000000120406031a3310050201050c0718120302021230000a11df010c9f2bd9098609f6f1f7e2b107a3fe9c8cb503a7d0d2cbbb01fe96e4e0bd0185928481e33cc2b0afad24a7e9e99b0c8da3a38909e5fbfed909cfc3ede703a1fed4f3039ac1a4cd01fae5ccc54c000601b501ccc49725fff0b916e6a9ef0bf8d2f10f000501b501a0f3d9018afbf30188bdcd6ebbdd24e99f2292ad168bf90a85b706ea8903acbd20000601b5019b2287210c9f06001a01b501cd01000506fb01c902000ca32bdd098609fa9197d7ed07a6aede95e103a8db87f2cf01fee9eb91c90185bdc4a7d73cd693b4f924b3d8b9af0c919dbde509e995daf509d2d69fcb03a3879ea7039bc7b59901fbb7c5b14f000501b20153e7ecbb268ca5d516ede3b30bfcc6ad10000501b201a1fbf5018ba9a70188ea996edfe924f5a32292ad1693950a88db06ea8903adc920000601b201af2287210ca306001a01b201c8010006049a01ab2be509860a80cfd7c2e507ab8fe2a8b903aaeff2c0f702808ff7f3e1018694c4f3bf3cfdd9c09124cbb5d9d70c9991f39d09efc993ad09d8fb839303a598b18f039dd3d6b101fcdbb7894b000601b9019ebd8326a5908d16fcd6bb0c84ada50f000501b901a48cad018c848f0189c3b16fa881258dab2292ad16a1cd0a8fa306ea8903afe120000601b901d72287210cab06001a01b901bf010103000705c301bb02000caf2be909860a83eef7b8a107adc0a4b1e503abfaa7e88b0280e2fea4ed0186c08599b33d91bcc5dd24d7a4a9eb0c9d8c8df909f2e2efc909dc8db4f703a6a0fac3039ed9e6fd01fdadaff54f000501af0154b9e5a726b1c5a917848fff0c88a0e110000501af01a594c9018cb1c30189effd6fcc8d2599af2292ad16a8e90a92c706ea8903b0ed20000501af013deb2287210caf07001a01af01ba01000505bd01ab02000cbd2bf7098607b5ea8bd2bf03afdee2b191028385d4d0d70187d8a69e893dd6d799a72580e7c2b10caaf7ebbb09fdfcf2ab09e78de39503a9fefbb903a2afa18701ffcc96ef49000601ac0199b2a526dcffcb179e99ad0c95f4f30f000501ac01a8f1ab018dd0b9018b8c8770cab725c3bd2292ad16c28b0a9e8506ea8903b4d720000601ac01b12287200cbd06001a01ac01aa01000605bd01c12bfb098607b89acddbeb03b0e997d8a50283d8db81e3018883e6c3fd3deaba9ef3258cd692c50caef286970a8196cec709eaa094f903ab87c4ed03a3b5b1d302809e8fdb45000601af01b4dac926e9b4e717a5d2f10c99e8af0f000501af01a9f9c7018dfded018bb8d370eec325cfc12292ad16c9a70aa1a906ea8903b5e320000601af01c52287200cc106001a01af01a5010100000d9f02000cc72c81098607bbe3b0e9ed03b2b8e7d3830284d5a4cbb50188c586fceb3e888ee7a5259ebc8ae30cb4e9aea10a85fd98f109eefbdfcf03acd4b2fb03a4fecac502819984fd4f000601b301ddd6ff26fc84d117b0e9970c9fd5c90f000501b301abc5f1018ec1fb018bfbc571a4d525e1c72292ad16d4910aa69f1a000501b301b501000601b301e32287200cc706001a01b3019e010203000606da010d9d02000cc92c83098607bcfbd1eec303b2fe82a6cd0284fee7e3fb0188dae78fe53e9280aa8b25a4b3b2ed0cb6e6bbcf0a87ca86ff09f0c4f8c103ad98d7d503a5c1d2eb0281c281b34a000501af0155ebab9127829f9f17b4c5f90ca1cfa710000501af01ac89ff018ed8d5018c91eb71b6db25e7c92292ad16d7df0aa7f106ea8903b7fb20000501af013eed2287200cc907001a01af019c010200000d9902000ccd2c87098607bfac93f7ef03b488b7cde10285d1ee9587018986a7b5d93ea5e3afd725b0a283810cbae0d6ab0a8ae3e39b09f3d7aaa503aea1a18903a6c7e3b7028293fa9f4f000601ac0186d3b5278ed4bb17bbffbd0ca5c2e30f000501ac01ad929b018f8689018cbeb771dae725f3cd2292ad16defb0aab9506ea8903b98720000601ac01812287200ccd06001a01ac0198010005059a010cd32c8d098607c2f4f785f103b5d887c8bf0286ceb7ded90189c7c7eec73ec3b7f88925c287fb9f0cc0d7feb50a8fcaadc509f8b2f4fb03afee8f9703a890fca902838eefc146000601a601afcfeb27a1a4a517c795e30cabaffd0f000501a601aedec5018fca97018d81a97290f92685d32292ad16e9e50ab08b06ea8903bad920000601a6019f2287200cd306001a01a6019101000601a601d52c8f098603b69da29c890286f7faf79f0189dda881c13ecda9baef25c7ffa3a90cc2d58be30a91979bd309f9fc8ded03b0b2b3f103a8d484cf0283b7ebf73f000601a601bda3fd27a7bef317caf2c50cada9db0f000501a601afa2d3018fe0f1018d97cf72a2ff268bd52292ad16edb30ab1dd06ea8903bb9f20000601a601a922871f0cd506001a01a6018f01010000000cdb2c95098603b7ecf296e70287f4c4c0f1018a9ec8baaf3eeafe83a125d9e59bc70cc8ccb3ed0a95fde5fd09fed7d8c303b1ffa1ff03aa9d9dc10284b2e19901a3918e9356e6a0b327ba8edd17d688eb0cb396f506f5eee103b0eefd0190a4ff018ddac172d991269ddb2292ad16f89d0ab6d306ea8903bcf10180000601a201c722871f0cdb06001901a2010d8901010000010700810cff02000ce52c9f09860289c494bbcf018b8ba999913f9cb5d19f25f7b9e3f90cd2bdf6d30a9dfe8cc30a86c5d4fd03b4d4d9c103acecc6ff0285ffcfa7778bbba94c90c2ab27d993e314e1cca30af089bd05d5f0c502fbd485019196c173b3af26bbe52292ad178aa30abeed06ea8903bfcf01eeb17cef3ff922871d0ce50bad0b930983038101e701a5694d372321150f0b07050301130cfe010201a600390101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1427component_01Block47 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1427,1,true⟩,⟨1453,2,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 186 0xdfd0200050601ed0100050601e50100051c01e1020517042d740732070701040201010e1100052001d90100052001cf0205010a0e1618610b080401010118180d080412050200000dcb1b00050601c10100050601bb0100050601ab0100050601a70100050601a10100051b019f025b0c3b060601090f60010a050d9d020300000d9916000506019301000506019101000506018b020100000d810208080201010f36035f151b011512080210050cff02031e00450101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1427component_01Block48 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1427,1,true⟩,⟨1453,1,true⟩],1455,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1427component_01Block46 (.nil))
      26 2297 0xbb32aed098621f2e1b4d0d514aba0ecb0b3099fa699fedd06e3e0a49091038ab7b3aa9f01ecd4b8b2f97bfbbc82a738acbe98a921e7bef4ff0ba2bfd1d5098fc5c4e508fad3addb03859796f702fe9be4c901e9c18de16a91facf4deb84cb23b0d3c5159d98c30b8fa59d0586f9d3038495e50181b1f77f89c966ed9922a4b32292ad14c98509aceb06edd7038ef901efaf7ad138ff21b9230bb3019c001a01f401e901010000050005070119182902020101011502010e07030d0603020118000000020305151b2c020215110a1403020e2600050101060db3010000000bbf2af909862296b993dce914c0d5bf84bf09a983f9df9106eaf1eaac95038dd6d39fdb01eecdcbc69d7cfdfcf48338e7e7a98d228b8ae5bb0baeaea1e9099992d9b909848ac3870388b0f3930381ae96ad01ebb6f8a56b81d9cb4ebcfdb723d5f39915b3c58f0b9affd1058ca2df0387aeb90182ba9301808fad67d9bd22c8bf2292ad14ded909b6d706f4f303929d01f1ab7ad139bb21b9230bbf019f001a01e701d501010000150431290103010101181302020e01010406120000000204020201020204151816018c1e031006102d000a0ffc010bc92b83098614d2c1aecac909b19289c4e706f0eb8fc3c30390b0d8c1cd01f09d9bc0fb7deaddd2e539999ef78b22a8dfaded0bb89fe4cf09a192ffff098bf8bfc1038b86aad50383fdbfeb01ed83e6b36bdee8dd4f81a29123f4f89f15c694f90ba4e0a70590daa9038a82ff0183abd50180feeb68b3db22e6c92292ad14f0df09bef106faf50394fb01f2fd7cef39ed21b9220bc90196001a01b901c501000505de01c302000bcb2b85098614d68a91d8cb09b2e1d9bfc506f283b0c8990390f5f3959701f0c6ded9c17e80bde5df39a390b9f122aed6d5f70bba9cf1fd09a2dfee8d098dc1d8b3038bcacfaf0384c0c89101edace2e96bf1b8c74f8ef6a323fb92ed15c9f1db0ba6da850591cbeb038ac78d0183c2af0181959168c5e122eccb2292ad14f4ad09c0c306fc8f0395c101f3a77cef39f721b9220bcb0199001a01b901c201000505de01bd02000bcf2b89098614dd9bd7f4cf09b680f9b58106f4b3f2d1c5039280a8bcab01f199e58acd7eabfe8bd339b6f3bfbd22bac5a68b0bbe978cd909a5f9caa90990d48a97038cd398e30385c6d8dd01edfedbd56c96d89b4faa9ec72487c88915d1ab9f0baacdc10593aeef038bcfa90183efe30181c1dd68e9ed22f8cf2292ad14fbc909c3e706fec30396cd01f3fb7cef3a8b21b9220bcf0199001a01b601bc01000605e001d12b8b098614e0e4bb82d109b7d0c9afdf06f5cc93d69b0392c5c38ff501f1c3a8a3937ec1de9ecd39c0e582a322c0bcce950bc0949a8709a7c6b8b709929da389038d97bdbd038689e18301eea7d88b6ca9a8854fb7f2d9248de2d715d588810bacc79f0594a0b1038c93b7018486bd0181d88368fbf322fed12292ad14ff9709c5b906ffdd03979301f4a57cef3a9521b9220bd10195001a01b601b901010000000bd52b8f098614e7f6819ed509baefe9a59b06f7fcd5dfc70393cff8b78901f296aed49f7eed9ec4c139d4c887ef22ccab9ea90bc48eb4e309aae094d30995afd4ed038ea086f103878ff1cf01eef9d0f76ccec7d94fd39afd249a97f315dcc1c50bb0badb059683b5038d9bd30184b3f1018284cf699fff238ad52292ad1586b309c8dd07829103989f01f4f97cef3aa92287220bd5019c001a01b901b3010100000eab02000bdb2b95098614f2d0aac8db09bfded995b506fbc5b8edc903959fc8b1e701f392f89df17faebefdaf39f29cd0a122de9196c70bca85dced09afc6defd099a8b9fc3038fecf4ff0388d98ac101eff4c6996d86b7974ffc97b324ace7dd15e7d7eb0bb6a7f50598d7fb038ee7fd0184f7ff0182c7c169d691239cdb2292ad15919d09cdd30785df0399f101f5f77cef3ac72287220bdb019f001a01bb01aa010200000e9902000be72ba10986158884fd9ce709c9bcb8f5e90782d6ff89cd0398bee8a7a301f58c8bb1950180b0ffef8b3aadc5e1852381dd87830bd5f4ad8109b993f3d109a3c2b4ef039386d19b038bebbca501f1eab0dd5b000501b80150ce909f24d287b115fe84b70bc282a910000501b8019280d10186809b0183cda56ac2b523c0e72292ad15a6f109d7bf078cfb039d9501f7f37cef3b832287220be72c001a01b8019801000505ed010bf32bad0986159db9cff0f309d39a98d69d0789e8c5a5d1039bde889cdf01f7859ec4b90181b3c0e0e73ae8eef1e923a5a8f7bf0be1e2fd9509c2e188a509acf9ca9b0396a0adb7038efdee8901f3e09ba152000601bf01a0898b24f7a7851694b1830bcddcdd0f000501bf019599a5018788b70184d3896baed923e4f32292ad15bcc509e1ab07949703a0b901f9ef7cef3bbf2287220bf32c001901bf010e8701010000010700810dfd02000bfb2bb5098615abdcdca8fb09d9d8d8c195078ec9c9b8a9039df2f2eb8701f8ababa6d101828ac1accf3b90b4fd8123bd8697e70be9d7b2cd09c994c0dd09b39eade30398b1c09f03918a8fa101f5848cf960000501bb0151d6d9d3259091bd16a3a48b0bd5c3d510000501bb0197a9dd0187e39f0185aca16bf6f123fcfb2292ad15cafd0eafbf0798ff03a2d101fb977cef3be72287220bfb2c001a01bb01fc01000501bb01ed02000c872bc1098615c191aefd8709e3b6b8a1c90795db8fd4ad03a19292e0c301faa4beb9f501838d829eab3bcbde8de523e0d288a30bf5c682e109d2e1d5b109bcd5c38f039bcb9cbb03949cc18501f6f9f7bd55000601bb01a8d2bf25b5b19116b9d0d70be19e890f000501bb019ac2b10188ebbb0186b2856ce39524a1872292ad15e0d10eafbf07a09b03a5f501fd937cef3ca32287220c872c001a01bb01ec010200000de502000c8d2bc7098615cbebd8a78d09e8a5a891e30799a3f2e2af03a2e1e2dba101fba18883c70183cea2d7993be9b2d69723f2b880c10bfbbdaaeb09d7c89fdb09c1b18de5039d988ac90395e5d9f701f7f4ecdf01a3918e9352d1cef525c880fb16c4e6fd0be78ba306f5eee1039c8edb0189afc90186f4f76d99a724b38d2292ad15ebbb09f6d506ea8903a7c701eeb17cef3cc12287220c8d0bad0b930983038101e701a5694d372321150f0b07050301130de4010201be00310101000100
      (by decide) ⟨727, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1427component_01Block49 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1427,2,true⟩,⟨1453,1,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 188 0xdfd0200050601ed0100050601e70100051e01e1021530032704010101010b0e1605100204101300051c01d90100051c01cf02090601590501010a0e11100d01020e050200000dcb1700050601c10100050601bb0100050601ab0100050601a70100050601a10100051f019f020230010b3d3d04060117011206190e050d9d020300000d991a000506019301000506019101000506018b020100000d81020403181102190102015f15010224250110050cff02031e00450101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1427component_01Block50 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1427,1,true⟩,⟨1453,1,false⟩],1455,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1427component_01Block48 (.cons fangEightIntervalAt1427component_01Block47 (.nil)))
      21 112 0xeeb0200054001d70203020102020101121d780d02060201190610020d09010101181b00051a01c7021f1812060b060202020d0c070a070d05060112050200000ec51b00050601bf0100050601bb0100050601b50100050601ab01000506019b020100000e8902010900270101000100
      (by decide) ⟨727, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1427component_01Block51 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1427,1,false⟩],1455,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1427component_01Block45 (.cons fangEightIntervalAt1427component_01Block40 (.cons fangEightIntervalAt1427component_01Block38 (.cons fangEightIntervalAt1427component_01Block37 (.cons fangEightIntervalAt1427component_01Block39 (.nil))))))
      20 139 0xf6e0111040601121c0222090201012f0b01030301020203011617001968010809040601154201030101010101162f03011213001c66010eab0200050601a70100051e01a1020f031c033013020312051205010e0b011200052a010e9f020005060199020100000e8f020100000dff02110204030e0901121617020601182f021005022100250101000100
      (by decide) ⟨727, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1427component_01Block52 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1427,1,true⟩,⟨1451,1,true⟩],1549,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      31 2617 0xc8d2bc5098615c884dea1cb09e6c7fca6c5079881ca8b9903a297fee29701faf4e5d4c10183b78acadf3bdeedc4f123ec8ec2f70bf9afc0fd09d5eded8d09c1b18de5039ccfa4af0395e5d9f701f7c995e953000601bb01c387a325c1b1ed16c0eadb0be581850f000501bb019bc68d018997af0186f4f76d99a724b38d228cab15ebbb09f6d506e8ef03a7c720000601bb01c12281220c8d06001a01bb01e70100050ec101e302000c912bc9098615cf9583c3a709e9e6d387a9079ab1d6c18d03a3a29bd7e301fbc7ddb4d50183e2c39bcb3bf2cd8cc523f7fb87c30bfda982c109d987819109c4c3bfc9039dd7d5db0396ebeac301f89b809d55000501b50152deaadf25cde4f116c8a2f70be8f3e910000501b5019cce910189c4db0187a1c36dbdb324bf91228cab15f2d709f9f906e8ef03a8d320000601b501d52281220c9106001a01b501e201000501b501db02000c972bcf098609eed4d598bf079df9e991fb03a4f1c7889501fcc49184f30184a3d894ed3c909cb8832489ddeeb50c839fa4e709ddecdf9709c99f8a9f039fa49fdd0398b583b501f995dfeb4f000601b501879ff925e0b1b716d3b7a10beedfff0f000501b5019e9a97018a88dd0187e4b56df3c524d197228cab15fdc109feef06e8ef03aaa520000501b5013cf32281210c9707001a01b501da010005079001d102000c9f2bd7098609f59282da8707a2da81fde303a78680f3ad01fdea80c59b0184fac9b6c53cb7dbc7ab24a1b6f7cd0c8b92a7ef09e49f879f09cfc3ede703a1b582b5039ac1a4cd01fab9b4d34f000601b201bde6f125f997bf16e2a7d90bf6c5c70f000501b201a0aa9f018ae3b50188bdcd6ebbdd24e99f228cab168bf90a85b706e8ef03acbd20000601b2019b2281210c9f06001a01b201d00100060ea901a32bdb098609f8b0d9baeb07a58a8eb3d703a8909de8f901febcf8a5af0185a68287b13ccbbb8eff24ada3bc990c8f8be9b309e7b89ba309d2d69fcb03a2bdb3e1039bc7b59901fb8b9f874b000501b20153d98aad2685cac316e9dff50bfab8ab10000501b201a1b2a3018b90e10188ea996edfe924f5a3228cab1693950a88db06e8ef03adc920000601b201af2281210ca306001a01b201cb01000601b201ab2be3098609feee86fcb307a9eaa79fbf03aaa4d7d49101ffe2e7e5d70185fcf3a9893cf2fa9ea724c4fcc5b10c96feecbb09edeac3ab09d8fb839303a4ce96b9039dd3d6b101fcaef3ef4b000601b2018fd1a5269eb0cb16f8d0ad0c829df30f000501b201a3c2ab018bebb90189c3b16fa881258dab228cab16a1cd0a8fa306e8ef03afe120000601b201d72281210cab06001a01b201c1010006068c01af2be709860a828cdddd9707ac9ab3d5b303abaef4c9dd0280b5dfc5eb0186a8abf9f53d86d9e5fb24d0e989fd0c9af8adff09f183d7af09dc8db4f703a5d6c7e5039ed9e6fd01fd80dea34b000501c50154aaf4e126aae3cf178088c90c8690d710000501c501a4caaf018c98e50189effd6fcc8d2599af228cab16a8e90a92c706e8ef03b0ed20000501c5013deb2281210caf07001a01c501bd0101000012080e0a18160213050a240114060e1400070396010dad02000cbd2bf5098607b4c2df928903af92d9e5a70282d882d6b10187c0b294ef3dcbe8a0e124faa4fa870ca8e1d3ad09fc9bddbd09e78de39503a9b3f4bf03a2afa18701ff9f92d94a000601af018ab0f326d6969d179a8dab0c93e2b50f000501af01a8a6bd018db7bf018b8c8770cab725c3bd228cab16c28b0a9e8506e8ef03b4d720000601af01b12281200cbd06001a01af01ac01000505f001a902000cc12bf9098607b6f2ebc7fd03b09cf6daf30283aafab6c50187ebeae5db3ddfc7e8b5258691bed30cacdb94f109ffb4f1c109eaa094f903aabca5eb03a3b5b1d301fff0fd8d49000601e601a5d4af26e2c9a117a1c5c70c97d5990f000501e601a9aec1018de4eb018bb8d370eec325cfc1228cab16c9a70aa1a906e8ef03b5e320000601e601c52281200cc106001a01e601a80102000020010315021929030102100107140502160112000000060b03051206181811012500050b0118100303021302010101011a0c000a09ad010cc72bff098607babafe98eb03b1eca28ba50284a7ae86e30188acffdefd3dfd9793f32597f4a5c50cb2d1b7970a849acfc709eefbdfcf03ac88efed03a4fecac50280ebdcdb46000601ac01cec9c926f595e717acd9f10c9dc1af0f000501ac01aafac7018ea8ed018bfbc571a4d525e1c7228cab16d4910aa69f1a000501ac01b501000601ac01e32281200cc706001a01ac01a101000606df01c92c81098607bbd384b3e503b2b1b0c68b0284d0e9f6ed0188c2dc87b33e8786f7dd259deac7eb0cb4ce97f90a85e799c909f0c4f8c103accd88c303a5c1d2eb028194d1f545000601af01dc9ba726fbafa917b0b5ff0c9fbae10f000501af01abbec9018ebfc3018c91eb71b6db25e7c9228cab16d7df0aa7f106e8ef03b7fb20000501af013eed2281200cc907001a01af019f010100000d9b02000ccd2c85098607be8390e9d903b3bbcdbbd70285a3e1d7810188ee94d89f3e9ae6bfb125a9d78cb70cb8c7d9bd0a8980adcd09f3d7aaa503add5b9ef03a6c7e3b70281e6bca94f000501af0155f7bee32787e2ad17b7ee9b0ca3adc510000501af01acc6cd018eecef018cbeb771dae725f3cd228cab16defb0aab9506e8ef03b98720000601af01812281200ccd06001a01af019a01000501af019502000cd32c8b098607c1cba3bac703b58af8ec890286a095a79f0189afa9d1c13eb8b5eaef25bbb9f3a90cbebdfbe30a8de68bd309f8b2f4fb03afa283f103a890fca90282e19bf749000601af01a0b3fd279aaef317c382c50ca999db0f000601af0192d3018fb0f1018d81a97290f92685d3228cab16e9e50ab08b06e8ef03bad91f000601af019f2281200cd306001a01af0194010200000d9302000cd52c8d098607c2e3a9d5c103b5d087a6ef0286c9d197a90189c585f9f73ec2a5ced925c1b095cf0cc0badcc50a8fb2d5d509f9fc8ded03afe69cc703a8d484cf02838a91914f000601a601ae85db27a0c8b517c6ded30cab938d0f000501a601aed6d5018fc7c7018d97cf72a2ff268bd5228cab16edb30ab1dd06e8ef03bb9f20000601a601a92281200cd506001a01a6019201020000000cdb2c93098603b79fb2d7a10287c684e7c7018a869af3993edff4fa9725d392fcc10cc6b0feeb0a9498b3db09fed7d8c303b1b2e6c903aa9d9dc1028484f0df01a2f4af9556d6faf527b394fb17d1f2fd0cb0ffa306f4d2d703b0a2db01908bc9018ddac172d991269ddb228cab16f89d0ab6d306e8ef03bcf101800006019b01c722811f0cdb06001a019b018b010005019b010ce52c9d0986028995b097f9018af2e8bda73f91a3eda925f0e2a7ff0cd0a0e2d50a9c97a5e50a86c5d4fd03b487e1f703acecc6ff0285d1bae176f6bdcf4c838dbd27d294c514ddf8850aee949b05d4f0d302fb91930190fcf773b3af26bbe5228cab178aa30abeed06e8ef03bfcf01ee877cd93ff922811d0ce50bab0b930983038101e701a5694d372321150f0b07050301130d8101010198003b0101000100
      (by decide) ⟨774, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1427component_01Block53 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1427,1,true⟩,⟨1451,2,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 153 0xe810200050601f10100050601e90100050601e30100050601dd0100050601d30100050601cd0100050601c30100050601bf0100052101af0271061d3706010102010115041304011910050dad020300000da91c00051e01a3023f0d1d020602020315030c0c0d05060110050200000da119000506019d01000506019501000506019301000506018d020100000d8302010900450101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1427component_01Block54 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1427,1,true⟩,⟨1451,1,true⟩],1453,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1427component_01Block52 (.nil))
      25 2279 0x1070081000bad2ae5098621dafc9ff39d149cfddff8ab0998e7da93e506deff9ffdb90388a2c8dbf701ebaeabd0e17ba4bbb6bf3884f88d9121cfe1d4d70b9acb9c9d0989928cad08f5f7e385038386848f02fcd2cbd701e89d9c8969c7bba74db4b4832397e98d158ea5bb0b87bea50583b3cb038285ad0180d78f7ec6d766b7872292ad228cab14be9b09a7f506ea89038da701eeb17ad138e121b9230bad01a0001a01eb01f701000507f80101040202190a3b02300d0a000604d201011200000027071a1701180e05050e220f060102011016000b04dc01b32aeb098621ece4fd87c314a7d697eaf5099dd5dca4fb06e2c7b2cea70389f1f48ca901ecaadfa0ff7be5d0afe138a2c7b8cf21e1c4bbc90ba0c1bec3098df7eab308fad3addb0384d2ce9102fe9be4c901e997fbd769ffa0f94ddda99d23aab5d31599b9e50b8daabb058687d50383d1b301819b917f89c966ed9922a4b3228cab14c98509aceb06edd7038ef901efaf7ad138ff21b9230bb3019a001a01bc01ed01000601bc01bf2af709862290b6b7b08f14bd8787d08909a7b1e0c7a706e9d7d7f083038d90caed8d01eea3c6c1bb7ce7faa2a538dde68fcb22858a89ad0bacae838f0997c3a6bf09848ac3870387ebe2950381ae96ad01eb8dbaf36aeeec9d4eaf93d123cfcedf15afe2b90b9982e7058bafe90386e9bf0182a39501808fad67d9bd22c8bf228cab14ded909b6d706f4f303929d01f1ab7cd939bb21b9230bbf019b001a01b601d9010006039b01c92b81098614ceefe4e4af09afbeb9b9a106efcff6f6e5038fea93938b01eff2f1f1ed7dd4c7ecb3398f9582dd22a2d9b4eb0bb69de6f9099fc298c9098bf8bfc1038ac0ddc30383fdbfeb01ecda84f56bcbeafb4ef3aca723eecea915c2aeff0ba2e1e1058fe6cf0389bdc9018394c30180feeb68b3db22e6c9228cab14f0df09bef106faf50394fb01f2fd7cd939ed21b9220bc90195001a01e501c90101000003030103010115160202018c0202141c010d0a0101140000001c180a3b05151b020a0505030c2b000a0d82010bcb2b83098614d2b7f7b59d09b18de4e9d306f0e7fd91df0390afa1cdf101f09cade1f77deaa494e9399984e6c722a8cfd7910bb89ac7db09a18ee2cb098dc1d8b3038b84f6990384c0c89101ed82fa8f6bdeb7c14f80fe8523f4e7eb15c68b8d0ba4db930590d7fd038a81cb0183ab990181959168c5e122eccb228cab14f4ad09c0c306fc8f0395c101f3a77cd939f721b9220bcb0196001a01b601c501000605e201cf2b87098614d9c89cd6f909b4acbbcab706f39889c7d30391b9bec3bd01f0efa5c28b7e95dce5d539ace4ae9b22b4bc9bdd0bbc94899f09a4a7f6cf0990d48a97038c8da7c50385c6d8dd01edd4e4c36c83d0cd4f9ca1c124819aef15cdc3a90ba8cdf70592bad9038b89cf0183d8c50181c1dd68e9ed22f8cf228cab14fbc909c3e706fec30396cd01f3fb7cd93a8b2281220bcf0195001a01b901bf01000505e401bd02000bd12b89098614dd90afa7e709b5fbe6fae906f4b08fe2cd0391feccfea301f198e1b2957eabb98e8b39b6d4928522bab2be830bbe90ea8109a5f4c0d109929da389038cd1c09b038689e18301edfdd9dd6c969d934fa9f39f2487b4b115d19fb70baac7a90593ac87038bcdd10183ef9b0181d88368fbf322fed1228cab14ff9709c5b906ffdd03979301f4a57cd93a952281220bd10199001a01bd01bc01020000010700810eb702000bd52b8d098614e4a0d4c9c309b99abddbcd06f6e09c98c1039388e9f3ef01f1ebd992a97ed6f1def739cab3d9d922c69f82cf0bc28aabc509a98dd4d50995afd4ed038dd9f1c703878ff1cf01eecfc4916cbbb69f4fc596db2493e7b515d8d7d30baeba8d05958ee3038cd5d501849cc7018284cf699fff238ad5228cab1586b309c8dd07829103989f01f4f97cd93aa92281220bd501a3001a01b601b601000604a901db2b93098614eef98cbc8d09be88bfece306faa8aee9af0394d895a4a101f2e88ce2c77f9886d89939e883859722d881e9c10bc880cdeb09adf3b2db099a8b9fc3038fa6bbc90388d98ac101efcaa3df6cf39bf14fee8bf524a6b3fb15e3ebfd0bb4a6a30597e2ed038ea1db0184e0c90182c7c169d691239cdb228cab15919d09cdd30785df0399f101f5f77cd93ac72281220bdb0195001a01b801ad01000504ab010be72b9f09861584a9fca1a109c7e4c48f8f0781b8d48b8b0397f6ec858501f4e0f4838301809ab0cadd3aa3a1dc9322fbc7b7a50bd3ed92b709b7beeee709a3c2b4ef0392bfcfcd038bebbca501f1bfe2fb52000501bb0150bff6a924cbcd8715fa94d10bbffecf10000501bb0191b9e70185e8cd0183cda56ac2b523c0e7228cab15a6f109d7bf078cfb039d9501f7f37cd93b832281220be72c001a01bb019b010100000e8b02000bf32bab09861599daec86b509d1c0c8b1bb0788c8f9ace7039b95c2e5e901f6d9dba3bf01819cdabda13adec0b38f239f8d85890bdfd9d78309c18aaaf309acf9ca9b0395d8e3d1038efdee8901f3b5a2975b000601b80191e0dd24f0e6931690bda50bcbd6fb0f000501b80194d1f30186f0d10184d3896baed923e4f3228cab15bcc509e1ab07949703a0b901f9ef7cd93bbf2281220bf32c001901b8010e8a01020000000bfb2bb3098615a7fbb6c9ed09d7fdf5f383078da99298cf039da9fcd18101f7ffcae3e70181f3cbdef93b85ffc2b723b6e68ea10be7ccda8b09c7bcd2fb09b39eade30397e9c6a903918a8fa101f4d8f6ff59000501b80151c8a7d52589cc9b169faddd0bd3bcc310000501b80196e1fb0187cba90185aca16bf6f123fcfb228cab15cafd0eafbf0798ff03a2d101fb977cd93be72281220bfb2c001a01b801ff01000501b8010c872bbf098615bdaca6af8109e1d9fa95af0794b9b7baab03a0c8d3b1e501f9f8b284a30182f5f5d1bd3bc19e99b323daabdc850bf3b99ed709d1888f8709bcd5c38f039b82daad03949cc18501f6ceb69b01a2f4af95529a928925aee5a716b5d6b10bdf94ef06f4d2d70399fa870188d3ad0186b2856ce39524a187228cab15e0d10eafbf07a09b03a5f501fd937cd93ca32281220c870bab0b930983038101e701a5694d372321150f0b07050301130def010101b500310101000100
      (by decide) ⟨726, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1427component_01Block55 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1427,2,true⟩,⟨1451,1,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 153 0xe810200050601f10100050601e90100050601e30100050601dd0100050601d30100050601cd0100050601c30100050601bf0100052301af020402010b0d300d02020302012d040d04070112050dad020300000da91e00051c01a302360e0c0c0c040702040302013a100e050200000da117000506019d01000506019501000506019301000506018d020100000d8302010900450101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1427component_01Block56 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1427,1,true⟩,⟨1451,1,false⟩],1453,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1427component_01Block54 (.cons fangEightIntervalAt1427component_01Block53 (.nil)))
      22 123 0xef90200052001ef021a01020402010e0404022a11080203173101121500052201db0100050601cb0100051c01c70205030402130f0b017917033d05070e050200000ec11700050601bf0100051b01b902010b341f01012f0117020a050eb7020300000eaf16000506019d020100000e8d02010900290101000100
      (by decide) ⟨726, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1427component_01Block57 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1427,1,false⟩,⟨1451,1,false⟩],1453,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1427component_01Block56 (.cons fangEightIntervalAt1427component_01Block55 (.nil)))
      22 137 0xef90200051e01ef020118160223080101010131020e050301101300052a01db0100050601cb0100052401c7020b070401012a0714140301010101012d0c060402030116050200000ec11f00050601bf0100052301b9021b02010101421701041901180b020301070112050eb7020300000eaf1e000506019d020100000e8d02010900290101000100
      (by decide) ⟨726, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1427component_01Block58 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1427,1,true⟩,⟨1447,1,true⟩],1543,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 2753 0xc872bbb098615b5e29592f509dea0fdfcfb0791f68786a7039fb5d4d4a901f9a09998ff0182c7dcb7e13bac9eb0cf23cddf83c90bef9fd6c309cdd582b309bcd5c38f0399f1d69103949cc18501f5f7b3d753000501b80151fd919d25a1cdd316ade1e50bdb82bb10000501b80198e9b30188a3910186b2856ce39524a1872280a715e0d109f1df06e6bb03a5f520000601b801a321f5220c8706001a01b801f5010006078f018d2bc1098615c0b6ea96c709e38da4d0890795bcf8dced03a184b6f08301fa9ca0f6b5018388dab1eb3bc9e3a2a523dfbbc7e30bf593eda109d2b987f109c1b18de5039bbdd7fb0395e5d9f701f6f1e7fd51000601bb01a5f7ff25b493d116b8f2970be0ecc90f000501bb019ab4f10188e6fb0186f4f76d99a724b38d2280a715ebbb09f6d506e6bb03a7c720000601bb01c121f5220c8d06001a01bb01ed010005078901e902000c912bc5098615c7c4cdc3d309e6aae987bd0797ec99ebf103a28ea382bf01faeefbb4d90183b483d8c73bddbbee8923eba3f59f0bf98bfcb509d5d18bc509c4c3bfc9039cc5d9970396ebeac301f7c3b5c155000601b501c191eb25c0c2a516c0a7e30be4ddfd0f000501b5019bbcc5018994970187a1c36dbdb324bf912280a715f2d709f9f906e6bb03a8d320000601b501d521f5220c9106001a01b501e801000501b501e102000c972bcb098609eb978fdacb079bb38bc2b703a3dd859e9901fbeb83928f0183f581d2d13bfb80dfdf23fd80b9b90bff80939309dab5918309c99f8a9f039e91db810398b583b501f8bde9e74f000501b50152e9f8cd25d388a316cbb8950beac88b10000501b5019d88830189d8810187e4b56df3c524d1972280a715fdc109feef06e6bb03aaa520000501b5013cf321f5210c9707001a01b501e001000505ce01d702000c9f2bd3098609f1d298c9b307a091cde0bf03a5f0ddc39101fd90b88ed70184cbd4a0893ca2b1f7a72494d194b10c86f0b1bb09e0e598ab09cfc3ede703a0a1ddb9039ac1a4cd01f9e184ef4f000601b201a0aca525ebe5cb16daa3ad0bf2aaf30f000501b2019f97ab018ab2b90188bdcd6ebbdd24e99f2280a7168bf90a85b706e6bb03acbd20000601b2019b21f5210c9f06001a01b201d60100060bb601a32bd7098609f4efdd80e707a2c0eeefc303a6fac9d5cd01fde392ccfb0184f6fdc6e53cb68ac38b24a0b9c1ed0c8ae8c0cf09e3fd9bff09d2d69fcb03a1a9ded5039bc7b59901fab2d2b34b000601b201bbc69125f8949f16e1d8f90bf69ca70f000501b201a09eff018adfd50188ea996edfe924f5a32280a71693950a88db06e6bb03adc920000601b201af21f5210ca306001a01b201d101000605f601ab2bdf098609fbaae5efcf07a79fb18dcb03a98ea1fac501ff88c7c9c30185cdd0949d3cddbbdad324b88a9ce50c92d8def709eaada3a709d8fb839303a3b9e18d039dd3d6b101fbd5edbb4b000501b50153f1f9e92690f1c716f0c4910bfdff8f10000501b501a2aea7018bba8d0189c3b16fa881258dab2280a716a1cd0a8fa306e6bb03afe120000601b501d721f5210cab06001a01b501c701000505f001c302000caf2be3098609fec8aaa78307a9ced29ccf03aa988e8d8101ffdba287e70185f8f9baf93cf194a6b724c3f2caa10c96d0ee8b09edc5a6fb09dc8db4f703a4c1e2a9039ed9e6fd01fca7baff4f000601af018d93d5269da09b16f7f9dd0c81f0c30f000501af01a3b5fb018be7a90189effd6fcc8d2599af2280a716a8e90a92c706e6bb03b0ed20000501af013deb21f5210caf07001a01af01c2010200000db302000cbd2bf1098607b1f486919d03adfac8cdd30281fcdee1e5018790ca82bb3db68aafd524ed9fe9b30ca4b5a39109f8d9b3e109e78de39503a89de6cb03a2afa18701fec58aad4f000501e00154ecae8f26c8c3c11791f5a70c8fbdb910000501e001a790e1018d85cb018b8c8770cab725c3bd2280a716c28b0a9e8506e6bb03b4d720000601e001b121f5200cbd06001a01e001b20102000021031107121c0204050604020101310d06020301140000001401010101180e38022f010d0403010101021230000a0ad8010cc12bf5098607b4a3a7a0a103af84b4e08f0282cfb9a0890187bbf3a9973dc9e2fbb924f98896ef0ca8adb2a509fbf1b7b509eaa094f903a9a5e7e703a3b5b1d301ff96d7f146000601ac0187c7fb26d4f2951799aaf30c93aeed0f000501ac01a898b5018db2e7018bb8d370eec325cfc12280a716c9a70aa1a906e6bb03b5e320000601ac01c521f5200cc106001a01ac01ad01000605ba01c72bfb098607b7ea98f6e703b0d396fbe90283cbc0fdbf0187fcf1a3a13de7a7ed8f258ae4db890caea1c9830a80d5bcf309eefbdfcf03aaf1e9d103a4fecac50280918c9745000601af01b0aedd26e7b89317a4bba50c9998fb0f000501af01a9e3f3018df6d1018bfbc571a4d525e1c72280a716d4910aa69f1a000501af01b501000601af01e321f5200cc706001a01af01a701000506db01a502000cc92bfd098607b981e9bea903b1988d85870283f4ee9cd1018892c5f6cf3df19493812590d8f1e70cb09dd0cd0a82a1bedd09f0c4f8c103abb5ea9f03a5c1d2eb0280b9f2f949000601b301bdfbd326edcfbd17a8968b0c9b91d50f000501b301aaa7dd018e8d9f018c91eb71b6db25e7c92280a716d7df0aa7f106e6bb03b7fb20000501b3013eed21f5200cc907001a01b301a401020000010700810da102000ccd2c81098607bbb18acdad03b2a1f997c30284c7c8daf50188bdef9dab3e84ecdee5259cc19fa30cb495dfe10a85b9c2b109f3d7aaa503acbdebbb03a6c7e3b702818bc0bd53000501ac0155d995bf26f9fe9117afcbd70c9f838910000501ac01abafb1018ebabb018cbeb771dae725f3cd2280a716defb0aab9506e6bb03b98720000601ac018121f5200ccd06001a01ac01a00100050597010cd32c87098607bef7fca3f303b3f0dbb39d0285c3d0b8ab0188feed97b53ea2b1d0bb25ae9de3bd0cba89f6bf0a8a9dc7ef09f8b2f4fb03ae89eda503a890fca9028285f4e346000601ac0181fca1278cc48f17badc890ca4ed970f000501ac01acfaef018efea5018d81a97290f92685d32280a716e9e50ab08b06e6bb03bad920000601ac019f21f5200cd306001a01ac019901000601ac01d52c89098607c08fccebb503b4b5d1bcbb0285ecfdd7bd018994c1eae33eac9df6ad25b491fa9b0cbc85fe890a8be9c9d909f9fc8ded03aecdedf303a8d484cf0282aedbc501a2baf199568fc9972792dbb917beb6ef0ca6e5f106f29ac303adbed9018f94f3018d97cf72a2ff268bd52280a716edb30ab1dd06e6bb03bb9f7f000601a101a921f5200cd506001a01a1019701010000000cdb2c8f098603b684b3d8950286e985b4f30189d5bfe4ed3ec9e2e88325c5eebeb50cc1fa94e70a90cdcf9709fed7d8c303b099efdd03aa9d9dc10283a98feb75efe4a54a0005019e01a5a1b7030009019e01cebbd1030005019e018fd8dd72d991269ddb2280a716f89d0ab6d306e6bb03bcf1180006019e01c721f51e0cdb06001a019e0191010100000d8702000ce52c9909860288b7e7d0cd018ac1e785d33efb80a5bd25e3b3b08b0ccbe6bad90a98c9d8a90a86c5d4fd03b2edf2e303acecc6ff0284f591d576ccc29b4be8a3e127c4968914d6cfc90aeaa9d705d2f0ef02fa8baf0190c9e373b3af26bbe52280a7178aa30abeed06e6bb03bfcf01edb37cad3ff921f51d0ce50ba70b930983038101e701a5694d372321150f0b07050301130d86010201a1003f0101000100
      (by decide) ⟨771, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1427component_01Block59 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1427,1,true⟩,⟨1447,2,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 132 0xe870200050601f70100050601ef0100050601e90100050601e10100050601d70100050601d30100050601c90100050601c50100050601b30100051e01af020d04010113021c0f0915022a1408010310050200000da91900050601a70100050601a101000506019b010005060199010005060193020100000d8902010900450101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1427component_01Block60 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1427,1,true⟩,⟨1447,1,true⟩],1449,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1427component_01Block58 (.nil))
      25 2248 0xbab2adf098621c993c2def71492a5a885e10993f9d882cf06dbb78daccb0386d39dabc501eab1f880c37ae3a6bd9d37e7a8e1d321bdfeede50b94d4f9f70984acaea708f4aeca930381b9ba8d02fc8fc3b101e7a2bcbb698fd5d54d8bbee923859cc7158391910b81d28f0580dfc10380b9a70180938d7eb0b166a581228cab2280a714bacd09a6a306e8ef038ce101ee877ad138d721b9230bab019c001901be010f8102000506a401ff02000bad2ae1098621cf89d5c4c11495ec99dca70995c8ba9ea906dcceddf48d03879893b4e301eadba59fd57af8fb90cb37f19587c521c3f384c30b96d181c10985f8b09108f5f7e3850381fdbadb02fcd2cbd701e7cba39d69a29bd34d998bdf238bb3f11586ebf70b83cae90581d0c70380fd910180a9db7ec6d766b7872292ad2280a714be9b09a7f506ea89038da701eeb17ad138e121b9230bad019e001a01be01fe010005069f01f502000bb32ae7098621e0ec8df59f14a0c0eedff9099ab4e0f1b706e095cfcad30388e6f5d0bd01ebd7acfd8b7bb9f98ad5388ed9f99b21d5cfc8dd0b9cc5989f098adcb5cf08fad3addb0383c9bcc502fe9be4c901e8c5d7c369d9edcd4dc1f2c1239df9ef1591fca90b89b4f70584a3d90382c8cf0180edc57f89c966ed9922a4b32280a714c98509aceb06edd7038ef901efaf7ad138ff21b9230bb3019e001a01c001f4010203000701ec010bbf2af309862284b0fed6db14b5ea98e79d09a48dae97d306e7a3b2f7df038c84ba87f101edcfbcb7f77cbbf4fee938c9e3dcc721f988d1910ba8adc5db0994a4c0cb09848ac3870386e1c0990381ae96ad01eabac08f6ac991c14e93c08523c385eb15a89d8d0b9589930589c9fd0385dfcb0181f59901808fad67d9bd22c8bf2280a714ded909b6d706f4f303929d01f1ab7cad39bb21b9230bbf019c001a01e801df01010000061c30170d111101010d0b010c0000001c03010201010e070318032503031717020e0c01142a00070d8201010700810000000bc92afd098614c7ccd197fb09ac9799a29506ed99c5dda9038edd88b68701ef9e9ed3d17da89c9fcf38fb819a812296cdc2e70bb299ebcd099ca0c9dd098bf8bfc10389b5c39f0383fdbfeb01ec86c1f96ba5efb74ed7c0d323e1fabd15bae38b0b9ee4d5058dff9b0388b2dd0182e69f0180feeb68b3db22e6c92280a714f0df09bef106faf50394fb01f2fd7cad39ed21f5220bc9019d001a01b901cf01000504a801cd02000bcb2aff098614cb93c2eec109ade5fbbdef06eeb196a4eb038fa1febfa501efc7cbf2e37dbdf0f2fd3984edbff3229cc1d9c50bb495f397099deccbc7098dc1d8b30389f9c3ed0384c0c89101ecafa8db6bb8b5b54ee58dc923e891e715bebdf10ba0ddaf058ef0a10388f6c70182fced0181959168c5e122eccb2280a714f4ad09c0c306fc8f0395c101f3a77cad39f721f5220bcb0199001a01b901cc010200000ec702000bcf2b83098614d2a1a69bcd09b183bff5a306f0e0b7b3ef0390abead1e101f09aa6b1877de99a99d93998c68bd722a8aa87810bb88e82ab09a184cf9b0990d48a97038b81c5890385c6d8dd01ed80f69f6bddc1b14f80a7b523f4c0bb15c5f3bd0ba4cee30590d2ad0389fe9b0183aa890181c1dd68e9ed22f8cf2280a714fbc909c3e706fec30396cd01f3fb7cad3a8b21f5220bcf019f001a01b601c601000602ef01d12b85098614d5e897f29309b2d2a290fd06f1f887fbb10390f0e0daff01f0c3d3d0997dfeeeed8739a2b2b1c922ae9e9ddf0bba8a89f509a2d0d18509929da389038bc5c5d7038689e18301eda9dd816bf087af4f8df4ab23fad7e515c9cea30ba6c7bd0591c3b3038ac2850183c0d70181d88368fbf322fed12280a714ff9709c5b906ffdd03979301f4a57cad3a9521f5220bd10195001a01b901c301000504a601bd02000bd52b89098614dcf5fb9f9f09b5efe6c8b106f4a7a98ab50391faccedbb01f196ae8ebd7eaa9893e339b68afdad22ba86cb9b0bbe82998909a5e8d4d90995afd4ed038ccdc6f303878ff1cf01edfbaac56c9593ab4fa98e97248786b915d183ef0baab8f10593a5bf038bc9d90183edf3018284cf699fff238ad52280a71586b309c8dd07829103989f01f4f97cad3aa921f5220bd50199001a01b601bc01000604a801db2b8f098614e7cad0a2f109badc8d9bbf06f7ee9ae0fb0393c9af899501f292b5ebf37eeb968ded39d3cfef8322cbe38fb50bc3f6afe709aaccda97099a8b9fc3038e99c8dd0388d98ac101eef5deeb6ccce5a54fd1f4f92499ccb715dc94a10bb0a2ff0595f8d1038d95970184b1dd0182c7c169d691239cdb2280a715919d09cdd30785df0399f101f5f77cad3ac721f5220bdb0195001a01b701b301000504aa010be72b9b098614fcf3faaa9509c4b4dac1db06fefbfe8e870396e6f3c0c901f48ac5a6df7fed9282813a8ed9d2af22ef9c97e90bcfdedda309b494e59309a3c2b4ef0391b1ccb1038bebbca501f0eac7b751000601bb01a3c2bd24bed8b315f2b5850bbbf79b0f000501bb0190ac930185b9b10183cda56ac2b523c0e72280a715a6f109d7bf078cfb039d9501f7f37cad3b8321f5220be72c001a01bb01a1010100000e9102000bf32ba7098615929da4b1b909ce8da7e7f7078689e1bb93039a84b7f7fd01f682d4e1cb0180ef8df6953ac9e3b5db2392d5a09d0bdbc78adf09bddcf08f09acf9ca9b0394c9d085038efdee8901f2dfb0835b000501b80150f5908124e3e4af1688d5e90bc7cbb710000501b80193c38f0186c1850184d3896baed923e4f32280a715bcc509e1ab07949703a0b901f9ef7cad3bbf21f5220bf32c001a01b8019001020000000bfb2baf098615a0b8eb8bd109d4c8b0d6df078ae8a3d99b039c98909cf501f7a889de930181c5e0c3cd3af194cda323aaa5fb950be3b7a98709c48cf7b709b39eade30396d9d2bd03918a8fa101f482cb8b01a2baf19951abc3d924fcc1d71697c1810bcfae9f06f29ac30395d2b701879bbd0185aca16bf6f123fcfb2280a715cafd0eafbf0798ff03a2d101fb977cad3be721f5220bfb0ba70b930983038101e701a5694d372321150f0b07050301130e85010101bb00310101000100
      (by decide) ⟨724, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1427component_01Block61 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1427,2,true⟩,⟨1447,1,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 134 0xe870200050601f70100050601ef0100050601e90100050601e30100050601d70100050601d30100050601c90100050601c50100050601b30100052001af0203150711180711041a2a0315181c1814480812050200000da91b00050601a70100050601a101000506019b010005060199010005060193020100000d8902010900450101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1427component_01Block62 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1427,1,true⟩,⟨1447,1,false⟩],1449,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1427component_01Block60 (.cons fangEightIntervalAt1427component_01Block59 (.nil)))
      24 92 0xf83020100000f810800050601f50100050601e10100051a01d10206040101055a300f070102020c050200000ecf1500050601c70100050601c50100050601bf0100050601b50100050601a3020100000e93020109002d0101000100
      (by decide) ⟨724, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1427component_01Block63 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1427,1,false⟩,⟨1447,1,false⟩],1449,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1427component_01Block62 (.cons fangEightIntervalAt1427component_01Block61 (.nil)))
      24 92 0xf83020100000f810800050601f50100050601e10100051a01d102021d18141506010f02280f010c050200000ecf1500050601c70100050601c50100050601bf0100050601b50100050601a3020100000e93020109002d0101000100
      (by decide) ⟨724, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1427component_01Block64 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1427,1,true⟩,⟨1439,1,true⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 2486 0xdf502000c912bbd098615b8a3e1c4ab09dfb39587e50792e1a0c1b9039fe6b1d7f701f9bdb7b4e10182d784d2bf3bb399b19123d1f5d0d70bf0d1f09d09cee5a0ad09c4c3bfc9039aa1e08f0396ebeac301f694a08956000601bb0186e08325a5fd8d16b0b1bb0bdcb2a50f000501bb019999ad0188b38f0187a1c36dbdb324bf9121e89f15f2d709f9f906e1d303a8d320000601bb01d521dd220c9106001a01bb01f401000501bb01ed02000c972bc3098615c2f0f0ea8d09e49c84dee30796a5d0a3af03a1b481caa101fab8e7acc7018397d4ce993bd0c9af9723e3c5cfc10bf6c1efeb09d3c5f4db09c99f8a9f039becd1c90398b583b501f78dfddf55000601b501afa9f525b8b5fb16bbb9fd0be298a30f000501b5019ae3db0188f6c90187e4b56df3c524d19721e89f15fdc109feef06e1d303aaa520000501b5013cf321dd220c9707001a01b501ec0100050abc01e302000c9f2bcb098609ead2c4a88b079b80e5a5f703a3c696e2d901fbdda7a1cf0183ede9f3913bf7ded79f23fb85cdf90bfeacc4d309d9f1bac309cfc3ede7039dfb93c1039ac1a4cd01f8b0a5a74f000501b20152e5b78d25d181e316ca9ad50be9f5cb10000501b2019cf1c30189d0c10188bdcd6ebbdd24e99f21e89f168bf90a85b706e1d303acbd20000601b2019b21dd210c9f06001a01b201e201000604c401a32bcf098609edede48cdf079daeafe79b03a4cfa1aef501fcafc79c93018498f4c5cd3c8ba9aba32486e5cd950c82a1ef8709dd879db709d2d69fcb039f82b4bd039bc7b59901f981b98b4b000601dd0180bdd925dda7d716d1cb810bede49f0f000501dd019df8b70189fdbd0188ea996edfe924f5a321e89f1693950a88db06e1d303adc920000601dd01af21dd210ca306001a01dd01dd010100001004041108182704021b0e0918020e00000003221102018b030212061404060d0626000c04c901ab2bd7098609f4a4a3d68707a289c4e9e303a6e1b6c7ad01fdd487919b0184ef89eac53cb2bed3ab249ea5cbcd0c8a8cc3ef09e3b2e39f09d8fb839303a190f6b5039dd3d6b101faa3e0d34b000601b501b6caf125f5f3bf16e0abd90bf5c1c70f000501b501a0869f018ad7b50189c3b16fa881258dab21e89f16a1cd0a8fa306e1d303afe120000601b501d721dd210cab06001a01b501d301000504c901cf02000caf2bdb098609f7bfc3badb07a4b78fab8703a7eac193c901fea6a78bdf01859a94bd813cc689a7af24aa85cae90c8e81eea309e6c8c69309dc8db4f703a29897b1039ed9e6fd01faf4f4b74f000501b20153d1d1bd268299b316e7dc850bf9b09b10000501b201a18d93018b84b10189effd6fcc8d2599af21e89f16a8e90a92c706e1d303b0ed20000501b2013deb21dd210caf07001a01b201ce01000605f201bd2be909860a82def2db8107acd6d48fc503abcaa69eab0280c696f8cd0186b0f9ddd33d8acecdbd24d395c88b0c9bdcc2d909f1d4e0a909e78de39503a5f1cae303a2afa18701fd90f9d54b000601e201b0a8c726ad9e891781c59f0c86f3c10f000501e201a4e5a9018ca1e3018b8c8770cab725c3bd21e89f16c28b0a9e8506e1d303b4d720000601e201b121dd210cbd06001a01e201bd010100001f020201180f2709020201010101131d0113050114000000084a1601012b040d0801010101010e2c000a0af4010cc12bed09860a85fa92bfd507af849ed0e903acd3b0eac7028198b6f3910186dc84b08f3d9e99a1c124def5c7a70c9fd1ed8d09f4eac39d09eaa094f903a6f8ebdf03a3b5b1d301fde28db94c000601af01cbaf9326b9c3fd1788f5cb0c8ae2950f000501af01a5ec9d018ccedf018bb8d370eec325cfc121e89f16c9a70aa1a906e1d303b5e320000601af01c521dd210cc106001a01af01b9010005048a01b302000cc72bf3098607b2c8ceb2df03aea180dcf1028293e6eaf701879cd4abe93dbbc99fc724f0c5c6910ca5c1ecdb09f9cb97cb09eefbdfcf03a8c3dd9903a4fecac501fedbeb8f49000501af0154f3f98526cbfceb1793fe8d0c90c89310000601af01b6cb018d9299018bfbc571a4d525e1c721e89f16d4910aa69f19000501af01b501000601af01e321dd200cc706001a01af01b2010200000db102000cc92bf5098607b3dfb3d3b103aee5c682ff0282bcf6e8990187b299d5873dc5aec9c924f6b5c5df0ca7bcc1f509fb96898509f0c4f8c103a987add703a5c1d2eb01ff84b5814f000601ac0181bcab26d28fe51797d6a30c92bfbd0f000501ac01a7fa85018da8d7018c91eb71b6db25e7c921e89f16d7df0aa7f106e1d303b7fb20000501ac013eed21dd200cc907001a01ac01b001000605bc01cd2bf9098607b68cfe94d503afeed0cf9b02838f96e2dd0187dda4a7c33dd8f99dcd258295c4fb0cabb1eca909feabebf909f3d7aaa503aa8eced303a6c7e3b701ffd5c8e545000601af019cc2f726deb5d9179f86cf0c96ae910f000501af01a980f9018dd5d3018cbeb771dae725f3cd21e89f16defb0aab9506e1d303b98720000601af018121dd200ccd06001a01af01ab010100000da502000cd32bff098607b9d1adf6cb03b1bca0c1c502848ac6dac301889df4a39d3df6a99bd32593e5c3e50cb1a1ebf70a838cc0a709f8b2f4fb03abd9c08d03a890fca90280cfa6bb4f000601b301c58ce926f0eec717aa8f910c9c948f0f000501b301aacba7018e998d018d81a97290f92685d321e89f16e9e50ab08b06e1d303bad920000601b3019f21dd200cd306001a01b301a401000901b301a302000cd52c81098607bae893979d03b280e5e7d30284b3d6d7e50188b3b9ccbb3e808ec5d52599d5c3b30cb39cc1910a84d7b1e109f9fc8ded03ac9d90cb03a8d484cf0280f7f0ad01a1c7f5a155d2d08f26f781c117ade7a70c9e8bb906edaa9b03ab8ee1018eafcb018d97cf72a2ff268bd521e89f16edb30ab1dd06e1d303bb9f0183000601ae01a921dd200cd506001a01ae01a201020000010700810d9d02000cdb2c87098607beacc2f99303b3ceb5d9fd0285af86cfcb0188f489c8953e9dbec3db25aba5c29d0cb98cc0df0a89b8868f09fed7d8c303ade8828503aa9d9dc10281f1ce83759caf8d57000501a10189baaf03000901a101cabf9903000501a1018ef38572d991269ddb21e89f16f89d0ab6d306e1d303bcf118000601a101c721dd1f0cdb06001a01a1019c01020000000ce52c91098603b6a59098c30286fcd6c1f50189dfe496ab3eceb995e525c8d5c0a30cc2f1eae10a91aebdb10a86c5d4fd03b0ba94bb03acecc6ff0283bcbfbd75f8cbb34bb2d0a927a8999114c7fed10ae2d4cf05cef1a702f7ffe7018fe3bb73b3af26bbe521e89f178aa30abeed06e1d303bfcf01ec8b7bd53ff921dd1e0ce50b9f0b930983038101e701a5694d372321150f0b07050301130d91010101a400390101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1427component_01Block65 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1427,1,true⟩,⟨1439,1,true⟩],1449,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1427component_01Block64 (.nil))
      29 2650 0xf9102000bab2ad7098621b1b2c6c3ef148484ddc2a9098dbcaac18706d6d6f4c0e30384bee3c0ad01e98c88c09b7a8cb59bc537bfe9d2ab21a6a5e4cd0b8ce1f6ef08fdfa869f08f4aeca9302ffa8d7b502fc8fc3b101e5fee7d368c5a3bd4cd4f7f122ecb6bf14f4a0d90af9ecc704fd9a8902fea99f7fb8b57eb0b166a581228cab21e89f14bacd09a6a306e8ef038ce101ee877bd538d721b9230bab019e001a01d901900102000002040103012c010316037501010d1a0a0f04020419000809b6010f8d02000bad2ad9098621b7a4c0e7891487c98da49f098f89fab3b106d7edd9e1b5038583a8e6bb01e9b598bdbd7aa1fac4e337c9cefcad21ac95e49b0b8edccc8908ffc4f7d908f5f7e38502ffeca7f302fcd2cbd701e6a7b1c568d7dcab4ce2bb9722f2c9b914f7f8ef0afbe3f104fe8abf02feecd97fcef37ec6d766b7872292ad21e89f14be9b09a7f506ea89038da701eeb17bd538e121b9230bad019e001a01be018c010200000f8302000bb32adf098621c8faafd0d71492969cca810993f2ea8aaf06dbb289c3ab0386d0f8d8e501eab0c8b5a37ae2cac0bd37e6fefab321bde5e3850b94cccbd70984a5cc8708fad3addb0381b799ad02fe9be4c901e7a18f9b698f86f54d8b8589238582a7158381b10b81c9ef0580dbe10380b787018092ad7f89c966ed9922a4b321e89f14c98509aceb06edd7038ef901efaf7bd538ff21b9230bb301a4001901f0010f82010200006e03040101010e1e042306040201140416020d0a0101160000001003160205181701130102072b0612011031000a11de010bbf2aeb098621eca68da3f314a7b0bb95c5099dc4c9b8ab06e2bae987970389ec98bdb901eca7a8a4ef7be3eab7f138a1def6bf21e185e0d90ba0accaf3098de6f4e309848ac3870384ccfca10381ae96ad01e994cac769fddc894ddc98ed23a9f483159992b50b8d95eb0585fea50383cbe3018199a101808fad67d9bd22c8bf21e89f14ded909b6d706f4f303929d01f1ab7bd539bb21dd230bbf019c001a01bc01ed0100050ee3010bc92af509862289dff0d3f514b986a9ff9309a5c8d8f3fd06e8ace3aab1038cc2f2fbff01edf4f897997ccfc5868738d2d9c8c921feb5dedf0baa91f4f50995ddac85098bf8bfc103879f8ed70383fdbfeb01eadfbc816ad9f8af4e9fe9ab23c8d2e515abcba30b96eabd058ab0b303869d85018289d70180feeb68b3db22e6c921e89f14f0df09bef106faf50394fb01f2fd7bd539ed21dd230bc9019c001a01b901dd010100000edb02000bcb2af7098614bccad9e18909a796a8e6a706e9c3c8cb83038d87b8a28d01ee9e8894bb7ce58aafa538dcbef2cb2284a5dead0bac8cca8f0997a89dbf098dc1d8b30387e2df950384c0c89101eb8885f36aecb19d4eadacd123cee5df15afa3b90b98e1e7058ba0e90386e0bf0182a0950181959168c5e122eccb21e89f14f4ad09c0c306fc8f0395c101f3a77bd539f721dd220bcb019f001a01ba01da010008038f01000bcf2afb098614c3d3b9a4f509aab1c8cafb06ebf1938ca7038e90c2eea901eef0a88eff7d909581e138f089c6cf229085ddc90bb081f4c3099abe80b30990d48a970388ea80910385c6d8dd01ebd999d76b91a2f94ec8b39d23db8bd315b6d3e50b9cd0bb058d81d50387e7b30182cd910181c1dd68e9ed22f8cf21e89f14fbc909c3e706fec30396cd01f3fb7bd53a8b21dd220bcf0197001a01d501d3010100001601010e0a2b050c05010301012a040216020101141a00070bd5010ed102000bd12afd098614c797e986eb09abff98bda506ed87f8acf9038ed58894b701ef99b88ca17da5daaaff38f9eef0d12295f5dd970bb1fcc9dd099c88f1ed09929da3890389add0cf038689e18301ec81e3c96ba3dbe74ed5f6c323e19ecd15baabfb0b9ec7e5058df28b0388aaed0182e3cf0181d88368fbf322fed121e89f14ff9709c5b906ffdd03979301f4a57bd53a9521dd220bd1019a001a01bd01d0010203000705e801cb02000bd52b81098614cea0c8cad709af9ab8a1f906efb5c2ee9d038fde92e0d301efebd886e57dd0e4fdbb398db9c4d522a1d5dcb30bb5f1f491099f9ed4e10995afd4ed038ab4f1cb03878ff1cf01ecd2f7ad6bc8cdc34ef0fd8f23edc4c115c1dca70ba2b6b9058fd2f70389b1e1018390cb018284cf699fff238ad521e89f1586b309c8dd07829103989f01f4f97bd53aa921dd220bd50199001a01b901ca01000501b901c102000bdb2b87098614d8edd7f0b909b483a7f8f706f2f9f2d0930391abe2d2fd01f0e787fecb7e91b4f99539aae9c2db22b3a5db9d0bbbe1f3df09a3ffa98f099a8b9fc3038bffe3850388d98ac101edccd5836bfff88d4f99c78123fffdaf15cce4e90ba89cb70592a499038afc8f0183d4850182c7c169d691239cdb21e89f15919d09cdd30785df0399f101f5f77bd53ac721dd220bdb0199001a01ba01c0010200000eaf02000be72b93098614ee87f6bbfd09bdd587a6f306fa82d293ff0394c782b7d101f2dde7ee977f92d4f0c939e5c9bee722d6c5d8f10bc7c1f2fb09adc0d1eb09a3c2b4ef038f95c5f9038bebbca501efc090af5a000501b8014feadae524a4ef8b15e2f5ed0bb3e8b310000501b8018e90eb0184daf90183cda56ac2b523c0e721e89f15a6f109d7bf078cfb039d9501f7f37bd53b8321dd220be72c001a01b801ae01000502f7010bf32b9f09861583a29587c109c7a6e6d4ef07818bb1d7eb0397e2a29ca501f4d4c7dde3018093f4e7fd3aa0a9baf322f9e5d6c50bd3a1f29709b781fac709acf9ca9b0392aba8ed038efdee8901f1b3cbdb52000601bf01bbeec924c9e0e715f986f10bbfb4af0f000501bf0191a5c70185e1ed0184d3896baed923e4f321e89f15bcc509e1ab07949703a0b901f9ef7bd53bbf21dd220bf32c001a01bf019d01010000010700810e9302000bfb2ba709861591b3d48f9909cddda69e970785e6c6dab30399f4b7b4dd01f5f987d2eb0180ea8a8cf53ac7bee2fb2391a5d4fd0bdb8cc6ff09bdadc0af09b39eade30394b9eae503918a8fa101f2d5f3a35f000501b80150f1fbe124e2accf1687e7c90bc791d710000501b80193b3af0186bbe50185aca16bf6f123fcfb21e89f15cafd0eafbf0798ff03a2d101fb977bd53be721dd220bfb2c001a01b8019201020000000c872bb3098615a6cdf2dadd09d7af85cc93078cefa69e9f039d8fd799b101f7efe7c2b70181ebaa84a93b829edf8723b4c5d2d10be6ecc69b09c6eee98b09bcd5c38f0397cfcdd903949cc18501f4c9aecf58000601b801c38fc525879eab169df8cd0bd2ddd30f000501b80196c88b0187c2d90186b2856ce39524a18721e89f15e0d109f1df06e1d303a5f520000601b801a321dd220c8706001901b8010e8102000501b8010c8d2bb9098615b19b8280bf09dc97f5a3910790b3d68095039edda78bdb01f8eb97ba9d0182abfa80833b9fcedd8d23c695d1bb0becdcc5e909cbcfbdb909c1b18de503999abf930395e5d9f701f5c38ca501a1c7f5a151ebd9b72599d79916a9818f0bd8c3d106edaa9b039892b9018886930186f4f76d99a724b38d21e89f15ebbb09f6d506e1d303a7c701ec8b7bd53cc121dd220c8d0b9f0b930983038101e701a5694d372321150f0b07050301130df9010101b500370101000100
      (by decide) ⟨724, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1427component_01Block66 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1427,1,true⟩,⟨1439,2,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 180 0xe01000501a7010e830200050601fb0100050601f50100050601ed0100050601e30100050601df0100052401d50202020117010e050517015e130401011918020a090202161900052601cf0100050601bf0100052001bb02020602060130760e0302020419180f02040412050200000db31b00050601b10100050601ad0100050601a70100052101a502192e01020f120206020203182d02010110050da3020300000d9d020100000d9302012400450101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1427component_01Block67 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1427,2,true⟩,⟨1439,1,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 166 0xe0100050199010e830200050601fb0100050601f50100050601ef0100050601e30100050601df0100051801d5021e195a07110a120101020a0d00052401cf0100050601bf0100051e01bb020609040105150430100402012c05170210050200000db31900050601b10100050601ad0100050601a70100052101a5021a0119040f0401180d04040318230d0110050da3020300000d9d020100000d9302012400450101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1427component_01Block68 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1427,1,true⟩,⟨1439,1,false⟩],1441,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1427component_01Block65 (.cons fangEightIntervalAt1427component_01Block66 (.nil)))
      26 337 0xf99020005060191020100000f8f0212070e34041304023a0805030c050f8d020300000f831e00052001ef021104030e0a2a0612050f0817020e0802010112050200000edf1b00050601db0100050601d50100052301d302180f0a18140409080202010130010905030812050ed1020300000ecb1e00050601c30100050601b1020100000e9f020109002901010801bf010ba72ad3098621a5ced1fdbb13fcfbfdfebd098aa18adcb306d4a9a9ffbf0383b5d8f49101e8b9e8c5d779e1aac98937ac9efea7219ac5e5b10b88ecccbb08fae4a3ab08f19c98af02fea1b6b902fb89b2e501e5add3ef68a0b1e14cb9f1a522e090cb14ecf0ad0af5fdf304fbb99d02fda2ab7f8bb97e83e56680f52280a721e89f14b3b109a2ff06e6bb038bd501edb37ad138c321b9230ba70b9f0b930983038101e701a5694d372321150f0b07050301130f97010101b700070101000100
      (by decide) ⟨720, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1427component_01Block69 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1427,1,false⟩,⟨1439,1,false⟩],1441,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1427component_01Block68 (.cons fangEightIntervalAt1427component_01Block67 (.nil)))
      26 154 0xf99020005060191020100000f8f0215041b1602180a0703010101010a0c1703120102030116050f8d020300000f832800052001ef02130619300a0801020312100d0a010b01020112050200000edf1b00050601db0100050601d50100052301d30214063a0304020201130106180a060402010212050ed1020300000ecb1e00050601c30100050601b1020100000e9f02010900310101000100
      (by decide) ⟨720, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1427component_01Block70 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1427,1,true⟩,⟨1433,1,true⟩],1559,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      31 2448 0xc972bbd098615b7b2cbc49b09deffdcc1f50792bbc3ec89039fd59eeba701f9b392c0b10182d1d2eaef3bb0dfeae123d0b9c0870bf09395ad09ceb2bfbd09c99f8a9f039a90eabf0398b583b501f68a8cd953000601b80183aef325a4b89d16afbbab0bdbf4b50f000501b8019988bd0188adbf0187e4b56df3c524d19721d69915fdc109feef06de8503aaa520000501b8013cf321cb220c9707001a01b801f50100060ec5019f2bc5098615c5bcc4ee8309e5b2e58f8d07979496fa8103a1e6a1daaf01fad6facfe90183a7ba91b73bd7e09f9923e7ecf98f0bf7f9d38509d4dad49509cfc3ede7039c9e9c87039ac1a4cd01f7abddd151000601b501b99f9b25bcf6f516be94930be3cdcd0f000501b5019b9595018987870188bdcd6ebbdd24e99f21d699168bf90a85b706de8503acbd20000601b5019b21cb220c9f06001a01b501eb010005049c01e702000ca32bc9098609e8cca9b5d90799c0c0c0fd03a2eee391f301fba8eed7c50183d2ade4db3beba0b9b523f3c6d5d30bfbecf1f109d7eedec109d2d69fcb039da4f4eb039bc7b59901f7fcc68d4f000501b50152d497af25c996a116c5c0c70be7ba9910000501b5019c9bc10189b3eb0188ea996edfe924f5a321d6991693950a88db06de8503adc920000601b501af21cb210ca306001a01b501e601000508c401dd02000cab2bd1098609eeffb282f1079e9993cef503a4ffe680fb01fcccd6e6fd0184a8958ba33c92a0eded248afa8edb0c83d3afc909de96f39909d8fb8393039fb2a6b3039dd3d6b101f99e97854f000601b2018a87d725e1d4f916d499af0bef93b10f000501b2019ea899018a8db30189c3b16fa881258dab21d69916a1cd0a8fa306de8503afe120000601b201d721cb210cab06001a01b201dc01000602e701af2bd5098609f298f6a9bd07a0c5bd95f103a688a7b8bf01fd9ecaeed90184d388dec73ca5e188892496d3eb9f0c87c6ceb509e1aafdc509dc8db4f703a0b8ff97039ed9e6fd01f9eeffc14b000501b50153a4ffeb25edf4a516dbc5e30bf2fffd10000501b5019faec5018aba970189effd6fcc8d2599af21d69916a8e90a92c706de8503b0ed20000501b5013deb21cb210caf07001a01b501d70100050a9801c702000cbd2be3098609fdb2a5b0c707a8e0cecea303a9e68cbaed01ffbda189db0185e99dc2853cea81e3eb24bfcdef8d0c9599faaf09ecb1a1df09e78de39503a490b5f503a2afa18701fc89ed934f000601b20183a4b12698e1ff16f5a1990c80bc870f000501b201a384df018bd6f5018b8c8770cab725c3bd21d69916c28b0a9e8506de8503b4d720000601b201b121cb210cbd06001a01b201c60100060a8d01c12be709860a80cbe9d79307ab8cf8959f03aaeecdf2b102808f9591b70186949195a93cfdc1fe8724cba7cbd10c998d999b09efc5ac8b09eaa094f903a5978ed903a3b5b1d301fcdad5cf4b000601c3019e9cc526a581ab16fccdcd0c84a8d30f000501c301a48b8b018c83d9018bb8d370eec325cfc121d69916c9a70aa1a906de8503b5e320000601c301c521cb210cc106001a01c301c10101000002010e02074402022b12070611000909fc01bb02000cc72bed098607aecfb6bfd903acbbb085d702818a839d810186d4bed29f3d9ae2a5b124dcee96b70c9efa87bd09f4a3bbcd09eefbdfcf03a6e193ef03a4fecac501fdd3f2a949000601b301c6d0e326b7b0ad1787d09b0c8a8bc50f000501b301a5d4cd018cc6ef018bfbc571a4d525e1c721d69916d4910aa69f1a000501b301b501000601b301e321cb200cc706001a01b301ba01020000010700810db902000cc92bef098607afe5cba39703acffd0e1b90281b2fda0ef0186e9f8bbf13da4c2b2bf24e2db84d90ca0f3d6f309f5edc0e309f0c4f8c103a7a4c0a103a5c1d2eb01fdfca6c753000601af01d48ced26bdc083178ba6b50c8c81eb0f000501af01a697e3018cdda1018c91eb71b6db25e7c921d69916d7df0aa7f106de8503b7fb20000501af013eed21cb200cc907001a01af01b8010200000db502000ccd2bf3098607b291f4ea9303ae889298fd028284f1a8cb018794ec8f953db882ccdb24eeb4e19d0ca4e6f5df09f981cb8f09f3d7aaa503a8ab998503a6c7e3b701fecd8f8301a0f1d8a754ef858126c9dfaf1792d2e90c8feeb706e9d5fd03a79e8f018d8a85018cbeb771dae725f3cd21d69916defb0aab9506de8503b9870189000601e5018121cb200ccd06001a01e501b401020000120904010103041418181204010117150103110301020101180000000401010102010101062901720909060102022b0613030102183a000a06cc010cd32bf9098607b5d4b394cd03afd4f4aca30282ffdfb4950187d599cc8b3dd5a2f48524fffbac830caad3e48109fddfdad109f8b2f4fb03a9f59e9b03a890fca901ffc6abdd7494ab934a000501a701dc8eb103000a01a701828702000601a701cd9b7290f92685d321d69916e9e50ab08b06de8503bad917000601a7019f21cb1f0cd306001a01a701ad01010000000cd52bfb098607b6eac7f88b03b0999588850283a8d9b8830187ead3b5dd3ddf8381932585e89aa50caccdb3b709ffa9dfe709f9fc8ded03aab8cacd03a8d484cf01ffeedffb74a6da9550000501aa01e29e8703000901aa01c4f28103000501aa018de3cd72a2ff268bd521d69916edb30ab1dd06de8503bb9f18000601aa01a921cb1f0cd506001a01aa01ab010100000da502000cdb2c81098607baad86a2c503b1e5f79bab0284a3c7c3cd0188ab80f2d33dfca3a8bd2597aee58b0cb2baa1d90a8487efa909fed7d8c303ac82cfe303aa9d9dc10280e7fcd574dde79b4b8ab1df26f4cd895b000901a101c7c1ef03000501a1018ea6e372d991269ddb21d69916f89d0ab6d306de8503bcf118000601a101c721cb1f0cdb06001a01a101a401000502cd010ce52c8b098603b4bb9ae6950285f0a9d6f3018996a282ed3ead83ea8325b4cf8cb50cbc9aaee70a8bfa89970a86c5d4fd03aed3addd03acecc6ff0282b281eb75b9d2a544000501ac01939bb703000901ac01cbf1d103000501ac018f96dd73b3af26bbe521d699178aa30abeed06de8503bfcf18000501ac013ff921cb1e0ce507001a01ac01990101000019180b200517011701240c010c120007019d010d8502000cf92c9f0986018aece4a3a13f8ec4ed8f25ef8fdb890ccfdac9830a9bdebcf30a96a1cdf103b3f4e9d103b28b99fb0285c68c9776f1a8b94b8ab1df27d0b89314bd81f70adcf4e905d4d19502f6b7910190f6d174e7eb26f7f921d69917aeaf0acfa106de8503c58b01eb8d7b9340dd21cb1c0cf90b990b930983038101e701a5694d372321150f0b07050301130d840102019600370101000100
      (by decide) ⟨779, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1427component_01Block71 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1427,1,true⟩,⟨1433,1,true⟩],1461,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1427component_01Block70 (.nil))
      29 2320 0x507ad01f902000bbf2ae5098621da9df89de5149cc594f8a30998cdfdf0ed06deecb1d2e1038899ffa5cf01eba99996c97ba1e2c2d73883dba9f921cf83ccaf0b9aabeee50988f8dbf509848ac3870382fdc9a70381ae96ad01e89892b169c593ff4db2dbbb239786d5158deab30b879fad0583a5c30381fcf50180d4a701808fad67d9bd22c8bf21d69914ded909b6d706f4f303929d01f1ab7b9339bb21cb230bbf019f001a01bc01f801000602fb01c92aef098621f7c7ffd4f314ae91ccccc509a0cde8d1ab06e4db99c497038aefa2f0b901ecf5fba9ef7c8d83d2f138b4bbebbf21eca3f3d90ba48bfbf30990eaf5e3098bf8bfc10385cea7a10383fdbfeb01e9e297c76aa0ff894df687ed23b5d58315a099b50b90eeeb0587d5a50384cce30181c4a10180feeb68b3db22e6c921d69914f0df09bef106faf50394fb01f2fd7b9339ed21cb230bc9019b001a01bf01e701000502f501e502000bcb2af1098621fdb6e7c6a914b1d48af6ff09a29acae4d106e5f1aea7d5038bb3c3cc9b01ed9ef5addd7ca2bdbcc338be9bf8cd21f290e1fb0ba685cba90992b4faf9098dc1d8b3038691d3d30384c0c89101ea8acbe56ab3ae8b4e83c3f723bbe4d915a3efcf0b92e5910588c59f03858ff90181dad30181959168c5e122eccb21d69914f4ad09c0c306fc8f0395c101f3a77b9339f721cb230bcb019f001a01b601e401020000000bcf2af5098614b8d987cbf309a5b48f8b9d06e89dd7eed1038cbc8583df01edf0e9b5b97ccdb18fe738d1dc92e921fdeabebf0ba9f8ea950995c985a50990d48a97038798acb70385c6d8dd01eadbb4a16ad88c8f4e9ebc8b23c8848515ab9c830b96d1dd058aa593038696a5018287b70181c1dd68e9ed22f8cf21d69914fbc909c3e706fec30396cd01f3fb7b933a8b21cb220bcf019c001a01b901dd0100050ad701db02000bd12af7098614bc9bc5f6ad09a780f19ec306e9b3ecd28f038d80a5dfc101ee99e3b9a77ce2eaf9b938dbbc9ff72283d7ace10babf2b9cb0997938abb09929da3890387dbd8e9038689e18301eb83e8bf6aeabb914eabf89523ce93db15aef29d0b98c883058b958d0386d9bb01829de90181d88368fbf322fed121d69914ff9709c5b906ffdd03979301f4a57b933a9521cb220bd10199001a01bd01da01020000010700810ed502000bd52afb098614c3a0c2cba109aa9ab5c58f06ebe096998b038e88e7978501eeebd7c1837d8ddeccdd38eefcba93228fb189a50bafe5d8b7099aa794e70995afd4ed0388e2b1cd03878ff1cf01ebd4d0fb6b8f99954ec6f0a923dab38715b69ed10b9cb4cf058cf5810387dfe70182cacd018284cf699fff238ad521d6991586b309c8dd07829103989f01f4f97b933aa921cb220bd501a3001a01d001d4010200001a05310417011518030e180208010e14000703a2010ecb02000bdb2b81098614cde7fdcacf09af80dbff8106efa2d4c3c5038fd5c9aaab01efe6c5cccd7dce8c89d3398c9ce1bd22a0f7d48b0bb5d2c6d9099f85a4a9099a8b9fc3038aacb6e30388d98ac101eccdedd555000501ba014eefa4c723ece28915c1a19f0ba297c110000501ba0189a9a901838de30182c7c169d691239cdb21d69915919d09cdd30785df0399f101f5f77b933ac721cb220bdb2c001a01ba01ca010200000eb902000be72b8d098614e2f6f3c9ab09b8cda8f2e506f6a7d198b90392ef8dd0f701f1dca1e3e17ecee783bf39c6ddb09122c484e9d70bc1aca39d09a8c1c3ad09a3c2b4ef038dc0c18f038bebbca501eec0a7895a000501e7014fc08d832491c08d15d7a6bb0baddda510000501e7018cbcad0184948f0183cda56ac2b523c0e721d69915a6f109d7bf078cfb039d9501f7f37b933b8321cb220be72c001a01e701b801020000030202030e0a180628021602180903030406120000001208012c01032b020219130510030402102c000a0692010bf32b99098614f885e9c88709c299f5e6c906fdaccdedad039688d1f7c301f3d1fdfaf57fcfc1fdab3a819dfee522e791ffa30bcd85ffe109b1fde2b109acf9ca9b0390d4cbbb038efdee8901f0b2e0bd51000601b80190f5bf24b69e9115edabd70bb9a3890f000501b8018fcfb101859abb0184d3896baed923e4f321d69915bcc509e1ab07949703a0b901f9ef7b933bbf21cb220bf32c001a01b801a701000501b8010bfb2ba1098615868fe2f1ef09c8ccfeb3e1078285a0fba5039899d4e6cb01f4f5e68aad0180a5a9a3f33aa89eb39d22fec5b8ab0bd4ecbdb909b8a5f78909b39eade30392e1fd8303918a8fa101f1d4b1b552000501b80150c6e5e724cedce915fc84bf0bc0fca110000501b80191dc890185f4830185aca16bf6f123fcfb21d69915cafd09e7f306de8503a2d120000501b8013be721cb220bfb07001a01b8019b01000504db010c872bad0986159b9ed8f0cb09d299cba7c507898a9dd099039bb3998d9701f6ebc2a1c10181a6849ddf3ae2df81f123a1d2cdf70be0c699fd09c1e2968d09bcd5c38f0395f687af03949cc18501f3c6eae952000601bb0197cea324f3baed169289db0bccc2850f000501bb0194ef8d0186faaf0186b2856ce39524a18721d69915e0d109f1df06de8503a5f520000601bb01a321cb220c8706001a01bb018b010100000e8302000c8d2bb3098615a5e693eff909d6fff1e1b7078cccdbfad3039cfffba0bd01f7e6b0ad8b0181e6b1dad53affffa99b23b39998dd0be6b3889f09c6c0a5cf09c1b18de50397c08cc50395e5d9f701f4c087c35b000601e801c082c12585e9ef169d8ca90bd2a4f70f000501e80196b8cf0187bdc50186f4f76d99a724b38d21d69915ebbb09f6d506de8503a7c720000601e801c121cb220c8d06001901e8010e82010200001701570402110a1701020a060301010210000000030406030102010117012f01543c10081603122d000a01bf010c912bb7098615aceb90c4ed09da99b68883078ef985c1cf039e88bcd88101f8b8a4b4e7018291a5adf93b93bfc3b723bef2f5a10beaa6a78b09c9d4affb09c4c3bfc90398c6e5a90396ebeac301f590efff01a0f1d8a751dafad52592899b16a4b8dd0bd691c306e9d5fd0397befb0187eaa90187a1c36dbdb324bf9121d69915f2d709f9f906de8503a8d301eb8d7b933cd521cb220c910b990b930983038101e701a5694d372321150f0b07050301130dfd010101b500330101000100
      (by decide) ⟨730, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1427component_01Block72 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1427,1,true⟩,⟨1433,2,true⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 253 0xe8d020100000e850800052201ff021c03020201180f0921080303012a030f0109010214170005019601f70100050601ed0100050601e70100050601dd0100050601d90100050601c90100050601c30100054e01bd0100053801030100050101050185012f315b03010159131809041a050dbb0f00052301bb021f02030f091829020202011810070109030502010201010118050db9020300000db52400052401af0216010118010f090f1d010101011701130203020a0b0216050200000dad1f00050601a501000506019b020100000d8702030503020101181106010413015418050201010101012904030c0b021c050d8502032a00450101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1427component_01Block73 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1427,1,true⟩,⟨1433,2,false⟩],1435,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1427component_01Block72 (.nil))
      29 214 0xfb30200050601a501000506019d010005060199020100000f8f020d08041419061613020203121e110203020112050f8d1e00051d01fb022103181813050b080201011909080711070112050ef91800053301e90100050601e70100050601df0100050601dd0100054001d7027717021206180b03050203131607110810050ed51600051f01cd0203020102030101012709125b18060202012b1a0514050ecb020300000ebb020100000ea9020d08062f02140805080201010101011813020c080202030118050200000e9d02014800370101000100
      (by decide) ⟨717, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1427component_01Block74 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1427,2,true⟩,⟨1433,1,true⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 217 0xe8d020100000e850800052001ff0203480a03020202010101011805130a070504121500057c01f70100050601ed0100050601e70100050601dd0100050601d90100050601c90100050601c30100053e01bd021504020117120205180d0406010c081c110812050dbb1800051b01bb0247010b0d04141101010203171915030110050db9020300000db51c00051a01af02773113050c09030b0d1b15010c050200000dad1500050601a501000506019b020100000d8702070204040101011304491843020249041019020214050d8502032200450101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1427component_01Block75 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1427,2,false⟩,⟨1433,1,false⟩],1435,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1427component_01Block74 (.nil))
      29 222 0xfb30200050601a501000506019d010005060199020100000f8f020a0102030103020117021107150201720401010b2515020218050f8d2400051b01fb0201030102035f193a0805010c3a2b060210050ef91600053b01e90100050601e70100050601df0100050601dd0100054801d7020402010118170117015e13050101181101060b060401010218050ed51e00051f01cd02040302011912220d041902120401010a0705020114050ecb020300000ebb020100000ea9020d04020201012c1b0d02040402012e011101070114050200000e9d02014400370101000100
      (by decide) ⟨717, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1427component_01Block76 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1427,1,false⟩],1433,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1427component_01Block69 (.cons fangEightIntervalAt1427component_01Block63 (.cons fangEightIntervalAt1427component_01Block57 (.cons fangEightIntervalAt1427component_01Block51 (.cons fangEightIntervalAt1427component_01Block50 (.cons fangEightIntervalAt1427component_01Block49 (.cons fangEightIntervalAt1427component_01Block75 (.cons fangEightIntervalAt1427component_01Block73 (.cons fangEightIntervalAt1427component_01Block71 (.nil))))))))))
      29 995 0xb9f2ac5098620fcb0fa878513e49dafd18308ff81dbbc8d06cc89e59b8102ffd5f3e9af01e699f8d8e978cac5a8b736e7d9d89920f1b5e88f0afb91f88508efd8899508eaf7b4e702fac8838702f8fd91cd01e391ced1679fa3df4bdb9a9b22b58bf514d387930ae8bacd04f5a6a302f9ca957dee877daacd65b8dd21e89f21d69914a4f9099cb706e1d30389bd01ec8b7b93389b21b9230b9f019b001a01bd01b101000504b101a302000ba72acd09862193ec99ccdd13f2a7a8faeb0985b4e489a506d0e2b8a8f90381e6f6d8b701e7bde0e8a179a0acceff378eda8cd12188e9a1970b82f8b5dd08f6809ded08f19c98af02fcd5b4cf02fb89b2e501e4b39fc967e8dfe74c918ac322cdcacd14e1dffb0af093e504f8e68b02fbd6ed7ec7cf7e83e56680f52280a721d69914b3b109a2ff06e6bb038bd501edb37b9338c321b9230ba7019d001a01ba01a201000504c9010bab2ad10986219fc9e9afc913f9aca5cfdf0988cea8aff106d38ee1eff50382efb88ffb01e88fd4effd79cba0a2a337a29aa6ed2194c2fddb0b86ebd4c908f994a89908f4aeca9302fddc8db302fc8fc3b101e5848885688dbdeb4cac82d722d9e9f914e98caf0af480b104fac5ff02fcdd997ef4b37eb0b166a581228cab21d69914bacd09a6a306e8ef038ce101ee877b9338d721cb230bab019a001a01ba019b01010000000bad2ad3098621a5b8d1a0ff13fceee3fa99098a9b8ac39706d4a4f6d3b30383b3d8ebdd01e8b8cef3eb79e0da8bf537abfab3fb219aafebfd0b88e5a3ff08fadeadaf08f5f7e38502fe9fb9e502fcd2cbd701e5acbca3689feced4cb9bee122dff9cf14ece2c90af5f6d704fbb5f902fda0af7f8ae57ec6d766b7872292ad21d69914be9b09a7f506ea89038da701eeb17b9338e121cb230bad01a0001a01d50197010100000f040101011505162e041728040202021016000701c2010f8d02000bb32ad9098621b78588f5a11487b69ef9c7098f81b0fd8906d7e7b4fded038580baff8301e9b3bcffb57aa187c8eb37c99adba521abf6b6e30b8ed292a108ffbcbcf108fad3addb02ffe9befb02fe9be4c901e6a5d8fd68d6f9f34ce1f2ff22f2a8d114f7e5970afbd9c904fe85e702fee9f17fcdfb7f89c966ed9922a4b321d69914c98509aceb06edd7038ef901efaf7b9338ff21cb230bb30b990b930983038101e701a5694d372321150f0b07050301130f8c010201bb00187a010eeb0200053a01d702190202032e180c03040105190c0c090202040701141700051801c7021937180d01030718060b0502090a050110050200000ec51900050601bf0100050601bb0100050601b50100050601ab01000506019b020100000e8902010900370101000100
      (by decide) ⟨716, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1427component_01Block77 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1427,1,true⟩,⟨1429,1,true⟩],1561,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 2318 0x3060202020101012b052a04011306061219120000000e051800050bc601141c2d022903051603100a000b0bdd019f2bc1098615bde3a8969709e1f2fafeb90794cbe2dcdd03a0d0feaa9301f9fdb299a50182f8c4fafb3bc2b6cf9523db8795f30bf3d7dcd109d1a0e5a109cfc3ede7039b8af78b039ac1a4cd01f6d3aded51000601b5019be4cf25afc58116b68fe70bdfb2f90f000501b5019a82a10188d68b0188bdcd6ebbdd24e99f21ca95168bf90a85b706dbd103acbd20000601b5019b21bf220c9f06001a01b501f1010005078701ed02000ca32bc5098609e58bacfbd50796f7a0fce903a1d98efec701facf88ff910183a3a9a48f3bd5efedc123e6dcdba70bf7c9c98d09d4b3df9d09d2d69fcb039c919fdf039bc7b59901f7a3f9b94f000601b501b6d39325bbdffd16bdb9cb0be39e950f000501b5019b889d018982df0188ea996edfe924f5a321ca951693950a88db06dbd103adc920000601b501af21bf210ca306001a01b501ec010005078701e302000cab2bcd098609ebbc90f68d079bce9dbd8103a3e9b0a7af01fbf2b6cae90183f8f1f6b73bfce2aa9923fe87e68f0bffada28509dad9d39509d8fb8393039e9df187039dd3d6b101f8c590d14f000501b20152ecb09b25d495f516cc8d930beaf4cd10000501b2019d94950189dc870189c3b16fa881258dab21ca9516a1cd0a8fa306dbd103afe120000601b201d721bf210cab06001a01b201e201000602eb01af2bd1098609eed4c2f3a9079df9dbdd8d03a4f1c0fbe301fcc48db0d50184a3d69fcb3c909bc8c52489ddabc30c839f8ec109ddeccd9109dc8db4f7039fa499db039ed9e6fd01f995dc9d4b000601b901879edf25e0b0f116d3b6f70beedfe90f000501b9019e9a91018a88db0189effd6fcc8d2599af21ca9516a8e90a92c706dbd103b0ed20000501b9013deb21bf210caf07001a01b901dd01010300070de901cd02000cbd2bdf098609f9e9f1e9cb07a691f5cdb703a8cdfba39901fee1fd958f0185b9b5afd13cd4a3f2df24b2c8deb90c90edca9309e8eef88309e78de39503a2faa88103a2afa18701fbafe4e74f000501b20153e5a1cd268b8fa316ed89950bfc978b10000501b201a1ef83018ba581018b8c8770cab725c3bd21ca9516c28b0a9e8506dbd103b4d720000601b201b121bf210cbd06001a01b201cc01000609f701c12be3098609fd82a3e6e707a8bdb3edc303a9d68bf7cd01ffb3d3fafb0185e499d8e53ce7dd918b24be9ea3ed0c94dfb6cf09ec81f1ff09eaa094f903a480d0d503a3b5b1d301fc80b0b34b000601b5018090912697aa9f16f4b2f90c8082a70f000501b501a2f4ff018bd1d5018bb8d370eec325cfc121ca9516c9a70aa1a906dbd103b5e320000601b501c521bf210cc106001a01b501c701000505f101c102000cc72be909860a81e6eee2d107abfed19dd503aba2a4f69b0280ae9693dd0186a4b096c33d84f2fecd24cfdecbfb0c9aca99a909f0dea8f909eefbdfcf03a5ca8dd303a4fecac501fcf9a1e54f000601af01a8b5f726a9d2d916ffb1cf0c85e3910f000501af01a4bdf9018c94d3018bfbc571a4d525e1c721ca9516d4910aa69f1a000501af01b501000601af01e321bf210cc706001a01af01c001000505e601bf02000cc92beb098607ad94b0addb03abe6ada0b50280d781c6d30186b9e2ab8d3d8ecfcde324d5c9aed50c9cc38fc709f2a7e5f709f0c4f8c103a68da1fd03a5c1d2eb01fda1c7cb49000601e601b5ed9926afe097178386c10c87d8df0f000501e601a580f7018caafd018c91eb71b6db25e7c921ca9516d7df0aa7f106dbd103b7fb20000501e6013eed21bf200cc907001a01e601be010200002c0600052001170118050e0101010101121a01030d04030103011a0000000402030101010118160812541f0a29020415122b000a0882010ccd2bef098607afbfeecde703aceebdf4e90281a8d8acbf0186e4c6d4a13da288ec8f24e19ef4890ca0b4fc8309f5badff309f3d7aaa503a793cad103a6c7e3b701fdf2939701a0b89aab54d0dbdd26bbfb93178ab0a50c8bc3fb06e79de903a686f3018cd7d1018cbeb771dae725f3cd21ca9516defb0aab9506dbd103b9870180000601a7018121bf200ccd06001a01a701b901010000000cd32bf5098607b3818bfdf903aebad6f3b70282a39ac5a10187a4dd91ff3dbf9ed9d124f2df9c970ca69fdedd09fa9796ed09f8b2f4fb03a8dd87cf03a890fca901feeb84c973eaeae750000501aa01cea3cd03000a01aa01858b02000601aa019acf7290f92685d321ca9516e9e50ab08b06dbd103bad917000601aa019f21bf1f0cd306001a01aa01b301000503f501b102000cd52bf7098607b496eb8dff03aefedf9dd10282cc85f8970187ba8fa6c93dc8fba8e724f8c9fef10ca898d4fb09fbe0d3eb09f9fc8ded03a9a09bf903a8d484cf01ff93aaaf73fd93a14d000501aa01d4b18b03000901aa01c2f4dd03000601aa01b0f972a2ff268bd521ca9516edb30ab1dd06dbd103bb9f17000601aa01a921bf1f0cd506001a01aa01b0010200000dab02000cdb2bfd098607b7d888be9103b0caf89c9f0283c6c890f90187faa5e4a73de69196a9258a8aa6ff0cae83b7d50a80bd8ae509fed7d8c303aae9d8f703aa9d9dc102808c9be174b48ccf4aefc88326e6d9c55b000901a101c5c3d303000501a1018df3f772d991269ddb21ca9516f89d0ab6d306dbd103bcf118000601a101c721bf1f0cdb06001a01a101aa01020000000ce52c87098603b39fa1efa1028592e18fc70188e5a0cb993e96e0a29725a7a094c10cb7e086eb0a88acbbdb0a86c5d4fd03adb9bec903acecc6ff0281d5d8df758fd6f14a0005019801859cfb030009019801c9f1ed0300050198018ee3c973b3af26bbe521ca95178aa30abeed06dbd103bfcf1800050198013ff921bf1e0ce507001a0198019f010100000d8b02000cf92c9b0986018abb9698fd3ef7feb9f325e1cbefc50ccb99a5970a988b9dc70a96a1cdf103b2d989ed03b28b99fb0284e8d2db76c6ebb54aefc88327c2a3e714b5d9bb0ad98aa505d2cea102f5b1ad0190c2ed74e7eb26f7f921ca9517aeaf0acfa106dbd103c58b01eab97ae740dd21bf1c0cf90b950b930983038101e701a5694d372321150f0b07050301130d8a01020000010700810d85020d032611040212010b0203110c050d83020301b600390101000100
      (by decide) ⟨780, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1427component_01Block78 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1427,1,true⟩,⟨1429,1,true⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1427component_01Block77 (.nil))
      27 2213 0x511b7010bcb2aed098621f1a4e5a5e514aaafd6b0a3099ef2e1b8ed06e3bac7bae1038aa6a0bdcf01ecca93bec97bf68a9ad738aa84d1f921e682e4af0ba280f6e5098f92e3f5098dc1d8b3038586a1a70384c0c89101e9b6fab16a8dabff4de7d3bb23af8ed5159ca2b30b8ee7ad0586ddc3038484f50181aca70181959168c5e122eccb21ca9514f4ad09c0c306fc8f0395c101f3a77ae739f721bf230bcb019c001a01bf01eb01000509bb01e502000bcf2af1098621fcfe9cc6a114b1b29190c709a28b93b68906e5e685daed038baeb1928301ed9beaa4b57ca0eec3eb38bdbdf0a521f1d8a9e30ba5f2e3a10992a5ddf10990d48a9703868cc9fb0385c6d8dd01ea87c5fd6ab1fcf34e82c1ff23bba9d115a3cc970b92d2c90588bce703858af10181d8fb0181c1dd68e9ed22f8cf21ca9514fbc909c3e706fec30396cd01f3fb7ae73a8b21bf230bcf019f001a01e801e40102000037110223040201010201011915020e0202020204140000001b01030302110718181007012a060f0a102e000b03a501d12af3098614b4f3aec0d909a3d7acb4d706e6fbe4eaf3038bf2b9bc9d01edc4d5d7ab7cb6a0d8b538c79abfbb21f7c38cbd0ba7ebd9bf0993ef9aef09929da3890386cfdea5038689e18301eaafebe36ac4a5ad4e8ff9a123c1b78f15a7a1890b94c8970589acb90385cdef0181efa50181d88368fbf322fed121ca9514ff9709c5b906ffdd03979301f4a57ae73a9521bf220bd10195001a01b601e101000603a601d52af7098614bbf5e9a0fd09a6efdeb1f306e9a7a38aff038cfaca90d101ee96acbd977ce18581c938dad3dde7228398d1f10babddc5fb09978294eb0995afd4ed0387d686f903878ff1cf01eb80b7af6ae8f6a14eaae7e523cdd28b15aecaed0b98b3b3058b8bdd0386d3eb01829bf9018284cf699fff238ad521ca951586b309c8dd07829103989f01f4f97ae73aa921bf220bd50195001a01f001db01000507d001061b1818120301012703040101010c01050202010216000000020302040203030119019e010404014d0a15080401142f000a07cb010bdb2afd098614c6b9c1b1b309abd4a9addd06ece8c0bb91038ec6e38f9f01ef90eed5f97da19bbfa738f7e9cba92294d8f9ff0bb1c8a8d5099bdecbe5099a8b9fc303899fc3f70388d98ac101ebf9a8e151000501b7014ed38dcb23dffac515b9c9c30b9e949d10000501b701889ce50182def70182c7c169d691239cdb21ca9515919d09cdd30785df0399f101f5f77ae73ac721bf220bdb2c001a01b701d101000601b701e72b89098614dbc0f1d29f09b59dbfa5b106f3eafb9bb50391df958cbb01f185f387bd7ea1c8bae339b295a6ad22b7d9ca9b0bbd9dee8909a597b9d909a3c2b4ef038cb2bdf3038bebbca501edeb8bc550000601b701a3d9972484cbb915cfc6ef0ba9d5f10f000501b7018baed90183e4f30183cda56ac2b523c0e721ca9515a6f109d7bf078cfb039d9501f7f37ae73b8321bf220be72c001a01b701bf0100050695010bf32b95098614f0c8a1f38b09bee6d59d8506faedb5fbd90394f7c789d701f2faf7b9817fa1f5b69f39ecc181b122dada9ab70bc8f3b3bd09aed0a7cd09acf9ca9b038fc5b7ef038efdee8901efdceea951000501ba014ff4a4e324a99cad15e5c49b0bb597c510000501ba018ec0cd0184eaef0184d3896baed923e4f321ca9515bcc509e1ab07949703a0b901f9ef7ae73bbf21bf220bf32c001a01ba01ad010100000ea302000bfb2b9d098614fecd97b3d309c597b997bd06ffc4b2bbf1039787e8b2bf01f49ea584d97ff7be88c73a93b3be8922f285a59f0bd0d78cb509b4f69bc509b39eade30391d2899703918a8fa101f0fe85c15a000601b801aa81eb24c1d2a515f497e30bbcedfd0f000501b80190ccc50185c4970185aca16bf6f123fcfb21ca9515cafd09e7f306dbd103a2d120000501b8013be721bf220bfb07001a01b801a201020000000c872ba909861593d4c7d4bf09cee0cf8f910786c6ed9c95039aa09aafdb01f693a9b69d0180f7eb84833acddf998d239585f5bb0bdcacd1e909beaf89b909bcd5c38f0394e5839303949cc18501f2efe8a558000501ec0150facdb724e6a399168a958f0bc8afd110000501ec0193deb90186ca930186b2856ce39524a18721ca9515e0d109f1df06dbd103a5f520000601ec01a321bf220c8706001a01ec01910101000011020202010101180f210b06040201181502010c0504020218000000031401131b010f01091719180c0d0e30000a04db010c8d2baf0986159e989fe4f509d3c59a8afb078a888acca7039becb3aea901f78debceff0181b881c1e13aeaf586cf23a6c69dc90be297b4c309c38bc0b309c1b18de50396aec0910395e5d9f701f3e8d9d752000601b801a2f39d24f8cbd3169593e50bce90bb0f000501b80195a7b301878d910186f4f76d99a724b38d21ca9515ebbb09f6d506dbd103a7c720000601b801c121bf220c8d06001a01b80189010005039c010c912bb3098615a59adac59909d6ddcc8897078cb3c8ecb3039cf4c482dd01f7dfc2b4eb0181e2e5eaf53afeaea4fb23b29be2fd0be689a0ff09c69ebaaf09c4c3bfc90397b4e8e50396ebeac301f4b9a5a352000601e401bde1e12584e6cf169cbdc90bd1fbd70f000501e40196adaf0187b9e50187a1c36dbdb324bf9121ca9515f2d709f9f906dbd103a8d320000601e401d521bf220c9106001901e4010e8301010000060f1b01182a0401010612250b010e000000121f1002010202330a0406030c25000701c301010700810000000c972bb9098615afdeb2d5cf09dbc2978481078ff4e69cc5039ec0dd81ab01f8da84cdcd0182a2fca8d33b9bc492bd23c3dc8b8b0bebf483d909cafaf1a909c99f8a9f0398fea5e30398b583b501f5b296d501a0b89aab51e687c725978f8916a7bc9f0bd7dcc106e79de90397f6a90187fce30187e4b56df3c524d19721ca9515fdc109feef06dbd103aaa501eab97ae73cf321bf220c970b950b930983038101e701a5694d372321150f0b07050301130dfb010101bc002d0101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1427component_01Block79 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1427,1,true⟩,⟨1429,2,true⟩],1545,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 196 0xe8b020303150201301701170118020708020203011500053e010e850200053e01fd02100d071817191402010b00051d010705040405010101160900051a01f3021719022c1502020201210801030309040408121500054201ed0100050601e30100050601df0100050601cd0100050601c90100050601c30100050601bf0100051e01bb021d06010413012a0f06010135020d010b10050200000db51900050601b30100050601ab0100050601a101000506018b020100000d8502010900450101000100
      (by decide) ⟨772, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1427component_01Block80 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1427,1,true⟩,⟨1429,2,false⟩],1431,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1427component_01Block79 (.nil))
      33 190 0xfc70200050601bb0100050601ab0100050601a50100052701a1020802024113020602020101180111020203120102020216050f9f020300000f97020100000f812800050601f10100050601ed0100050601e70100051c01e30211020217460202010128080d0b010e1100053401dd0100053401d302020005060103010101010102024d040a000607015302010502010201025a060c180108020226050200000ec11800050601af0100050601a3020100000e93020109003f0101000100
      (by decide) ⟨715, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1427component_01Block81 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1427,2,true⟩,⟨1429,1,true⟩],1545,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 194 0xe8b021a06170d0c18170122100e020302010110050200000e851a00053c01fd020e07051a23070204182e010109100e1100052001f30201020101010101240c18015e130102020101182107050202181b00054401ed0100050601e30100050601df0100050601cd0100050601c90100050601c30100050601bf0100052001bb021204030b25230204061618020a080401010212050200000db51b00050601b30100050601ab0100050601a101000506018b020100000d8502010900450101000100
      (by decide) ⟨772, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1427component_01Block82 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1427,2,false⟩,⟨1429,1,false⟩],1431,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1427component_01Block81 (.nil))
      33 173 0xfc70200050601bb0100050601ab0100050601a50100052701a1020f0401031b3d03010302010122070303010f0202020416050f9f020300000f97020100000f812800050601f10100050601ed0100050601e70100052201e3020505010118440201010a0e120609070103020102141700051c01dd0100051c01d302042632040105011812040b0c03010e050200000ec11700050601af0100050601a3020100000e93020109003f0101000100
      (by decide) ⟨715, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1427component_01Block83 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1427,1,false⟩],1429,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1427component_01Block76 (.cons fangEightIntervalAt1427component_01Block82 (.cons fangEightIntervalAt1427component_01Block80 (.cons fangEightIntervalAt1427component_01Block78 (.nil)))))
      20 3037 0xfc50216021a06100d03100a0501080201020410050fc3020b14021f01020e0a080707010c050fbb021e060e02100b02031901060235000603a90112050fb5021a0e0a0f01060804010101101108050410050f9f0213020102020806100a110202030c1b01060112050f9d0213021102021c0c0303021b030805030110050f8d02030310020c02100d02010905020d1055000504e9010f8b02021d060e040d01020806100906020e050ef9022a0414270709020203010a050ef3020402050c1a084209032b07010c050eed0201012050090104010112080402020d0210050ee102020201034f00060ae10102010005088f01170100050601370201030102021b2e12020522050ed702501a040c0609020215070502020d1f00057101d502110d031d030801030201160405010604070112050ed1021402011e050e09040216040303010d0410050ecf0202011002020d010904012229020203100d030901030416050ecb0201010a11041b040101110e020805020210050ec502090502090720290601190907046b00062a01b70202010a05131008000709ae010a250210050ea702020e030d12430705011a09130005098a0110050e9f022d030e02101504040309070b020307040216000501ad010e93021f16040107000609cd010e09010806040107000505f3010e890202030a080d0a04480404031f010f010110050dfd020a1900053301020e030d02014e0101200904030114050dfb020c01010d1c04024c0201021010020601070112050df702050301012e0005059201010f034f0e020110021704020216050df102150319170517000607af01030b1002010806000505c70116050ddf02120102100310020e0203040601100e0a0502010114050dd9020e0110010d1503040401010f0b180e050dd302080402121f02030204071d0602040101020412050dcd021d1c0512205f0a1004040a050dc502043c0739010a0a02201907010c050dbb0217040201016d0005028a010301000605ef010e02050402020307000507f601041e050db90201030d06090601020745110120080502010112050dad021c0201011002080501020b03032a00051a0103200804020500064f01a3020c0203120b030d060a000501c501050d010f0b060114050da1020d161904032d030e010119071f1f0209060212050d9d024b02030a061010020102040401010109100601080104390006069f010d8502131012010202010a000805fe0112070403000506e5010418050d830201260904024a0501011907080106010110050cff020d02030b0310120102040501010f010f01032d000502ba010602d801f9020d310c02010109060a07030a03010e050ce502030b0201100e02100a0202010a0c04070726000504c70116050cdb04000502d4010504d7014911141002090910050cd5020309020f000504d901100d030a04000502dd011e0205040816050cd302051b0d031d1310040b020a050ccd021107100a05030c0207040201010127042900052e01c9021105011f0f02010704020c070b020308080112050cc702070f010d03090442060404021a070209020412050cc10211373200051c010901050a0202010106040812050cbd020904020109171008040201010f010e0101030204060216050caf2a00052f0102010d02010906010f013015040402010a080e0807021a050cab021b000502c7010d050c2f130201020301020b00060393010ca3021104000601c00109061e02110b02030209000602c001020418050c9f0204010201010c000601a0010201302d0101010d030910020202021a050c970214000502fd010d12010300057b0102290810050c9102040412010f010d01024b0201010a072110050c8d0202020202130f01095401010b0f060109050312050c870207100d02110905010a060105040702030345000702980118050bfb02050005029e0110010915010138130202010d050e0b020416050bf3020b030101011a07090502072100066201100d10030116050be70204040201101d3b11040101200109040410050bdb020204030201010f3e25090202010d031818050406010116050bd5020f0202022f09040302010e0c050103010204070114050bd15200050901100d02160400072101090709070705000506a801010100052101cf02090202020e021115020b000623010f0604040305030108000515011c050bcb02090600050b010d1c06010502020700062f01150404020908011a050bc9020405011a07093f110401010a06010f0c0201010214050bbf0220040c0c022a0007010101100e010101080700071d011a050bb3020202120a17050403010101110902020302010202011a0006059001021c050bad0211020202100a1c0202020201010a040c0412010114050bab02090420020113020406011d02010302040202020214050ba702060a07101f0109020202010f411b020410050b9f02019300000fb902000b9f2ac1098620f0cd85c0d113dd94d08d9708fbe6bbd7b906c9dc9ad9dd02fecce99d9301e5c7d8dea5789fbad5fb36d48f849520e5d5e8f30af79ccdd108ecc2a6a108eaf7b4e702f9c0e28b02f8fd91cd01e2c0baed66fab2834bc093cf22a8e68114cbd6e70ae4cbf904f3c5b702f8c3a17dc18b7daacd65b8dd21e89f21ca9514a4f9099cb706e1d30389bd01ec8b7ae7389b21b9230b9f01ef001a01ba01b8010006069301a72ac909862187fff481c913eb99c5cddf0982979fd1f106ceb39799f50380dd8ac5fb01e6eb86a9fd78f583a8a336fb81c0ed20fd80f3db0aff80a6c908f2e89a9908f19c98af02fbcdb3b302fb89b2e501e3e1d28567c3d3eb4bf5f0d722c19bf914daaaaf0aeca2b104f783ff02facf997e9ab37e83e56680f52280a721ca9514b3b109a2ff06e6bb038bd501edb37ae738c321bf230ba70199001a01bd01a9010100000fa302000bab2acd09862193d9aba28513f29c80ae830985afd1cf8d06d0ded5ba810381e59b9aaf01e7bcdd8fe9799fe7d1b7378ebadf992188d6b98f0b82f2938508f5fb949508f4aeca9302fcd3dc8702fc8fc3b101e4b29dd167e8a4df4c90df9b22cdb6f514e1d4930af08dcd04f8e3a302fbd5957ec7877eb0b166a581228cab21ca9514bacd09a6a306e8ef038ce101ee877ae738d721bf230bab01a3001a01df01a201020000010301010301010102010101011646055b03150201322c0102021a20000705fa010f9f02000bad2acf09862199c686f2a313f5dd9dde950986fbeacddb06d1f4b4ca870382a9a3c4c901e7e5c8c2df79b599e681379897aeaf218ec19be90b84eb89a308f7c4d19308f5f7e38502fd96f0b102fcd2cbd701e4dac3b767facd994c9e96bd22d3c4b314e5a9850af2839b04f9d2f502fc98937eddb17ec6d766b7872292ad21ca9514be9b09a7f506ea89038da701eeb17ae738e121bf230bad019e001a01bd019e010200000f9502000bb32ad5098621ab8c99e2fd1480a0f5eecb098be0b5c9c506d5b5d1fa990383f5bcc39701e8e08adbc179f5b0a3df37b5ad9bf121a081c3f70b8ad5ebfd08fca1888d08fad3addb02fee0adaf02fe9be4c901e5d3b4e968b1c6c74cc6bca322e5eced14f0a7db0af7e48504fca1eb02fde18d7fa0af7f89c966ed9922a4b321ca9514c98509aceb06edd7038ef901efaf7ae738ff21bf230bb301a3001901bc010f9402000502fb010bbf2ae1098621ce98bfc4b11495a8a68fb70995a9cbc19906dcb88cdabd03878deec0b301ead58f8d857af5dd9f9b37efd8f6f521c38294930b96abb1b10985d9f68109848ac3870381f3a7ab0381ae96ad01e7c597cd699fb9a34d9787ef238abde11586a5870b83a5d90581bfd70380f3810180a6ab01808fad67d9bd22c8bf21ca9514ded909b6d706f4f303929d01f1ab7ae739bb21bf230bbf019c001a01bf01ff010100000eef02000bc92aeb098621ebb889d5c714a6eeb98091099da6c8ba9f06e2a4e8aadb0389e29893b501eca1a88bd37be0d8868d38a0a882e321e09881d50ba08880c7098dc9a6f7098bf8bfc10384c38cfd0383fdbfeb01e98ed4cb69fb83c54dda9c9923a981971598cdc10b8cf1df0585edf10383c1f7018195fd0180feeb68b3db22e6c921ca9514f0df09bef106faf50394fb01f2fd7ae739ed21bf230bc90b950b930983038101e701a5694d372321150f0b07050301130eee010201c200270101000100
      (by decide) ⟨714, rfl⟩ (by decide +kernel)
end

theorem fangEightIntervalAt1427component_01_closed : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1427,1,false⟩],1429,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  fangEightIntervalAt1427component_01Block83

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H3_R1_H3_R1.H3 := by
  change rawFangClosedBelow [(3, 1, true), (5, 1, true), (7, 1, true), (11, 1, true), (1427, 1, false)] 1429 3 (10 ^ 21)
  exact box_closedBelow_iff_raw.mp fangEightIntervalAt1427component_01_closed
