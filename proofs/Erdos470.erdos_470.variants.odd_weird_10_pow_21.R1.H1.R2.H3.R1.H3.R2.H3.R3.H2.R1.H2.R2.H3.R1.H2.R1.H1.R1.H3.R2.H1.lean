import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H3_R2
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
  private theorem rankEight1155Head1259component_10Block0 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,true⟩,⟨1297,1,true⟩],1811,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      27 2120 0x109302000e932b89098613f0e8acfce70984ddfd95e906d0a2e4a9cd0381c9ff87a301e7acb2d1957997a0cf8b378ac981852186abe7830b828ecd810a8dd0e6c909e7ddb7d303af9af7c303a2c9e7f101b8e6fcaf75cd94fb3dccfee55d000501af01e6b9ed03000d01af018faec363d59b2ac7931ebd9112a4d70bcdcb120007079101d4010007079101210e9303001a01af019201020000108302000e9f2b950986098cb387fbcd06d5f29fb8c103849182d3ef01e8f0ceb2a979fe84bef737b9a4f9d921a2afe2cf0b8bbacbc50a9699ffad09f086bddf03b288d58f03a5ace9f501ba83dbab76b0f4a73c98d8a35c000501af01f4d9e103000e01af01a88f63d59b2aeb9f1ebd9112adfb0bd7b7068fa902e2d301d5d11a000801af019f01001901af0110820200050a8701f902000ea72b9d09860991c18f94e506d9d1f1c2b90385eb8586f701e9f3b69de17ac2c789bf37d8b7ca9121b587dfd70b91d7f59d0a9bf5bac509f5ccc1e703b3fcbe9703a799c0cd01baec9ad376f3b3ef3cbac08b1ba0a6b110fe99d95e000d01ac0190f99763d59b2b83a71ebd9112b8a30bddff0692e102e2d301d6c91b000801ac01a701001a01ac01f80100060e9701b72bad0986099bdd9dc79506e19195d6a903899f89ed8701ebf985f4d17bcbcc9ecf3896dceb8121dab7d9e70b9e92c8cd0aa7acb0f50a80d8c9f703b7e490a703aaf2edfd01bcbd99a377f8b2ff3cfe8fdb52000501af019199c903000d01af01929ba763d59b2bb3b71ebd9112ccf30beb8f0699d102e2d301d8b91b000801af01b701001a01af01e50100050aa501d502000ec52bbb098609a4d5ea939f06e7d8c5a7db038c9cce86b501edddfbd0d37cc3c0e18d38cd9db7e321fb91d4d50ba985f1c70ab1acb8bf0a8ab3918503bb8ee89503ae9185d701bdf4888978ece29d3db9a5b156000501d801a1e9bb03000e01d801a99563d59b2bddc51ebd9112def90bf6cd069fd314000501d8018b01000601d801200ec503001a01d801d401020000180d062d1701010101052e0e07010e00000002181201010307270101191008040f040101122a000501010604a4010000000ecb2bc1098606eac0a2ef95038dc08fecdb01eec089c19d7cf6f2d98338e4cbb48d228993d2bb0baddbf0e90ab5d184f10a8ec7d48b03bcc5d6fb03afc2c6d901bec2b7c7799ed1f33dd2d34f000608c101a8f9b503000d01d20193e5fb63d59b2befcb1ebd9112e6d70bfbc312000701d201dae502000801d201cb01001a01d201cd01000502f8010a09091201161a0430010f08020e0000000102010201131674221a16020c0a01021022000b05cc01cf2bc5098606ecb08bf491038ead91869f01ef81bdb6f97d9993fea738f494dca92292bfd0ff0bb0eac5d50ab8bee2bd0a91aad68f03bdbfcbbf03b0b8f28501bef6d79b79bff1d73de3c7934c000501a601add9b103000e01a6018ebf63d59b2bfbcf1ebd9112ebeb0bfee711000801a601a101000801a601cf01001a01a601c901000509ad010ed12bc7098606eda880b6cf038ee3d1d38101efa297b1e77daaa4d0f938fbf9b0b7229795d0a10bb2b1f08b0ab9f5d1a30a92dc979103bdfcc5e103b0f487db01bf90e78579d0c1c93dec818d4d000501ad01b089af03000e01ad01a2e163d59b2c81d11ebd9112eeb50c80b911000801ad01bf01000801ad01d101001a01ad01c701010000010700810fc302000ed52bcb098606ef97e9bbcb038fd0d2ecc501efe3cba7c37dccc5f69d398bc2d8d322a0c1cee50bb5c0c4f70abce3aeef0a95bf999503bef6baa503b1eab38701bfc586d979f1e1ad3dfcf5815a000501a901b4e9ab03000e01a901cba563d59b2c8dd51ebd9112f3c90c83dd11000701a901dbfb02000801a901d501001a01a901c2010005049c01c102000ed72bcd098606f08fddfe8903908793b9a701f084a5a2b17dddd6c8ef3993a7ace122a597ce870bb787efad0abe9a9dd50a96f0da9703bfb3b4c703b2a5c8dd01bfdf96c37a82b19f3e85aefb50000501d001b799a903000d01d00194dfc763d59b2c93d71ebd9112f6930c85af12000701d001dc9902000801d001d701001a01d001c0010200001f181a02012b030101180a0d0117010110000000040b1412181502300b0707010c26000a058e010ee12bd7098606f4e7a4cabf039297d6b99101f1a7e788d77eb3a9e68939ba9ed1a722bcc5cab10bbeecc3bb0ac5acc7d30a9de89fa103c1e497f103b4cdb58b01c0e1e5d57ad5c0d93eafd0dd4d000501a301c3899f03000d01a30195c4f163d59b2cb1e11ebd911383850c8dc912000701a301ddaf02000601a3011f0ee103001a01a301b5010100000fa902000eed2be309860394deda85dd01f2ec82e9eb7f9a8dd5f539e8fac9fb22d8c9c5fd0bc898c1ff0acdf5e0b734000601a301c4d1f5bd04000601a301c1fec4d177eaa6a708000901a301d1a99303000e01a301bebd63d59b2cd5ed1ebd911392c10c97b511000701a301dee302000801a301ed01001a01a301a8010200000fa302000ef32be909860396829bec8301f3ce90dab57fcdbfcdeb3a80a8c6a522e6cbc3e30bcceec1a10ad29aace9340006019b01c688e4a3040006019b01c2ccf48f789adaf9080009019b01968cff03000d019b0196fba363d59b2ce7f31ebd91139a9f0c9cab120007019b01dfbd020006019b011e0ef303001a019b01a201020000000ef92bef098601f4b09ecaff018080f1c5e13a97d6c2cf22f4cdc1c90bd1c4c0c30ad6bef99b0783a9f2d103c7bfd38902abe3a69b01c39ba3cd78cb8fcb3bfaa19f1ba0a6b1119d829d08c8a9a903f2aa8702aaffd10197b88963d59b2cf9f91ebd9113a1fd0ca1a1068c9d02e2d301e0976fbb32d51eb31d0ef90a9109eb0983038101e701a5694d372321150f0b07050301130f9b0101019e00330101000100
      (by decide) ⟨905, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_10Block1 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,true⟩,⟨1297,1,true⟩],1669,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_10Block0 (.nil))
      32 2465 0x11f102000d8529fb09861ec4e5e19e8712a9a3baabd108aa84bdb6df068de193b99b02e3ac94bcf501d59abfbe936fd782e3cd32e1deada31ebad29b950a93c6898709a899abff0985a2afc5038db38ed50381e0e59701eeb8a2b30180bceb5f00051087012388e6a504000801bb010594cea904000501bb01848fd575d48f279c851ebd9117c4830f000701b801aea502000b068d018501001a01b801f00102000011c502000d9d2a9309861efd80b0b38f12cb809d858908b9aed382a706998089d78302e8ba9bd68d01d8a2f780bb71a4cac3a533bf969ecb1ef2da92ad0aa69e868f09b9abddc70995f4bbdd03938ec9ed0387a6e99f01eae48bf96df8abb564000504d201c593ff03001201e50182ed58e0c127e49d17efab0b000701e501b4bd02000b01e5019d01001a01e501c401020000051417011007014827080118180301120201120000000d08540404191d0d010202020c280005010106079e010000000da12a9709861f86afbdcbfb12d0cfd893fd08bbf5d6cef3069aeff2dbff02e9a79cefd101d8e4aaf69771c6ebe8c933cedfc6e71efc8690f10aa9acdafb09bc99bb930998d7bde1039488beb103889d94cb55000601b80199cb9903001a01b801abb158e0c127f0a117f6c70b000701b801b5c102000b01b801a101001a01b801bd01000504a801bb02000da32a9909861f8b878498b112d3b7b5dbb708bd9998b599069be7e79ebd02e9ddddbcb301d98584f18571d7fcbb9b33d6c49af51f80dc90930aaaf485b109bdd0a9f9099a88fee30394c5b8d30388d8aaa155000502ed016eaa9b8b04001902ed0186bfd358e0c127f6a317fa950cd6f7068c9d03b68315000b05e401a301001a01b801ba01000605e401ad2aa309861fa2bce596bf12e1be89c0d908c3cae1b4d706a0bfadeaf302ebeea0bc9d01daa8c6d7ab72adcfd8b533fdbbbfbb1f988a8cbd0ab2d8d9bf09c4e2d3f709a180c3ed0396f69bfd038b8096cf01ed808dc96efdaac53bfaa19f21edddaf62001101b80187a4fd63d59b2894ad09000601b8010af9f503001101b801ad01001a01b801a90100050fd0010db92aaf09861fbeca8ce18312f2acbaedb508cb9fec9abb06a68ee8f9e702eeb5a488e901dbece2b8bf7394b3c8a134ac97b88f1fb48e88890abc84d88309cdabecdb09a9a9c9f90399e3f9c9038de398d352000601bb01e189f103001a01bb019ec963d59b28b8b908000701bb0183e102001101bb01b901001a01bb019501010000119302000dbb2ab109861fc3a1d3adb912f59498b4ef08ccc3ae80e106a786ddbca502eeebe4d5cb01dc8dbcb3ad73a5c49af334b3fc8c9d1fb8e487ab0abdcc82b909cee2dbc109aadb8afb039aa0f3eb038e9eaea95b000501b9016ff1d9e304001901b90188b2eb63d59b28bebb09000701b90185b302000f01b901220dbb03001a01b90192010008078701118302000dc52abb098613839aec9a9108d2f4f7809f06abdea488db02f0fca7d5b501ddb0fe99d373fb97b88d34daf3b0e31fd09283d50ac5b0d6c709d5f585bf09b1d2d085039cd1d7950390c69ad750000501b20170c4e99d04001a01b201989563d59b28dcc508000701b2018dcd02001101b201c501001901b201118202000602e701cd2ac30986138eb9e2b7f908d882fe99b706afbdf692d302f2d6aa88bd01deb3e6858b74bfda82d534fa86819b1fe2ea80dd0acbce809f09dbd0c0d709b798d48d039ec5c09d0392b2f1af4b000601b50187a8e503001901b50189e99d63d59b28f4cd09000701b501949502001101b501cd01001a01b501f501000502e701ed02000dd32ac909861396f0fb8ea708dbedc3cca906b2a5d3da8d02f3f9ebeee301df95f3f5d574f38bfacb3591b3fdc51ff0ebfec30ad0a3ffc109dff58d8909bbad9793039ffcaf830393e4b2b14f000601b201b998bb03001a01b201a68363d59b2986d308000701b201998b02001101b201d301001a01b201ec01000604a001d92acf0986139fa893e4d508dfd888ff9b06b58db1a1c702f59dadd58901dff881e69f75a6bdf2c135a8e1f9ef1ffeedfca90ad4f9fee309e499d9bb09bfc1da9903a1b39de9039595f3b34b000501b50171eb889104001901b5018ae2e963d59b2998d909000701b5019e8102001101b501d901001a01b501e30101000010db02000ddf2ad5098613a7dfacbb8308e3c2ceb28d06b7f58ee98102f6c0efbbaf01e0da8fd6e975d9efeab735c08ff699208ceffa8f0ad9cffe8509e8bea5ed09c3d69d9f03a2ea8ccf0396c7b4b501b3eee3dd729cf7e73bfaa19f62000501b901acfdb703000d01b9018b9fcf63d59b29aadf09000701b901a2f702001101b901df01001a01b901da010203000702eb01c102000df12ae7098613c184f6be8d08ef829ecae306c0aca7bfaf02faabb4eea101e380b9a8c776f485d299368699eb9720b6f5f3c10ae7d1fbeb09f5ac8b8309d093e6b103a78ed981039adbf7bb01b5aaefa573b2c6e93cb8fab75c000501b201be8a8f03000d01b2018cd68163d59b29e0f109000701b201b1d902001101b201f101001a01b201c001000602eb01f72aed098613c9bc8f94bb08f2ece3fdd506c3948586e902fbcef6d4c701e3e2c7999177a7b7ca8f369dc7e7c120c4f7f1a70aeca7fb8d09f9d0d7b509d4a8a9b703a8c5c7e7039c8db8bd01b5f99ee373e4b6bf3cd38aa158000501b901c59a8903000e01b90192e763d59b29f2f708000701b901b6cf02001101b901f701001a01b901b7010100000107008110b302000dfb2af1098613cf8bcaa3af08f5b3e7caa106c583ee8be502fcbbf7ee8b01e4a3fb8eed77c9d8efb336ad918fdd20cea3efeb0aefb6cff909fcbeb58109d78babbb03a9bfbcab039d83e3e901b6adbeb77485d6a33ce4bfbd66000501b201c9fa8503000e01b201bbab63d59b29fefb08000701b201b9f302001101b201fb01001a01b201b201020000000dfd2af3098613d1f3a7eae908f6d7a9b0c706c5fbe2cea302fcf2b8baed01e4c4d589db77dae9c28536b4f5e3eb20d2f9ef8d0af0fdfaaf09fdf5a3e709d8bcecbd03a9fcb6cd039dbef9bf01b6c7cea17496a6953ced9a8b5f000501b201ccaa8303000d01b2018dcfcd63d59b2a84fd09000701b201bbc502001001b2010dfd02001a01b201af01000501b2010e892aff098613e2e1d997c508feacb496ab06cbcb9ddd9702ffb9bc87b901e688f0eaef78c1cdb1f136e3d1dcbf20eefdead90afaa9f8f30a86bebccb09e0e5f2c903acea949903a0a1fbc301b7e4ad9d74fa85c13da1b9df1ba0a6b110dac9f708c8a9a903f2aa8702aaffd1018ec99963d59b2aa9891ebd9112a4d70bc5b1068c9d02e2d301d4e56fbb32d51eb3210e890a9109eb0983038101e701a5694d372321150f0b0705030113109f010101af003f0101000100
      (by decide) ⟨834, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_10Block2 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,true⟩,⟨1297,1,true⟩],1599,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_10Block1 (.nil))
      22 1902 0xcc129b709861da5c580f7db11c9dccdae9d07fecd80a0d305edf499e4df02d4ef808af101ccc2ccecf76b90cce9e930d98081c71d9be6b49109decce6db08f7cff4f308d68f8d8102fd9ad1d102f28584ab01e4dce49758000a01ca01d3f09303000901ca01f9d99502aaffd17eded170eec325cfc11ebd9116c9a716000701ca01b5e302000601ca01c51eb3220cc106001a01ca01fd010100004415030316012f06080e000b01e401c729bd09861db3cbd4dcfd11d293e684cb0882b7c5d3c505f0dbf7ac9902d692c1f19701cda4daddc16bc3fee1df30f0adfdf11da9e8b1f709e3a2e5fd08fbf4c1a508daa3d08702fed1c0b702f3b6c5ad01e5cac0a156000a01e401e4c08503000a01e401899302000501e4019bb771a4d525e1c71ebd9116d4910e000801e401b501000601e401e31eb3220cc706001a01e401ef01000501e4010606020c06180513181818030905040202120000001a120a4706011217070c08050c22000b039901c929bf09861db8a39ba9b311d4fbc3cc850883db87b9eb05f1d3ebeed702d6c982bdf901cdc5b4d8af6bd58fb4b130f892d1ff1daebeb19909e4ea90b308fdabb08b08dbd5918902ff8ebad902f3f1db8301e5ef89cf56000a01bb01ea85ab03000901bb01fceebd03000501bb01afd971b6db25e7c91ebd9116d7df0e000701bb01b7fb02000501bb013eed1eb3220cc907001a01bb01eb010005039a01e302000ccd29c309861dc1d2a8c29f11dacafedaf90886a28b86b705f3c3d4f3d302d7b683d7bd01ce86e8ce8b6bf7b0d9d53187dbfa9b1db7eaafdd09e7f8e59f0980998dd708deb8938d038088af9d02f4e886af01e6b89cab5a000a039a01f58ff703000801de0104feb99102aaffd17fd89d71dae725f3cd1ebd9116defb17000701df019fed02000b01df01cd01001a01df01e20102000013052b1503470314010e000506be0165012a06121302031809260118010e0f000b04df01d329c909861dcfd8fca7c111e38297b1a7088a8cd0b9a905f6abb2bb8d02d8d9c5bde301cee8f6bed56caae2d1cb319f89f6c51dc5ecadc309eccee4c10984bdda8908e2ccd6930381bf9e8302f699c7b101e7a5f8b556000a09b00185dfe903000901bc0180e98f03000601bc0195837290f92685d31ebd9116e9e50e000801bc01b301000b01bc01d301001a01bc01d50101000012d102000cd529cb09861dd4b0c2f3f711e5e9f4f8e1088bb0929fcf05f7a3a6fdcb02d990868ac501cf89d0b9c36cbbf3a49d31a6eecad31dcac2ace509ee968ef70985f4c8ef08e3fe97950381fc98a502f6d4dd8701e7cac1e360000a01bc0187d9f503000901bc0181ceb903000601bc01a9a572a2ff268bd51ebd9116edb30e000701bc01a1f502000b01bc01d501001a01bc01d00102000012c502000cdb29d109861de2b796d99911eea18dcf8f088f9ad7d2c105fa8b84c58502dab3c7f0eb01cfebdeaa8d6cefa59c9331be9cc6fd1dd8c4aacb09f2ec8e99098a9995a108e892da9b0383b3878b02f8869e8901e8b89ded60000a01e70197ebbb03000901e70183feb703000501e70180e68b72d991269ddb1ebd9116f89d0f000701e701a3bb02000b01e701db01001a01e701c40102000017072d020514050e04012a080a09030110000000661109070801181813051818050d0403102a000b01db01e529db09861df9ecf7d7a711fca7e1b4b10895cca0d1ff05fee2cb91bb02dcc48af0d501d18fa090b36dc4f8b9ad31e593ebc31deff2a6f509fad0e2a70991abbf9f08ef8a9fa50385e3eab502faae8ab701e9ef8cd356000a01db01b2de8503000901db0187f98903000501db0181cbb573b3af26bbe51ebd91178aa30f000701db01a68502000b01db01e501001a01db01af010100001918260901151d0c09020a0000002004182a06131912091a0a1e000a04b6010cf929ef09861ea8d8b9d3c31298b588fef508a2afb2d0fb068891d8aaa702e0e590f0a901d3d6a3dcff6ef09ef3e132b382b4cf1e9ece9fc90a8a9a8ac3099fd0939b08fcf9a9b9038ac5b18902fefde39301ecdcea9f57000a01b901e8c39903000901b9018feead03000601b901968974e7eb26f7f91ebd9117aeaf0e000701b901ab9902000b01b901f901001901b901128702000502f6010cff29f509861eb6df8db8e512a0eca1d5a308a699f883ed068af9b5f1e102e288d2d6cf01d4b8b1cdc96fa3d0ebd732cab0b0f91eacd09daf0a8ef089e509a3f4dfcd09818decbf038bfc9fef0380afa49501edcac6a957000901bd0122f8d4df04000901bd01929eab03000601bd01d2ef759dfd2789ff1ebd9117b9990e000701bd01acdf02000a01bd010cff02001a01bd01fb0101000001070081000d8329f909861ec08e9ad1d112a6bbdce49708a8e0fbd0b9068ce99ef6dd02e2f5d3f09301d4f9e5c3a56fc5f290fb32d9f9d9951eb5fc9bf30a91feded109a6e2bd990983f0eec3038cf694b30381a5cfc101ee93d9850180bcebe73bfaa19f2383b5e310acfdb708c8a9a90593e8ff02aaffd10183fbb375c2892796831ebd9117c0b50cd6f7068c9d03ade301d4e56fbb32d51eb3220d830a9109eb0983038101e701a5694d372321150f0b070503011311f3010101c000290101000100
      (by decide) ⟨799, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_10Block3 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,true⟩,⟨1297,1,true⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_10Block2 (.nil))
      26 2104 0x1b07021e0c0530011c161202020d00090caf0114ef02000be728dd09861bd2e19888dd10cba0db9eeb0becce9cccf107c58eefa5a505c3e09eb4f902c1daa58cb701c182fcd4a1658ddfe2ff2dfaceb8d11bc9c8d5970998c2f1dd08b7aafb850897db9fa702e7e3d3d702dd9eb58d01d7eeff81628fc5af65000501c001dac1e503000901c001d689b302aaffd177ced76ac2b523c0e71ebd9115a6f116000701c0019d9502000601c001831eb3230be706001a01c001ee01000501c001cb02000bf328e909861beeeebfd3a110dc8f8ccbc70bf8d3f6dac507cce3fa8b8905c9afd9c3ed02c4a1a8d98301c2c798b5b565f4c3d2eb2ea9aab1a51be5ccd0e309a1eef0a108bff493e908a084a5b302ead1b1a302e081b79101d9cab79562f3a4db3bfaa19f20fbe1c96c000901c001dae9af02aaffd178c8a36baed923e4f31ebd9115bcc516000701c001a0b902000601c001bf1eb3230bf306001a01c001ca0102000014b302000bfb28f109861c81ccda84f910e7ae82e9af0c80d7ddb8fd07d1f281a4a105cd8fabcde502c5fbab8c8b01c3ca80a0ed66b9869db32ec8bd81dd1bf8a4cdeb09a88c99f908c5cfcf8108a5caa9bb02ecc59aab02e1ee8de901dadcdccd63b5e4a36a000501c40191f6e103000901c401ddfed702aaffd17999ab6bf6f123fcfb1ebd9115cafd16000701c401a2d102000501c4013be71eb3230bfb07001a01c401b20100080cb001149102000c8728fd09861c9dda81cfbd10f89cb4968b0c8cddb7c6d107d9c78c8a8505d2dee6dcd902c8c2aed8d701c58e9c8281679fea8d9f2ef798fab11c94a8c9b709b1b898bd08ce98e7e508adf3afc702efb2f7f702e4d18fed01dcb894e16499c3cf65000501bd01b396c503000901bd01e2ded303000501bd0192f76ce39524a1871ebd9115e0d10e000701bd01a5f502000601bd01a31eb3230c8706001901bd0114900200050cab010c8d298309861cabe0d5b4df1180d3ccecb90c92e0a4cdbb07ddb1d1bcf705d5c6c4a49302c9e5f0befd01c5f0a9f2cb67d39c85952f8ec6f6db1ca2aac79d09b68e97df08d2bdb49708b287f2cd02f0e9e6dd02e682d0ef01dda5f0eb64cbb3a561000501dc01c3e6b703000901dc01e58ed103000501dc01cfdd6d99a724b38d1ebd9115ebbb0e000701dc01a7c702000601dc01c11eb3230c8d06001a01dc01ff010100000906120618160218151b020d0401010410000000190006099901000013f502000c91298709861cb58fe2cdcb1186a387fbad0c96e297fcd707dff8d589c305d7b6ada98f02cad2f1d8c101c6b1dde8a767f5bdaab92f9e909ef71cabd6c5e109b99ceccb08d5ab91e308b4eaf4d102f1e3dba102e6f8fc9b01ddef83c764ecd38967000501c101cef18303000901c101e6d9a502aaffd17af8a16dbdb324bf911ebd9115f2d716000701c101a8d302000601c101d51eb3230c9106001a01c101f401000501c101e502000c97298d09861cc396b6b2ed118edaa0d1db0c9ce58583c107e3e39abcb505da9e8af0c902cbf6b3bee701c793ebd8f168a8efa2af2fb5be9ba11cb9d8c3c709bdf2ebed08d9cfde9508b8ffb7d702f39aca8702e8aabd9d01dedcdfd160000a01bb01dfc0f503000901bb01e989a302aaffd17bb5876df3c524d1971ebd9115fdc116000701bb01aaa502000501bb013cf31eb3230c9707001a01bb01e401000501bb01d102000c9f299509861cd5f4d0e4c51199f996efc307e8f1a1d5cd05ddfddcfac102cdd0b5f1ef01c896d3c4a968edb1ecf72fd4d0ebd91cccb0c0cf09c49095c508dfab99ad08bec5bbdf02f58eb38f02ea9793f501dfef85895a000901d00121f5d68d04000901d001ec9ecb03000501d001868f6ebbdd24e99f1ebd91168bf90e000701d001acbd02000601d0019b1eb3220c9f06001a01d001d0010200001318050d1e11072d030e030205010e14000a0685010ca3299909861cdfa3ddfdb1119fc8d1feb707ebb8a5a29905dfedc5ffbd02cebdb78bb301c8d887ba85698fd3929b2fe49a93f51cd5dcbf9309c79eeab108e298f6f908c1a8bde302f688a7d302eb8dbfa101e0b897e557000a01b80180e0d903000901b801ede99f03000501b801aed36edfe924f5a31ebd911693950e000701b801adc902000601b801af1eb3220ca306001a01b801c501010000000cab29a109861cf281f8af8911aae7c89c9f07f0c6acbbb105e3cd9889b502d097b9bebb01c9daefa5bd69d495dce33083ace4ad1ce8b4bc9b09cdbc948908e7f4b29108c6eec1eb02f7fc90db02ecfa95f901e1cabd9d5d000a01cf0196f5f103000901cf01f0fec702aaffd17cffdb6fa881258dab1ebd9116a1cd16000701cf01afe102000601cf01d71eb3220cab06001a01cf01b1010100000f02130c05210a06123612010c12000702ff0113a902000caf29a509861cfbb185c7f511b0b783ab9307f38db087fd05e5bd818eb102d184bad7ff01ca9ca39b9969f6b782873092f68cc91cf1e0badf09d0cae8f508eae28fdd08c9d1c3ef02f8f6859f02edf0c1a501e293cff95b000a01bf01a280bd03000901bf01f2c99b02aaffd17da89f6fcc8d2599af1ebd9116a8e916000701bf01b0ed02000501bf013deb1eb3220caf07001a01bf01a80102000001070081138702000cbd29b309861d9c95f3deef11c48d929fa907fc85fcd48705ec84b0dfe302d481fef1ad01cc8198f79b6aeeabc4c530c9b6d9ab1d92bab5cd09dbbe91ef08f4e297a708d3ac8afd02fca0dd8d02f18ed8ff01e493d1bb0180bcebe73bfaa19f22c8e5c710acfdb708c8a9a904f88ec102aaffd17eb68d70cab725c3bd1ebd9116c28b0cd6f7068c9d03b4d701d4e56fbb3eb11eb3220cbd0a9109eb0983038101e701a5694d372321150f0b07050301131386010201c200310101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_10Block4 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,true⟩,⟨1297,1,true⟩],1435,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_10Block3 (.nil))
      26 2415 0x1000601d9011aaa91aac9c50fe68ab392c30ba4abfffaf9079790aec2cd05a283bbdbc103e1b9aad3d302b2b08fc0ef02a0ef99cbe501b7e9d68da90183a6f4ae8b3c0005019d013da39cd9e3050065019801270b9f03001a03b301f1010bbf024efeb3ffdccf0b9f2895098660a588c3f72be2a6e4d91aa1b0efcf08e0bafac50883f3e6ad07e5e4fadf02d6d1a28f02cccca8f501cdcaae895db989a7420005029b0193838d030009029b01b9c9cb02aaffd171f58f65b8dd21e89f1ebd9114a4f9099cb7068c9d0389bd1f0006029b019b1eb31c0b9f060019029b010bb8010300000202011f019c041529010106050c14000805be01d102000ba7289d09861abcefc4fb9d0ff1a9a9b0ab0bacafe6d9b1079c9eb5dbe505a5e38de5b903e48ff7c8bb02b48a91f3f702a2bce1abbd01b8ecbdf8e1018484ac9fb360e9cb8ebf3dcee9fdcb2c81b9b5911ab488ecd708e6d8a49d0889cfa1c507ebaafee70783a9f2d102d8c58b9702ceb8ffcd02abe3a69b01cedcd3c101c8d5b2fb01b3eee3dd0193d4bbd3018faadba10180bcebe75dfbc8ef5b9b979551e0f39344f49beb01aa000501cf01a998a503000901cf01bcdef303000501cf01c6976680f52280a71ebd9114b3b109a2ff068c9d038bd517000601cf01c31eb3310ba706001a01cf01d0010006058401ab28a109861ac69ed294890ff6f8e4bf9f0bb0b1da88cd079ee5b9a8b105a7d2f6eab503e5bb9e82ef02b4f7938dbb02a3a3c59ba901b9adf1eebd0184b3889887618becb3e32c9182ddad1abdb4eb9b08e9e6f989088cbcff9107ee8e80eb02d9beffdb02cfafaaf901cfa5e69d5e9ce8d372000501cf01b4a2f103000901cf01bea9c702aaffd172eedb66a581228cab1ebd9114bacd09a6a3068c9d038ce11f000601cf01d71eb3260bab06001a01cf01c101000604f801ad28a309861acaf698e0bf0ff9e0c286d90bb2b2d3e09b07a088fb8ed705a8caebacf303e690f1a08902b5add3da9d02a3d6f7939f01b9cecbe9ab0184cab694b1619cfd86b52c98e7b1bb1ac28aeabd08ebaea3bf088df3edf707efbfc1ed02d9fbf9fd02cfeac0cf01cfcaafcb5eadb8c572000501e601b9e89703000901e601bf8ef103000501e60182fd66b7872292ad1ebd9114be9b09a7f5068c9d038da717000601e601e11eb3260bad06001a01e601b9010100001a070217020e071b130416011c0a080202011218000706c00116a302000bb328a909861ad8fcecc5e1108297dadd870bb8b5c0e78507a3f3c0c1c905abb2c8f4ad03e891eaf7d702b6d195c0c302a4f18cfb8101bab0d9d9f561d0aefeab2cb095ade51ad08ce8a308f084a2e1089298baa907f3d484f302dbb2e8e302d19c81d101d0b88bd55edfa89b71000501c301cab88903000901c301c1beef02aaffd173bfe366ed9922a4b31ebd9114c98509aceb068c9d038ef91f000501c30138ff1eb3250bb307001901c30116a20200050bcb010bbf28b509861af58a9490a51093868c89e30bc4bb9af4d907abc8cba7ad05b1828483a103ec93dea6f302b998998d8f01bbf4f5bb8962b792ee972cdef1a6b91aec90e3ef08f9b0a1a5089ae1d38d07fbfd8aff02dea0c6af02d3ff83d501d293c3e95fc387c73bfaa19f1febd7ed6f000901c301c69eeb02aaffd174b9af67d9bd22c8bf1ebd9114ded916000701c301929d02000601c301bb1eb3240bbf06001a01c301f501010000000bc928bf09861b8cbff58eb310a18cdfef850bcebffbaadf07b1fa94a6eb05b5d9cacfd703efbffeb8f502bba8dc8cf901bd98b7a1af638ce68bb12d85e8caff1b83bee099098194f5b308a1f3fd8b0882f4d08902e0d1a9d902d6a6f08301d3cab2cf609697816d000501c60187b2ab03000a01c60199bd02000501c6019ed968b3db22e6c91ebd9114f0df0e000701c60194fb02000601c601ed1eb3240bc906001a01c601d101000503b301cb02000bcb28c109861b9197bbdae910a3f4bdb6bf0bd0c0f582ad07b39dd68d9105b6d1bf929503f095d1d68f02bbdf9cd9db01bdb9919c9d639df6de832d8dcd9f8d1b8894dfbb0982dc9fe908a3aaebf10884a6918b02e18ea3fb02d6e285d901d3eefbfd60a6e6f36a000501ed018cf7d103000901ed01cafee703000501ed01b2fb68c5e122eccb1ebd9114f4ad0e000701ed0195c102000501ed0139f71eb3240bcb07001a01ed01ca0102000021031830040f010103041201011803110104120000000145140105010810270a0a26000a06dc010bcf28c509861b9ac6c8f3d510a9c3f8c5b30bd4c2e8b1c907b5e4d9d9dd05b8c1a8979103f1c0f890c302bccc9df39f01bdfac591f963c09883a72d9d96c7a91b91c0ddff0985eaf4d508a698c9bd088789938f02e28898bf02d7d8b18501d4b88ed960c886d767000501c60198829d03000901c601ccc9bb03000501c601dbbf68e9ed22f8cf1ebd9114fbc90e000701c60196cd02000601c6018b1eb3240bcf06001a01c601bd0101000015b702000bd128c709861b9f9e8fc08b10acabd68ced0bd6c3e2899707b7889bc08305b9b99cd9cf03f296cbaddd02bd82dec08101be9b9f8ce763d1a8d5f92da4fb9bb71b9696dda10987b29f8b08a7cfb8a30888bad49102e2c592e102d893c6db01d4dcd88760d8d6c970000501f4019dc7c303000901f401cdaee502aaffd175efe168fbf322fed11ebd9114ff9716000701f401979302000601f401951eb3240bd106001a01f401b6010200001505111f270917010f0b04080912000701f4017404180f060315031602120501180e0b1011000a01de01a902000bd528cb09861ba8cd9cd8f710b1fb919be10bdac5d5b8b307b9cf9f8ccf05bba985decb03f3c1f1e89102bdefdfd9c501bedcd382c363f3c9fb9d2db4c4c3d31b9fc2dbe5098ac0f3f708aabd95ef088b9dd69502e3bf87a502d989f28701d5a5eae360f9f6ad6a000501d801a8d28f03000901d801cef9b903000501d80198a5699fff238ad51ebd911586b30e000701d801989f02000601d801a91eb3240bd506001a01d801a8010200000c0c0c0c063e05053c03060101020e14000901c701159502000bdb28d109861bb6d3f0be9910bab2a9f28f0be0c8c2bf9d07bdb9e4bfc105be90e3a68502bf93a1bfeb01bfbee0f38d64a6fbf3932dcbf2bffd1badc4d9cb098f96f39908aee1e2a1088fb2999b02e4f5f68b02dabbb38901d693c6ed61abe6833bfaa19f20b9a28110acfdb708c8a9a904d1a9b702aaffd176d58b69d691239cdb1ebd9115919d0cd6f7068c9d0399f101d4e56fbb3ac71eb3230bdb0a9109eb0983038101e701a5694d372321150f0b07050301131594010201be002b0101000100
      (by decide) ⟨717, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_10Block5 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,true⟩,⟨1297,1,true⟩],1363,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_10Block4 (.nil))
      22 2658 0x19d1020004000601d4011981c1bd8aad0f80f48b869b0adc89e3a98112000c01c20103c9adf6b8ab06000601bc010292b593eecd06000601b6017cddfdb2a305006b01b101260ad703001a03a001d0010cf9024b84c4b79f870ad727cd098606e991eddff50580a6d9828902a385f9f5a701aed0afc6b15bbcb1a4ef29c9ff90e118f9998a8708a8b383ad07d0bcd1d507b3eed69702c5bef0c702bbfa9cdd01c3a5dd9156000601ef018cc9db1dcbc4b511e0c2d30983beff049d89e302bb91976c9bc76985dd208fd71ebd9113a3810cd6f706b6ab02f5e501e0a36fbb35b31eb3200ad73b001a03a001e8010400000e071103052c0630180e020404010e14000903ae0119af020004000601d901198fc890efcf0f89aba3dcc90ae28cd0afeb12000c01c70103cbaef08ff906000601c1010293cfa9d6af06000601bb017da487a7a105000501b6013abbbf92a905006601b101270add03001a03e101ae010cdb024baed8b2ceed0add27d3098606ecfcb392e705838eb6c9c302a4a9bbdbcd01afb2bdb6fb5befe39ce529e1ad8d8b19879b87ed08ad8982cf07d4e19e8707b883999d02c6f5dfad02bdabdddf01c493b99b56000502980141b193891ddc94a711eabfb10988c895049fb9e102bcc29d6cd8ad69c0df20a1dd1ebd9113adeb0cd6f706b9f902f7b701e1a16fbb35d11eb3200add3c001a03ee01d70100050aab0106100835113c050803080a000514c10103021a0e1f573f110409030b000c118b0106029c0119a2a6aba1a70f94ca99fab10aea90b78ea312000c028a0103ce85bd84e106000602840102959cf1b68706000601fe017e81bf98c905000501f9013ae78cb69105001901f4010506ce010a01ef010506ce010601ea01bfc1eca104000606ce018cf6b1a90188e5f1f309000501d60159d6fcbd5786d48f51e0f39341e1f4f13feba48b3bfaa19f2efce5e31c003501be013301001b01be011983010d043703060103100310050406020e054be6f381e3f50ae527db098606f28abaabff0586ee88d3bb02a683be8ed501b0b5a5a2b35cb4a5e7ad2a80bfddc31999f384f508b3a6aca707dabcd99f07bdc99da502c8e9c8b502bf98b4b701c5a5ded364000501d7013feba48b1df2a9bf11b4c4830c000501d701a2cf8902aaffd16da9b563d59b20b9e51ebd9113bca308eced068c9d02f9cf1f000501d70135f91eb3200ae507001a038201c10103000018a7020009000601d90119ccbaa6d18d0fadefe3fdbb0afc98fea2e106fdca8ac4d518000601c10103d488aa8bcb06000601bb010298ebb2edad06000601b5017fd3dcf7c305000501b0013bc99aa6db05006601ab012701001b01ab0118a6010c97024ce5aef3f3a70af727ed0986058fa5a1a9e902a9ee83c1c701b2dbcef4915dcebbcf8f2ac6c9d2c119c3f8fea708c1a8aa8d07e7aabeb507ca86e6b702cd8e94e702c3acf7bd01c7eef2f151000501f60140d5e4d91ea4999511d1ca810c000501fa01a9df8302aaffd16edfe763d59b20eff71ebd9113dce108fbcf068c9d02fec51f000501fa0136d31eb31f0af707001901fa010c93020005079701f7020003000602930119e3f087cf9b0fbbf6b7e2dd0b869dded8e70783fbd3c49318000601fb0103d7b4ca9dcd06000601f501029aecacc4fb06000601ef010180c8c2e59506000501e9013bffdaf3bd05001901e4010503e7010a01df010503e7010501da0101c3b2ef8d05000603e7018fe48ef5018bc8f3f70180bcebe70e003d01c1012e0b8103001a03e201f601060403030a071010040104170e010102010204020201020118054dabd096edd10b8127f709860593fce7f69f02abfec6c1b101b3ff90dab75ea48eeca92aedc0f78719dba6fad108c98cfe9b07eebce8b307d0feabc102cfbef89102c5d4e3eb01c9a5e1d75bbfdaf96b000502a101bff3d303000902a101add9d502aaffd16fc59163d59b218e811ebd9113eee70983e9068c9d0381a31f000602a101851eb31f0b8106001a03dc01fb010400000a0905180e0a14170301012e041103031016000512010305280a0c22020e0a1815040c000b0a8001b70200030006028e011a84d4f5e6950fcfccc6d6f30b94a4b2be89078cf4a0909d059ac497c7d103dc8c90ea8324000601ea01029dd48a8cb506000601e4010181ec84cbbb06000501de013ccc82929305001901d9010503b0010a01d4010506d7010501cf0101c5abb0c305000706d7019afddb018cfab4f908003d01bb012d0b8f03001a039701b6010d0402040110091601050406010d030e010301020404030118054e8dfee1b2bf0b8f2885098602aefc8adadf01b5e486b6b95f9c83aee72ba481c3e919fc80f5bf08d480a79507f8bceffd07dad8f2cf02d2e9cfff02c8f2fbc501cba5e3995cb48a9765000501dc01e6d8dd03000901dc01b39efb03000501dc01d2ff64a8ad21b88f1ebd91148889098fa7068c9d03858d17000601dc01cb1eb31e0b8f06001a038001db0104000017a5020009000601de011a8e8482ff810fd59c81e5e70b98a6a5eda5078fbba3dce9059cb480cccd03ddb7b7a4b724000601ba01029ebaedfca106000601b40101829ae0c48f06000501ae013ce1e8e48705001901a9010503a7014c01a401280b9303001a03c001a4010bd5024eaa8c88fd830b932889098602afe98bf4a301b6a5baac955fbea4d48b2bb3caec851a85acf48308d78efc8107fbaacdc907ddbbf4d302d3e3c4c302c9e9a6f101cbeef5f55cd5a9fb4e0005029c01f1e3a9030009029c01b4e9cf02aaffd170fbc364ccb921c4931ebd91148fa50992cb190005029c0199010006029c01df1eb31e0b9306001a03ba01d20104000001030118130401161a0f051b010d07051000000009010303010230331010190d0c26000a06a2010601f7011a92dbc9cbb70fd883dfada10b9aa79fc4f30790dee5c38f059dabf58f8b03de8d8ac1d102b09fccc185029eee9ff49730000601c7010182b28ec0b906000501c1013cecdc8d8105001901bc010783a9f2d105000a01b70102abe3a69b05000501b20101c695f19101b3eee3dd0191e9ad99018dc6bec314003d019e012d0b9503001a038b019b010bcf024eb892dce2a50b95288b098601b6c694a7835fcfb5a6dd2bbbafc0931a8a82f3a508d8d6a6b707fce1bcaf07deedb5d502d4a0bee502caa4bcc701cc93bfa35ce5f9ed3bfaa19f1ef7a8cf50000901ed01b5cef903000501ed018fe564debf21ca951ebd911492f309949d068c9d0386df17000601ed01e91eb31d0b9506001a038b01cd0103000027070b07080c2418301602010c12000902fc01178b020004000601d9011a9c8ad6e4a30fddd39abc950b9ea992f48f0793a5e98fdb059f9bde948703dfb8b0fc8502b18ccddac9029fd583e48330000601a9010182e0eab98d06000501a3013d82c2def5050065019e012701001b019e01178a010bc9024ed4a084ace90b99288f098601b787c89cdf5ff1d6cc812bcaf8e8af1a93aef1e908dbe4fba307ffcf99fb07e1d0b7d902d59ab3a902cb9ae7f301ccdcd1ff5d8799d13bfaa19f1f82b39b10acfdb708c8a9a904b799cd02aaffd171b8a96582cb21d6991ebd91149a8f0997c1068c9d0387eb01d4e56fbb37fd1eb31d0b990a9109eb0983038101e701a5694d372321150f0b07050301130bc5010401a200230101000100
      (by decide) ⟨681, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_10Block6 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,true⟩,⟨1297,2,true⟩],1779,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 269 0x10bb0200052301b5022b011b0118100701040d0205181305021205120510b31800051f01b30100051f01a302281709181813010201010a260f0a0e0510a10203000010950201000010852000050601fb0100050601e70100050601d70100054b01d102092e171406191c0807060a050fcf02400601011811030410081811071404030a0a010114050400000fcb02130205071117230c012d03010d080101013e00073d01c90100051d01c50243016c141f240602010b01010c050fc3020300000fc31800052001b702070711081503041418180f0904090601040112050200000fab1b00050601a5020100000f9f021c0f01041817010f081918170511030110050f9d02031e00430101000100
      (by decide) ⟨889, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_10Block7 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,true⟩,⟨1297,2,true⟩],1621,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_10Block6 (.nil))
      36 250 0x12d5020005060105570112b3020f061b0f051901150401180f160c0e05020000128b020f0702062a2b0203151a0104090a0101100502000011ff3000051d01f70246490c04060111091a1303010c0511f50203000011f31800050601c70100053501c102130314081701101704022c070c0203060101120511bf02020307291f1302031204022502020701100504000011bd3000050601ad010005060199010005060195020100001185020f020102161d01300e0a2b0202020e0511830203000010f92000050601ef0100050601e70100050601dd0201000010c302040414181848280107220d030c090101100510c102031e00450101000100
      (by decide) ⟨810, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1259component_10Block8 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,true⟩,⟨1297,2,true⟩],1495,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_10Block7 (.nil))
      37 331 0x15990205102018090d01011818020c04030202100515971700051d01f3021204041402040f0801120615031c140c010c120514ef1800052901cf0100050601b70201000014950216061810170909080301031602180c060601120514930203000014832400053001f90215020419181019051910061407010e0513f70234040f1f022a1405020103010c0513f50205000013e92b00050601d30100052101c90201061305022f0117140518020c070301100513c71600051f01b50201000013ab02161b03110708100c0c0e220315010e0513a91a000517018b026611131c1a1c0c20041202010c0513890203000013811800053b01f3021319140301040c1d022a04030202080b0101120512f10203000012ef0215061911071503110601041020090b01100502000012e50201000012d90205320720050301300c01060203010e05024e00470101000100
      (by decide) ⟨747, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_10Block9 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,true⟩,⟨1297,2,true⟩],1369,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_10Block8 (.nil))
      36 327 0x19b502110713130a0e08022f25020703010e0519b3020300001989023102011f220403120401011a0b090201100502000018ad3300050601fb0100052e01bb021512040519171f12020a0b020c0517b902291c021119340f01010306020c0517b70205000017a90201000017a1021a1b071503181103042907020a0101040304420005018f01178f026e1e0411040318150102110712080f0601011205178d1900051f01f70100051f01d502060f060318021074041c0220060b0e0516d10203000016c51a00050601bf0201000016a7021b19040f05141b180118040904010304100516a30203000015fb2200050601d70100050601cf0100052001c1021d0601101906012f12071708050105050101120502000015bb0201000015ad0223134c021006011902170a0515ab023106031118052c040f0504030c0515a902054300450101000100
      (by decide) ⟨684, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_10Block10 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,true⟩,⟨1297,1,true⟩],1299,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_10Block5 (.nil))
      17 2469 0x1f0103010a0b03182402050203090f1a1411000c0e89010602ac0117e6f8a3b0b706000602a6010a99eab3ddf306000c02a00103b3a3bbf4d1060006029a01028595a3f99706000602940176db90abb9050005028f0137b387d081050019028a010503f8010a0285010503f8010502800101b4b5e49105000703f801e1b8990180efc7c30800050e8b0154be80ed5281969f51e0f3933dfaa2e13c91f6db1400050e8b01a0bdb32afac2c10700050e8b0194d5cf1bab87b507003101c701360a9503001a03ce01970109040103130e020f010d1302071002020301120547b4e8ea91a50a95278b09860ea494fbd0a106befdf2b08f04e1b1d3f08b0294ffa6908501a69996f08357878bfddd27c985b99317df83a2a507f5818bb707a1aa89af07868cf4d502b5e3ade502acd9d1c701b9eee8a354be80ed3dfaa2e11c94d5cf10f2e6c908cbda8d0482f9f902abf5d566fee563fcc71ec9951ebd9112abf308ab9d068ed102e3df01d5b96c9932e91dc1210a9501ad001a03bd01cb0103000006061404043f0902144a1602301a160115000803be011d87020004000601f10117ebcfe9fced06000601eb010a9bebadb5c106000c01e50103b3f98f91eb06000601df010285c8d5f18d06000601d90176f2bea7e305000501d40137bdfaf8fb05001901cf010503c0010a01ca01050a93010501c50101b4d9a4ab0500060a930184fbc88304003d01b6012c01001b01b6011d86010ec50247c2efbdf6c70a97278d09860ea6fcd997db06c0a1b496b504e2a9c8b2c90295b5e6dce701a6b9f0eaf157989cd0af27d0ea8da117e3d9a1c707f6c8b5ed07a2e0f8950787beb5d702b6a0a88702ad94e79d01ba93b1d154ced0df3e86bb9b1c9a9af510f6909308cdb2bf0483dfa302acb0d767938763d59b1ecf971ebd9112afc108acef068feb02e4a501d5e36c9932f31dc1210a97019d001a03ac01c301040000020214180101031801a4020406040208031017000906d4011ce7020004000601dd0117f4fef795d906000601d7010a9feda0e4dd06000c01d10103b5a4b5cc9f06000601cb010286afb9e0f906000601c50177a19aa0b705000501c00137d3e1caef05001901bb01050391014c01b601280a9b03001a039101e6010eb70247defce5c18b0a9b279109860eaccc94a6cf06c2e8b7e38104e499b1b7c50296a2e7f6ab01a6fba4e0cd57babdf5d327e0b3b5bd17ed85a08b07f9d78ad907a5ced5e1078aa1b7db02b79a9ccb02ae8b92c901badcc4ad54eff0c33e9eec8f1ca5a5c110fce3a708d0e3a30485a9f702ada6db67bbcb63d59b1edb9b1ebd9112b6dd08b09306929f02e5b101d6b76c9933871dc1210a9b019c001a039101b3010400001c8b020009000601dd0118918c9ee09d06000601d7010aabf2faf2b106000c01d10103b9a6a8fbbb06000601cb010288e3e5b0bd06000601c50178adae8ab305000501c001389595c0cb05001901bb010503c2014c01b6012801001b01b6011c8a010e890248b3a4dca0d70aa7279d09860ebdbac5d3ab06cabdc2c8e504e9e8ecc6b90298e9ebc2f701a8bfc0c1e158a1a1e5bf288f8fae911889899bd7088383899d07ae97eec50792cabde702ba87fa9702b0ee94cd01bcb7fcc155d3cfef3ee7feeb1cc6c5a51190dce308daf5cf048a89f302b088e768b59763d59b1effa71ebd9112ccb108b9ff0699bb02e8d501d8b36c9933c31dc1210aa7019d001902e6010e850104000003030a13053c0c020c064c182a2c06051017000518010601040301010512450103144c481a1202031213000c0bea010602cc011895e3e5acd306000602c6010aadf3f4c9ff06000c02c00103b9fbfc98d506000602ba0102899797a8b306000602b40178c4dc86dd05000502af0138a088e9c505001902aa010507d3010a02a5010507d3010502a00101b798e69505000607d30186e6d6bd0182ed928f09000507d30155e49fe153a2c5db51e0f3933ef497a53d88a2873bfaa19f2cf7c7bf2bcf86852ae9cecd1ccc8acb1be0ecc92c000507d701faf7d91a95ea8307000507d3019486ad10d3dadf07000507d301a0cdd703002d01cb013d0aa903001a03d301fb0125040202010111051b0c01010101100a03030d010201160548c1abb085f90aa9279f09860ec0a2a39ae506cbe184af8b04eae0e188f70299a0ac8fd901a8e09abccf58b2b2b8912896f4829f188ddf9af90884cab3d307afceddab0793fbfee902bac4f4b902b1a9aaa301bcdcc5ef55e49fe13ef497a51ccc8acb119486ad08dcce81048aef9d02b0c3e968c9b963d59b1f85a91ebd9112cfff08bbd1069ad502e99b01d8dd6c9933cd1dc1210aa901b1001a03be01fd0103000005050e07010119080c04130401151d0a0c011218000514012608010118230d0e160c0206060b0e0f000b07bb011bd1020004000601d80118a3eab991f506000601d2010ab3f6e1d0e906000c01cc0103bbfcf5f0a306000601c601028ab1ad909506000601c001798ae5fbdb05000501bb0138c0e2e4b305006501b6012701001b01b6011bd0010df10248ebbfabb5df0aaf27a509860ec8d9bbf19306cfcbc9e1fd04edc8bed0b1029ac3edf5ff01a9c2a8ad9958e5e4b08728aea1fec9189be198df0889a0b2f507b3f3a9dd079890c1ef02bbfbe39f02b2daeba501bdcaa1f956968fb73f98e0d31cdcdabd119e838b08e1d797048d9f9b02b1f4ef69869f63d59b1f97af1ebd9112dae908c0c7069ea302eaed01d9db6fbb33eb1dc1210aaf019d001902e6010de8010400001402070118180e390118021203020e15000a0495010602e20118f3bae9a58b0ef8bcf2afed0ad686f6a29712000c02d00103c7acfce0dd06000602ca0102919afe86eb06000602c4017c97f3bda505000502bf0139fa8b9ccd05001902ba010783a9f2d105000a02b50102abe3a69b05000602b001bcdeea9d01b3eee3dd018af193850186e8a7a7130005029c0158b0ddc955e5a4d351e0f39340e880ad3ef4f8df3bfaa19f2ea5dbd72cf88d8d2ae9cecd1dbaf4c31cccb6f11be3b7811ba0a6b11afba1bb19d8fbfb11d6c5f51194a0f710acfdb70cd08daf0ca0e0d50bd6fe9509a192ab08feb5e908c8a9a905f297a705dc8afd05b9d4bd6c002901c0014401001b01c00119f301010204071914033f0c0203100d02100210054adab0bbefa10ad127c7098606e5a7a8ad8304fdbefbbacf02a1e2b88f8101adeea1d5e75b88ffacf929b2d194b718eb978ca108a3dd848b07cc9885a307afda939102c48881e102bac8dbdb01c2b881870180bcebe740e880ad1dbaf4c311d6c5f508feb5e9049ad9e502b9e0916bdee168cadb1ffdd11ebd911398970cd6f706b2dd02f49301dfa56fbb35951eb3200ad10a9109eb0983038101e701a5694d372321150f0b07050301130cf9010301c400190101000100
      (by decide) ⟨649, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_10Block11 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,2,true⟩,⟨1297,1,true⟩],1779,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 269 0x10bb0200051f01b502040c3d1101040112011c051104010e0510b31400051f01b30100051f01a3022b0419250405010e0b16021501030e0510a10203000010950201000010852000050601fb0100050601e70100050601d70100054d01d10211130c17120216050101280811080e050fcf020c0f10210114031c181305030603050810050400000fcb021306191103100b011104021911020e0404030401144200053f01c90100051f01c5020e0d1121030c500301030b0603020e050fc3020300000fc31a00052001b7021107230c011415040201180b0a020a07030612050200000fab1b00050601a5020100000f9f020b080401180b08011c411a0401010e050f9d02031c00430101000100
      (by decide) ⟨889, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_10Block12 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,2,true⟩,⟨1297,1,true⟩],1621,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_10Block11 (.nil))
      36 254 0x12d5020005060105590112b3020405011907050b130204581f3a010e011005020000128b02150203161c2307041a120f0805030e0502000011ff3000051f01f7020c1312031c042606180c0e1402010e0511f50203000011f31a00050601c70100053701c102340d06011206062a160101160217010b08020301140511bf02170115041c1f07061204021109070b05100504000011bd3200050601ad010005060199010005060195020100001185021f010e0a14270a140718020214010e0511830203000010f92000050601ef0100050601e70100050601dd0201000010c3021008181705180d0b1818030808040101100510c102031e00450101000100
      (by decide) ⟨810, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_10Block13 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,2,true⟩,⟨1297,1,true⟩],1495,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_10Block12 (.nil))
      37 333 0x1599020a08050122060c29022e03020e050301100515971700051d01f3020f010a140628080a0c010111060121020d01120514ef1800052701cf0100050601b7020100001495020e0b030a0c0215030a0e110718120619100514930203000014832200053201f902070607121502012e01010c0b29060102100513f702013501230b012a100c2000065e01f50205000013e90700050601d50100051f01c9021a19052c110601300307070501020e0513c71400052201b50201000013ab020b01012d018f04180a080204030e050201100513a91d000517018b0225041330052a0c08030201010c0513890203000013811800053b01f3020d0b1a172c02030c0c15010409060602100512f10203000012ef021202050304081b0d181404180b090d010e01120502000012e70201000012d9020c0d120d1403131b0219150c010d01011005025000470101000100
      (by decide) ⟨747, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_10Block14 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,2,true⟩,⟨1297,1,true⟩],1369,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_10Block13 (.nil))
      36 341 0x19b5020202110712191d111d02020f07010e0519b302030000198902120805181218130c18170307070105012c000701e70118ad0200050601fb0100053401bb02666f0d0e150102020609010401020e0517b9020e081c022a1707150d17030406010101100517b70205000017ab0201000017a10219030f0d12360c0a0217010202050f01100502000017910238030705010a0e18110106181602180216011205178d6400051f01f70100051f01d702181c2c160217010c0c02070d02010e0516d10203000016c71a00050601bf0201000016a70212022a041a1712071807020701010601100516a30203000015fb2200050601d70100050601cf0100052001c102070106140415032d020c0a03210106070101120502000015bb0201000015ad021a0618110619110103180318020e01050102120515ab021519111f1c0101160c12050e01010e0515a902054d00450101000100
      (by decide) ⟨684, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_10Block15 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,true⟩,⟨1291,1,true⟩],1803,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 2206 0x29101a060111141d1802020804090e000000110e1d1104030314010e0701011929040301122500050101060c98010000000e932b83098613e585bced9d08ffb184b1d306ccacbef9df02ffe5d6e5f101e6a3b489f778cfbfece936e9fa8ec720f2e2ef910afbcbcfdb0a87d2e5f309e7ddb7d303ad9bccd103a2c9e7f101b7f9c5b57587c3b93da8c1e75c000501b501dcc0bf03000d01b5018ed9d1639a992ac7931eab8b129ebf0bcdcb068a9502e18101d49d1b000801b5019301001a01b501a101010000109302000e9f2b8f098613f5e9f092d1098781ca9fdf06d1f8d0869b0382ab98dff501e7e6dbd39379b5e6eecd3798bab2a3218ed69e950b84f28a870a9096f4ff09f086bddf03b087d1d503a5ace9f501b995c7c975eae7dd3c98d8a362000501ac01ead7fb03000d01ac018fd2d5639a992aeb9f1eab8b12adfb0bd7b7068fa902e18101d5d11b000601ac01210e9f03001a01ac019201000602db01a72b970986098c8cce93e706d5d6868ec30384849a86cd01e8e8f683fb79fa80efe537b7baca8b21a1a392ed0b8b8bdbcf0a95eeff8709f5ccc1e703b1faaaad03a799c0cd01b9fdc98176acfff53cbac08b1b9094eb10f492a35a000d01af0190a3ad639a992b83a71eab8b12b8a30bddff0692e102e18101d6c91b000801af01a701001901af01108702000502db01f502000eb72ba709860996a2d5fbf706dd90f29f930387b69cd3fd01eaedaae5cb7b82b4f29537f5baf9db21c6bcfc9d0b97befedf0aa19f93970a80d8c9f703b5dfdbdd03aaf2edfd01bbcdcbf177b1b0a53cfe8fdb56000501ac018786f303000d01ac0191c4dd639a992bb3b71eab8b12ccf30beb8f0699d102e18101d8b91b000801ac01b701001a01ac01f401000602db01c52bb50986099f95fce78506e3d4b0edd9038ab1fef7d701ecd198fb817bf9e2b49f38abdba3b121e783c8b70ba2abedbd0aab99a4e50a8ab3918503b988b6f703ae9185d701bd83ceb378a59acf3db9a5b152000501af0197ccf903000d01af0192d1f7639a992bddc51eab8b12def90bf6cd12000801af018b01000801af01c501001a01af01e301000503fb01dd02000ecb2bbb098609a2fe9fde8b06e6bab9b3f7038bd4dff4d901edb2ecdfcf7cacf5f59138c2fbb59f21f4fd9ff90ba6ff8ad30aafbbacab0a8ec7d48b03babeb9b903afc2c6d901bdd1cfbd78d6ece13dd2d39f56000501a6019ed8d703000e01a6018eb9639a992befcb1eab8b12e6d70bfbc311000701a601dae502000601a601200ecb03001a01a601dc010006089d01cf2bbf098606e8a994b88b038cc1a0c88501edf3f9f8837ccf82f5dd38d2bbc19321fea3daa50baa8bf3b70ab2a7b1af0a91aad68f03bbb7e5e503b0b8f28501be85d09978f7f8ed3de3c7934c000501a601a3b5eb03000e01a601b6e5639a992bfbcf1eab8b12ebeb0bfee711000801a601a101000801a601cf01001a01a601d7010006089701d12bc1098606e9a0c1fa95038cf7c0f1db01ee94c0c49d7ce089b68338da9bc78d2282f6f7bb0babd2a7e90ab3ddb3f10a92dc979103bbf4bbfb03b0f487db01be9fd0c77988bef33dec818d4c000501a901a5e4b503000e01a901cafb639a992c81d11eab8b12eeb50c80b911000801a901bf01000801a901d101001a01a901d501000504a801d102000ed52bc5098606eb8f9cfea9038de481c58701eed5cddcd17d8296b6cf38e9dbd381228c9db1e70baedf90cd0ab6c9b8f50a95bf999503bcede8a703b1eab38701bed3d1a379a9caff3dfcf58150000501ad01aac1c903000d01ad0193f3a7639a992c8dd51eab8b12f3c90c83dd12000701ad01dbfb02000801ad01d501001a01ad01d001020000010700810fcf02000ed72bc7098606ec86cac0b3038e9aa1eedd01eef694a8eb7d939cf6f538f1bbd8fb2290f0cefd0bb0a5c4ff0ab7ffbbb70a96f0da9703bdaabebd03b2a5c8dd01beedd1d179ba91853e85aefb5a000501d201acf09303000e01d20187bd639a992c93d71eab8b12f6930c85af11000701d201dc9902000801d201d701001a01d201ce01020000120c010a0d190b091c011c1d010c0502100000001f0407280206120e08013d0407020e28000a06a5010ee12bd1098606f0dbae8ae50390a9c3bf8b01f098f5a5ed7de8bdb8b339989bf6dd22a890e0eb0bb885caf90abf8dc88131000601a901bfd9edab04000601a901bfefd3b77789bd8308000901a901b8d98503000d01a90194ecab639a992cb1e11eab8b1383850c8dc912000701a901ddaf02000801a901e101001a01a901c3010100000fb702000eed2bdd098606f6a7bf97a10392ef85b98f01f1dc9cef897ecee4ba9739c6dc9ab922c4848fef0bc1ac85a50ac7d1d78d3a000601a001c2c5f2af04000701a0018bd5cb77eaa6a707000901a001c6f0c103000d01a00195e5af639a992cd5ed1eab8b1392c10c97b512000701a001dee302000601a0011f0eed03001a01a001b601020000000ef32be30986039491e6b69101f2bdf0d3d77f81f7fb8939ddfcaca722d1fde7b10bc5ffa2bb0acbf3ded331000601a001c3fbf4f104000601a001c1d9d6d5789adaf908000901a001968cff03000e01a001a1f1639a992ce7f31eab8b139a9f0c9cab11000701a001dfbd02000801a001f301001a01a001af01000501a0010ef92be909860395b4c7b39301f39fc4b8a57fb58bbbfb39f59cbe9522dff7bef30bcad2bfd10ad095e6992b0006018f01c5b1f7b3040006018f01c2a7d7df78cb8fcb080009018f019d829d03000d018f0196deb3639a992cf9f91eab8b13a1fd0ca1a1120007018f01e097020006018f011e0ef903001a018f01a9010005018f010f8b2bfb09863abafcf3df2389e4c5b90bd8cc97930adcfbfceb06ff95afcb03c9d3fef902aab1e59901c491dafd79dcadc13bd6e1851b9094eb11b1e1f708c3a09303f082fd02a9cecb019893f9639a992db08b1eab8b13b9970989cf0688cf02e18101e2a56ef932b71ea11b0f8b0a8b09eb0983038101e701a5694d372321150f0b07050301130f970101018c00390101000100
      (by decide) ⟨901, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1259component_10Block16 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,true⟩,⟨1291,1,true⟩],1669,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_10Block15 (.nil))
      33 2456 0xd8529f509861eb2db9cbefd129eb6ddf2cb08a58d9f85c5068a929fa69902e1d9dfd79701d49c9fe7c16f94f297df32c3d6e7f11ea8cdd7f70a8dc4c7fd09a2d7b3a50985a2afc5038bc7e6b70381e0e59701edab8aa17ff0e25b00050fdd012388e6a504000801bb010591c79304000501bb0183c1b775d48f279c851eab8b17c4830f000701b801aea502000b02f0018501001901b801128302000502f001d702000d9d2a8d09861eead4c7bbd512bfffc4bdb308b4aeaae1dd0695aac1bf9102e6e4e3cb9f01d7a2eef9f970e1c09ba733a0d7afa91ee0b4b5ff0aa091bcd509b3dfd1bd0995f4bbdd03919ff0bf0387a6e99f55000504ab016db79ed704000804ab011201b501b3bf58e0c127e49d17efab0cd6f70688cf03b4bd14000b08d7019d01001a01b801d60100060a8c01a12a9109861ef3fe8ed0b912c5cbd5c9ef08b6f3ecdbe10697999cc3a502e7d1a49ecb01d7e3fc92ad7183cd9bf333b097bb9d1ee9daf0ab0aa39ea5b909b6cbd6c10998d7bde10392999ceb03889d94cb01ebab8cad6dd8aae35a000501bb01cfa6ab03001201bb01dbeb639a9927f0a108000701bb01f08902001101bb01a101001a01bb01cf010005079f01cd02000da32a9309861ef8d2f29aeb12c8b1de908d08b896cdd8e3069890ca85af02e887c4c8a101d884c2dec77194d3dc9933b7f7c1971eeeae8dc10aa4e4d9eb09b881d983099a88fee30392d5f3810388d8aaa101ebceccc76de8f0e93bd6e18521d4afc166001101bb0185f081639a9927f6a309000701bb01f1db02001101bb01a301001a01bb01cc01000501bb01bb02000dad2a9d09861f8ffae48ee512d6b088efa308bec4b2c9ed069ce5adcfe102ea96e698cf01d9a7a3dbc971e9f49dd733ded7def91f85ce9faf0aacc4dfe509bf8fe5cd09a180c3ed039585a1ef038b8096cf55000501bb016ebbcf8704001901bb0186d4ef639a992894ad09000601bb010af9f503001101bb01ad01001a01bb01ba0102000011a702000db92aa909861fabf7b9cd9112e794bc94d708c694f8b7f906a2b1bedc9d02ecdca892d301daeacba4e572d09b9fbb348d9882d51fa1c1ceb30ab5eb9a9109c7d3f4d909a9a9c9f90397f1a6f3038de398d35b000601bc019ef3ab03001a01bc01cdf3639a9928b8b908000701bc0183e102001101bc01b901001a01bc01a601000808bc01000dbb2aab09861fb0cc9d97c312e9fac4daf508c7b7d9b4fb06a3a8ec9ea702ed92c8bca901db8b91f0ff72e1a1dfe13494f888cf1fa694ebc90ab7b1cec309c989f79b09aadb8afb0398adfd89038e9eaea953000501b2016fafb9b104001901b20187e289639a9928bebb09000701b20185b302000f01b201220dbb03001a01b201a3010006049901c52ab5098612f7f8efba8b08cde5bea68506a7fdcfe8d902efa1ea8cd701dcadf2ee8173b6c2a19f34bbd8a6b11fbdb4fdb70abf91d4bd09d09883e509b1d2d085039addabf70390c69ad74b000601b5018297cf03001901b50188c6f7639a9928dcc509000701b5018dcd02001101b501c501001a01b5019301010000118702000dcd2abd098613839191d38308d2f0c29a8d06abdb85f18102f0faebb3af01ddb08d9ee973fadca2b734dad8be991fd081f28f0ac5aba68509d5f08ded09b798d48d039cd084cf0392b2f1af55000601b201c4afe703001a01b20197cf639a9928f4cd08000701b201949502001101b201cd01001901b201118602000605d201d32ac30986138bc3aba5dd08d6d8e5919306aec18eb79f02f29dccb0b101de91e183b774adefe3a934f1f8d0871fddfbc9d10ac9fec39b09da9295b309bbad9793039e8687910393e4b2b14b000501b20170f681f904001901b20189d491639a992986d309000701b201998b02001101b201d301001a01b201fd01000508e9010dd92ac909861393f5c4f8b708dac188889906b1a796fdbd02f3c0adadb301def3b4e88574e183a49b358998e1f51febf5a1930aced1e0b109deb49cf909bfc1da99039fbc89d3039595f3b34c000601b501a7d48b03001a01b50190d3639a992998d908000701b5019e8102001101b501d901001a01b501f301000504a001eb02000ddf2acf0986139ca7decb9108dea9aaff9f06b48d9fc3db02f4e38eaab501dfd588ccd3759496e58d35a0b8f3e31ff9eef8d50ad3a4fdc709e2d6a4bf09c3d69d9f03a0f28c950396c7b4b501b384a38f71d9a69d3bd6e1855c000501b901a3a68d03000d01b9018acd95639a9929aadf09000701b901a2f702001101b901df01001a01b901ea010200000107008110d102000df12ae1098613b5beabc39f08e9e293e4b106bcbfb996b502f8cbb1a1bb01e1fa83fabd76add1a7e335e699a9ad20a3dbff9b0ae19ed58909efbcbb9109d093e6b103a59493db039adbf7bb01b4bfbfa772ee9cd33c95958d66000501b201b4a8d503000e01b20182db639a9929e0f108000701b201b1d902001101b201f101001a01b201d001020000000df72ae7098613bdf0c595f908edcab6dbb706bfa5c1dcd302f9ee929ebd01e2dbd7df8b76e0e4e8d535fdb9bb9b20b1d5d6dd0ae5f1f29f09f3dec2d709d4a8a9b703a6ca969d039c8db8bd01b58dc0b1739feee53caf95bb5f000501b501bbb4b303000e01b501bf9d639a9929f2f708000701b501b6cf02001101b501f701001a01b501c70101000010c302000dfb2aeb098613c3bcd6a2b508f08ff8d5bb06c1949ce0e702fadad2f1e901e39ce4f7bf7782f1e9a1368cf9c78f20bafc91890ae8fedb8309f6cac7db09d78babbb03a7c3c2c9039d83e3e901b5c1c18d73c0faf13cc0c0af62000501e201c091c703000e01e201e7c9639a9929fefb08000701e201b9f302001101e201fb01001a01e201c2010200001501030505131e2503010118150111020204010114000000170101051810050329150a0b0d190e2c000a02eb010dfd2aed098613c6a2dee8d308f1b2d9d2bd06c28bcaa2f102fb90f39bbf01e3bdabc3d97793f8a9c73694d9cd8920bfcfae9f0aeac58fb509f880ca9d09d8bcecbd03a88098df039dbef9bf01b5dbc1bb73d1c0f73cc995e959000501b201c2c09103000d01b2018cfbdf639a992a84fd09000701b201bbc502001001b2010dfd02001a01b201bf01000501b2010e892af9098613d787928e8708f9839fc0c906c7d7dbafad02fdd6b595c301e580d38cf577fa9fabab36c399f0e520dbc2dda30af3ebc9e10a80c4d9a909e0e5f2c903aaec9de303a0a1fbc301b6f7c3cf74b4e59b3cfd96c51b9094eb10d0d7cd08c3a09303f082fd02a9cecb018df4e3639a992aa9891eab8b1299ed0bc5b10688cf02e18101d3e76ef932b71ea1210e890a8b09eb0983038101e701a5694d372321150f0b070503011310af010101af003d0101000100
      (by decide) ⟨834, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_10Block17 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,true⟩,⟨1291,1,true⟩],1599,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_10Block16 (.nil))
      24 1893 0x139302000cc129b109861d9498e2ddd911bfa8bb9ecf07f9efbdeb8105eab893dfc502d3a594ceab01cbc9bfc8cd6ad1958dd330bc959dbd1d8abff88b09d8ead2d908f2aadde108d68f8d8102fbb8f4cb02f28584ab01e3d5acad5b000901d001bfadc103000901d001f6e1f703000501d00193cb70eec325cfc11eab8b16c9a70e000701d001b50100060fed013ec51ea1220cc107001a01d001920102000010010219140202167a131d02130413000809d801138502000cc729b709861da2978dbcef11c7dad4f1a907fdd7e0e28705ed9e9ca5e302d4c7f5cbad01ccab93ad9b6b84a8cec530d3b5afab1d98b9cfcd09ddbdefef08f6cce5a708daa3d08702fceef78d02f3b6c5ad01e4c2c7bb5b000901ba01cff3c703000a01ba0190c102000501ba01d08d71a4d525e1c71eab8b16d4910e000801ba01a701000b01ba01c701001a01ba018401020000138102000cc929b909861da6ebf187a111cac0ddb7c707fefac1df8905ee95c9e7ed02d4fe95f58301cccbd9f9b56b95af8eeb30db95b5a51d9d8cece309df84a4a108f882e7e908dbd5918902fdabcda302f3f1db8301e4e6fb9560000901df01d5b5c903000901df01f9f5af02a9cecb7ee4a371b6db25e7c91eab8b16d7df16000701df019ee902000b01df01c901001901df011380010200000f30290402131a030102030704090e0000000d022b092a1e10080c0a01020c25000b01d301cd29bd09861db095b89c8511d08ceec4830881c083d98d05f084a4ec8102d5ead6c8af01cd8ce791e96bb7bc8fb730ead5c1991da6b3a78f09e2918d8508faeeeced08deb8938d02fea4f9cf02f4e886af01e5afe2c956000901d301e0b9cd03000901d301fbbf8b03000501d3018ccf71dae725f3cd1eab8b16defb0e000701d3019fed02000b01d301cd01001a01d301f7010100001c0602140412061d131818050d01020101021218000b04eb01d329c309861dbe93e2fb9b11d8bf8896dd0885a8a6d09305f2eaadb29f02d78db7c5b101cdeebaf6b76beacfd0a93181f5d3871db4acfed109e6e4aa9b08ff90f4b308e2ccd69302ffdafc9102f699c7b101e69cfdd756000901b701f0ffd303000901b701fdedd503000501b701c9917290f92685d31eab8b16e9e50e000801b701b301000b01b701d301001a01b701e901010000000cd529c509861dc2e8c6c5cd11dba590dcfb0886cb87cd9505f3e1daf4a902d7c3d7ef8701ce8f81c2d16bfbd690cf3189d5d9811db9809be709e8aadecd0980c6f6f508e3fe9795038097d2a702f6d4dd8701e6c1b1b15d000901d20187d9f503000801d20104fed2c302a9cecb7fdda772a2ff268bd51eab8b16edb317000701d301a1f502000b01d301d501001a01d301e5010100001b060201210f1811041b1205011602011016000806a701d902000cdb29cb09861dd0e6f1a4e311e3d7aaafd5088ab3aac49b05f6c7e3bac702d8e6b8ec8901cef0d5a79f6caee9d1c131a0f5eaef1dc6f9f3a909ecfdfbe30984e8febb08e892da9b0381cdd4e902f8869e8901e7aeccbf5a000901e20197ebbb03000901e20181818d03000601e20199e972d991269ddb1eab8b16f89d0e000701e201a3bb02000b01e201db01001a01e201d801020000170706101a1c0f05320f0410000712011401062a0925010711072d0201010e0f000a0684010ce529d509861de88ee398dd11f1d5d58eeb0890e18fb5a505fb9cc784f902daf5dabcb701d093b6a4a16d848a92ff31c7d688d11dde9a859709f4de81dd098bf78b8508ef8a9fa50383fd83d702faae8ab701e8e4cf8157000901bb01b2de8503000901bb0184f9b303000501bb0180fed773b3af26bbe51eab8b178aa30f000701bb01a68502000b01bb01e501001a01bb01c301010000129b02000cf929e909861e96dec780d1128dd2aacd97089dbcd997b90684c68e99dd02df949ddd9301d2d8f89ea56eaecb95fb329596c4951e8cdaa8f30a849e8dd1099a93a49908fcf9a9b90388dbe1b302fefde39301ebd0d48560000901bb01e8c39903000901bb018ce9ff03000501bb0182c8b374e7eb26f7f91eab8b17aeaf0f000701bb01ab9902000b01bb01f901001a01bb019a01020000128f02000cff29ef09861ea4dcf1dfe7129684c49ff108a1a4fc8ebf0687ac96dffb02e0b6feda9501d3bacc82f36ee1ded6ed32acb6d6831e9ad480b50a88f1aae7099eb5abdf09818decbf038a91e3f50380afa49501ecbdef9360000801cf0122f8d4df04000901cf018f98c903000601cf0184f5759dfd2789ff1eab8b17b9990e000701cf01acdf02000a01cf010cff02001a01cf018e010200000407084d080f0724061008010c12000701c001128702000d8329f309861eae86b8f4cb129bd0d5acad08a3eabe88c306899af1e48f02e1a3bfadc101d3fbd99ba76f83ebd7b932bbf6e1f71ea3fabae10a8bfe93cb09a1a1b0e30983f0eec3038b8b90a10381a5cfc101ed86d6c77ff0e29d3bd6e1852383b5e310a3a68d08c3a0930590e2a502a9cecb0183ada175c2892796831eab8b17c0b50cd6f70688cf03ade301d3e76ef932b71ea1220d830a8b09eb0983038101e701a5694d372321150f0b07050301131286010201b900290101000100
      (by decide) ⟨799, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_10Block18 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,true⟩,⟨1291,1,true⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_10Block17 (.nil))
      31 2602 0xbd128c109861b8f8d9a97e910a2d4dcc1bf0bcfcee6d3ad07b2d587929105b69c9eeb9503efefccf18f02bbc782b0db01bdaace9d9d6396a8fd832d8a92d08d1b868b96bb098283dce908a2d9d0f10888bad49102e0f39afb02d893c6db01d3dedcfd609fb5f368000501c3018abcd103000901c301cad1e703000501c301a9fb68fbf322fed11eab8b14ff970e000701c301979302000601c301951ea1240bd106001a01c301d101000601c301d528c509861b98b6e1accd10a8a0edcdfb0bd3cea9dca107b59ac98c9505b88af9efa903f19a8df48b02bcb3c3848701bdebdbb5d163b8b5fdcf2d99d2dc811b8fb1d0e7098590c5cd08a5c5d5f5088b9dd69502e1ecc7a702d989f28701d4a7c4b160c0c1ff66000501bd0195c0d503000901bd01cc9bc302a9cecb75d2a7699fff238ad51eab8b1586b316000701bd01989f02000601bd01a91ea1240bd506001a01bd01c301000604ec01db28cb09861ba6b58c8be310b0d387a0d50bd9cdcea9cf07b982ec839b05baf182b5c702bdd6a4818901becdaf9a9f63ebc9bec12db0f2edef1b9daba8a90989e3e2e308a9e7ddbb088fb2999b02e3a2c9e902dabbb38901d594dfbf60f2949160000501c401a686db03000901c401ceca8d02a9cecb768ee969d691239cdb1eab8b15919d16000701c40199f102000501c4013ac71ea1230bdb07001a01c401af0101000001070081158902000be728d709861bc2b1e1ca8f10c1b7bac6890be5cc97c4ab07c0d3b1f1a705c0bd93c28302c09be5fb8d01c090d6e3bb64d1f0c0a52ddfb391cb1bb99ed7ad09938a9d8f08b2abecc70897db9fa702e68eceed02dd9eb58d01d6ef95db61d5b8b56e000501eb01c792e703000901eb01d3a7a102a9cecb7787ed6ac2b523c0e71eab8b15a6f116000701eb019d9502000601eb01831ea1230be706001901eb0115880102000020021a1728010701040e06061104090d100000003018100602051c0e011701180c050602102b000a10be010bf328e309861bdeaeb788bb10d29bedebbd0bf1cae0df8707c8a3f7dfb305c689a4cebf02c2e1a7f59101c1d3feacd765b897c2892e8df3b5a71bd59286b1099cb0d7bb08baeffbd308a084a5b302e8fad3f102e081b79101d8c9cbf762b8dcd961000501bd01e89ef303000901bd01d884b503000501bd0180f16baed923e4f31eab8b15bcc50e000701bd01a0b902000601bd01bf1ea1230bf306001a01bd01e301010000000bfb28eb09861bf181c5b28310ddb49084b50bf9c9e6f0ef07cdaefbd3bb05c9e6dad6e702c4baa99be901c2d698ddbf65fcb1c3a12eacf3cd8f1be7defb8909a2caa98308c0c885db08a5caa9bb02eaedacc902e1ee8de901d9db9adf62faf4f13bd6e18520fea6fb6f000901c001db97ed02a9cecb78d1c96bf6f123fcfb1eab8b15cafd16000701c001a2d102000501c0013be71ea1230bfb07001a01c001cb01000502fd01a902000c8728f709861c8cfe9af0af10ee98c3a9e90c85c8b08bcb07d4ffc1c1c705cfb2ebe3a302c6ffeb95ed01c499c0a6db66e2d8c5852edbb3f0eb1c83d2aa8d09abf0e3af08c98c94e708adf3afc702edd9b1cd02e4d18fed01dbb5d0fb63de999564000501bd019fb38703000901bd01dff58102a9cecb79cacd6ce39524a1871eab8b15e0d116000701bd01a5f502000601bd01a31ea1230c8706001a01bd01a80100050bfd010c8d28fd09861c9afcc5cfc510f6cadcfcc30c8bc7d4d8f907d8e7e4b8cd05d298f4a9c102c8a2cc92ef01c4fb948ba96795ec85f72ef2d482d91c91cc81cf09b0c480c508cdae9cad08b287f2cd02ef8fb48f02e682d0ef01dca2ec89648feba761000501c001aff98d03000901c001e2a3cb03000501c001878f6d99a724b38d1eab8b15ebbb0e000701c001a7c702000601c001c11ea1230c8d06001a01c0019701010000148d02000c91298109861ca4a68ce4a910fc96ee88ff0c8fc797e1ed07dbada6b2d105d487cfadd502c98f8ce69b01c5bca1a3dd67b7f986c32f82948ecd1c9af2bbfb09b3d0e9a908d09aa1b108b4eaf4d102f088e0bb02e6f8fc9b01dcebd3bd64b0f7b36a000501d801bafd9103000901d801e3eda703000501d801afbb6dbdb324bf911eab8b15f2d70e000701d801a8d302000601d801d51ea1230c9106001901d801148c010200001d02090c0602181813040106360a01021017000708ed0113fd02000c97298709861cb2a4b7c3bf1184c987dbd90c95c6bcaf9b07df95c9a9d705d6edd7f3f302cab1ede39d01c69df588ab67eb8cc7b52f99b4a0bb1ca8ec93bd09b8a486bf08d4bca8f708b8ffb7d702f1bee2fd02e8aabd9d01ddd8eecb61000901c001cbc39703000901c001e69bf102a9cecb7aebfd6df3c524d1971eab8b15fdc116000701c001aaa502000501c0013cf31ea1230c9707001a01c001fc01000501c001e702000c9f298f09861cc4f7c5ed87118fe1a9f4d10c9dc5c2c18307e4a0cd9ddf05dacb8dfc9b02cc8aef89f501c7a08fb99368afa6c8cd2fb8b4b8a31cbbb9889509bebdd88708da94b2ff08bec5bbdf02f3b1bbd502ea9793f501deeabdb360000901ba01e1cb9f03000901ba01e9afa903000501ba01bcd56ebbdd24e99f1eab8b168bf90e000701ba01acbd02000601ba019b1ea1230c9f06001a01ba01e601000501ba01dd02000ca3299309861ccea18d81eb1195adbb818d07e6e68f97e305dcb9e980af02ccf7afdda101c7e19cd1c768d1b3c9992fc7f4c4971cc4dfc2c109c1cac0eb08dd80b88308c1a8bde302f4aae88102eb8dbfa101dfb3a4e75a000801ba0121eccfa304000901ba01eaf98502a9cecb7be5816edfe924f5a31eab8b16939516000701ba01adc902000601ba01af1ea1220ca306001a01ba01dc01000501ba01c902000cab299b09861ce0f49babb311a0c5dd9a8507ebf1938beb05e0979f88d702ced0b183f901c8e3b782af6995cdcab12fe6f4dbff1cd7acb79909c7e492b308e2d8c28b08c6eec1eb02f69dc0d902ecfa95f901e0c4f3cf5a000901ba0182d7ab03000901ba01ee8cbd03000501ba01b5d96fa881258dab1eab8b16a1cd0e000701ba01afe102000601ba01d71ea1220cab06001a01ba01c801000501ba01bf02000caf299f09861cea9de2c09711a691eea6c107eeb6d585ef05e285fa8ceb02cfbcf1d7a501c9a4c49ae369b7dacafd2ff6b4e7f31ce0d2f1c509caf0fb9708e5c4c78f08c9d1c3ef02f796ed8502edf0c1a501e18ddb835a000901ba018ddbaf03000901ba01efd69902a9cecb7cde856fcc8d2599af1eab8b16a8e916000701ba01b0ed02000501ba013deb1ea1220caf07001a01ba01be01020000139d02000cbd29ad09861d8aef9bc8f511b9dcaa929307f7a9fbf0fd05e8c9b8dbb102d2b8d3faff01cb88b2b0996aaf888d8730acd591c91d8199bddf09d5dde9f508efbed8dd08d3ac8afd02fabfc89f02f18ed8ff01e38cc4f97ff0e29d3bd6e18522b4a9bd10a3a68d08c3a09304f5989b02a9cecb7deb9f70cab725c3bd1eab8b16c28b0cd6f70688cf03b4d701d3e76ef93eb11ea1220cbd0a8b09eb0983038101e701a5694d372321150f0b0705030113139c010201bd003b0101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_10Block19 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,true⟩,⟨1291,1,true⟩],1441,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_10Block18 (.nil))
      18 1793 0x6e1c1712030a3025090101010c0000002113081401060e0713050c2418010e1f000a04fe010601d9011aad98eefdcf0fe7f5a8fec90ba5d3e6b5eb0797fb92d0e705a2d1e2ffc303e1f1a291f902b2d3dbc5cd02a190e1a4af01b7ff83dcfb0183b694f9a160b0a0b6e53daaabf4a9460065019301270ba703001a02e701ef010bbf024f87caccf8ed0ba7289709862be7b1d38b1aa4b7b1ed08e1bd90cf0884eb9c8707ebaafee702d6f989ad02ceb8ffcd01cde29f9b5dc3f6f53d000501d40196d2a703000901d401ba8be103000501d40182ad6680f52280a71eab8b14b3b109a2ff0688cf038bd517000601d401c31ea11b0ba706001901d4010bb701030000000bab289b09861ab6c2b692b30fedc1ba8b850ba9d3a9bedf079ac0d4caeb05a4c0be83d703e39be394f502b3c09c98f902a1f788a69301b8c090f5af0183e4d59cfd60d2adb7b13dc085d1e52bf6f1deff1aadddec9908e4c9f9b30887d7a18b07ee8e80eb02d7f2b5d902cfafaaf901ceab86cf5de583817f0005029701a1d6ab030009029701bbd5bd030005029701aad966a581228cab1eab8b14bacd09a6a30688cf038ce1170006029701d71ea1270bab06001a029701df010bb30204020202110f0110030204010102020e0804030103111605030000280602010e0a1502012e020d070301011000000014031277080e060103010a3f000b028001ad289d09861abb9799dce50ff0a7c2d1a30babd38b8399079be3b5c7ed05a5b7ebc5e103e3f183d6b302b3f6bcc2cf02a2aa9be78501b8e0d7c1c90183fbf5aeeb60e3b3f7d73dcaf2c0c32bfed1e4f91ab2b189af08e690ade508898da3cd07efbfc1ed02d8af8bef02cfeac0cf01cecfbaa95df5c98777000501fb01a798ad03000901fb01bcbaab03000501fb01beef66b7872292ad1eab8b14be9b09a7f50688cf038da717000601fb01e11ea1270bad06001a01fb01d7010100000702011804141815031815020d0106010416000505e901142216161c0e2203080307040c0d000a0980010bb328a309861ac995c4bbfb0ff8d9dca3fd0bb1d2afd0c7079fcbd8bef305a89df48bff03e5f0e59aed02b5999dbfd102a3c3d6a9db01b9c2aba6970184c1d5e4b56196c7b8c92c95f1f6e71ac0aae0f108eae3cafb088dafab9307f3d484f302d9e58eb102d19c81d101cfbcd5b75ea79b9973000501fd01b7deb303000901fd01bee8f502a9cecb72fbb166ed9922a4b31eab8b14c98509aceb0688cf038ef91f000501fd0138ff1ea1260bb307001a01fd01bf0101000008010e08021701041411041b180d05020201010114000000160b0c091727060301180f090e0b2b001001f701bf28af09861ae59299faa71089be8fc9b10bbdd0f8eba307a79c9eacff05adea8598bb03e9f0a8a3e102b7dedfb9d502a5f6cbaf8701bb85d2efb361fceebaad2cc4b29ac31adc9e8ff508f48a85a70895f3ba9f07fbfd8aff02dcd193b502d3ff83d501d1978bd35f8abfbd6c000501f101d8eabf03000901f101c3c68902a9cecb73f4b567d9bd22c8bf1eab8b14ded909b6d70688cf03929d1f000601f101bb1ea1250bbf06001901f101169101010000043d072d19020f090c01030302040e000000080527040203230919180f06020226000803bf01010700810000000bc928b909861afcba8beea11097bcbaa8c70bc7cfe0c1c507adca839e8905b2bee8e2ed03ed9acaeb9702b9ee818a8301bca8b3ecb562d28efbeb2ceb92b8a51af3bea1e308fbea8ba1089d81c6e90882f4d08902df80c2a302d6a6f08301d2cd8e955fdd9ddb6e000501e001f4b4c903000901e001c7beaf03000501e001d9a368b3db22e6c91eab8b14f0df0e000701e00194fb02000601e001ed1ea1240bc906001a01e001ed010100000f01031801061218601402260705021105011218000801dc01e702000bcb28bb09861b818eefb8d3109aa2c2eee50bc9cfc285ff07aeece49b8b05b3b696a4f703edefebacd502baa4a1b3d901bcc8fab8cf62e395bc912cf2f2be9f1af891bef908fdb0bfd3089eb7c9ab0884a6918b02dfbd98b902d6e285d901d2f1c1ef5fede3e13bd6e1851ff9f6cb72000901dc01c8a39d02a9cecb74edb968c5e122eccb1eab8b14f4ad16000701dc0195c102000501dc0139f71ea1240bcb07001a01dc01e6010200000712011619301715070c050203010e14000701cb0115d902000bcf28bf09861b8ab8b6cdb7109feed3fba10bcdcf858ef307b1b2a6958f05b5a4f1a98b03ef9aacafd102bb90e2878501bd8a87d1836385a2bcdd2d82b2ca931b81b7f9a50980bda8b708a1a3ceaf088789938f02e0b6c4e502d7d8b18501d3baa9a3608eefed3bd6e1852084facf10a3a68d08c3a09304c9ecf902a9cecb7595e568e9ed22f8cf1eab8b14fbc90cd6f70688cf0396cd01d3e76ef93a8b1ea1240bcf0a8b09eb0983038101e701a5694d372321150f0b070503011315d8010201c4001d0101000100
      (by decide) ⟨720, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_10Block20 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,true⟩,⟨1291,1,true⟩],1329,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_10Block19 (.nil))
      26 3049 0x4e0101030f1d0203180a100a0c010e0f000603b80107008103000503ad010601d30118e4dbb4fee90eefd0b9b2bf0acfde84b6ad12000c01c10103c59fac928f06000601bb01028ff99abe8906000601b5017bceaef9a705006a01b0012601001b01b0011a9b010d9d024aae929efcbb0ad127c1098606e1a4c8d19104fac5bde69502a0b6edc5db01ad87a8909d5ad388ea83299a8fd38d18dcbccbbb089ee9c3e907c7d8aff107afda939102c2c88ffb02bac8dbdb01c1c4effd57000502a601c1cfff1da9bbd111cc8a9708feb5e904989ae702b9e0916b9efb68cadb1ffdd11eab8b1398970cd6f706b2dd02f49301dfa56ef935951ea1200ad13b001902a6010d8d010300000e040301020a091a02010e0a18170118020b09031400000006070314010328070116010111071b1401013000081c9e0101150202191318041501031602020a0d1011000c1fa8010601dd0118f2d9dfddff0ef882d385990ad5dda983db12000c01cb0103c79f8dd6c906000601c501029192d580df06000601bf017c948faef105000501ba0139f8a9a6f905001901b501050689014c01b001280ad703001a02fe01f7010cff024ad88d9f99fd0ad727c7098606e58cebc89704fdabc6acb302a1d9cec2dd01ade8fbf4eb5b869caaf529b1afe4fb18eab6a2fd08a3bce0ff07cbfab7b707b3eed69702c3fe92bd02bbfa9cdd01c2b28b8b7ff0e29d40e683d91dba81d711d681810983beff049ac9b102bb91976bdbbd6985dd208fd71eab8b13a3810cd6f706b6ab02f5e501e0a36ef935b31ea1200ad70196001a02fe01fb01000509a3010601d3011980d88abd950f80b4ecd7f30adbdccdd18912000c01c10103c99eef9b8306000601bb010292ac8fc3b506000601b5017cd9efe4bb05006a01b001260add03001a03a801d5010cf9024b82889fb7bf0add27cd098606e8f58ebf9d058091cef2d102a2fcafbfdf01aecacfd9b95bb9afebe729c8cff6e918f8affabf08a88ffe9507d09cbefd07b883999d02c5b494ff02bdabdddf01c39fa6997ff0e29d418ab7b31dcac7dd11dff7eb0988c895049cf7fb02bcc29d6c97ff69c0df20a1dd1eab8b13adeb0cd6f706b9f902f7b701e1a16ef935d11ea1200add0196001a03a801ea0103000019a9020009000601fa011993ab98e6dd0f8bcd8ef0eb0ae3dbd3e2f112000c01e80103cbf3f1a0fb06000601e2010293f8ddc6fd06000601dc017db6f0abf305000501d7013ac4a3ae8b05001901d2010506a2010a01cd010506a2010501c80101bfc1eca105000606a2018ca2f8930188e5f1f37ff0e29d59a1efaf11003901b0012e01001b01b00119a8010cd5024bba81cab4970ae527d5098606ee8092b3a50583ef84faf902a4d5b0e6b701afccea8aa15bfdc9ecff29e7d08ed1198afcef9708aea9cfdd07d5f4c98507bdc99da502c7a6edd702bf98b4b701c4b0f5817ff0e29d3feba48b1de0cfe511b4c48367000501d301a08bb302a9cecb6ce8d7639a9920b9e51eab8b13bca308eced0688cf02f9cf1f000501d30135f91ea1200ae507001a02fd01d40100050c92010601d80119bda699849f0fa4e3dbe8f90af5d9c1cafb06f9b8fb98b718000601c00103d1f395eea906000601ba010297c58d8eff06000601b4017f8891ccd105000501af013ba5f792d905006501aa01270af703001a039f01c9010cab024cb7f2cb8cdd0af727e70986058ca19ecdd302a8bdd3ddbd01b1f1e5b88b5d9784afd52aadb0c49b19b4e9f5dd08bca3a79f07e2dadfd707ca86e6b702cbc8f59d02c3acf7bd01c6f8c6ab5ab6e5e554000501f50192a1f703000901f501a7979102a9cecb6e9e9d639a9920eff71eab8b13dce108fbcf0688cf02fec51f000501f50136d31ea11f0af707001a039f01a4010300000006000601fa0119d4ce8af8990fb2e286c88f0affd8a9a19d06ffe6e089c118000601e20103d59db8b5df06000601dc010299c4eed3b906000601d6017ffcb2a5f705000501d1013bdc97bcaf05001901cc01050c91010a01c701050c91010501c20101c3b2ef8d0500060c91018f8efd97018bc8f3f77ff0e29d0d003d01aa012e01001b01aa011897010c8d024cfdeaa0e8cb0b8127f109860590f682988502aaccf5adeb01b394c6b58d5deca4f1932ad490e1fd19cc8a87cb08c483ad9907e9e8eca107d0feabc102cdf8a48b02c5d4e3eb01c8aec8ed5b89c48355000501d701adec8103000901d701ab8fb702a9cecb6f838b63aa83218e811eab8b13eee70983e90688cf0381a31f000601d701851ea11f0b8106001901d7010c8b02000508ee01d7020003000601d90119f59fc480f70fc6acc2b3e10b8dd6d480b30788da86f4cf0597b9c0e6cb03d9f29c809124000601b501029caaf799d706000601af0101819f93a2f906000501a9013ca891c3c105006501a401270b8f03001a02fb01d6010bf3024ddfdecc82e50b8f27ff098602adc8d7d1c501b4f8b4cac35ee3d2b39d2b8ab18bd319ecd0d3e508cef09bf707f3e2fdef07dad8f2cf02d1a0ffa502c8f2fbc501caadb2e35bfdaead4e000501d701d4ba8f03000901d701b0d1b903000501d70190a564a8ad21b88f1eab8b148889098fa70688cf03858d17000601d701cb1ea11e0b8f06001a02fb01eb0104000017c5020009000601d90119fec98b95db0fcbf8d3c09d0b91d69789a7078b9fc8eed30599a89beadf03db9cdd838d24000601b501029d919e9bbb06000601af010181cdd3c6d506000501a9013cbdeba0fd05006501a401270b9303001a02f801c4010be7024dfbdba1c1910b932883098602aeb598a4f101b5b9c1e2f75f85dfb3e92b99f197c719f5f78e9108d1fd84db07f6cf82f307ddbbf4d302d29aabd102c9e9a6f101caf69a975c9ebab94e000501d401dfbe9303000901d401b29b9503000501d401b8d164ccb921c4931eab8b148fa50992cb11000501d4019901000601d401df1ea11e0b9306001a02f801e201000509df010601d9011a839deee08d0fcededc86bb0b93d5f8cde1078cc2a9ebd5059a9fc9ace903dbf1fdc4cb24000601b501029dc4b1dcad06000601af010181e4f3d8c306000501a9013cc8d88fdb05006501a401270b9503001a039d01bb010be7024e89d9cca0a70b952885098602aeebb8cec701b5da88af915f96e5f48f2ba1d19dc119facaaba708d3c3b98d07f88585b507deedb5d502d2d781e702caa4bcc701cb9acdf15caf80bf4e000501f901e5809503000901f901b3808303000501f901cce764debf21ca951eab8b1492f309949d0688cf0386df17000601f901e91ea11e0b9506001a03b001dd0103000017ab0200090006028e011a8cc7b5f4f10fd4aaed92f70b97d5bbd6d5078f87ebe5d9059c8ea4b0fd03dd9cbec7c724000601ea01029eaad8de9106000601e401018293b3fc9f06000501de013cdeb1ed9705001901d9010503cc010a01d4010503cc010501cf0101c6dcf1c505000603cc0191c781bf018df99a9f7ff0e29d0d003d01b7012e0b9903001a03d001aa010902020202130907090c0406010716010109080114054ea5d6a1ded30b992889098602afd7f9a1f301b69b95c7c55fb8f2f4db2bb191a9b51a83f0e5d308d6d0a1f107faf18ab907e1d0b7d902d3d0ae9302cb9ae7f301cbe3b5a55cd08ccb3bd6e1851ef08499690009029901b4c9df02a9cecb70f5936582cb21d6991eab8b149a8f0997c10688cf0387eb1f000502990137fd1ea11e0b9907001a03b701d50104000006120f0a170118140103111e010c030701021218000903a2011791020004000601ff011a9ac5e0d4870fdcdd86e5d10b9dd4e0a4830792f08edcdf059ef4acf79b03df9ca08c8102b0fada9ef5029fc493a0e730000601cf010182d994b1e906000501c9013cfef8b9b105001901c40106ff95afcb05000a01bf0102aab1e59905000501ba0101c7c7b29301b384a38f01929582c9018ec5a3e97ff0e29d5d81dedd5adad0fd200039019e012f01001b019e011790010bc9024ecfd1a1fc950b9f288f098601b6fce9ac935fec86b5cd2bc8b1bba31a91eabd9508dba3bf8707ff9391ff07e5e4fadf02d586b0d502cccca8f501ccd0d0b35d81dedd3bd6e1851f80ca9f10a3a68d08c3a09304b6f8a902a9cecb71b1d565b8dd21e89f1eab8b14a4f9099cb70688cf0389bd01d3e76ef9389b1ea11d0b9f0a8b09eb0983038101e701a5694d372321150f0b07050301130bc8010401a2002b0101000100
      (by decide) ⟨664, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_10Block21 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,true⟩,⟨1291,2,true⟩],1785,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 227 0x10c50200053301c30220180e130801050d072d08010c0510c10211021a1b10070a0807180f08010a020102020701142800052f01b10100052f01a502201702100619010118110b1102020e0510a3026f010110071c1c220e1c08010b010e05040000109502010000108b3000050601f70100050601e50100050601df0100050601db0100050601d70100050601d30100053901d10210080f05041811180204013003110201010112050fcf020300000fc502020104290215011c032f010d0b010e050200000fb93400050601b30100050601ab020100000f9902010900430101000100
      (by decide) ⟨892, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_10Block22 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,true⟩,⟨1291,2,true⟩],1627,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_10Block21 (.nil))
      36 235 0x12db021001030e0802182b05040c041c030f07100512d91700053b01c7020318041121181107180d010504020e05020000129d17000506019102010000128b0210101506191416331002020201050e05128702030000128702141102051c2a02181403011503010e0512853300053501d90100050601d30100050601cf0100050601bd0100050601a90100051d01a7020603071101451704131a03010c0511a50203000011970201000011891e00050601ff0100050601f70100050601ed0201000010d30201010101131e0413551b0501021918031402120510d10203000010cb02012600450101000100
      (by decide) ⟨813, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_10Block23 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,true⟩,⟨1291,2,true⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_10Block22 (.nil))
      36 234 0x158d0203050101161a040e02045e1103171c0318011205158b0203000014e7020407141404291a011c0b02010303042f000601900114cf0200050601ad01000506019b010005060191020100001481021902152a020601121e03090407020e0513fd1a00054101eb0100050601e10100050601cb0100050601c101000506019f010005060197020100001389020e05050c1f040115030f08011811070d0b01120513850203000013830201000012fb02410707280122070403181c0906040101100502000012ed0204110c0a0302182d033002090d010e0512eb0203000012e902015d00470101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1259component_10Block24 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,true⟩,⟨1291,2,true⟩],1375,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_10Block23 (.nil))
      36 311 0x19af0200050601cf02010000189d0700050601dd0100050601cb0100050601c10100050601af020100001795020813011e12061501090f1c170c0517930203000016f5020f0d18390f12051b0a0101050301012e00071e01e50201000016dd021d19061107290711110c020904090201101900051a01c502170211110e1811040113071701020b0902011205020000169702070516040f0912363e0802300f0a0e05169502045c03020319110107020a01010404010101124200052f01f302310518090c02012a050f030303020e0515f102012d03180e030501011101050118020209040701140504000015eb0206130f0a1828060101040e0624010b01100515e74500051901dd0217191305180f02072c040d0704010e0515d90203000015d51a00050601c90201000015b302010900450101000100
      (by decide) ⟨687, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_10Block25 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,true⟩,⟨1291,1,true⟩],1293,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_10Block20 (.nil))
      17 2266 0x1402020214040810182c0201011a0b030403011300071a0105010301030e0c090f140478181802020c04040114000a0ec1011ded020004000601dd0117cfc2c2b2a906000601d7010a8fe5d3a7ed06000c01d10103aff79be2cf06000601cb01028394aaa1c906000601c50175e6aabde705000501c00136fcc7839f05001901bb01050a88014c01b601280a9103001a039f01ec010ef90246eec7c796fb0a91278109860e968ea7eaff06b8cca9b0d104dcda8da3d50292eee3909b01a4f5d589dd56b1b8e0c327a28e94cd17c7d5a5fb07ed9cb7a9079a97dfb10783a9f2d102b3b2cabb02abe3a69b01b8b7f9bd53eaf1b33dbda8bf1bf8fb9110e296d708c8a9a903feffa702aaffd16699bb639a991ebd911eab8b12a4d708a7f9068c9d02e2d301d4e56c9932d51dc1210a91019c001a039f01f601040000040417271d0104140317100b0c12000a03bf010601d80117d8ec89c78d06000601d2010a93e596b0e106000c01cc0103b1a1dce5cb06000601c6010283fad1a3ad06000601c0017694eae1c305000501bb013792a0e0db05006501b601270a9503001a03bf01c9010eed02478ac49cd5a70a95278509860e9bdab8f7bb06bb91ebaad504dec8e8a7e90293dba3e3c701a5b6e2a29156d3c5e18f27b1cea0c117d0fbe0a707f0a9a08d079d83e4b507868cf4d502b4abf6e702acd9d1c701b980e0f1548bfdbf3dd5cafb1c83ff9510e8e5f308cbda8d0480c98302abf5d566c1e7639a991ec9951eab8b12abf308ab9d068ed102e3df01d5b96c9932e91dc1210a95019c001a03bf01e40103000014020402100801010b0d181305260802020605010204040118000000031104020118030b0a1815031812030431000b0ede010601d80117ddc0ed91bf06000601d2010a95e4f7f59b06000c01cc0103b1f6fda78906000601c6010284ade4e49f06000601c00176ac8af3b105000501bb01379d8dcfb905006501b601270a9703001a04a701b9010ee1024798c2c7b4bd0a97278709860e9ec0c1bdd906bcb4cca7d704dfc095e9f3029491c48d9d01a5d7a8eeab56e4cca1b527b9aea6bb17d5cefdbd07f1efd4bf079eb9e6f70787beb5d702b4e8ccfd02ad94e79d01b9a594cb549cc3c53de1dc991c89c19710ec8dc108cdb2bf0481adf102acb0d766d5fd639a991ecf971eab8b12afc108acef068feb02e4a501d5e36c9932f31dc1210a97019c001a04b401dc01030000090605010216043e090114040e08040a020b1218000a04b6010602e70117e6eab4a6a306000602e1010a99e4bafe8f06000c02db0103b3a1beaa8506000602d5010285948be68306000602cf0176dacb978d05000502ca0137b2e7acf505001902c5010504b6010a02c0010504b6010502bb0101b5a0a4df01b384a38f0184e0eaed0181bbd18d7ff0e29d54bdcfd152b1caf151b0bec13df9fed53cb5b6f53bd6e1852ca0a3cf2b93f0af2ad0a0df1c94c59b1bbb98fb1b9094eb1ac6c8c919f2a9e919c9e0b910f2dcdd10bd8efd10a3a68d0c88e6e70be2c1c70bd088f708ecedc308d0e3a308c3a09305d0f49f05bf84ff05b6b7af0482f7cd03f695ed03f082fd0190002501c3014601001b01c3011d97010404031d030a040f0201091014040e0547b4bf9cf2e90a9b278b09860ea48cd2ca9506befa8ea1db04e1aef0ee870294fe84e0c901a698b686df5786d9a28127c8eeb2af17def5b7e907f4fcbda307a1a5ebfb078aa1b7db02b5e1f9a902ae8b92c901b9edfbff54bdcfd13df9fed51c94c59b10f2dcdd08d0e3a30482f7cd02ada6db66fea9639a991edb9b1eab8b12b6dd08b09306929f02e5b101d6b76c9933871dc1210a9b01aa001a03b101cb010300001b011501010318181303020e05031a0d07010202141a000a0783010601e2011882e789e4cf06000601dc010aa5e38498eb06000c01d60103b7a181b2f906000601d0010287c780ebaf06000601ca0177e68c82a105000501c50137f3f4c5a905001901c00106ff95afcb05000a01bb0102aab1e59905004201b601290aa703001a03a601b901000503a60188b59daded0aa7279709860eb4f185efc906c6cad48fe704e6fb81fac30297c3c6dacd01a7dbddcffb57ed80a3e527f7aed68b17fae8e6ed07fea2f7cf07a9e9fb870792cabde702b8cdfead02b0ee94cd01bbc8b29b55a0f3f53ec2e6891cb5d1a71186cab108daf5cf0487d4e102a9cecb67f7ad639a991effa71eab8b12ccb108b9ff0699bb02e8d501d8b36ef933c31dc1210aa70196001a03a6019c01030000051302011503027432040a020204020315000a03d6011cab020004000601d8011887bbedaf8106000601d2010aa7e2e5dda506000c01cc0103b7f6a1f4b706000601c6010287fa94aca106000601c00177fdac948f05000501bb0137fee1b48705006501b6012701001b01b6011caa010e9f024896b3c88d830aa9279909860eb7d78eb5e706c7edb58ce904e7f2afbccd0297f9e784a301a7fca49c9557fe86e48b27ff8edc8517ffbc848307ffe9ac8107ab9ffdc90793fbfee902b98ad4c302b1a9aaa301bbece5f555b1b9fb3ecef7a71cbb93a91189f1ff08dcce810488b9cf750005029d018bc3639a991f85a91eab8b12cfff08bbd1069ad502e99b01d8dd6ef933cd1dc1210aa9230019029d010e950104000006221304180114010310160c0a0109010117000516010f07030312110801010f1c053003090309011213000718010b0335031703171417060d06010103011011000a0390010601d8011895ba988e9706000601d2010aade28aaad306000c01cc0103b9f683b8f106000601c601028993ceeef706000601c00178c38cc9d905000501bb01389fa880a105006501b6012701001b01b6011bfd010e890248c0aec8aac50aaf279f09860ec089a888c106cbd5d883ef04ead8b882eb02999cc881a501a8ddf880e358b19aa4fd2896aeedf3188db5dbc50884bcc99707afc2858f079890c1ef02bac0d78502b2daeba501bcda818355e38c8d3ef3ab811ccbd9af1193e8e908e1d797048ae89902a9cecb68c885639a991f97af1eab8b12dae908c0c7069ea302eaed01d9db6ef933eb1dc1210aaf0a8b09eb0983038101e701a5694d372321150f0b07050301130dfe010301ba00190101000100
      (by decide) ⟨646, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_10Block26 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,2,true⟩,⟨1291,1,true⟩],1785,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 219 0x10c50200052f01c3020501140511136c103c1202010c0510c10212020505010c09011b411f090b030101102400052b01b10100052b01a5020b062c161336010d060203010c0510a3020d160d2532020509030201010c05040000109502010000108b2c00050601f70100050601e50100050601df0100050601db0100050601d90100050601d30100053901d1020c01040b09180410046b08043103110510050fcf020300000fc5020406010e0a041417015c150631090e0210050200000fb93400050601b30100050601ad020100000f9902010900430101000100
      (by decide) ⟨892, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_10Block27 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,2,true⟩,⟨1291,1,true⟩],1627,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_10Block26 (.nil))
      36 246 0x12db02160a28180a0e07020f010a0512d91100053901c70215030107220a180b0a0317220f010e05020000129d17000506019302010000128b02020404580863302f1111030d0c051287020300001287023b0d0414180612130515031403010c0d100512853300052901db0100050601d30100050601cf0100051d01bf02101f1916010112060a1412010c0511bd1200052101a90100052101a7020d2517010a0c020b0805130511070c0d100511a50203000011971c00050601890201000011810700050601f70100050601ed0201000010d30205016001130547010b0d4506070f0e0510d10203000010cb02012200450101000100
      (by decide) ⟨813, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_10Block28 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,2,true⟩,⟨1291,1,true⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_10Block27 (.nil))
      36 230 0x158d0219011e11020103011811060114042901020103011405158b0203000014e7020a07011e150132120611070901080601100502000014cf3900050601ad01000506019b0100050601910201000014810203184601011103041206090807010e0513fd1a00054101eb0100050601e10100050601cd0100050601c30100050601a1010005060197020100001389020d051e181404130511040318090105050401120513850203000013850201000012fb020c0733100c0c0c1e1b030c010c0502000012ed020f0b32181404061e0e1203020c0512eb0203000012e902015700470101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_10Block29 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,2,true⟩,⟨1291,1,true⟩],1375,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_10Block28 (.nil))
      36 310 0x19af0200050601cf02010000189f0700050601dd0100050601cb0100050601c10100050601af020100001797020501072a120473010618180210020203100517930203000016f502050801140844131d0207010804030e3200051e01e50201000016dd0202021815030425071301041a070906011800061801c5020c0904011811061219052f0407010c03100502000016970219060b26161505120501181001080e0516950219070a0a1b080b1e3002070b02010101103e00052901f3020e0c061415030c3a01011c0d07010e0515f1020a06080c0c11113c1c02050903040e0504000015eb020401030201011c1416025c0e0e2a0f010e01120515e74100051d01dd021209180302172a1906180901070104010101120515d90203000015d71e00050601c90201000015b502010900450101000100
      (by decide) ⟨687, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_10Block30 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,true⟩,⟨1291,1,false⟩],1293,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_10Block25 (.cons rankEight1155Head1259component_10Block24 (.nil)))
      21 1453 0x1df502000a912781098601edcfe9a5efc94f9acde1fac348d58dbf839b46eec7c796fb189caf95818917cfc2c2b2a90ec49ca69a9f06cdc785ddb104ec89b7b3b50299ed81f4bb01a98e9adfbd56b1b8e0c328a1edfead17c7d5a5fb0886e2e68961000601d401b3b2cabb04000601d401b8b7f9bd53eaf1b33dbda8bf1bf8fb9110e296d708c8a9a903feffa702aaffd16699bb639a991ebd911eab8b12a4d708a7f9068c9d02e2d301d4e56c9932d51dc1260a9144001a01d401f4010200001dd302000a952785098601eeadd094a9ad4fb9f086e38f48f1e595e2c7478ac49cd5a718a5f787a0ed17d8ec89c78d0ec9fad193db06d094eadab504edfe9b86c9029adca3c8e701a9d0fbdef156d3c5e18f28b1e0c1a117d0fbe0a70889f9d9ed66000701d101abf6e703000701d10180e0f1548bfdbf3dd5cafb1c83ff9510e8e5f308cbda8d0480c98302abf5d566c1e7639a991ec9951eab8b12abf308ab9d068ed102e3df01d5b96c9932e91dc1260a9543001a01d101d201000603a501972787098601eedcc3cbc69f4fc9c19997b549809181929d4798c2c7b4bd18aadb80b0df17ddc0ed91bf0ecce9e6d0b906d1bbdd98f704eef8ccf093029b93f4b2fd01a9f2ac9ecb56e4cca1b528b9d9e2db17d5cefdbd088bc593df5c000601d401b4e8ccfd04000701d401a594cb549cc3c53de1dc991c89c19710ec8dc108cdb2bf0481adf102acb0d766d5fd639a991ecf971eab8b12afc108acef068feb02e4a501d5e36c9932f31dc1260a9743001a01d4010503a5011da102000a9b278b098601efbaaaba80834fe8e3be8081499ce8d7f1c947b4bf9cf2e918b4a2f2d0c317e6eab4a6a30ed2c891c9f506d489c295fb04f0edb0c3a7029c839687a901aab58d9dff5786d9a28128c9cca5cf17def5b7e9088edc87c361000601d101b5e1f9a904000601d101b9edfbff54bdcfd13df9fed51c94c59b10f2dcdd08d0e3a30482f7cd02ada6db66fea9639a991edb9b1eab8b12b6dd08b09306929f02e5b101d6b76c9933871dc1260a9b44001901d1011da002000603a501a72797098601f1d3df85adaf50c6caacb9e549f2efdc8fcd4888b59daded18d0fac9afef1882e789e4cf0ee3e392b6a906dbf2f18d8704f6cbdbbce3029ed0fb84ad01abfdb09c9b57ed80a3e528f9a3eeab52000601d40198a0e2ef04000601d401b8cdfead04000701d401c8b29b55a0f3f53ec2e6891cb5d1a71186cab113000501d40187d4e102a9cecb67f7ad639a991effa71eab8b12ccb108b9ff0699bb02e8d501d8b36ef933c31dc1260aa72b001a01d401c1010100001cb302000aa92799098601f282d2bccaa150d69bbeee8b4a819bc7bfa34896b3c88d8318d5dec2bfe11887bbedaf810ee6d2a7f38706dd99e3cbc904f7c68da6ad029f88cbeec301ac9ee0dbf557fe86e48b29819d8fe55c000601d10199ec9ce104000601d101b98ad4c302b1fcc7f901bbece5f555b1b9fb3ecef7a71cbb93a91189f1ff08defeb30488b9cf26000501d1018bc3639a991f85a91eab8b12cfff08bbd1069ad502e99b01d8dd6ef933cd1dc1260aa923001a01d101b201020000000aaf279f098601f38face2a0f751858ef68afd4aac9f89cea548c0aec8aac518e48aadefb71895ba988e970eef9fe8a9a106e18ebb878f04fab5a2e38b02a0afbead8501ad82f29b8358b19aa4fd299988f49317b9dbceb9089ececab707e8c99a9302bac0d78502b2daeba501bcda818355e38c8d3ef3ab811ccbd9af1193e8e908e1d797048ae89902a9cecb68c885639a991f97af1eab8b12dae908c0c7069ea302eaed01d9db6ef933eb1dc1260aaf0a8b09eb0983038101e701a5694d372321150f0b07050301131c85010100001aa3020901140412052743030d0a051aa102130c010218011917270a15050c0b0e051a9f0205000019ff021340121e011502011802070102060502100519fb0271011704031810201501020711020b070203120504000019db020102b100270101000100
      (by decide) ⟨646, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_10Block31 (hcut03 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,false⟩,⟨1301,1,false⟩],1303,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,false⟩],1303,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,false⟩],1293,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons hcut04 (.cons hcut03 (.cons rankEight1155Head1259component_10Block10 (.cons rankEight1155Head1259component_10Block9 (.cons rankEight1155Head1259component_10Block14 (.nil))))))
      20 1905 0x1da1020300080aaf01e9c3d592a1f74debf1dbb5fd0c00060ab50145a980ffc0870600060ab501178dd5d595ad0ea494fbd0a106befdf2b08f04e1b1d3f08b0294ffa6908501a69996f08354c0cf9def27c985b9931785feab873300050ab40107d7aa8ead0500060aaf01acd9d1c704005f0aaf01a0010203000a0aaf01e9f1cefd85ad4dfb9aa9d78f0c00060ab50145b6d2f9fedd0600060ab50117929bd3aa9f0ea6fcd997db06c0a1b496b504e2a9c8b2c90295b5e6dce701a6b9f0eaf154d19fd1d527d0ea8da1178ac2e7dd07f6c8b5ed07d8ebcd9f3d00060aaf01ad94e79d0400640aaf01080ab201eacdc2d2cc994e99ebc699b30c00060ab80145d1f6eefc890600060ab801179ba7cfd4830eaccc94a6cf06c2e8b7e38104e499b1b7c50296a2e7f6ab01a6fba4e0cd2400050ab20127e0b3b5bd0500050ab20107f9d78ad907dbeecb830a00060ab201ae8b92c90400050ab2017cdb84bd0400560ab201ef010103000d0ab201ece19dd3a0dd4ef5df9be09f0c00060ab80146a3e2cdf48d0600060ab80117b6cbc4d1af0ebdbac5d3ab06cabdc2c8e504e9e8ecc6b90298e9ebc2f701a8bfc0c1e12400050ab201288f8fae910500060ab2018383899d07e4f7c4af0900060ab201b0ee94cd0400050ab2017cdb84bd04000d0ab201daf5cf0300530ab201ed8f97be84934f8587ea81b10c00060ab80146b1b4c8b2e30600060ab80117bb91c2e6a10ec0a2a39ae506cbe184af8b04eae0e188f70299a0ac8fd901a8e09abccf2400050ab2012896f4829f0500060ab20184cab3d307e6b983a10900060ab201b1a9aaa30400050ab2017cdb84bd04000d0ab201dcce8103004c0ab201d902000aaf27a5098601ee9984feaeb54fb381d4e4e748ebbfabb5df46daaab7eee518a3eab991f517c8e3bda4f70ec8d9bbf19306cfcbc9e1fd04edc8bed0b1029ac3edf5ff01a9c2a8ad9958e5e4b08728aea1fec9189be198df0889a0b2f507eafdbff702bbfbe39f02b2daeba501bdcaa1f97cdb84bd3f98e0d31cdcdabd119e838b08e1d797048d9f9b02b1f4ef69869f63d59b1f97af1ebd9112dae908c0c7069ea302eaed01d9db6fbb33eb1dc1260aaf01b400190294011bd801020400050998011302070a0d01181105021106010f08011802080608011617002a098c010a95278b098601f0c9f08eb8f55098d084e8a749c8dba8f59f47b4e8ea91a518c2f3e2fcb517e6f8a3b0b70edbabeecad306d888a6d0bd04f3e3fa98f1029dadb7c5bf01ab9ba1a9d957878bfddd28e1f5d38917df83a2a50893caddb507f5818bb702b5e3ade567000601d101b9eee8a354be80ed3dfaa2e11c94d5cf10f2e6c908cbda8d0482f9f902abf5d566fee563fcc71ec9951ebd9112abf308ab9d068ed102e3df01d5b96c9932e91dc1260a9544001a01d1019f01010000000a97278d098601f0f99bbd80b750a8b3e9d5bd49d798a1cce547c2efbdf6c718c7ddb5eef717ebcfe9fced0ede9eb9f5e106d9b0e092cf04f4dfbdfccb029de5cadbc501abbcf9d0c357989cd0af28e9f8b1d317e3d9a1c708959889f763000601d401b6a0a88704000701d40193b1d154ced0df3e86bb9b1c9a9af510f6909308cdb2bf0483dfa302acb0d767938763d59b1ecf971ebd9112afc108acef068feb02e4a501d5e36c9932f31dc1260a9743001901d4011d8f010100001cef02000a9b2791098601f1d7f29a8fbb50c7fbb3afe949f49292fbf147defce5c18b18d1b0dbd3fb17f4fef795d90ee483d0cbfd06dc81d396f304f6d6c5c3ff029ed5f187d101ac80aa9e9757babdf5d328f9fdeee717ed85a08b0898b2e2fb67000601d401b79a9ccb04000601d401badcc4ad54eff0c33e9eec8f1ca5a5c110fce3a708d0e3a30485a9f702ada6db67bbcb63d59b1edb9b1ebd9112b6dd08b09306929f02e5b101d6b76c9933871dc1260a9b44001a01d401ee010200001c9302000aa7279d098601f3f3f6b1bcc751a6d290beed4acaffe7899548b3a4dca0d718eeaacd838718918c9ee09d0ef5b394ced106e3f4aca3df04fcbbdc9a9b02a1a6e48bf501adcabc879358a1a1e5bf29aa8ea6a31889899bd708a282ee8766000701d10187fa9703000701d101b7fcc155d3cfef3ee7feeb1cc6c5a51190dce313000601d10189f302b088e768b59763d59b1effa71ebd9112ccb108b9ff0699bb02e8d501d8b36c9933c31dc1260aa72a001a01d1019201020000000aa9279f098601f4a3a1e0848951b6b5f5ac834ad9bcdfe0db48c1abb085f918f3949ff5c91895e3e5acd30ef8a5dff9df06e59ce5e5f104fdb79ffdf502a1def7a1fb01adec94adfd58b2b2b89129b29184ed188ddf9af908a3d09ac907f1f2b6cb02bac4f4b902b4e9b9a101bcdcc5ef55e49fe13ef497a51ccc8acb119486ad08e9b4eb048aef9d02b0c3e968c9b963d59b1f85a91ebd9112cfff08bbd1069ad502e99b01d8dd6c9933cd1dc1260aa90a9109eb0983038101e701a5694d372321150f0b07050301131c83010100001bd70270020611050213040117011107180e0c0e020202020116051bd5020708030519100615061717010118020a0505020114051bd30205000019fb023709460a4701020a09040a0519f70203000019d7020102a900290101000100
      (by decide) ⟨646, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1259component_10Block32 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,true⟩,⟨1289,1,true⟩],1823,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      27 2085 0xe9f2b8d098613f1f0a0e0ab09859be0abe506d0d08af5b90381decae3f701e7b8e088e1799ddcfebf378dc1c59121888ddcd70b82d9f49d0a8e95f1c509f086bddf03afb1fb9703a5ace9f501b8f0ebd375d3b8ef3c98d8a35a000501af01e7acd903000d01af018fb6976386c32aeb9f1ea58912adfb0bd7b7068fa902e0bb01d5d11b000601af01210e9f03001a01af019701010000108d02000ea72b950986098aa5e393bd06d4ace2a7f10383b7a186bf01e8bae0d0d979e1e9bcc737acbbca89219ad6f99f0b88f2a8b50a93eceb9d09f5ccc1e703b1a4a3df03a799c0cd01b9d8d8bb7695c3f73cbac08b1b8ae4a910f0e59164000d01ac019086df6386c32b83a71ea58912b8a30bddff0692e102e0bb01d6c91b000801ac01a701001901ac01108c020006078c01b72ba509860994b9e8e2ed06dbe6918ce10386e8cdcbcf01eabee1e0c97aea82b8d737eaafd3f921bfe9b2af0b95a390e50a9f9adecd0a80d8c9f703b588f4ef03aaf2edfd01bba8b28b7799da873cfe8fdb52000501af0183d68103000d01af0191a7ef6386c32bb3b71ea58912ccf30beb8f0699d102e0bb01d8b91b000801af01b701001a01af01f9010005038401e902000ec52bb30986099dabadd8a706e2a8aa85830389e3e4c88d01eca2a2debb7be198a5a538a0c59ccb21e0a9c4ad0ba08dec8f0aa992f3c70a8ab3918503b8b0fbed03ae9185d701bcde90c1788dadb53db9a5b156000501d5019498e303000e01d501b4ed6386c32bddc51ea58912def90bf6cd11000801d5018b01000801d501c501001a01d501e801020000090134010501880329011705030c0000000810012d0a120116020f1c110c23000d08d701cb2bb9098609a192efe68906e58debcaed038b86a5a28301ed83e394b57c94a1d3eb38b7e0e0a521eea0b9e30ba4e093a10aadb48ee90a8ec7d48b03b9e6daa303afc2c6d901bdac828f78bef5db3dd2d39f52000501af019ba38d03000d01af0192f1a36386c32befcb1ea58912e6d70bfbc312000701af01dae502000801af01cb01001a01af01e1010100000fdd02000ecf2bbd098609a3d7f199f506e6fc97a489038bf2d0b3a701edc4e3b8b17cb6a7f2ef38c79de2e121f7c588870ba7ecadad0ab09fcbd50a91aad68f03badfeec703b0b8f28501bddff8c378dffb9f3de3c7935c000501ad019fffa903000e01ad0199c76386c32bfbcf1ea58912ebeb0bfee711000801ad01a101000601ad01200ecf03001a01ad01dc010203000704a901db02000ed12bbf098606e7f3ad90d7038ca8e5fbf901ede5a3caaf7cc7ab82b138cefca3ff21fc97af990ba9b2bab30ab1d5aa8b0a92dc979103bb9cb8d903b0f487db01bdf9f3dd78f0be813dec818d50000501a601a2adb703000e01a601add96386c32c81d11ea58912eeb50c80b911000801a601bf01000801a601d101001a01a601da01000508bf010ed52bc3098606e9e1d8e9f3038d95918d9d01eea6a3eeab7ce9b1a1b538deb9a6bb2285bbfdbd0bacbed4bf0ab4c0e6f731000701d60195ccfd03000701d601adea917991c3c507000901d601a789d303000e01d601d5fd6386c32c8dd51ea58912f3c90c83dd11000701d601dbfb02000801d601d501001a01d601d501010000430201010106091c161a021b2b0401011000000003010110081403141b010118171105020101122c000b02f901d72bc5098606ead8eed6c1038dcba6d5ef01eec6e480a97cfab4b0f738e697e7d9228a8ea4cf0bae84e1c50ab5f6c5ad30000601ad01bcd2978f04000601ad01bec7e5ab79a28607000a02f901a9b7e103000d01ad0193ea8f6386c32c93d71ea58912f6930c85af12000701ad01dc9902000801ad01d701001a01ad01d301000902f901c902000ee12bcf098606efacdbf5c7038fda92c18901efe9a4da9f7dcfc3fec1398cf0adef22a1a9e8a90bb5e3a2e30abd839dbb34000601cc01bf8189e904000601cc01bfc9cdad7789bd8308000901cc01b59ea703000d01cc0194cee96386c32cb1e11ea5891383850c8dc912000701cc01ddaf02000801cc01e101001a01cc01c8010200002e0a09020202311305010a0000002a160d28010101181004010318010e22000a058c010eed2bdb098606f4f7df819b03929f93f4f501f1aca5c6937eb5d6dbcd39bba7b5a322bd97d3950bbf87f1870ac5c5d3ff31000601a701c1ecc6d504000601a701c0e5b0c977eaa6a708000901a701c3b2fb03000d01a70195c7d56386c32cd5ed1ea5891392c10c97b512000701a701dee302000601a7011f0eed03001a01a701bb01010000010700810fb502000ef32be109860393c1d4ceeb01f28de5fc8d7ee8e08a9339d2c2f8fd22cb8ec8cb0bc3da98990ac9e6efa138000601a301c3a2a58b04000601a301c1b3a297789adaf908000901a301968cff03000e01a301848b6386c32ce7f31ea589139a9f0c9cab11000701a301dfbd02000801a301f301001a01a301b4010200000faf02000ef92be709860394e495a8e101f2efa6b2877f9be9b8d939e9debcd722d985be810bc8acbfab0ace888ac3340006019501c4d883c1040006019501c28193e578cb8fcb0800090195019d829d03000d01950196c0c16386c32cf9f91ea58913a1fd0ca1a1120007019501e0970200060195011e0ef903001a019501ae01020000000f8b2bf909860180b585c4ab3aafb187e52382ea9ea30bd6a3b4e10adaebdca906fde3eec903c8f99ee302a9f6cfc301c3eae8cf5bb1ecc73bcaf6a71b8ae4a911b1e1f708c1c7e103efa0cf02a993c90197f5e36386c32db08b1ea58913b9970989cf0687b502e0bb01d3bd6ee332ad1e9b1c0f8b0a8909eb0983038101e701a5694d372321150f0b07050301130f9b0101019800330101000100
      (by decide) ⟨911, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_10Block33 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,true⟩,⟨1289,1,true⟩],1699,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_10Block32 (.nil))
      31 2181 0x11d302000da32a9109861ef2c1c1c6a912c4dac0f6ff08b6c0b4e4d10696f3c0a7d502e7c091cc9b01d7d9d7addd70fe9bbcc333adddf8cd1ee89ee1fb0aa2dfcba909b69293b1099a88fee303928686bb0388d8aaa156000501bb016dd38db304001901bb0185d5bb6386c327f6a309000701bb01f1db02001101bb01a301001a01bb01d201000501bb01c102000dad2a9b09861f89e4e3e1c712d2d688d49108bcecf8a69f069bc7adc6db02e9cefdb7b501d8fc9887d371d3ab8a8d33d4b6bee31effbaa5d50aaabe8cc709bd9eebbf09a180c3ed0394b4f995038b8096cf55000501d1016ea5db9d04001901d10186ba956386c32894ad09000601d1010af9f503001101d101ad01001a01d101c001000504be01030f082b16082c040c030202060e0e000805f501ad02000db92aa709861fa5dbf39beb12e3b791f78d08c4bbfcc1e306a192b0d2af02ec93feeba101dabf98f3c772b9bde7993482edc6971f9ba890c10ab3e2daeb09c5e1a28309a9a9c9f90397a0b681038de398d355000601b80188ebe903001a01b801b3816386c328b8b908000701b80183e102001101b801b901001a01b801ac01000605ef01bb2aa909861faaafe0baf112e69cd3bcf708c5debd9bd906a289c6befd02ecca94b3f301dadfd985c572cac0f6db348acc87b51f9ffab7d30ab5a8e7f109c79780b909aadb8afb0397dd8093038e9eaea951000601b50199aecb03001901b50187c7936386c328bebb09000701b50185b302000f01b501220dbb03001a01b501a901010000119902000dc52ab3098612f4989b9a8908cc8b80dda706a6ddb3de8302eed9809f8d01dc8299dfbb739fd0c4a534b1a4cdcb1fb795fbad0abd87a98f09cea3d8c709b1d2d085039a8bf2ed0390c69ad755000501b5016febfcb504001a01b501abed6386c328dcc508000701b5018dcd02001101b501c501001a01b5019801020000118d02000dcd2abb098612ffaea1b1b108d19583c4ff06aaba8b90bb02f0b1d6c1d501dd849aa7b373e3dd82ad34d09ed2c31fc9df97f50ac39fdda709d3fad29f09b798d48d039bfe9bb50392b2f1af55000601cd01ae87bd03001901cd0188fcb56386c328f4cd09000701cd01949502001101cd01cd01001a01cd018c0102000002020117190510010254111201182c051500080bb801118302000dd32ac109861387dee682ef08d4fcc5d2e106ad9fccd6a502f1d4979bcb01dde5daddad7496e6b0f334e7ba969d1fd7d68dab0ac7f284b909d89bedc109bbad9793039db3f9eb0393e4b2b150000501b20170dfcfe304001a01b201b8eb6386c32986d308000701b201998b02001101b201d301001901b201118202000602eb01d92ac7098613908faad4ad08d8e487e0c306b0858e9c8f02f2f6d7f5c101dec79b93a774c9efdfb934fed5d9f71fe5cd82e10accc4abcb09dcbd88e309bfc1da99039ee9d8a1039595f3b34b000601b90191988903001901b90189f5a16386c32998d909000701b9019e8102001101b901d901001a01b901f9010100000107008110f102000ddf2acd09861398bfefa5eb08dccbc9eea506b2eacfe1f902f49998cfb701dfa8dbc9a174fcf98dff3595f19dd11ff3c3f8970ad196d2dd09e0dea48509c3d69d9f03a09fb6d70396c7b4b501b2e0e2f571c2e0af3bcaf6a766000501b201a088ff03000d01b2018ab1d76386c329aadf09000701b201a2f702001101b201df01001a01b201f001000508cd010df12adf098613b1d1bd9aa508e8829097cb06bb9b94b3b702f880dadd9901e1cd9ceb8f76969599d135dbc3e8df209da8d8b90adf8dc89309edc1f5eb09d093e6b103a4c0d1f9039adbf7bb01b49bd9fd72d7b9a13c899dff59000501b201b1889703000d01b2018be6f96386c329e0f109000701b201b1d902001101b201f101001a01b201d501000601b201f72ae5098613ba8281ebe308ebe9d2a5ad06be80d5f9a102f9a39bb78f01e2aedda18976c99ec89735f2dfacb920ab9fcdef0ae3dfefa509f1e3918d09d4a8a9b703a5f6b0af039c8db8bd01b4e9cbcb738981c73ca3999958000501b201b892c103000e01b201a3af6386c329f2f708000701b201b6cf02001101b201f701001a01b201cd01010000000dfb2ae9098613bfcd84f7b708eeaed3d99906bfef81d2bd02fa8fc6c8b301e2efddc58576eba4e79b36829caef520b4c49c930ae6ec89b109f4cecdf909d78babbb03a6efc4d3039d83e3e901b59dc1ff73aa878b3cb4c0d55f000501b501bceedd03000e01b501cbd36386c329fefb08000701b501b9f302001101b501fb01001a01b501c70101000010c502000dfd2aeb098613c2b2c6bda108efd194b38f06c0e697bf8b02fac5dc918501e3909dd78376fca7f6dd3689faf09320b996c3a50ae8b296b709f684acaf09d8bcecbd03a7ac8ee5039dbef9bf01b5b7bd9973bac9ed3cbd94b362000501b501bf9ceb03000d01b5018cdfe56386c32a84fd09000701b501bbc502001001b5010dfd02001a01b501c40102000010b502000e892af7098613d393cfe09d08f7a098ced306c6b19acadf02fd8addc4f101e4d39ec2f777e2bad3e936b8b1f7c720d584ae910af1d6e4db09fec6e2f309e0e5f2c903aa97cbd103a0a1fbc301b6d3a0b5749ddab93cf18ae762000501cd01cdb1bf03000d01cd018dd8d16386c32aa9891ea58912969f0bc5b10687b502e0bb01d3bd1b000801cd018901001a01cd01b4010200000d021c140406421304010c03020601011016000701ba0110a702000e932b81098613e18f97bdaf08fdccdc90a106cb8587e9e502ff99c9b08b01e5f5df9ced78b7caa1b336df8abddd20ec9ff1eb0af9b5a5f90a85d3bb8109e7ddb7d303acc6beab03a2c9e7f101b7d588b774f0a8a33d9cadbd1b8ae4a910d9988508c1c7e103efa0cf02a993c9018ebdab6386c32ac7931ea589129ebf0bcdcb068a9502e0bb01d49d6ee332ad1e9b210e930a8909eb0983038101e701a5694d372321150f0b070503011310a6010201b300390101000100
      (by decide) ⟨849, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_10Block34 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,true⟩,⟨1289,1,true⟩],1603,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_10Block33 (.nil))
      25 2158 0x138d02000cc729b509861d9cb0a0b29511c49cf9eaf307fc8d94bc9d05ec89d3a3d102d484b1bedf01cc82d0f2b96aef8bf2e730c9e2bfe91d92d4d9bf09dbc6f39508f4ea9bfd08daa3d08702fca3b3ff02f3b6c5ad01e4959f995b000901bb01c984dd03000a01bb0192fb02000501bb01b6ff71a4d525e1c71ea58916d4910e000801bb01a701000b01bb01c701001a01bb018c0102000001070081000cc929b709861da1848dd19b11c782bbb0dd07fdafd5969305ed80e9909f02d4bac787b101cca39184b76b808f82a930d1c181871d97a780d109dd8d809b08f69ffab308dbd5918902fcdffe9102f3f1db8301e4b9cbd761000901ba01cec5d303000901ba01f8f7d503000501ba01cb9171b6db25e7c91ea58916d7df0e000701ba019ee902000b01ba01c901001901ba01138702000506a601ff02000ccd29bb09861daaabe88fa711cccdbebcb107fff4d6c9ff05eeef94e9bb02d5a6f298d501cce491a8b36ba295a1ad30e0fe83c31da0cbcef509e0999aa708f98bb79f08deb8938d02fdd992b502f4e886af01e582a4d35a000901d201d9c7bf03000901d201fac18902a993c97ef3b571dae725f3cd1ea58916defb16000701d2019fed02000b01d201cd01001a01d201fe010200002207011101301104031818020a0504041500080cb30112f102000cd329c109861db8a7afecb911d4fe838def0883dc98d7e105f1d4d6afa502d6c9b2f2cb01cdc5d1dead6bd59ecff330f899c79d1daec2c4ab09e4ebc1b908fdacd2c108e2ccd69302ff8ef0eb02f699c7b101e5efaa8d5b000901ba01ea8aa103000901ba01fcef9703000501ba01afeb7290f92685d31ea58916e9e50e000801ba01b301000b01ba01d301001a01ba01f00102000012ed02000cd529c309861dbcfb9d8bbf11d7e3c4d3d90884fed9b1d705f2cbec9bf302d6ffc8bb9d01cde691f0ab6be6a1dfb530fff888bb1db394ebbd09e6b1cebf08fee2b0f708e3fe979502ffcbbafd02f6d4dd8701e693d6cb60000901df0187d9f503000801df0104fdd3f102a993c97fc3fd72a2ff268bd51ea58916edb317000701e001a1f502000b01e001d501001a01e001ec01020000212602230118061a040c06010c0000001112191101062f290d070803010123000c01e401db29c909861dcaf6e4e8d111e09489a5970888e69bbfb905f5b1ade1dd02d8a289959301cec7d2a6a56c99ab8dfb319793cc951dc18be0f309eb83f5d1098383cc9908e892da9b03818199b302f8869e8901e780dc8556000901e40197ebbb03000901e4018081ff03000601e40180b372d991269ddb1ea58916f89d0e000701e401a3bb02000b01e401db01001a01e401df01000501e40110020414180e21130c11010c010b0e000507c7010b0a0422110101150318051912190e0f000a0aad010ce529d309861de29a8783ef11ee8fd182a9088f92df818705fa859b80e302dab0f580ad01cfea93809b6ceebadbc531bdec92ab1dd8a7a4cd09f2e2b6ef098a90a4a708ef8a9fa50383b08c8d02faae8ab701e8b6babb57000901bb01b2de8503000901bb0183f9c103000501bb0180e58d73b3af26bbe51ea589178aa30f000701bb01a68502000b01bb01e501001a01bb01c90101000012a102000cf929e709861e90e0cbbaab128a86e0bccd089bebe684a30683acf5beef02dececcd6e101d2af94b4876e98d9f6d9328b9d9ed71e86deac810a829fb9ab0998a9d4c308fcf9a9b903888df1c102fefde39301eba1f7a760000901b801e8c39903000901b8018be8c503000601b801aec174e7eb26f7f91ea58917aeaf0e000701b801ab9902000b01b801f901001a01b801a001000505fb010cff29ed09861e9edc9397bd1292b7a58e8b089fd3a89285068692b784d902dff18db0d701d390d4ea816ecbe3a59f32a2b8e2b11e94d5a1b70a86f1e0bd099ccaefe509818decbf0389c3cff70380afa49501ec8efce157000801b80122f8d4df04000901b8018e96d303000501b80182eaf7759dfd2789ff1ea58917b9990f000701b801acdf02000a01b8010cff02001a01b8019501000601b8018329f109861ea883edd5c9129882a899df08a298a9c5f1068880e2ddf502e0ddb8c1fb01d3d1d58dfd6eede9c4a332b1f5e4ed1e9df9efdb0a89fdfac9099fb6acd10983f0eec3038abce49b0381a5cfc101ecd7d5dd56000901b80183b5e303000901b8018fe08703000601b801939b75c2892796831ea58917c0b50e000701b801ade302000b01b8018301001a01b8018d01000504c3010d8529f309861eacd7daf4cf129ae7e9dfc908a3baea9fe70688f7f8cac302e193ce8acd01d3f2959ffb6efeecd3e532b9d4a68b1ea2cc96ed0a8bc487cf09a0ec8b870985a2afc5038af9aead0381e0e59701ecfc829b7fd7b4af3bcaf6a72388e6a563000801d3010590c4e104000501d30183a7ad75d48f279c851ea58917c4830cd6f70687b503aea518000b01d3018501001901d301128901010000060c0102120918180f041b12080c0c011017000702f80111dd02000d9d2a8b09861ee4c5f9e99712bca9fca5c108b2d8f2d6ef06948dfee1eb02e69dd0f2a501d6f896f7e370cb928dfd3396c2b4f31edaa7ecc50a9e8da49709b1f0f88f0995f4bbdd0390d0a8850387a6e99f01eae48bf96da1c58d5f000501b801c593ff03001201b80199856386c327e49d08000701b801ece502001101b8019d01001a01b801dc01020000000da12a8f09861eededd4a7a312c1f4ffb19508b59df48adb0695fcaabb8702e789fc83c901d7b9979bdf70ed98ad8133a5ffb7af1ee3ccbae90aa199bea309b4dcb4fb0998d7bde10391c9bca903889d94cb01ebab8cad6dc2cad13bcaf6a721cfa6ab10a088ff08c1c7e103efa0cf02a993c90185c1a96386c327f0a11ea58912969f0af0890687b502e0bb01d3bd6ee332ad1e9b220da10a8909eb0983038101e701a5694d372321150f0b070503011311d5010101bb002f0101000100
      (by decide) ⟨801, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_10Block35 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,true⟩,⟨1289,1,true⟩],1543,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_10Block34 (.nil))
      23 1837 0x110f301d040111071a1501010c000801fc0114b102000c8728f509861c87b4f8d0d510eaecc8b0b30c8396d8a2c907d3bcfdfedd05cea498909102c6beffaa9f01c3f2ccb2f966cea882a72ed29298a91bfe8af4ff09aa83d1d508c7b2cebd08adf3afc702ed90efbf02e4d18fed01db8a8fd963cab5d765000501fb0198e79d03000901fb01defcbb03000501fb01b2bf6ce39524a1871ea58915e0d10e000701fb01a5f502000601fb01a31e9b230c8706001a01fb01b0010200002107290d02090115030403120c0000003e030a150f0801180c07040118180f0a1026000714010d0a2c1661121e16030c05080c000c099a018d28fb09861c95b0c0ade710f39d8d81f10c8994e4dce307d7a4c08cbf05d189d9d5fb02c7e1c0849501c4d48ce8f36781b1b0ed2ee9addc831c8c81eab509aed5f8e708cbd3e9df08b287f2cd02eec6cdf502e682d0ef01dbf7959363fbfdfd60000501c001a9a9ff03000901c001e1aac902a993c979eef56d99a724b38d1ea58915ebbb16000701c001a7c702000601c001c11e9b230c8d06001a01c0019f01010000149502000c9128ff09861c9ed89aebf310f8e8908dc50c8d93c2ae9f07d9e9c1c0ab05d2f885af9702c8cdeb95b901c5958d8cef67a3b7cff12ef8eadebf1c95a6b8d909b1e292f308cebfa6cb08b4eaf4d102efbfe29902e6f8fc9b01dcbfee8f649d83c16a000501c001b4abeb03000901c001e2f3fd03000501c00197996dbdb324bf911ea58915f2d70e000701c001a8d302000601c001d51e9b230c9106001a01c0019401020000148502000c97298509861cacd3e2c985118198d4df830c9391cee8b907ddd183ce8d05d5ddc6f58102c9f0abefaf01c5f6cdc2e967d6c0feb72f9086a2991ca39dae8f09b6b4ba8508d2e0c1ed08b8ffb7d702f0f5c0cf02e8aabd9d01ddacf3c966000901d601c4eecd03000901d601e5a28b02a993c97ad3cf6df3c524d1971ea58915fdc116000701d601aaa502000501d6013cf31e9b230c9707001901d6011484010200000f0102180f092a011a15081105010e15000807fb01ef02000c9f298d09861cbfa397c59d118caedaf6ab0c9b8f8a8bb107e2db86b5e505d9ba9ea7b902cbc98291f701c6f8ce8ae1689acdbcbf2faf80a7911cb5e6cad709bcccee9d08d8b7bbc508bec5bbdf02f2e7e99702ea9793f501debea5c160000901ba01daf2a503000901ba01e8b4f303000501ba01a4976ebbdd24e99f1ea589168bf90e000701ba01acbd02000601ba019b1e9b230c9f06001a01ba01ee0102000013e502000ca3299109861cc8caf283a91191f9de81ff07e5a087e9d105dba8ca80d502ccb5ada39b01c7b9ceaedd68bcd3dbc32fbebda9cd1cbf8b98fb09bfd988a908dba2f8b108c1a8bde302f3e0fdbb02eb8dbfa101df86febd60000901b701e5f49103000901b701e9fea702a993c97bccbb6edfe924f5a31ea58916939516000701b701adc902000601b701af1e9b220ca306001a01b701e401000506bb010cab299909861cdb9aa6ffc1119d8fe499a707eaaa8ad1a905df85a1b38d02ce8e83c5e301c8bbcef6d56980e099cb2fddb7aec51cd1d4b5c309c5f1bcc108e0f9f28908c6eec1eb02f5d3a68302ecfa95f901e098b0b557000801cd0121fbf7e904000901cd01ed918f03000501cd019d836fa881258dab1ea58916a1cd0e000701cd01afe102000601cd01d71e9b220cab06001a01cd01cf0101000035100727040111061d080b0211000c01e301af299d09861ce4c281bdcd11a2dae7a4fb07ecef8c859505e0f3cd8ca902cefaaed78701c8fccf9ad169a2e6b8cf2fecf4b1811cdaf983e709c8fdd6cd08e3e5aef508c9d1c3ef02f6ccbaa702edf0c1a501e0e189b156000901e30186f9d503000901e301eedac302a993c97cc5a76fcc8d2599af1ea58916a8e916000701e301b0ed02000501e3013deb1e9b220caf07001a01e301c5010100000511031008170f020701120501181305031612000000051d08132f0103121b0610030c28000a0392010cbd29ab09861d858cfe96f711b6a1b28de107f5e0d0facf05e7b5e684cb02d1f5c5d3c501cae09098c36a99fca59d30a389f9d31cfbb995e509d3e8b1f708edddc3ef08d3ac8afd02f9f4c1a502f18ed8ff01e2dfc0e357000901d401adc08f03000901d401f49bb903000501d401d2a570cab725c3bd1ea58916c28b0e000701d401b4d702000601d401b11e9b220cbd06001a01d401a301010000201814140304013e0a18180e0a17193015041218000701bf01139b02000cc129af09861d8eb4d8d58311bbecb599b507f8a5d2aebb05e9a491dde702d2e1f0e4e901cba190bcbf6abc82c4a130b2c6fc8f1d84dde48909d6f4cc8308f0c980db08d68f8d8102faedd5c902f28584ab01e3a899df7fd7b4af3bcaf6a722b8c1fb10a088ff08c1c7e104f5e4ed02a993c97dfac970eec325cfc11ea58916c9a70cd6f70687b503b5e301d3bd6ee33ec51e9b220cc10a8909eb0983038101e701a5694d372321150f0b0705030113139a010201b800270101000100
      (by decide) ⟨771, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_10Block36 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,true⟩,⟨1289,1,true⟩],1449,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_10Block35 (.nil))
      25 2508 0xbab289909861ab1a3d7bcc10feaaf81a4a70ba7b3eed0e5079989ddd6a905a3baab8c8d03e2bbfa9af702b3839f9ce302a1bdc9a9e101b89bc5f7d50183cac49ecf60bf98b8cb3db3ecd2c72bee96dfc51aa8c0ecc308e2eaf9c108868ad78907ee8e80eb02d7ae9d8302cfafaaf901ce8291b55dd2b6bb7900050293019bbce9030009029301bae48f030005029301948366a581228cab1ea58914bacd09a6a30687b5038ce1170006029301d71e9b270bab06001a029301e9010bbf0205041e0908010a020405010119060109070112050bb302040202020d04230203012600050f9a0101150407030204030201021a05050e000808c701ad289b09861ab5f7c4dbc70fed94c2ea910ba9b39db9c3079aac9eb09f05a4b1c0f8db03e39189e8c102b3b9b4e5b502a1f0d2d8a701b8bc8689d30183e1dfe2a960d09bc88d3dbed7adf12bf5f5a0e31aad9393d508e4b186c70887c0b5bf07efbfc1ed06fde3eec902d7eae79502cfeac0cf01cea6bdf35de2f99d7c000501d201a0fddf03000901d201bbc8e903000501d201a89566b7872292ad1ea58914be9b09a7f50687b5038da717000601d201e11e9b280bad06001a01d201e1010bb302020000000bb328a109861ac3f38cb8d90ff5c587bbcf0bafb1a9f3dd079e93e0be8105a79782bec503e590b8d19f02b4dbf5bfab02a389eee3f901b99dc6bfcd0184a7b2adb76183a4f6d32c8d90e4bd1abb8a898b08e983add9088be1d0e107f3d484f302d9a0c5cb02d19c81d101cf93c3ad5e94c1c37c000501f301b1c0c103000901f301bdf6f702a993c972e4cb66ed9922a4b31ea58914c98509aceb0687b5038ef91f000501f30138ff1e9b260bb307001a01f301c901010000100a0923041206181817010d04080e0000000f190910142001020927011404010e26000b0bbb01bf28ad09861adfea9bf2fd1086a690decb0bbbadc2e89107a5e2e4d9c505ace285ca9903e98f96a2db02b7a0f6f39702a5bca6fb9d01bae0c7abc161e9b7d3df2cbbc7ebf11ad6f7f3f708f2a7fbfd0894a487a507fbfd8aff02dc8c82b702d3ff83d501d0edcea15ef7d28f6c000501c601d2c68503000901c601c2d39302a993c973ddb767d9bd22c8bf1ea58914ded909b6d70687b503929d1f000601c601bb1e9b250bbf06001901c601169b02000504ec01f702000bc928b709861af78dbe8e9b1094a1d8bbdd0bc5aaacf3e707ac8fa89b9305b1b5f2e99f03ecb8e4a6cd02b9afe2deb101bc838885b762bec7a1a92ce2a0b2871aee93b7d108fa86bd9b089bb0dfb30882f4d08902debaf59102d6a6f08301d2a3acd75fca9ff96a000501df01ee8ad303000901df01c6cad503000501df01c29168b3db22e6c91ea58914f0df09bef10687b50394fb17000601df01ed1e9b240bc906001a01df01f601020000180529130105091018020f0403010e00000017000601cb0106089001cb28b909861afbe1abada11097879a81c70bc7a9dbdcc507adb1e8f58905b2ad88d5ed03ed8df3f49702b9e5f8a78301bca3c897b562cfcab0eb2ce9fef3a51af2e5dee308fbcccaa1089ce6bde90884a6918b02def7bfa302d6e285d901d2c7d9955fdae2db66000501c701f3cbc903000901c701c7afaf03000501c701d6a368c5e122eccb1ea58914f4ad09c0c30687b50395c117000501c70139f71e9b240bcb07001a01c701ef0101000001070081000bcf28bd09861b858985ebad109cd29d8d9b0bcba8b9ae8107aff6eaa8f505b49bb4af8903eeb8938fab02bad2a3b8a701bce4c8bbb162f1d0cfef2cf9bbf5e11afc8aad8708fed8e4ad089fd1fad5088789938f02dff0d3c702d7d8b18501d390b2915ffbe89f3bcaf6a71ffecdb579000901c601c8f8e302a993c974fec768e9ed22f8cf1ea58914fbc916000701c60196cd02000601c6018b1e9b240bcf06001a01c601e10101000015db02000bd128bf09861b89dcf38ab3109fb7ded3850bcda7e896df07b199ab82eb05b592ca9bd703ef8da2dcf502bb88b980f901bd8588cdaf6382d3dfb12d819ab6ff1b80dcd49909809ef1b308a187d98b0888bad49102e0ad9dd902d893c6db01d3b4decf608cab8170000501dc01848eab03000901dc01c9ddbd03000501dc0192d968fbf322fed11ea58914ff970e000701dc01979302000601dc01951e9b240bd106001a01dc01da01000501dc01201910080d02072c0c0c010c0c000903aa0115cd02000bd528c309861b9384cdc8bf10a582e1ded90bd1a6c5e89b07b3deacb6d705b780f5f4f303f0b7c1f88902bbf4e4929d01bdc688f1ab63a4d9feb52d90d7b9bb1b8a81a2bd0983ab8bbf08a3f395f7088b9dd69502e1a6b1fd02d989f28701d3fdb7cb60adb0c56b000501c6018f909703000901c601cba6f103000501c601bafd699fff238ad51ea5891586b30e000701c601989f02000601c601a91e9b240bd506001a01c601cc0102000015b902000bdb28c909861ba18095a5d110adb3a6b0970bd7a4d2a2b507b7c5eec4b905b9e6b7badd03f2b6f0e0e702bd97a4ec9301bea7c9a7a563d7e3acfb2da7f2fd951b97f897f30987fdb2d108a894b199088fb2999b02e2dc90b302dabbb38901d4eabd8560def8eb70000501db019fd2f903000901db01cdd4ff02a993c975f7b369d691239cdb1ea58915919d16000701db0199f102000501db013ac71e9b240bdb07001a01db01b8010200000c080802160613012f1915030507070201010101141a000a04be010be728d509861bbcf7a4dff510be94afd3930be3a0eb96e907bf94f2dffd05bfb1bac6b102bfdca69fff01bfeaca939964bdf68a872dd6aa84c91bb3e682df0991a280f508b0d6e7dd0897db9fa702e5c7cd9f02dd9eb58d01d6c4c7f961c289b761000501bd01c0d8bd03000901bd01d2b19b02a993c976f09f6ac2b523c0e71ea58915a6f116000701bd019d9502000601bd01831e9b230be706001901bd01159102000601bd01f328e109861bd8eeb49a9910cef5b8f68f0bef9d848b9d07c6e3f6fbc105c4fcbdd28502c2a1a7d3eb01c1adcaff8d65a488e7932e84e18bfd1bcfd3edcb099ac6cf9908b9999ea108a084a5b302e8b38a8b02e081b79101d89ed2ed62a59a8360000501bd01e1de8103000901bd01d78db702a993c977e98b6baed923e4f31ea58915bcc516000701bd01a0b902000601bd01bf1e9b230bf306001a01bd01eb01000501bd010bfb28e909861bebbde996b110da8bbf8db70bf79abfae9507cbedf9e39905c8d99584bd02c3f9fdf6b301c2afcbc78565e895a59b2ea3db90f51be29d8a9309a0df83b108bef097f908a5caa9bb02eaa5b2d302e1ee8de901d9b084e562e7a58b3bcaf6a720f7e1d910a088ff08c1c7e104daa09f02a993c978b9d36bf6f123fcfb1ea58915cafd0cd6f70687b503a2d101d3bd6ee33be71e9b230bfb0a8909eb0983038101e701a5694d372321150f0b070503011314d3010101ba00310101000100
      (by decide) ⟨724, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_10Block37 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,true⟩,⟨1289,1,true⟩],1383,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_10Block36 (.nil))
      20 2582 0x1000602960119b89fbf95a50fa1dfd98ce30af3c4adadd906f888cbb4ad18000601fe0103d196e4b9f306000601f80102978dd5efc506000601f2017eeef8beab05000501ed013b9a968c8305001901e8010503d9010a01e3010503d9010501de0101c281ae8b05000603d9018df0e4cb018aca8ed109000503d901a4eec75897f28507000503d9019b84a340d5e4d907000503d901a5cc992e98da9b2ac7e6e50b003501aa01350af703001a03e501d5010cab024ca8debdbfef0af727e50986058b9ff384a102a882eebc8f01b1cec2a4895d84c7a5972aa4fdbfb919afe4f2ef08bacca6a507e195c08d07ca86e6b702cb8795af02c3acf7bd01c6d18ce95aa4eec754000503f6018ca4ed03000902bb01a6a9eb03000502bb0188af6386c320eff71ea58913dce108fbcf0687b502fec517000502bb0136d31e9b1f0af707001a03f601aa010300000805010103170118060e64130307121902150101141a000a0486010602b30119cfc2e1b0c30fafdba0e9f50afdc197b9af06feb58ef5fb180006029b0103d4c0b2bde506000602950102998d84d8a3060006028f017fe38290ed050005028a013bd0abd4d5050019028501050487010a0280010507b0010501fb0101c3b2ef8d05000607b0018ef2cccd018bc8f3f77fd7b4af5af7bcb158e8c9e351a0acfb42d7ceb54190faaf3bcaf6a72fd0eeef2ec2fbfd2d000507b001a7e9bb1dcdc3a11cca8fa91bf4fdcb0f003101bb013801001b01bb0118a30107040710160608010202020203150410070112054ceec8a491c90b8127ef0986058ff3e0a3a702aa91daa7a901b2f182fdff5dd9d6f2e12acbd685cf19c780b6c908c2aae7c307e8a2989b07d0feabc102cdb6888902c5d4e3eb01c886eb9f5af7bcb1660005028701a7e9bb030009028701aaa1ad02a993c96eed8963aa83218e811ea58913eee70983e90687b50381a31f0006028701851e9b1f0b810600190287010c91010300001d0203100406170106081a381200080df4010e04030318152a0403020a23031401041011000a03a9010601de0119f08dde89ed0fc3a1ebd2db0b8bbcdf96c10787a6d3ebb50596b5f99bc903d9949fdceb24000601ba01029bf2c69e8d06000601b401018185c2eae306000501ae013c9c96d3fb05001901a9010503a9014c01a401280b8f03001a03ee01e1010bf3024dd0a99a9dc70b8f27fd098602ad8cf1a3e701b4d4c3fbf15ed0ecdfaf2b81ebcea119e7c0c8c708cd95c2ed07f29aad9507dad8f2cf02d0de8f8702c8f2fbc501ca85a2d15beb8fdf4e000503fd01ceaff503000902ca01afe2a302a993c96ffa8764a8ad21b88f1ea589148889098fa70687b503858d1f000602ca01cb1e9b1e0b8f06001a03fd01f00103000010390e21190a08060d010a010c000000140910040203161a17101908030b0106020227000b0deb010602b20119f9b5b8c7f90fc8eceedeaf0b8fbbbce7fd0789ebd59fa10598a4a4f4e503dabebef7ff240006028e01029cd8d8fb990600060288010181b3f9f2970600050282013cb1ec8acf05001901fd010506f3010a01f8010506f3010501f30101c5f2b0f705000606f30190dca1b7018dad90d509000506f3018c95a359f9e7d907000506f301c4d3ef41fbbafd3bcaf6a7309ee0bd2f8f85c72ac7e6e51ed9b1e11dfdf7f31cf8ed8b1ca2d09127003101b301380b9303001a038e01cf010102041705020801080849040101112110054deca0a9d7eb0b932881098602adf99cb58b01b595c49fed5ef2f2feb32b91a8d0dd19f0e596eb08d0a1dcf907f585ea8107ddbbf4d302d1d7a3ab02c9e9a6f101cacdfbcd5c8c95a35d000501db01d9b1e103000901db01b1abd703000501db01a2ab64ccb921c4931ea589148fa50992cb11000501db019901000601db01df1e9b1e0b9306001a02ff01e7010303000603970117c7020004000601d90119fe89a5e6ff0fcbd2b0a4990b91baebd0db078b8e95f99705999bbae1b303db93cec5c924000601b501029d8be2a9df06000601af010181cb95b5f106000501a9013cbcd6e5f905006501a401270b9503001a03cd01c6010be7024dfa9bf1b4fd0b952883098602aeafb1fddd01b5b684b1eb5f83f68df52b998791fb19f5b7bdfd08d1e7e9ff07f6bbc8b707deedb5d502d293edbd02caa4bcc701caf2a88b5c9cd8854e000502a901def2d703000902a901b290b103000502a901b6bd64debf21ca951ea5891492f309949d0687b50386df17000602a901e91e9b1e0b9506001a03cd01e301040000450215021a2d0201160213070c0601020116000706ff01010700810000000017b502000c0006028b011a87b180a58b0fd19db3afed0b95b9c9a297078dd397ad83059b89e6bacf03dcbdede0dd24000601e701029df1f586eb06000601e1010181f9ccbda506000501db013cd2ac9ccd05001901d6010503d6010a01d1010503d6010501cc0101c6dcf1c505000503d6010191aa9385018df99a9f7fd7b4af5cbdddc95aaa9cab51a0acfb43e980ad429efb9722003901a401320b9903001a03b801b4010bdb024e969380efa10b992887098602af9bdd8f8101b5f784d5e75fa5fcacf92ba8c494b719fedc8ca108d4f4848b07f9a785a307e1d0b7d902d38d81e102cb9ae7f301cbbb81875cbdddc94e0005029401e9f4c3030009029401b3d9e502a993c970dee16582cb21d6991ea589149a8f0997c10687b50387eb1f000502940137fd1e9b1e0b9907001a03b201da010400001a02230f2b010301110502180d0a010110000000391404051002160317010e0604010e28000a03a2010601ed011a95acc8829d0fd9cdf881ab0b9bb7d5dcb10791bad9bae5059defa880b903debd9cc9bb02b0be9de8f7029f8b9192bd30000601bd010182bf9f88b306000501b7013cf2ecaecb05001901b2010503a2010a01ad0102a9f6cfc305000501a80101c7c7b29301b2e0e2f50a003d019e012b01001b019e01179b010bcf024ec085d886d70b9f288d098601b6d8c58be15fd985dbbf2bbfdfd8911a8cd381d708d9c6ab9d07fdc8a0c507e5e4fadf02d4c2e09702cccca8f501cca886c15cefa5ef3bcaf6a71efab7a551000901f501b687f303000501f5019b9765b8dd21e89f1ea58914a4f9099cb70687b50389bd17000601f5019b1e9b1d0b9f06001a038d01cd010300000e0e110317011404170117011802031102011218000a02f8010601de011aa7fbfcfeb50fe4e3fe98d30ba3b590ffa90796c4dca2bd05a1cbffb2f103e191daffe302b296f48bbf02a0d7b6ccd501b7dac5d3d901839c8d979b3c000501a2013d9e979bf3050019019d0106fde3eec905004c0198012801001b01980116f9010bbf024ef7f3f6fb9f0ba728950986609d9299c72bded9dd891a9f9c9e9f08dfdedfb508839f9a9d07ebaafee702d6b588df02ceb8ffcd01cdb9b8b95db1b0f73bcaf6a71f90bafd10a088ff08c1c7e104b99adb02a993c971ebdf6680f52280a71ea58914b3b109a2ff0687b5038bd501d3bd6ee338c31e9b1c0ba70a8909eb0983038101e701a5694d372321150f0b07050301130bbc0103019c001f0101000100
      (by decide) ⟨691, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_10Block38 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,true⟩,⟨1289,1,true⟩],1305,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_10Block37 (.nil))
      21 2520 0x10700811da90200080006028e0117e28e9e81910600060288010a97e1c3dbf506000c02820103b2cb96c9a706000601fc010284e0a792b106000601f60176c38693ff05000501f10137a7e9a2f705001901ec010503db010a01e7010503db010501e20101b5a0a4df05000610eb0184c6c19f0181bbd18d7fd7b4af54acefab52b1caf151a0acfb3dedda973cb5b6f53bcaf6a72c97c0b529003501b6013301001b01b6011da8010ed50247a6aada83b30a9b278909860ea1a29280d706bdd5ab8bf904e0b686809d0294c78eaed301a5f7bbe8e556f5b7dbbb27c18286d517da9aeab307f3b3ce91079fedc8d9078aa1b7db02b5a4c2f302ae8b92c901b9c98ec554acefab3dedda971c8efab910efafef08d0e3a3048291bf02ada6db66e9f36386c31edb9b1ea58912b6dd08b09306929f02e5b101d6b76c9933871dc1210a9b019d001a03af01d40104000016100505182b0201021503160a05010701031218000a0a8b010601e20117fe85adbbb506000601dc010aa3dddcd0a906000c01d60103b6c9f49ae306000601d001028792dfa9d506000601ca0177ceabaa9b05000501c50137e8e9c6f305001901c0010503b0010a01bb010503b0014201b601290aa703001a03b501c9010ea70247fa9088b29f0aa7279509860eb2839ba3d306c5a4afa7bd04e681898bf102978c8fe2bf01a7babcd4d957dbcab8c727efb98e8917f688d59f07fcd89cb507a8afff9d0792cabde702b88fffdf02b0ee94cd01bba399b9558ffff73eb6b3931caffffd118399cb08daf5cf0486eddb74000501ff01e2df6386c31effa71ea58912ccb108b9ff0699bb02e8d501d8b36ee333c31dc1210aa723001a03b501a4010300000103181505020c06027a260a0f01040301011218000706dc011cbb020004000601e7011882d99adabb06000601e1010aa5dd8bb98706000c01db0103b79f83e8ad06000601d5010287c5e8d89b06000601cf0177e5c6edf505000501ca0137f3d4a29d05001901c501050398010a01c001050398010501bb0101b798e69505003d01b6012a0aa903001a039301ba010e9f0248888bd08fb10aa9279709860eb4e8dce9bd06c6c6f081b304e6f89ef8bf0297c2a5ab9101a7dafce6d757eccdc88927f797cfa717fadafcb107fe9ea9bb07a9e5ddd30793fbfee902b8ccc9f102b1a9aaa301bbc7c5f755a0c2d93ec2c1fd1cb5c0f31186c0c508dcce810487d2b502a993c967f6f16386c31f85a91ea58912cfff08bbd1069ad502e99b01d8dd6ee333cd1dc1210aa9019c001a0393019d01000511ab010601e2011890d4e2b7cd06000601dc010aabdb97f3a106000c01d60103b99eb2d18b06000601d0010288df84e3ed06000601ca0178ab99b98305000501c501389494b49b05001901c0010506c8010a01bb010506c8014201b6012901001b01b6011c8d010e890248b1fea7a6e70aaf279d09860ebd99a1bafb06caaeb28f9504e9dde0bea90298e4e6858701a8bcbd9cd1589fd6f6cf288eb393811888d1f1e70882f0d0cd07ae86f8f5079890c1ef02ba82a8a702b2daeba501bcb4cbb155d28aff3ee6eebb1cc683d51190b5b308e1d797048a80c302a993c968b3a76386c31f97af1ea58912dae908c0c7069ea302eaed01d9db6ee333eb1dc1210aaf019d00190285010e86010300000203011a0101130518130401151d0a0205030201141b000512011d071701062a272001020a0d0c0d000c0def010601d80118dfe6a3c7b30eecd6fbde850acdd0b3e7df12000c01c60103c4c5bbf7f506000601c001028fc3a3fb9306000601ba017bb5edb7fd05000501b50139ccaac4e505006501b001270ad103001a03bd01a9010d9d024a9fb2ead6990ad127bf098606dff8fe87eb04f9c7d3f4d7029ffdd4d7f901ace4ffceaf5ac18bfeb12991f9e7ff18d7c98b99089d98aeb307c698be8b07afda939102c28894d902bac8dbdb01c19ebfcf56000503bd01b4eac51da3d3ab11c8cbcd08feb5e90497b0bd02b9e0916b89d968cadb1ffdd11ea5891398970cd6f706b2dd02f49301dfa56ee335951e9b200ad13b001a03bd0194010300000006000602920118ede1eba4c50ef587c0afc30ad3cec0a1f912000c02800103c6c4eae0d306000601fa010290dcc086e506000601f4017bfbc0838b05000501ef0139ecead6e305001901ea010507ae010a01e5010507ae010501e00101bdc9aaeb05000607ae018ad1b1ab0187b4b0f17fd7b4af589cc2a75695d9a551a0acfb40d997833f98b8f93bcaf6a72e9b90b92d91bafb2d003501b0013401001b01b0011a85010d83024ac9a5c1edcf0ad727c5098606e3e0c095cd04fcad95bac102a1a095b1ef01adc6c084a95af495acf729a995abd918e5c080cf08a1ead5c507cab9d9ad07b3eed69702c3bdf38f02bbfa9cdd01c28bc5897fd7b4af40d997831db4968d11d2c0bb0983beff0499decb02bb91976bc68f6985dd208fd71ea58913a3810cd6f706b6ab02f5e501e0a36ee335b31e9b200ad701970019028a010d8201030000160405131502180115171c0d07050e15000603be010e0202170101011815031503160218020a020503031616000a03ba01e3020003000601d80118fbddb381d70efdb88581810ad9ccccdc9312000c01c60103c8c499c9b106000601c0010291f5dc92b706000601ba017cc192ce9905000501b5013a8daae8e105006501b001270add03001a03ec01e2010cf9024af3989985850add27cb098606e7c882a3af04ff92d780ab02a2c2d68be501aea880baa35ba79edbbd29c0b0efb318f3b6f68508a6bcfcd707cedaf4cf07b883999d02c4f3d1c502bdabdddf01c2f8cac356000503ec01bbf9931dc4d8ef11a7cfcb0b000502bc019c8cd903000502bc0182c56386c320a1dd1ea58913adeb08e6a50687b502f7b717000602bc01d11e9b200add06001a03ec01f1010400001a031a0318120105182401010203010301011218000516010a060a1c1818170110072b01030101011011000b03c10119b50200040006028a01198eace7fdef0f88ce8b98a90ae1ca87ff8b12000c01f80103cb98d7ffd906000601f2010293c281cccf06000601ec017d9e80dd8105000501e7013ab8d5d68905001901e20106fde3eec905000a01dd0102a9f6cfc305000501d80101bfc1eca101b2e0e2f5018c878fe10188e5f1f37fd7b4af599095d55786d48f51a0acfb41adfee93feba48b3bcaf6a730003501b0013201001b01b00119b4010cdb024bab86b7f9cd0ae527d3098606ecd2858b870582efaeb2e302a49bacaead01afaa81829b5bebab99c529dfaaf4ab19868092cd08acd5b0ef07d4b1eea707bdc99da502c6e5fa8d02bf98b4b701c489fcbb7fd7b4af3feba48b1ddadcc711b4c48308c1c7e1049f9fc102a993c96cd38d6386c320b9e51ea58913bca308eced0687b502f9cf01d3bd6ee335f91e9b200ae50a8909eb0983038101e701a5694d372321150f0b07050301130cda010401b4001f0101000100
      (by decide) ⟨652, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_10Block39 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,true⟩,⟨1289,2,true⟩],1785,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 237 0x10cb0200050601c70100050601b70100051901a9020c074f3008070705080510a702030000109902010000108f1a00050601fb0100050601eb0100052001e302010213091848341004140410080d030403021400063f01df0100051f01dd0208070205011021183711150201010e050fdb1400053b01d90100056601d502062a06011107130203300408010404020101121500052f01cb02080d021d17100916010118110203021910050fc91600052b01bd0203111904131f250b0e0209010c050200000fb70245050c122a170405090202040c050fb5020300000fb1020100000f9d02013400430101000100
      (by decide) ⟨892, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1259component_10Block40 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,true⟩,⟨1289,2,true⟩],1627,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_10Block39 (.nil))
      36 257 0x12e3021515160c0e0219020202012d0f010b01101400051601cd02100e0614040e0a30320b010502040e0502000012a50214081817010423020303191105140601100512a302030000129932000506019102010000128d0700052301e1020200057b012704056c20030116060e12010c120511dd1100052901d90100050601d50100050601c30100051d01af021a49071501020123070703160c0511ad0203000011ad18000506019b01000506018f020100001185021c08163218180b060b08010a01010e0511831a00052301fd0100052301f3023201180f030301010104101502040103090d120510f10203000010d90201000010d102012600450101000100
      (by decide) ⟨813, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_10Block41 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,true⟩,⟨1289,2,true⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_10Block40 (.nil))
      36 314 0x1595020e0a181815030e0402010201181404020a050701140515931b00052701ef0100050601d70100054e01b5021701170314040e0e0d0601141c0d0b01100514b10203000014a30207032d030412020e0a18170102110501100514a1020d0d2906191c0f0104183c0008650104000014990201000014870b00052301f3021a09012f190b0a0101010f0702180c01010b120513ef1800052401e90100050601d30100054f01c9020e1901a304011813070c0901010c0513c71300053101a70204160404130130150714020a010506011005020000139d0206140417190e040630030b0703010e05139b2c00051f018f02010000138b0212031f1827060b090715020118010e0513890203000013810201000012f5023b03061c041202130518300d04030302100512f10203000012ef02014300470101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_10Block42 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,true⟩,⟨1289,2,true⟩],1375,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_10Block41 (.nil))
      36 412 0x19bb0211010202021107420617101509040e0519b9020302020311011e0201b409010c02040601100519b50205000018db0201000018a9023a080412060101183016020f090d05040201120518a54e00054701e702040501500603040201171b0a010a1000081801d50208021305111522111f020b0702010101100502000017cd020101130203280a54243017020c0517cb0203000017bb0204261e111f170108101602010c0517b9021207181107041019032d02030e050301100517b70205000017a102010612064a1443075f010f0102076b0005500116ff0278161e1103110419021b120201010e0516fb1500051b01ef0100051b01e702141715321b04170f02090a05160f0005670116cf0201000016a102055817030211060118020b0105060e0502000015fb1e00054b01f5020305101d018f031729040501010c0515f3020a0101151b0901800712061b0f05020e0515f10205000015e70204181317081104020f1f0f0a01020e0515e54000051d01df0201000015d10212054d0d03010201321302020c0515cf0203000015bd02012000450101000100
      (by decide) ⟨687, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_10Block43 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,2,true⟩,⟨1289,1,true⟩],1785,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 256 0x10cb0200050601c70100050601b70100051f01a90203250915160402013009030408010e0510a702030000109902010000108f2000050601fb0100050601eb0100051a01e3021508151a082b2d0d0a0401010c0f00054701df0100052501dd02010301010104070c0c3b0d14043c0804302f190114050fdb1a00053d01d90100057201d5021103030113010418110201110404020118210709141700053501cb02020403171d1404660d0104300408040910050fc91600053501bd02142f04011401030d040403230c0a0804030112050200000fb7020c190c08040b3d470114100f04050b0210050fb5020300000fb1020100000f9d02013e00430101000100
      (by decide) ⟨892, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_10Block44 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,2,true⟩,⟨1289,1,true⟩],1627,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_10Block43 (.nil))
      36 287 0x12e30204090601110717051301170d24090f01101400051601cd02030a181a6e0e0e0418180a0805020e0502000012a502120e170c0a0a050c1818240a02010e0512a302030000129930000506019102010000128d0700051d01e1020d0a0b03263a1701090107080c0511dd1200052501d90100050601d50100053a01c5020c0b0c191817011602180a0601080e0511c31400051b01af02010119485f0115012e1c090208040101100511ad1600051c01ad0100051c019d020203181801860802142c090a05119b02030000118f020100001185020809020111031c018e1a210a0103020e0511833100052101fd0100052101f3020901071430581a0615031b0d01020402100510f10203000010d90201000010d102012400450101000100
      (by decide) ⟨813, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_10Block45 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,2,true⟩,⟨1289,1,true⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_10Block44 (.nil))
      36 325 0x15950208051417051817141d020f0203010101100515931700051701f10214051113190c1203022326010c0514ef1200052101d70100054a01b5020b0e0b0904182d02010e0a2107060102100514b10203000014a3020f172101120619072e0e08010c0514a102080201020a2602116416011a18160201100504000014990201000014894b00052101f302052b0c040a690c0b19010b0d09070801100513ef1600052501e90100050601d30100054e01c9020b17040a10201502052e021202010e0513c71400052f01a7020e1e040e08140277010c220c0e010e05020000139d02171a2f0c060301022408080d02070e05139b2a000521018f02010000138b020e061503181876021c14020908040101100513890203000013830201000012f5020c2f0a03010427020219120f09020302100512f10203000012f102014500470101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_10Block46 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,2,true⟩,⟨1289,1,true⟩],1375,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_10Block45 (.nil))
      36 434 0x19bb0201010211070c1721361401020c0519b9021211020118150216021918020403010605020101140519b50205000018db0201000018a9026e0404131f1811060112020814090f01100518a54d00054d01e702130901011a300a0802043207070203010102121500051601d50206220c04086e15011814081105010e0502000017cd020212060b0c19110402010412021701120601120517cb0203000017bb02030404010230240b01220e305f01171a100517b9020d07240b012d02012509040e07020e0517b70205000017a102130614010e0d18110425100703060502730005520116ff021a0a251918160c0413100a0516fb1100051f01ef0100051f01e702023506171a111e010a07040102010e05161300056d0116cf0201000016a102120a1a1a290205290907020505020101100502000015fb2000054f01f5020f0f022d010e0c2d1f0c010501020e0515f30214041a04130b0e17180118050b0203020101120515f10205000015e70212022417011609110f09170c0d010e0515e54400052101df0201000015d1020c0e18131d0a240e0b01020903080201100515cf0203000015bd02012400450101000100
      (by decide) ⟨687, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_10Block47 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,true⟩,⟨1289,1,false⟩],1291,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_10Block38 (.cons rankEight1155Head1259component_10Block42 (.nil)))
      22 2590 0x1ebd020300070e9d0101ebe5b1b899bb4eccbb92dde9488db59299f11300060fdb011884bcb0ddfb0600070dfe01b5f183d1fd06c784eab0f304e7a5d6c5ff0297d6f8e5d101a7e7aef0971d00060fd501fa91a0e70400060e9a01fee9ecfb0400050e9501050ea4010501d401420ea4012601001c0ea401bc010200001e87020800070fd70101ecf1d3fcd6a14efb9bfef28b48b8a7cde3a31300061190011892e2c4cbe10600070fb801bebb8fc78706caf7fbb7c904ea93dac2ad0298fda992c301a8cb98d7f51d00050fcf012891f3cbe50500050fd4010883caa8e105000501d101050fd9010501d101420fd901260a9103001a0cd00186010203000911bf0101edcf95d4fee54f9ab1f1d4f748d4f3f5beef13000613c701189ca6d1eaa506000711a001c49797bfe306cdc4dc91ad04ec87dd95a10299ec9edb8f01a98ddf9d891d000511b70128a1dfe8b905000511bc010886dffba505000501d4010511c6010501d4014213c6012601001c11ff01e3010100001dd307000813de0101edfdf6c193874fa9fceb86ad48e39a89acd513000615970118a188d8b9c706000713bf01c7859bbc9106ceeb8cbe9f04ed81debedb029aa3d9bfb501a9af82bfd31d000513d60128a9d5f6e305000513db010888aae4c705000501d1010513e0010501d1014213e0012601001c13e001d201000604f6019b2789098601eedbb899bbcb4fc992dde99948ffe6b188a147a6aada83b318aacce5d88b17e28e9e81910ecce1a3b4ed06d1b7ed988304eef5e191cf029b92cf888101a9f1c984e756f5b7dbbb28b9c293b717da9aeab3088bc0b78b5c000601d101b5a4c2f304000601d101b9c98ec554acefab3dedda971c8efab910efafef14000501d1018291bf02ada6db66e9f36386c31edb9b1ea58912b6dd08b09306929f02e5b101d6b76c9933871dc1260a9b2b001a0ae301b101010000000aa72795098601f0f3fda2b59750a6d4b691dd49d5cba89b8547fa9088b29f18c7998db3d717fe85adbbb50eddf5bb9f8106d99e8fa5af04f4d1e98aab029ddfafe1e501abb99cd4a357dbcab8c728e986e9b359000601d4019581aed704000701d4018fffdf02b183a7d101bba399b9558ffff73eb6b3931caffffd118399cb08dbc2fb0486eddb25000501d401e2df6386c31effa71ea58912ccb108b9ff0699bb02e8d501d8b36ee333c31dc1260aa723001a01d401d1010100001cc302000aa92797098601f1a2de8ec9b950b69fafc39349e3f1bc88eb48888bd08fb118cbfb9482f91882d99adabb0ee0e3bf9baf06dac4bfd2a104f5cbeab3e5029e96eac68b01abdabff6ed57eccdc88928f0fcf7dd5c000601d10196cc97f904000601d101b8ccc9f102b1a9aaa301bbc7c5f755a0c2d93ec2c1fd1cb5c0f31186c0c508dcce810487d2b502a993c967f6f16386c31f85a91ea58912cfff08bbd1069ad502e99b01d8dd6ee333cd1dc1260aa94e001a01d101c201020000000aaf279d098601f2af80d3869f50e5809bd7b54a8ee3f7d29d48b1fea7a6e718daa1a7f0df1890d4e2b7cd0ee9adcb90b906deb7d0d8f704f8b9eeb093029fbd9af2fd01acbea9decb589fd6f6cf2988dfa2db17b0b68a91089bacd3df07e5bcd8db02ba82a8a702b2daeba501bcb4cbb155d28aff3ee6eebb1cc683d51190b5b308e1d797048a80c302b09df368b3a76386c31f97af1ea58912dae908c0c7069ea302eaed01d9db6ee333eb1dc1260aaf01b7001902e4011c95010100001ab1021204060e041b0201181106011719020a02030103010316051aad02300e0a181701110718180a030502020310051aab020500001a8b0201000019e902020318010b043919160202170c0519e50207080703282018182005050402010e0519e302056a00190101100dd0010601dd0117bcefb488e106000601d7010a87e6cd968506000c01d10103ada299dcd706000601cb010281c7dc9e8106000601c5017589a9f6af05000501c00136d193c8a705001901bb010506c7014c01b6012801001b01b6011eb3010f9d0246b6ce9c9aa30a8b26f909860e8af685d28706b3c1a5bcc904d8fcd79bad029195e1e9c301a3f3bad8f555ed9edfab27838dfce517b588b1a307e782e5e10794bfd5a906ff95afcb02b1bff1e302aab1e59901b7a6aad553a8d99b3d8ce3c71be2f38910d4f89f08c3a09303fbebef02a9cecb65c8e3639a991eab8b1ea5891299ed08a3830688cf02e18101d3e76c9932b71dc1210a8b019d001901d3010f99010300000007000601d80117caeafbe5f306000601d2010a8de4d9d09f06000c01cc0103afa1c8c5b506000601c6010282e0f8a9d306000601c00175cefcc1bd05000501bb0136f1d3daa505006501b601270a9103001a03f701fd010f8b0246e0c0f3b1d90a9126ff09860e93a6caa3c506b7a8e7caab04dbe298e1970292b8a2c3b901a4d4fb8eef56a0a88df1279aa9c0bf17c2ffa6d907ebd58cf30798e0f0cb0783a9f2d102b2f5d09902abe3a69b01b893b08f53daa1c13db190851bf3b5eb10deed8d08c8a9a903fe99fd02aaffd16685996386c31ebd911ea58912a4d708a7f9068c9d02e2d301d4e56c9932d51dc1210a91019c001a048801fe01030000060204033f0a0b0b02131b02020b01060401120000001401032608010f0601031b0b01050302102c000a0783010602a70117d492d6a3ff06000602a1010a91e3b7a1db06000c029b0103b0cbe7e0c90600060295010283c78b86df060006028f0175fdb3c8f1050005028a013787a990f905001902850106fde3eec905000a02800102a9f6cfc305000501fb0101b4b5e49101b2e0e2f50183f8cfd10180efc7c37fd7b4af53fba7855281969f51a0acfb3dc9add93c91f6db3bcaf6a72bfdc59b2afac2c12ac7e6e53c003501c701350a9503001a03b501db01150404010101100d03020e0d02011a040211120546fcb882ebfd0a95278309860e98f1cdaf9906b9ede8fe9704ddd0c4bab30293a4cdd4dd01a595fbb2eb56c2aeacf527a9e6c2fb17cca3f4fd07eee1a6ff079bccadb707868cf4d502b3eee4bd02acd9d1c701b8dc898b53fba7853dc9add91bfeb7d710e5bb8108cbda8d03ffe3b102abf5d566adbd6386c31ec9951ea58912abf308ab9d068ed102e3df01d5b96c9932e91dc1210a9501ad001a03a401ed010300000a16100a131a0201160c0e0c020b0e1400090393011dcb020004000601d80117d8e6c3c38506000601d2010a93e2e68ab906000c01cc0103b1a0f7ae9306000601c6010283fa94b5a506000601c0017694cf8ccb05000501bb01379293eca305006501b6012701001b01b6011dca010eed02478ab3cac98f0a97278509860e9bd78ef58306bb90a9d88d04dec7daa7810293dae39daf01a5b6bbc4e956d3b1bcb727b1c5849917d0f69c8f07f0a7b485079d828bed0787beb5d702b4abaecf02ad94e79d01b980b5c9548be9e73dd5bcc31c83f8cd10e8e1fb08cdb2bf0480c88b02acb0d766c1cf6386c31ecf971ea58912afc108acef068feb02e4a501d5e36c9932f31dc1210a970a8909eb0983038101e701a5694d372321150f0b07050301130ee5010401ba000f0101000100
      (by decide) ⟨645, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1259component_10Block48 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,false⟩,⟨1289,1,false⟩],1291,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_10Block47 (.cons rankEight1155Head1259component_10Block46 (.nil)))
      22 1670 0x1ebd02000a8b26f9098601e6a6f9bcd3a14ce2a8bef18b46b6ce9c9aa344e4e79b86d917bcefb488e116f6f7deacf30e8af685d28706b3c1a5bcc904d8fcd79bad029195e1e9c301a3f3bad8f553edbd9af127838dfce516efa7fbd907e782e5e107cfe2d3f302b1bff1e302aab1e59901b7a6aad553a8d99b3d8ce3c71be2f38910d4f89f08c3a09303fbebef02a9cecb65c8e3639a991eab8b1ea5891299ed08a3830688cf02e18101d3e76c9932b71dc1260a8b01b5001a01d401bc010200001e8702000a9126ff098601e7affa91cdb34d8ffe85ef9146e0c0f3b1d9458ddd8ac2db17caeafbe5f31784c9d8ebc90e93a6caa3c506b7a8e7caab04dbe298e1970292b8a2c3b901a4d4fb8eef549faeb6a3279aa9c0bf16fcf5b1db07ebd58cf307d4a790c902b2f5d09902abe3a69b01b893b08f53daa1c13db190851bf3b5eb10deed8d08c8a9a903fe99fd02aaffd16685996386c31ebd911ea58912a4d708a7f9068c9d02e2d301d4e56c9932d51dc1260a9101ba001901d4011e86010200001de502000a952783098601e88ba59fc9bf4daeb78ac39546fcb882ebfd45a980ffc08717d492d6a3ff178dd5d595ad0e98f1cdaf9906b9ede8fe9704ddd0c4bab30293a4cdd4dd01a595fbb2eb54c0cf9def27a9e6c2fb1785feab8707eee1a6ff07d7aa8ead02b3eee4bd02acd9d1c701b8dc898b53fba7853dc9add91bfeb7d710e5bb8108cbda8d03ffe3b102abf5d566adbd6386c31ec9951ea58912abf308ab9d068ed102e3df01d5b96c9932e91dc1260a9501bb001a01d101e401000606c701972785098601e8b8fae6c7c54dbdd3cced97478ab3cac98f45b6d2f9fedd17d8e6c3c38517929bd3aa9f0e9bd78ef58306bb90a9d88d04dec7daa7810293dae39daf01a5b6bbc4e954d19fd1d527b1c58499178ac2e7dd07f0a7b48507d8ebcd9f02b4abaecf02ad94e79d01b980b5c9548be9e73dd5bcc31c83f8cd10e8e1fb08cdb2bf0480c88b02acb0d766c1cf6386c31ecf971ea58912afc108acef068feb02e4a501d5e36c9932f31dc1260a9701b0001a01d101d301000601d1019b2789098601e994a5f4c3d14ddc8cd1c19b47a6aada83b345d1f6eefc8917e28e9e8191179ba7cfd4830ea1a29280d706bdd5ab8bf904e0b686809d0294c78eaed301a5f7bbe8e554f2c0b9a127c18286d51793cbe18907f3b3ce9107dbeecb8302b5a4c2f302ae8b92c901b9c98ec554acefab3dedda971c8efab910efafef08d0e3a3048291bf02ada6db66e9f36386c31edb9b1ea58912b6dd08b09306929f02e5b101d6b76c9933871dc1260a9b01b0001901d1011db101010000000aa72795098601eba6a79eb7f54eb7b7dfbda747fa9088b29f46a3e2cdf48d17fe85adbbb517b6cbc4d1af0eb2839ba3d306c5a4afa7bd04e681898bf102978c8fe2bf01a7babcd4d957dbcab8c727efb98e8917f688d59f07fcd89cb507e4f7c4af02b88fffdf02b0ee94cd01bba399b978000501d401b6b3931caffffd118399cb08daf5cf0486eddb13000501d401e2df6386c31effa71ea58912ccb108b9ff0699bb02e8d501d8b36ee333c31dc1260aa723001a01d401d1010100001cc302000aa92797098601ebd3fce5b5fb4ec6d4a1e7a948888bd08fb146b1b4c8b2e31882d99adabb17bb91c2e6a10eb4e8dce9bd06c6c6f081b304e6f89ef8bf0297c2a5ab9101a7dafce6d757eccdc88927f797cfa717fadafcb107fe9ea9bb07e6b983a102b8ccc9f102b1a9aaa301bbc7c5f77a000501d101c2c1fd1cb5c0f31186c0c508dcce810487d2b502a993c967f6f16386c31f85a91ea58912cfff08bbd1069ad502e99b01d8dd6ee333cd1dc1260aa93b001a01d101c201020000000aaf279d098601ecdcfdbab08d4ef4a9e8e5af48b1fea7a6e746daaab7eee51890d4e2b7cd17c8e3bda4f70ebd99a1bafb06caaeb28f9504e9dde0bea90298e4e6858701a8bcbd9cd1589fd6f6cf288eb393811888d1f1e70882f0d0cd07eafdbff702ba82a8a702b2daeba501bcb4cbb17cdb84bd3ee6eebb1cc683d51190b5b308e1d797048a80c302a993c968b3a76386c31f97af1ea58912dae908c0c7069ea302eaed01d9db6ee333eb1dc1260aaf0a8909eb0983038101e701a5694d372321150f0b07050301131c95010100001ab1020a040806150201111f1503161c080803010312051aad02120e18070b041703170116230207060110051aab020500001a8d0201000019e902010301020402010101011d3d3726067e0e060201140519e5020b02150314010201020c04018412280801100519e3020502c100290101000100
      (by decide) ⟨645, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_10Block49 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,true⟩,⟨1283,1,true⟩],1825,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      27 2078 0x109d02000ea72b8f098613f192e4dbf10984f1a292bf06d0b0f6f3fb0381d0b6869501e7b0a0b6f37999a3a2ed378bbeca832186f2acb50b82a68ee70a8de6afdf09f5ccc1e703afa28ff503a799c0cd01b8ea86e975cf8ffd3cbac08b5d000501af01e6dddb03000d01af018fb0f562cbc12b83a71e938312b8a30bddff0692e102dee901d6c91b000601af01210ea703001a01af019c01020000108902000eb72b9f0986098effa197cf06d7e5edd5cb0384ffe0b2c501e9b386d1c37aa0eb8c9d37c98de2d321abeed4e50b8ecfc6f70a998dc0ef0a80d8c9f703b384c0a503aaf2edfd01bab8e4d976d2d7ad3cfe8fdb1afad2e310f9c3ab64000d01da0190d1a562cbc12bb3b71e938312ccf30beb8f12000701da01d8b902000801da01b701001901da011088010200001702050f080115034811060d03050415000514010c0501011104161d1502191316060e000e0a9401c52bad09860997ebc0ac8d06dea495cb810387f995b9af01eb95c088e97b97b9f8b737ff83889921cc9bb88f0b99b3e8850aa2ffdfed0a8ab3918503b6aacacf03ae9185d701bbedd6eb77c5e5e73db9a5b152000501af0189fca103000d01af0191ddcf62cbc12bddc51e938312def90bf6cd12000801af018b01000801af01c501001a01af01f701000504b101f102000ecb2bb30986099bd0dffe8306e188828fcf03899af5aa8101ebf6c6b2e77bcaa4eff9389690e1b721da8a87a10b9e83ad8b0aa79eb6a33a000601d601b7dfbce104000701d601bb9a8577f790c907000901d6019182af03000e01d60199e162cbc12befcb1e938312e6d70bfbc311000701d601dae502000801d601cb01001a01d601f00102000013052d0216030f0404300105070703010101120000000d0d23131305122609080a26000b078f01cf2bb70986099e949fdfa706e2f59fe883038a86dff58d01ecb79ff9bb7bec96eaa538a5c4c7cb21e3a991ad0ba18ddb8f0aaa889ac736000601ac01b8d888ed04000601ac01bceef1c1789882b508000901ac0195dbe303000e01ac01c1ed62cbc12bfbcf1e938312ebeb0bfee711000801ac01a101000801ac01cf01001a01ac01eb0100050af3010ed12bb90986099fb5ffcff906e3ebeed49d038abcd59ad301ecd7ccdce57bfd8fe7bb38ad9ebad521e7f8d6b30ba2d2f2910aabbd8cd937000601af01b994aef304000701af0188dd9f78a8bbab07000901af019888bd03000e01af01d5f362cbc12c81d11e938312eeb50c80b911000801af01bf01000801af01d101001a01af01e9010100000fe502000ed52bbd098609a1f9bfb19d06e5d98cacd1038ba8bfe5df01ed98a6a3b97c9f81e1e738bcd2a0e921f197e0bf0ba5dda0950aaea6f0fd40000701af018cfaff03000701af01bcb4db78c9ad9707000901af019ce1f103000d01af0192fdff62cbc12c8dd51e938312f3c90c83dd12000701af01dbfb02000801af01d501001a01af01e401000501af01e302000ed72bbf098609a39b9fa1ef06e6cfdb98eb038bdeb58ba501edb8d386e37caffadefd38c4ac93f321f5e7a5c50ba7a2b7970aafdbe38f3a000601a901bac9a18504000601a901bdd6a0b978d9e68d08000901a9019f8ecb03000e01a901928562cbc12c93d71e938312f6930c85af11000701a901dc9902000601a901200ed703001a01a901e201000504ac01d702000ee12bc9098606eba0e5b5ed038debffc78301eedab2f7b57d84d7d0eb38eaedd3a5228cf4fee30baefcaaa10ab6e49de934000601d601bcf6dfa304000601d601bed7bb8f7789bd8308000901d601aaee8d03000d01d60193f6a362cbc12cb1e11e93831383850c8dc912000701d601ddaf02000801d601e101001a01d601d6010200001d02031f0c0712010518290601060603060412000000060a021e11020b2929020606060b0101102c000a06b1010eed2bd5098606f0e8bebf890390afbfa8a701f09cbfcbb17deaadbfef39998985e122a8d29d870bb89bb4ad0abfa1cad531000601ad01bfe0c3c704000601ad01bff2c1c377eaa6a708000901ad01b8faa903000d01ad0194eec762cbc12cd5ed1e93831392c10c97b512000701ad01dee302000801ad01ed01001a01ad01c901010000010700810fc302000ef32bdb098606f3ccab83d70391d19f98f901f0fdc5f5af7e9d98b7b139b096deff22b6c0ec990bbceaf9b30ac3c0a18b3e000601a301c195b5d904000601a301c0c084dd789adaf908000901a301968cff03000e01a301aad962cbc12ce7f31e9383139a9f0c9cab11000701a301dfbd02000601a3011f0ef303001a01a301c2010200000fbd02000ef92be109860392f2ff89cb01f1decc9fad7ed083aef339c7a4b89d22c4afbbab0bc1babeb90ac7def7c1340006019a01c2caa7eb040006019a01c18dc7f778cb8fcb080009019a019d829d03000d019a0195e6eb62cbc12cf9f91e938313a1fd0ca1a1120007019a01e097020006019a011e0ef903001a019a01bc01020000000f8b2bf3098601f481df9da77fe8c495b93a8ccdc3f722edfba8e10bcfa98dcb0ad4bafae32b0006019a01c6e8fea1040006019a01c2f691c55afbb2ed080009019a01b1e1f703000e019a019ba162cbc12db08b1e938313b9970989cf110011019a018b01001a019a01a9010005019a010f8d2bf5098601f4a28c80d17ff9bd92cf3a94a7b78122f2caede70bd0eea4cd0ad5efecf506f9cfabc303c7a5a4a702a8c58ec101c38ffda35b87babb3ba7b68d1afad2e311b4898108bcbecb03ecf9c502a7e2c30197afa762cbc12db68d1e938313bbe1098ae90683e702dee901d2bf6ea1328f1e891d0f8d0a8309eb0983038101e701a5694d372321150f0b07050301130fa70101019700330101000100
      (by decide) ⟨912, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_10Block50 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,true⟩,⟨1283,1,true⟩],1701,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_10Block49 (.nil))
      32 2241 0xdad2a9509861ef7a2e2d9ed12c7c88882db08b7e6c9bbb50697edadabc902e7f7c393e701d7faf58bf1718fcfcfaf33b5d2dea11eecfeb8c70aa4aa92ed09b7cbfd9509a180c3ed0392c3ff87038b8096cf53000501cd016de3ffdf04001901cd0185ea8762cbc12894ad09000601cd010af9f503001101cd01ad01001a01cd01d3010100000a6807012a050d0705010a1000070be70111bf02000db92aa109861f9389a087f912d89f939eaf08bfb188dfa1069db586b4e502eabb82f58b01d9bd81dfed71f5a5beb333e3ee90dd1f88dbd6eb0aadc99cf909c089aa8109a9a9c9f90395ade3ab038de398d356000601b801c6d5a303001a01b801e2ab62cbc128b8b908000701b80183e102001101b801b901001a01b801be0100060d9d01bb2aa309861f97daaaa4fb12db82ffe2fd08c0d2e8cff3069eabd5a0ff02eaf0f89ad101d9ddaec39772869ebbc933ebc883e71f8dab9bf10aaf8eb3fb09c1be9c9309aadb8afb0395ea89b1038e9eaea951000501bb016ed78e9904001901bb0186f6b162cbc128bebb09000701bb0185b302001101bb01bb01001a01bb01bb01000502f101ab02000dc52aad09861faeefddb68512e8f69eba8308c6fbc8838d06a2fcdfbe8102ecfec2d6af01daff8eb3e972dafbadb7349289c3991fa4b8f58f0ab6e8a78509c8c6d6ed09b1d2d085039897c7cf0390c69ad755000601b601a9aae703001901b60187dacf62cbc128dcc509000701b6018dcd02000f01b601220dc503001a01b601aa01000a04a001cd2ab5098612f485d0ccbb08cc82c7c5d506a6d79aeee902eed697ecc701dc80c1c191739edfa28f34b0f18fc11fb6f789a70abcfd838d09ce9a9fb509b798d48d039a88dfe70392b2f1af4b000501b5016feb8ebf04001a01b501aae762cbc128f4cd08000701b501949502001101b501cd01001a01b5019d01010000119502000dd32abb098612fcb1969aa508cfe7e797cb06a9bb87b3b702eff7f7dd9901dce1c7eb8f73d1ca99d134c7fee8df1fc4e5d8b90ac1ccc89309d2b8f5eb09bbad9793039bbdd1f90393e4b2b155000601b5019cb9a103001901b50188e6f962cbc12986d309000701b501998b02001101b501d301001a01b5019401020000118b02000dd92ac109861384dcdbe88f08d3cd86e9c106ac9ef3f88502f199d7cdeb01ddc2ce958d7484b5919334df8cc1fd1fd2d4a7cb0ac69c8d9909d6d7cca109bfc1da99039cf2c48b039595f3b355000601b601cde48303001a01b601a38b62cbc12998d908000701b6019e8102001101b601d901001a01b6018a01020300070399010ddf2ac70986138d88a1b5f908d7b2a6bbb706af82e0bcd302f2bbb7bebd01dea3d4bf8b74b7a088d534f69a9b9b1fe0c2f6dd0acaebd29f09daf6a2d709c3d69d9f039ea7b69d0396c7b4b501b1f6a2a770ff8ee53ba7b68d59000501b50196b1d503000d01b50189df9d62cbc129aadf09000701b501a2f702001101b501df01001901b5011181020005068601e702000df12ad9098613a68af29fb708e2e285b19906b7aea68abd02f6a0d790b301e0c6e7bd8575cfe0ef9b35bbc3a6f5208a8ee4930ad8daa1b109e7d2a5f909d093e6b103a2c68cd3039adbf7bb01b3b0a9ff72938f8b3be5b8d55c000501e601a7a6dd03000e01e60193d362cbc129e0f108000701e601b1d902001101e601f101001a01e601e601020000030302010101011841065506040101182f050e09150116000000130101010407121e411120010c2c000501010601b8010000000df72adf098613aeb6b7eda108e6c7a5838f06ba9292cf8b02f7c2b7818501e1a7ede7837682cbe6dd35d2d180932097fdb3a50adda9e6b709ebf0fcaf09d4a8a9b703a3fafee5039c8db8bd01b3fded9972c4b9ed3bffa4b35c000501b901aeaceb03000e01b901cfe562cbc129f2f708000701b901b6cf02001101b901f701001a01b901dd010100000107008110d902000dfb2ae3098613b3fe90f6bd08e98ae4e4b306bbffb0a7bf02f8aea1cc9101e1e8c7add776a4bde18935e284e6a720a19cbdb10ae0b494bb09eedae0d309d78babbb03a4f3caf1039d83e3e901b4b1c4d572e5abd93c90c1c766000501b201b3869f03000d01b2018bf7f162cbc129fefb09000701b201b9f302001101b201fb01001a01b201d801000505ed010dfd2ae5098613b6e1fdbb8b08eaacc4d58506bcf5ff93d902f8e496f1d701e288f4918176b5b6de9f35e9ded9b120a5ec82b70ae1f9abbd09f08fd2e509d8bcecbd03a5aff0f7039dbef9bf01b4cbb0b372f5e4cf3c99909159000501b501b5b2f903000d01b5018c8bf762cbc12a84fd1e9383128bb50bbbc50683e702dee901d2bf1b000701b5010dfd02001a01b501d50101000010c502000e892af1098613c7b988d6df08f1f783f8f106c2bdd89cf502fba7d6d2fb01e3cb80e4fd779b8ccda33697fa8bed20c1c9a0db0aeb98b5c909f8ccffd109e0e5f2c903a899d59b03a0a1fbc301b5e6b6e773d8ba933ccce7cd62000501b501c3bf9503000e01b501849b62cbc12aa9891e93831291cd0bc5b10685ef02dee901d3871a000801b5018901001a01b501c40102000010b702000e932afb098613d5aca7ade508f89fe3ac8b06c78ee2b9f702fdb5a18ed901e4ece0d5cf77efe9bf9136bebbcb9f20d8d6f9f90af2f2a8d309ffd5baab09e7ddb7d303aac793b903a2c9e7f101b6e7d1bd74aad6e13cf7f0bf62000501d101cf9ed703000d01d1018de8b962cbc12ac7931e9383129ebf0bcdcb068a9502dee901d49d1b000801d1019301001a01d101b6010200001a0f1c0202011503130201013106060304030102141a000701ba0110a702000e9f2b87098613e683b2c9b908ffeaa2cff706ccd6bbc39302fff8e0effd01e6aeeda9cb78d5bfae9536ecd6fddb20f4b4989d0afc91b2df0a8892e79709f086bddf03adb0f7dd03a5ace9f501b882d7f1758daca53c98d8a31afad2e310ddaaf308bcbecb03ecf9c502a7e2c3018ee0dd62cbc12aeb9f1e938312adfb0bd7b7068fa902dee901d5d16ea1328f1e89210e9f0a8309eb0983038101e701a5694d372321150f0b070503011310a6010201b300390101000100
      (by decide) ⟨850, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_10Block51 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,true⟩,⟨1283,1,true⟩],1609,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_10Block50 (.nil))
      25 2169 0xcc929b109861d8fcce3af8911bcc7d59c9f07f8cf8fbbb105e9c2c789b502d2efdabebb01cba9b6a5bd6ac0aedce330b4c3e4ad1d85f5bc9b09d7a7948908f0f7b29108dbd5918902fafd90db02f3f1db8301e3b1bd9d58000901b701b9f5f103000901b701f5fec702a7e2c37dffdb71b6db25e7c91e938316d7df0aa7f10683e7039ee91f000b01b701c901001a01b701050de701000ccd29b509861d98eef7e98d11c28faea5bb07fb92cf9cd505ebafe4e1e902d3dbc589c701cbea8fec916ae2a0d78f30c3f7cac11d8f94c6a709dab1c28d08f3e196b508deb8938d02fbf5dce702f4e886af01e3f9eaf158000901ba01c4f19503000901ba01f7c78303000501ba01a7e771dae725f3cd1e938316defb0aab950683e7039fed17000b01ba01cd01001a01ba019301010000138702000cd329bb09861da6e296c09311cabaf3f3a507fef7eeeecb05ee93d1a6b702d4fda4fa9901cccb96968f6b958bced130db85a3df1d9d8395b909df81879308f7ffeceb08e2ccd69302fdaacef902f699c7b101e4e6afaf60000901b70182a9b303000901b701f9f3dd03000501b701e3f962cbc12685d31e938316e9e50ab08b11000501b701b301000b01b701d301001a01b701860100050fea010cd529bd09861dabb3a0dd9511cd9ee0b7f3088099cedf9d05ef8aa092d102d5b39a9fdf01ccebc2f9b96ba684cbe730e2df96e91da1d2dabf09e0c69e9508f9b4defd08e3fe979502fde6f4ff02f6d4dd8701e58ac69957000901ba01dae7dd03000901ba01fad7fb02a7e2c37ef7ff72a2ff268bd51e938316edb316000701ba01a1f502000b01ba01d501001901ba0113810101000012f502000cdb29c309861db9a6bfb49b11d5caa685dd0883feeeb19305f1ee8cd79f02d6d4fa90b101cdccc9a3b76bd8efc3a930f9ecf0871dafc1a9d109e595e39b08fdd3b5b308e892da9b02ff9be79102f8869e8901e5f78ad761000901d00197ebbb03000801d00104fd84d502a7e2c37fb49172d991269ddb1e938316f89d17000701d101a3bb02000b01d101db01001a01d101f40102000014010517151c052b0e0e0d0502010e14000801d301df02000ce529cd09861dd0bbf2c5a511e3bdc4dce3088aa7cde4ad05f6bf96f4a102d8e2c4cc8f01ceeea994896cadccb59731a0aeafb91dc6cf82ef09ecefd6a50984dbf08d08ef8a9fa50381c9a5af02faae8ab701e7abfce95a000901d301b2de8503000901d30180f9eb03000501d3018098af73b3af26bbe51e9383178aa30f000701d301a68502000b01d301e501001a01d301de010200000e010103170117012f19150f07040101150008089a0112b502000cf929e109861dfee6d8e7b911ffa4828aef0896f98ccae105ffe1abaea502dcfdd9c3cb01d1b1e8f5ad6dd78698f331edb1ae9d1df4eab5ab09fca3bcb90992ece5c108fcf9a9b90386a4a1eb02fefde39301ea95e18d5b000801bb0122e8c39904000901bb0188e49703000501bb0181e0eb74e7eb26f7f91e938317aeaf0f000701bb01ab9902000b01bb01f901001a01bb01b401000501bb01a902000cff29e709861e8cd9f7bebf1287cfc7d8d9089adeac9cd70682c597f2f302de9fb9b49d01d292ef9fab6e89f190b53284bf87bb1e82d984bd0a80f381bf09978bbbf709818decbf0387d993fd0380afa49501eb82a5cb5a000901bb01c9bc9d03000901bb018b90f103000601bb019cfd759dfd2789ff1e938317b9990e000701bb01acdf02000a01bb010cff02001a01bb01a80102000012a102000d8329eb09861e95fc8bf8c3128d97a0e1f5089da1ebfdfb0684b2b5cba702df8ba3ffa901d2d3c8e5ff6eabe38ae13293f2edcf1e8bf88ec90a83fdafc30999f5a09b0983f0eec30388d1e0890381a5cfc101ebcad39f60000901eb01d3e7a903000901eb018cd9ad03000601eb01c58975c2892796831e938317c0b50e000701eb01ade302000b01eb018301001a01eb01a001020000050604020101010513170101880701101e1a01120000000201022c050f09541d0105010e220c020902122f000b01e6018529ed09861e9acd9695c5128ffb8da6c3089ec3cbeecd0685a984b7c102dfc199a4ef01d2f3f5c9a96ebcdc87f7329bcce0d91e90c7d3cf0a85c2c6c5099baa92ad0985a2afc503898e868f0381e0e59701ebeeea897f8baae53ba7b68d21d8fcef62000801e601058dbdcb04000501e60182d98f75d48f279c851e938317c4830cd6f70683e703aea518000b01e6018501001901e601129d010100000a0c080513181810070106121605030c0401010114000000060e021a19180f09301301050c2b000a04cd010d9d2a8509861ed29a90f1dd12b1a9a3ddeb08add8cab6a50690b8b6c9f902e4c898e7b701d5f88ef1a1708887e5ff32f883c5d11ec88290970a9880dadd09aca4ec850995f4bbdd038ee1ced70387a6e99f52000501d3016ce0b8af04001a01d301c9d762cbc127e49d08000701d301ece502001101d3019d01001a01d301ef010100001c031a0118160101062109040c0303031016000702fb0111e902000da12a8909861edbbca5abe112b6f0fce78708b09c8a97c90692a5d4a2ad02e5b483b2c301d6b8e8b7f570a9f9e0ab3387b7abe51ed1a19aa30a9b8b88e109af8ed0a90998d7bde1038fda9ae303889d94cb56000601bb0181aa9b03001901bb0184f1e362cbc127f0a109000701bb01f08902001101bb01a101001a01bb01e80102000011e502000da32a8b09861ee08dafc8e312b9d4e9abd508b1bdea889b06939ca38ec702e5e9f8d88901d6d9959b9f70baf2ddc1338f919eef1ed5f0dfa90a9cd09fe309b0c3c2bb099a88fee3039096c0e90388d8aaa101b1f6a2a76d91e3913ba7b68d1afad2e31096b1d508bcbecb03ecf9c502a7e2c3018585e962cbc127f6a31e9383128bb50af1db0683e702dee901d2bf6ea1328f1e89220da30a8309eb0983038101e701a5694d372321150f0b070503011311e4010201be002d0101000100
      (by decide) ⟨804, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_10Block52 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,true⟩,⟨1283,1,true⟩],1531,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_10Block51 (.nil))
      28 2108 0x218040d060514150315011a18010e0f000a01e9010bfb28e309861bdaf2d4c3bb10d091cca8bd0bf08cc8e68707c7aaf492b305c5b0c48dbf02c2b8fc869101c1bbe483d765abc0cb892e8891dca71bd1d7b7b1099b9d92bb08b9e8ced308a5caa9bb02e8cdc4f102e1ee8de901d8aec2f762acb5d93ba7b68d20e491f369000901e901d7b9b502a7e2c377f1f16bf6f123fcfb1e938315cafd16000701e901a2d102000501e9013be71e89230bfb07001a01e901ed01010000010104011a3927474f12030904090e0000006513100818181104020118110710010827000c0fa5018728ef09861bf6d991f1c710e0e8d7c4910bfc81d0e7c307cef5b3b69f05caf89d96db02c4fcbbe7b501c2fdf0d7d3669196ba8d2eb6ad8ee31bedb4d5d509a4bc9cc708c2a5fbbf08adf3afc702ebb7a99502e4d18fed01da87cbf3638f8b9d60000501d8018583df03000901d801dc92e902a7e2c378ea956ce39524a1871e938315e0d116000701d801a5f502000601d801a31e89230c8706001a01d801c9010100000303010301181905135f0b050918131e1500080dce0114b902000c8d28f509861c84ccb0c8cd10e9949d91fb0c81fc94e8a107d2dad3889505cddc89dba902c69e9bd88701c3def781d166c481b1cf2ecdbae8811bfba3a4e709a98be1cd08c6c4d1f508b287f2cd02ecec9ba702e682d0ef01daf490b163c0b5ff65000501c00195bcd503000901c001debfc303000501c001a6a76d99a724b38d1e938315ebbb0e000701c001a7c702000601c001c11e89230c8d06001a01c001b801000501c001ad02000c9128f909861c8deec582d110eedbf69b970c85f8c293b507d59e92e9b905cfc9a7b3dd02c78a86a39301c49fd0c8a566e5f3abfb2edceece951c84c2aef309ac968fd108c9aeb69908b4eaf4d102ede4e7b302e6f8fc9b01dbbcbe8563e1a7eb64000501c001a0b7f903000901c001e087ff02a7e2c379ceb36dbdb324bf911e938315f2d716000701c001a8d302000601c001d51e89230c9106001a01c001ac01000501c0019d02000c9728ff09861c9be1e3d9d710f787bbe9810c8bf386949307d983b2bbaf05d2ad93f8ab02c8abe693e501c580d6f2a36798dea3bd2ef3fca7b31c92b0fe8509b0e5d4d708cdcd8ccf08b8ffb7d702ef99d9c502e8aabd9d01dca982c360000901c001b0f0ef03000901c001e2b4d903000501c0018ac56df3c524d1971e938315fdc10e000701c001aaa502000501c0013cf31e89230c9707001a01c0019c01020000148702000c9f298709861caea68ccddf118296edfbb90c93ebe0eabb07de8ab1fdf705d687cfa99302ca83bba9fd01c68289ffcb67dcc298952f92e3f3db1ca4ef929d09b6fab0df08d3a0d59708bec5bbdf02f18af1dd02ea9793f501ddb9ddeb66000901d101c6e7b703000901d101e5c5d102a7e2c37adadd6ebbdd24e99f1e9383168bf916000701d101acbd02000601d1019b1e89230c9f06001901d101148601020000102a1905180d060c0d310a11000b07bc01a3298b09861cb7c8a187e31187dec784d50c97e88e95cf07e0cdf1df9b05d7f4ed81c702caefa5f58901c6c2e3c69f67feb492c12fa297d9ef1cae8e9ca909ba84dee308d68ab9bb08c1a8bde302f283bde902eb8dbfa101de828bbf5c000901ba01d1e2db03000901ba01e78e8d03000501ba0182e96edfe924f5a31e93831693950e000701ba01adc902000601ba01af1e89230ca306001a01ba01fb01000504ab01e702000cab299309861cca8cc9fbeb1192edf9978d07e5d4f1a1e305dbcfa8b2af02ccc6fb8ba101c7c496d3c768c29887992fc0ffa6971cc0ccb0c109c099baeb08dbde828308c6eec1eb02f3f4d68102ecfa95f901df92e6e75a000901ba01e7d9a303000901ba01ea9f8503000501ba01d3816fa881258dab1e938316a1cd0e000701ba01afe102000601ba01d71e89220cab06001a01ba01e60102000013dd02000caf299709861cd3aedeb5ef1198b5d2a0a907e898b1838705ddbcc68ae302cdb2e5d6ad01c884f09a9b68e48a81c52fd0b38cab1cc9ebbacd09c3a3e8ef08dec7e6a708c9d1c3ef02f4eda28d02edf0c1a501dfdb94bb60000801b70121f2d4c704000901b701ebe7c102a7e2c37bfb8d6fcc8d2599af1e938316a8e90cd6f70683e703b0ed1f000501b7013deb1e89220caf07001a01b701dc01020000000cbd29a509861cf3e6a680fd11abf0ca80cb07f184d097c505e3faee809902d0ac9add9701c9e7a9d1c169dad8eddf3086a8b1f11cea989df709ce8889fd08e8ba85a508d3ac8afd02f893acb702f18ed8ff01e1d8b4a15d000901ba0199848503000901ba01f1a59303000501ba0187b770cab725c3bd1e938316c28b0a9e850683e7039bdd17000b01ba01bd01001a01ba01b90101000013b102000cc129a909861cfd88babb8111b1b8a389e707f3c88ff8e905e5e88bd8cd02d19885a8a301caa883989569fccae88b3095dc98851cf3b7a88309d192b88108eba3e9c908d68f8d8102f98bf8c302f28584ab01e2a0e1f560000901d101a3ffa903000901d101f2edcf03000501d101afc370eec325cfc11e938316c9a70aa1a90683e7039ce117000b01d101c101001a01d101b0010200000c0403140408100b0d751506180c0c011016000a01be010cc729af09861d8afbd9928711b9e3e8d7d107f7adafcadf05e8cbf89d9b02d2b9e598f501cb8989c2936aafb5dfcd30ace9f1a31d81a5f79509d5e1fd8708efc2bfff08daa3d08702fac0ead502f3b6c5ad01e38da6b37f8baae53ba7b68d22b4b89f1096b1d508bcbecb04f59aa902a7e2c37debd571a4d525e1c71e938316d4910aa69f0683e7039ea701d2bf6ea1328f1e89220cc70a8309eb0983038101e701a5694d372321150f0b070503011313a1010101b4002f0101000100
      (by decide) ⟨765, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_10Block53 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,true⟩,⟨1283,1,true⟩],1449,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_10Block52 (.nil))
      26 2419 0x200825062e02191704090205010301011011000709ad011789020004000601d9011aa1c7bbbaeb0fe0f7d6f08d0ba0d5be86f70794e4f8f8e305a0a7f2a5af03e09cbfacfd02b1cca8a8a102a0918cb4cb01b7ade4fec70182fc91a3c53c0005019d013d8fa1d4ed050065019801270bab03001a02ef018801000502ef01e4d6b2b0c10bab289309866085d9bc992bd485e1971a98e9edc108ddcdf9eb0881a4f98307ee8e80eb02d5e1d38102cfafaaf901cd87b1e75d9ad0e93c000501d70188f0a303000a01d701908502000501d701d08166a581228cab1e938314bacd09a6a30683e7038ce117000601d701d71e891c0bab06001a02ef01c4010400001781020009000601d9011aa698c5d7ed0fe3dbc3b4db0ba2d3d4dcc1079686d8e9b505a19ec191c903e0f19c9eeb02b2829dcde702a0c3f7ac8d01b7ce91e1f10183939efce33c0005019d013d9a85f5fb0500650198012701001b0198011780010bc9024ef2c9d187c70bad289509866096d2b9af2bdbdfd4a11a9db9b2c708df9390ed0882d9eb9507efbfc1ed02d69df98702cfeac0cf01cdabc8d15dab89df43000501f2018eadf503000901f201b8f4a302a7e2c371e48766b7872292ad1e938314be9b09a7f50683e7038da71f000601f201e11e891c0bad06001901f2010bc001040000000bb3289b09861ab48be4aef30fec878982c50ba8ce98dd9f0799ebf8bbab05a482add69703e2efb2f4b502b3a3fdbeb902a1dcb892d301b8af988bef0183d8c888bd60c9bdb0f13dbab2d9a52bf2edadbf1aaba881d908e3e2d5f30886f8c1cb07f3d484f306f9cfabc302d7d2eb9902d19c81d102a8c58ec101ce988d8f01caaab49701b1f6a2a70193a3c09d0190c2eeb55ddcb4c1019d000501c9019ee6eb03000901c901bba0fd02a7e2c372a09966ed9922a4b31e938314c98509aceb0683e7038ef91f000501c90138ff1e892d0bb307001a01c901e70100050edc010bbf28a709861acff2a1dcff0ffcde949e990bb4c3a0dedb07a1b6b7df9705a9ca86dfb303e6ebe09fc902b5e7bd9fdd02a48db9dfdf01b9f1a4dfeb61af939ff52ca188dffb1ac7859ffd08ed81dfff088fb5eeb707fbfd8aff02dabccfbd02d3ff83d501cff1968b5ebf8a856d000501df01bfd8d703000901df01bffab103000501df0198bd67d9bd22c8bf1e938314ded909b6d70683e703929d17000601df01bb1e89250bbf06001a01df01b901010000233d0c1303061417010212050c12000b09d701c928b109861ae787d4ee89108ad1b2f59f0bbeba928acd07a7df9792b105ae9b90fcb503ea93b0d8ef02b7f587dbbb02a68bd0b5a901bb9384d0bd6283f091e32cc7ca9fad1ade92f99b08f4dbd3890896bea9910882f4d08902dcea8ddb02d6a6f08301d1a6889d5f91a6d36c000501c601db8cf103000901c601c3efc702a7e2c373fcdb68b3db22e6c91e938314f0df09bef10683e70394fb1f000601c601ed1e89250bc906001a01c6019301010000168d02000bcb28b309861aebd8df8b8b108db59fb9ed0bc0b8a8e09707a980f7838305af91dfe8cf03eae88dcadd02b8aafd818101bbb3b1b3e76294e98ef92ccfa492b71ae2e2bea108f6a0ea8b0897f39ba30884a6918b02dda6b3e102d6e285d901d1ca9f875fa1dfc970000501c601e0cac303000901c601c4d3e503000501c60190e168c5e122eccb1e938314f4ad09c0c30683e70395c117000501c60139f71e89240bcb07001901c601168c02000501c601ff02000bcf28b709861af4faf3c58f1092fcf8c3890bc4b4d68bab07abc4b6e4a705b0fefdc18303ec91c7aeb902b996e7cc8d01bbf48afabb62b6db89a52cded7f8cb1aec81c8ad08f9ab988f089adcffc7088789938f02de9effed02d7d8b18501d292ccdb5fc2d1b56a000501c601ebc5e703000901c601c69ca103000501c601b8ed68e9ed22f8cf1e938314fbc909c3e70683e70396cd17000601c6018b1e89240bcf06001a01c601fe01000501c601f702000bd128b909861af9cbfde2911095e0e587d70bc6b2ece0f507ace696d4f905b1f5ccad9d03ece6a4a0a702b9ccdcf1d301bc94b7dde562c7d486bb2ce6b1ebd51af0d18db308faf0af91089c91f1d90888bad49102dedba5f302d893c6db01d2b6e3c55fd38aab6a000501c601f183b903000901c601c780bf03000501c601ccf368fbf322fed11e938314ff9709c5b90683e703979317000601c601951e89240bd106001a01c601f601000501c601e902000bd528bd09861b82ee929c95109ba8be90f30bcaaf9a8c8907afa9d6b69d05b3e2ea85d103ee8fde848302bab8c7bcdf01bcd591a4b962e9c680e72cf5e5d1e91af9f097bf08fdfadd95089efbd5fd088b9dd69502dfd3f1ff02d989f28701d2ff91995ff3fc973ba7b68d1ffbfedd72000901c601c8c8fb02a7e2c374f4ff699fff238ad51e93831586b309c8dd0683e703989f1f000601c601a91e89240bd506001a01c601e80102000015d502000bdb28c309861b90e1b0f39b10a3d483dedd0bd0a9de8ce707b38ef6889305b6c6d6ca9f03f08df4d9cd02bbdaa7adb101bdb697ceb7639cb0f8a92d8cf3ab871b87dee6d10982caa29b08a39aacb3088fb2999b02e188e49102dabbb38901d3ebd5d760a5a6f970000501ed018cb7d303000901ed01caf5d502a7e2c375b19169d691239cdb1e938315919d09cdd30683e70399f11f000501ed013ac71e89240bdb07001a01ed01d40102000005052f010e0604541d07300606010b14000501ed01060c041d050f0319120501140412160503011213000b01e901e728cf09861bacc7eea1a710b4ab8efab10bdc9ee68ea307bad9b5abff05bc8eafd3bb02be9de78ed501bef8a4a2b3648286e7ad2dbb8eddc31ba3bc84f5098be9aca708abd7d99f0897db9fa702e3f2c8b502dd9eb58d01d5c4ded36187fcbd60000501e901ada9bf03000901e901cfcf8902a7e2c376a9b56ac2b523c0e71e938315a6f116000701e9019d9502000601e901831e89230be706001a01e901ab0101000012020416320f02022f03030d0601040110000000130401062d0f091104330e0703010e28000a01c4010bf328db09861bc8aeabcfb310c5829a96850be893ee8fdf07c2a3f4cfeb05c1d688dcd702c0e1a6eff901c0bab0f6af64e7dcd6b12de9aa8fff1bbf99a399099588b6b308b495868b08a084a5b302e6dcacd902e081b79101d79de7cf61ead2813ba7b68d20ce9bab1096b1d508bcbecb04d4a8bd02a7e2c377a1d96baed923e4f31e938315bcc50cd6f70683e703a0b901d2bf6ea13bbf1e89230bf30a8309eb0983038101e701a5694d372321150f0b07050301131585010101ba002d0101000100
      (by decide) ⟨724, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_10Block54 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,true⟩,⟨1283,1,true⟩],1363,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_10Block53 (.nil))
      26 3394 0x2130513030412027604181604030f0202110005160106040b2b1814020214031c0b0105010201011213000a11c9010601d80118defa8df8970eec9688aec10acda285fcd312000c01c60103c4b681fef106000601c001028fba8198f706000601ba017bb1d1ffd905000501b50139caaee6a105006501b001270ad703001a048501ad010d9d024a9ceea9e8c50ad727bf098606dfdbbdfdef04f9b282e4eb029ff3e9ffa501acdf8cb2e35abe80b2fd2990c5fff318d6dd99c5089cf4b39707c5f7bf8f07b3eed69702c1fd958502bbfa9cdd01c197f38357e7fa8d3f98b8f91da2d3af119df8a1660005048501979e9903000502d501868562cbc1208fd71e938313a38108e1af0683e702f5e517000602d501b31e89200ad706001a0485019601000911c4010602d60118ecedaccf9d0ef4c1cdfcab0ad39cc9fdb112000c02c40103c6b498d4bb06000602be010290d2c1ffbd06000602b8017bf6fb8bb305000502b30139eadbc9cb05001902ae01050784010a02a901050784010502a40101beb3ebb90500060784018acca7d3018880babb7f8baae55899a4ef56c68df750eff8a940d6e7eb3fbbf9933ba7b68d2e99b7f12daae8e92d0005078401b38ca51cecd9fd1bdc87f71b99d8bf0f0009078401d1ede311a7cfcb070005078401cce0d90caecb9107000514dc019ed7fd0988c89508bcbecb05f0cfa105e2c59905b290c70499caf3048fc3db1f002501b0014501001b01b0011a89010d85024ac6c885edd70add27c5098606e3c0ddcfe504fc95efa9b902a195c9eff701adc092dce15af0ebaabf29a7d3d99118e4cbe8d708a1c3f89d07ca9695c507b883999d02c3b2879702bdabdddf01c284b7c157000501d301bbf9931db38ca511a7cfcb0b000501d30199caf302a7e2c36bc29762cbc120a1dd1e938313adeb08e6a50683e702f7b71f000601d301d11e89200add06001901d3010d840200050383010601d80118ffb1d5c3a50effd1808ee30adb95a4d3d912000c01c60103c9878c9bf306000601c00102929dedddc506000601ba017cd3b1f0ab05000501b5013a95ecce8305006501b0012701001b01b00119db010cf9024afe9580c9ef0ae527cd098606e8c7dd92ad04fff0aadaa102a2ed9f868f01aec1c5ea895bb4cf9f9729c6bba5b918f789fcef08a7d8d4a507cfe9de8d07bdc99da502c5a39faf02bf98b4b701c39592e97f8baae53feba48b1dc982ed11b4c48367000502b5019cdbeb02a7e2c36c92af62cbc120b9e51e938313bca308eced0683e702f9cf1f000502b50135f91e89200ae507001a03df01ed01000511cc010602ba0119a98bb1c8b70f98d3d0f8a10aed84f0d5f306f3f7bc888f18000602a20103cf81d09cd1060006029c010295e7b091970600060296017ea3ad93b90500050291013af6f2f881050019028c010503e2010a0287010503e2010502820101c281ae8b05000603e2018d9ca099018aca8ed17f8baae559ef88ed5897f28550eff8a941f3cae140d5e4d93ba7b68d2f89b5b32e98da9b2aaeb8f71dfaadcf1db2d0d71c9fa0851bdbcfdd4100080dd80111fccec911d1ca811096b1d50ceba5eb0cccc79314002d01aa013e0af703001a03b201f9010cbd024bfba294d9a50af727df098605889bf0a88b02a6d2bed88501b0e4d8e8835ccd9085dd2a8be4b19319a0d5eaa508b5c7a3b707dcc5e1af07ca86e6b702c9c1f5e502c3acf7bd01c5dae0a359ef88ed3ba7b68d1dfaadcf5c0009028801a3e1f902a7e2c36dc6e562cfe520eff71e938313dce108fbcf0683e702fec51f000502880136d31e891f0af707001a03c501bc0103000018c70200090006029d0119c0a0e4d9c10fa6c6efcfa70af6fbe281e506faa09bbba918000602850103d2a9a0d5f706000601ff010297e5c6e6e106000601f9017f96f1d1cf05000501f4013bace89dc705001901ef010506df010a01ea010509f6010501e50101c3b2ef8d05000609f6018e9dbaef018bc8f3f77f8baae55ac1a5bb58e8c9e350eff8a942aff0e74190faaf21003901bd01320b8103001a03ab01c60125040501012e020503010201010101140d0b020414054cc0e2ae8cc30b8127e90986058cecfac58d02a8e08993e301b286b8d8d55da1ecf7cb2ab2a5f0c519b7e3c3c308bda196c107e3ce9c8907d0feabc102cbefb48302c5d4e3eb01c78fd2b55ac1a5bb67000501ee0195e1e903000901ee01a7d78f02a7e2c36eab8363aa83218e811e938313eee70983e90683e70381a31f000601ee01851e891f0b8106001a039801a3010400000401011502011d0f7305020217190c0d15000b0699010601d90119e0d8aca4cf0fba81e7afc90b84ef80d8eb07838cbacfe718000601c10103d6faaaf2f906000601bb01029ac9b3abaf06000601b5010180b8d1c2a106000501af013bf8a685a905006501aa012701001b01aa011883010c87024da28984eded0b8f27f709860593aba2bac302abd9be9acd01b3e8f28ffb5e98bbe3e52ae89b968b19d890a6ed08c885b7cf07edc0bb8707dad8f2cf02cf95bead02c8f2fbc501c98cf29b5bb4b3f555000501dd01bc91a703000901dd01ad94e103000501dd01b7ad64a8ad21b88f1e9383148889098fa70683e703858d17000601dd01cb1e891f0b8f06001901dd010c810103000001070081000b000601de0119e9fac0ded30fbfc9c0b8e50b88ebae83ff0785cffab18b059598c092f703d8a3e4d6d524000601ba01029baf899ab306000601b4010180e6ecf4dd06000501ae013c8deec7c505001901a901050397014c01a401280b9303001a03fc01f1010bfb024dbdefc29bf90b9327fb098602acc5a8e5d901b4a9cbd6cf5ebaadde912af7cefc9f19e1afb0f908cb8fe5d307f0aa9fab07ddbbf4d302d08e8ab902c9e9a6f101c9d59fef5bd5a5e14e0005048f01c78ccb030009048f01aedd9d03000502d801dfb964ccb921c4931e9383148fa50992cb11000502d8019901000602d801df1e891e0b9306001a048f01f8010300001e010514171d15230e02021202010114000c0aa5010602d60119eecbcafbd50fc2adacfdb30b8ae9c4d9c90786f1daa1dd05968f8eff9103d8f8c1c8c324000602b201029be1f491f506000602ac010180fdfacdfb06000502a6013c98d2e8d305001902a101050aa5010a029c0102a8c58ec105000502970101c695f19101b1f6a2a701909ff09b018dc6bec37f8baae55be5ded75a89f99f50eff8a943a8bcf34287a5db3ba7b68d308ad0892f97bfc12aaeb8f71eccca9d1e83a8b51cece39f1ca7d9a71afad2e319b5bbe112adf9ab1281fed31096b1d50d8ec4b10cef91a90bc6eccf09cef6b570002d01b701400b9503001a038b01e70115040104010109070e020213040601100b05080914054dcbe2e0f2ff0b9527fd098602acfb9e8b9f01b4c9f8b9f95ecba6dba72affa8efa919e5fef5ff08ccd4fcd507f1df91bd07deedb5d502d0cab0bf02caa4bcc701c9f9b6d95be5ded761000501d401ccca9d03000901d401afc1bb02a7e2c36ff3bf64debf21ca951e93831492f309949d0683e70386df1f000601d401e91e891e0b9506001a02f801f301000502f8010601d90119f7eddfb5d90fc7f58686cf0b8ee5f284dd0789b59a83810597fcacd7c503daa1fbac9f24000601b501029cc7ca80f906000601af010181ac9680b706000501a9013cae9baaef05006501a401270b9903001a02f801d5010bf3024de7c99ea18b0b992881098602ade788d6ab01b58ad280cd5eed98d5d32b8edcd5bd19ef9e808b08cfdfaad907f4c8f5e107e1d0b7d902d1c2fccb02cb9ae7f301cac1e4ad5c86d0c34e000501d401d7c5c103000901d401b189f703000501d4019bcb6582cb21d6991e9383149a8f0997c10683e70387eb17000501d40137fd1e891e0b9907001a02f801ea01000506af010601d9011a85e0fe8cdf0fd0a0cbd4b90b94e0b685bb078d9ab9d4f7059ae0999c9303dca09281e924000601b501029de08ae7bf06000601af010181f1bf8c9106000501a9013ccec88e9905006501a401270b9f03001a03bd01bb010be7024e91a2faa69d0b9f2887098602af88e8c6fd01b5ebd8aacb5fa083cd952ba5eaaedb19fd8ccf9d08d4aeefdf07f8e7cc9707e5e4fadf02d2f7eedd02cccca8f501cbaea8eb5cb7fba54e0005029901e7feb7030009029901b3b6d102a7e2c370d7dd65b8dd21e89f1e938314a4f9099cb70683e70389bd1f00060299019b1e891e0b9f06001a03b701dd01030000060c08301718010f1a14010703010e000000040c060327064308121509010c2400071801161a0511181603050d071802120202011011000a02fe010601de011a98a5a780e70fdbaffde6f10b9cd990dbe30792a1b997bf059ebad4ccfb03def385c9a102b0e0bddd95029fabb6c5c730000601ae010182cdf5f18906000501a8013cf9d992d105001901a30106f9cfabc305004c019e012801001b019e011799010bcf024ec8eff582b50ba7288f098601b6ed8bb7f35fe3e7c1ed2bc4d1fb831a8fcae3b508dac3cbe707febb94df07ebaafee702d4e986f502ceb8ffcd01ccbf84935cf9defd3ba7b68d1efdf4ff1096b1d508bcbecb04b6c7c902a7e2c371a7f56680f52280a71e938314b3b109a2ff0683e7038bd501d2bf6ea138c31e891d0ba70a8309eb0983038101e701a5694d372321150f0b07050301130bcc010301a2002b0101000100
      (by decide) ⟨681, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_10Block55 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,true⟩,⟨1283,2,true⟩],1787,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 227 0x10db020f0202031a0711170118430104010e0510d91500052b01d90100050601c70100050601b90100051f01a90203042911051c0118180d050501010e0510a702030000109f02010000108b2000051e01f90213060f0c130526080101230d0d04071100075001f30100052001ed0210010619130302140a110118180d07010301121500053001eb0100050601e70100050601e50100050601d90100053301cb0210090f0918111833030c02070201010110050200000fc5020d3c011e190c090603130a050fc3020300000fbf2e00050601ab020100000fa902010900430101000100
      (by decide) ⟨893, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1259component_10Block56 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,true⟩,⟨1283,2,true⟩],1629,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_10Block55 (.nil))
      35 367 0x12e3021315091810040415032b04010d010605100512df1700051501b9020e0a0f034b03380508040a0512b51000051b01ad0205030101071114010313014c30301801100512ab1600051b01a5022505021c141007191c08070201010101100512a30203000012a1020f0503010b0606012e1e2c04090c0e2c00051801f3022030040c01050131020b0304010f000501a00102000011eb0219031e2b020116041b01080507010e0511e91800052701e90100050601d70100053e01c102370e1704170116180101040c081b1501100511bf1600051d01bf02040e06110105290817011404180c05010601120511bd1800051f01ad0100051f01a102040110221701110202181b1102060e05119f0203000011971a000506018d02010000118502091b04014601010e0a180c0603020101100511830203000010e90201000010e102080302010115141f5e19010f0504240d100510df022b46060111060117030b080101020e05044f00450101000100
      (by decide) ⟨814, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_10Block57 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,true⟩,⟨1283,2,true⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_10Block56 (.nil))
      36 243 0x158b021802183a120313220b0106050c1000053301f102160614100707231b0418021003010201100514ef1600053301cd0201020c0c150302135f1308190e0a1801100502000014bd020614302c01020514110208090a010101100514b92e00051f01b10201000014a10203100602300f0602122b040502020e05149f02030000148b2000051d01ff020b330314180410220c0301070c0513fd1200053101eb0100050601e10100050601bd0100050601b30100051f01a502100306030e262c15031a130201010e0513a30203000013a11a00050601970100050601890201000013850201000012f702010f00450101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_10Block58 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,true⟩,⟨1283,2,true⟩],1383,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_10Block57 (.nil))
      36 286 0x19810200050601cd020100001889021d030202181204021511033b08050701100518871c00051901f7020e080a09044404033c05050101010e0517f51400051b01ed0202021611062c04110a14040d04040301100517e91600055a01db0100050601c102010000179f0213020302161919070a061304021a0a0606011205179b02220204292c05012f02020b010301030201011205040000178d020b26031701090f1503080f01240109010101120517890203000017855500050601ed0100050601bf0100051f01990214071818110204131705020310060e0516950203000016910201000016832000050601fb0100050601ed0100050601d90201000015b1020b09041208162f02010e0a18020b050402011205021d00450101000100
      (by decide) ⟨691, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_10Block59 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,true⟩,⟨1283,1,true⟩],1285,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_10Block54 (.nil))
      22 2977 0x1c03011903261f0d0c1a0c010b010e0f000a17ad010601dd0117aa9fff8cc906000601d70109ffe991f38d06000c01d10103aacddba6af06000701cb01fffbb6e3e905000601c50174acbbe7c705000501c00136a5e8daff05001901bb010503af014c01b601280a8903001a03df01fd010fc30245fedffda5db0a8926f109860dffdfffbadf06aeb7a2d4f104d59fffe8f5028fbd8bc6fb01a2f1ba90fd55a992a1a326e493f7ed17a2bf94db07e0eab1c9078ee8dbd106fde3eec902afcdc99b02a9f6cfc301b694f8dd52e6ce933cdca89f1bccefb110c7dcb708c1c7e103f8d98702a993c964f89b62cbc11ea5891e938312969f08a1b10687b502e0bb01d3bd6c9932ad1dc1210a89019c001a03f601be01030000020313051701187104030e1e0103020a010404010201161c000806fc01eb020003000602a40117aef189a9cb060006029e010a81e7a8c8d706000c02980103aba2b8989d0600060292010280aea1dbab060006028c0174c3c9c0e505000502870136b0ccfc8d0500190282010503d5010a01fd01051483010501f80101b384a38f05000614830182a8e6c57ff0e29d7f8baae552f7878951b0bec150eff8a93ce8afed3bd6e1853ba7b68d2bb8a29728003501cd01330a8b03001a03a501ea010705040e0a04020910020202012002071200070101011805468cd39bfce10a8b26f309860e82c3ebffad06afd982c5c304d696ced58f028ff380ecc101a391e6f4a755ba8b9eb926ebedeaf717a78ed9e107e2afc8cb07909dcde306ff95afcb02b089efa102aab1e59901b6b98fc752f787893ce8afed1bd2ad8310cb81b508c3a09303f9bda502a9cecb658ca162cbc11eab8b1e93831299ed08a3830688cf02e18101d3e76c9932b71dc1210a8b019a001a038e010513d0010001000601dd0117bce4a880d106000601d7010a87e1ecc9b506000c01d10103ada0ceede706000601cb010281c6e2c1f106000601c5017588f2ccbf05000501c00136d0f9dfb705001901bb010503a7014c01b601280a9103001a03a701b3010f9d0246b6acf881f30a9126f909860e8aefb1cd9706b3bea297b904d8fabb99dd029194e0dd9301a3f2ed9ea555ecf695fb2782fbc49517b4fda8f307e6ff8dd10794bca4990783a9f2d102b1bee1b302abe3a69b01b7a5d48553a8b1eb3d8cc6d71be2e5f910d4f0af08c8a9a903fbe9ff02aaffd165c8b362cbc11ebd911e938312a4d708a7f9068c9d02e2d301d4e56c9932d51dc1210a91019c001a03a701990103000009061807031601311613150b0c12000909c5011e91020004000601dd0117c686bcbad506000601d7010a8bde99f4c906000c01d10103aeca88d1c306000601cb010282acb8b0f506000601c50175b78dfefb05000501c00136e6c2a1d305001901bb01050d87014c01b6012801001b01b6011e90020005039001d293b5afff0a9526fd09860e90b78ad6b306b681e1f8dd04dae7d8f291029280cba89f01a4b3c6e4f9568ee890a72792afaaa917be9cb2ff07ea89bbd50797a688bd07868cf4d502b2b7adbf02acd9d1c701b7ee81d953c9a3d73da4d5f31bede19d10dbbaab08cbda8d03fdb2bb02abf5d565f0bf62cbc11ec9951e938312abf308ab9d068ed102e3df01d5b96ea132e91dc1210a950196001901da010f8801040000010700811dff02000e000601d80117cad7c6d7d706000601d2010a8ddcb0ca9306000c01cc0103af9ee5c3b106000601c6010282dfa3a8b706000601c00175ce9bd89905000501bb0136f1a6c2e105006501b601270a9703001a038c01fe010f8b0246e086d487850a9726ff09860e939af79b8106b7a3c1e9af04dbdea7deab0292b6c0cde501a4d3f3c8a3569fe18dbd279a899db317c2ebf88507ebced2d70798dafacf0787beb5d702b2f3d3c502ad94e79d01b89298c353d9dccd3db0ddc11bf39eef10dedfa908cdb2bf03fe96d902acb0d76684c562cbc11ecf971e938312afc108acef068feb02e4a501d5e36ea132f31dc1210a97019c001a038c01ff010400001ddd020009000601d80117d3f9db91db06000601d2010a91d8ddf5a706000c01cc0103b0c89fa78d06000601c6010283c4f997bb06000601c00175fcb78ad505000501bb013786ef84fd05006501b6012701001b01b6011ddc010ef30246fbed91b5910a9b278309860e98e2d0a49d06b9e781cad304ddcbc5b6df0293a2ab98f101a594cd8ef756c1d387e927a9bd83c717cc8b829107eed980db079bc4def3078aa1b7db02b3ec9fd102ae8b92c901b8dac69753faceb93dc8ecdd1bfe9a9310e5a9a508d0e3a303ffdf9502a7e2c366acd162cbc11edb9b1e938312b6dd08b09306929f02e5b101d6b76ea133871dc1210a9b019d001a03a401ee010400000a0a01180217330e240a020305030e14000a03c201fb020003000601d80117efe098bfe706000601d2010a9dcde5f6e306000c01cc0103b4c4ccd2a106000601c6010285f5fae4c706000601c001778789a28905000501bb0137c7c8cbd105006501b601270aa703001a03db01fa010ec50247cfa0c9bfb50aa7278f09860ea9b9dbbff106c1b1c0eebf04e3939ebffb0295e5eafa9501a6d6d9e2f357a7a8f6ed27d7d8b68317e7e8a0b507f7f88ae707a4828bdf0792cabde702b6d683f502b0ee94cd01bab3cf9354dda3fd3e919ab11c9f8bff10f987996c000502a50184b8c903000502a501a4f562cbc11effa71e938312ccb108b9ff0699bb02e8d501d8b36ea133c31e89210aa723001a03db01bd0104000012020202020411020118181305141e0b0b1600071801100204041301021a181503181806080703011213000b0a8f011ceb020004000601f10117f4b1a2dce906000601eb010a9fcbfcccad06000c01e50103b599a9c48f06000601df010286a8e5dc8906000601d901779e96fba705000501d40137d2acecdf05001901cf010503a5010a01ca010503a5010501c50101b798e69505000703a501acb6c703003d01b6012c0aa903001a03be01ea010eb70247dd93e896bb0aa9279109860eac9dc884bf06c2d3a0df9104e489edac9502969be09fdb01a6f786c69d57b8a1f48327dfb2a98d17ecb7e5bb07f9bda1e907a5b6fdf10793fbfee902b792a9fb02b1a9aaa301bad7e5fd54eddcf33e9da1ff1ca4c9d110fcac976c0005028801859ce7030005028801b8fb62cbc11f85a91e938312cfff08bbd1069ad502e99b01d8dd6ea133cd1e89210aa923001a03be01b5010400001cbd0200090006028a011882a4c1b3ef0600060284010aa5c6c0cd8b06000c01fe0103b797c099d906000601f8010287c1a6c2cf06000601f20177e3c0878105000501ed0137f2d9d08905001901e8010503d6010a01e30102a8c58ec105000501de0101b883a6e301b1f6a2a70185f9f9e10183b99bd97f8baae5559f87d553d2faad50eff8a93ec1b8e93dabe2a13ba7b68d30003501b6013201001b01b6011cbc010e9f024886edc49bcd0aaf279709860eb4c98dd2a906c6b8c0b18704e6edd9f0e30297bdc090ad01a7d88cf09b57eb8cebc527f6c082ab17faa6b4cd07fe8ce6ef07a9d5d4a7079890c1ef02b8c79c8d02b2daeba501bbc4aabb559f87d53ec1b8e91cb582c711869b9108bcbecb0487c9c102a7e2c367f58d62cbc11f97af1e938312dae908c0c7069ea302eaed01d9db6ea133eb1e89210aaf019d001901f3010e9e010400000501212703011503151b020a0206020101011219000a038e010b27b9098618d186efa1910ee3eac2e0d70ac7a7c1fbf517000c01cb0103c2b7eba9a706000601c501028ea1c0b2b106000601bf017aeca8f3ff05000501ba0139aa8282f705001901b50106f9cfabc305004c01b0012801001b01b0011ad3010dad0249f394cde3b30ad127b9098606dbf69eabf904f6ce96a09d029ed28a8ed301abfe8688e55a8b95bbbb28f9b8a6d518c8eecab30898a4ee9107c1d8e8d907afda939102c0c8a2f302bac8dbdb01c0abaec57f8baae5408eba971d929ab911be8fef08feb5e90494f1bf02b9e0916ac9f368cadb1ffdd11e93831398970cd6f706b2dd02f49301dfa56ea135951e89200ad10a8309eb0983038101e701a5694d372321150f0b07050301130da9010301b400230101000100
      (by decide) ⟨642, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_10Block60 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,2,true⟩,⟨1283,1,true⟩],1787,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 241 0x10db020c2232011e14140101010a0510d91100052d01d90100050601c70100050601b90100052101a90211010c1705130111050119170a070801100510a702030000109f02010000108b2200052201f9020105070c0804150318581f01180b0d090c020101141700052001f30100052001ed0205031801330a070601170118040503090103121500053601eb0100050601e70100050601e50100050601d90100053d01cb02060202020104080c180c0c48230a02011818090e010116050200000fc5020c01030201012d03156728041b160e050fc3020300000fbf3800050601ab020100000fa902010900430101000100
      (by decide) ⟨893, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_10Block61 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,2,true⟩,⟨1283,1,true⟩],1629,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_10Block60 (.nil))
      35 360 0x12e302420611070c0c1712070c0c17010903050701120512df1900051d01b9020506010414120604087d0303150418090f01120512b51800051701ad020c090506062201012f4601030c0512ab1200051901a5020c1a1804080c0b091c11040714010e0512a30203000012a10212012827010101010112061602090f01102c00051601f3020808154f2d0203070705010101010e0502000011eb023c2e02130510080405100a0511e92600052301e90100050601d70100053601c102770c070546170418040508080c0511bf1200051901bf020710491c14130302040c050201010e0511bd1400052101ad0100052101a1020d02090e050118170130180b010507011005119f0203000011971c000506018d020100001185020d0318041107185e1a2a060a0d020e0511830203000010e90201000010e102050d1201240427050c0c160101041401100510df02140a13140518170114081706030408011005044f00450101000100
      (by decide) ⟨814, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_10Block62 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,2,true⟩,⟨1283,1,true⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_10Block61 (.nil))
      36 245 0x158b020a0802222a11020514040f0902070f1200073501f102062c0a0e2e010115031802050a0201030101120514ef1800052f01cd021d011802042c1102052b070707030501100502000014bd020405082003011817290809100c0514b92a00052101b10201000014a1020c100418182b0f0a1902050c030203011005149f02030000148b2200051f01ff020401015a06184602183c0f0805090e0513fd1400052f01eb0100050601e10100050601bd0100050601b50100051d01a502160353030806121a03090c010c0513a30203000013a11800050601970100050601890201000013850201000012f702010f00450101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_10Block63 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,2,true⟩,⟨1283,1,true⟩],1383,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_10Block62 (.nil))
      36 287 0x19810200050601cd020100001889021b2a0403041415010213010319021601100518871c00051701f7020f17561205190404020806010c0517f51200051701ed020e082b010a30172201020b020c0517e90203000017db1800050601c102010000179f0202021107133214220807030201010e05179b020a081e15312803060307070105030e05040000178f0202020e0a1818150316240e010c05178d0211061007021701220e14041804050f01100517890205000017855c00050601ed0100050601bf0100051f0199021e020a0d190a0d130303181809100e0516950203000016910201000016832000050601fb0100050601ed0100050601d90201000015b102041b1404180b080513030d0d0207030505031205021d00450101000100
      (by decide) ⟨691, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1259component_10Block64 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,true⟩,⟨1283,1,false⟩],1285,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_10Block59 (.cons rankEight1155Head1259component_10Block58 (.nil)))
      26 1824 0xa8926f1098601e99edf8ccc914ddfcaaeeedb47a9c3cebcf345fedffda5db17e396c4e9d117aa9fff8cc90ea1f3f68c9706bdfac1a8b904e0d1a7aedd0294d3c0b89301a5fef3bba555a992a1a327c2e4d19517a2bf94db07f3e0f6d15e000601d401afcdc99b04000701d40194f8dd52e6ce933cdca89f1bccefb110c7dcb708c1c7e103f8d98702a993c964f89b62cbc11ea5891e938312969f08a1b10687b502e0bb01d3bd6c9932ad1dc1260a8943001901d4011f01000506c7011ef502000a8b26f3098601e9cd88add7a34def82e4c7e147b7d8e2c7a9468cd39bfce117e7f2f697e317aef189a9cb0ea4dec6f4d506bf9fabef9b04e1ca97d1c702958ab9a58901a69fef969f55ba8b9eb927cad1a9ef17a78ed9e107f5a9eee361000601d101b089efa104000601d101b6b98fc752f787893ce8afed1bd2ad8310cb81b508c3a09303f9bda502a9cecb658ca162cbc11eab8b1e93831299ed08a3830688cf02e18101d3e76c9932b71dc1260a8b44001a01d101f40100060898019126f9098601ead88490f8d94e9dac85d2f347e2989ee6cb46b6acf881f317f6888aa29917bce4a880d10ead9eb9ae8f06c38debc3c104e4b4e8ba850296afa3ebeb01a782e2a78d55ecf695fb27e297b3fd17b4fda8f307fa84d7995c000601d101b1bee1b304000701d101a5d48553a8b1eb3d8cc6d71be2e5f910d4f0af13000501d101fbe9ff02aaffd165c8b362cbc11ebd911e938312a4d708a7f9068c9d02e2d301d4e56c9932d51dc1260a912b001a01d101bd01000601d1019526fd098601ebb4d6d38efd4ebc9cf184ff47fec2c6fbb746d293b5afff17ffc0ecfebd17c686bcbad50eb2f3daff8b06c5d7c0d18504e6a6c8ffd902979d95c5d701a7c4d9dd81568ee890a727f1f0e5b117be9cb2ff07fd96c7bd5c000701d101b7adbf03000601d101b7ee81d953c9a3d73da4d5f31bede19d10dbbaab14000501d101fdb2bb02abf5d565f0bf62cbc11ec9951e938312abf308ab9d068ed102e3df01d5b96ea132e91dc1260a952b001a01d1019901000601d1019726ff098601ebe2fff49a8f4ecbd5a6de85488cd7db85ed46e086d4878518849d9eaccf17cad7c6d7d70eb5deabe7c906c6fcab97e704e79fb9a2c30297d48eb2cd01a7e5d5b7fb569fe18dbd27f9ddbe8b17c2ebf88507fedfbfcf5c000601d101b2f3d3c504000701d1019298c353d9dccd3db0ddc11bf39eef10dedfa913000501d101fe96d902acb0d76684c562cbc11ecf971e938312afc108acef068feb02e4a501d5e36ea132f31dc1260a972b001901d1011e8701010000000a9b2783098601ecbfd2b6b0b34eeac692909148a982839ad946fbed91b591188dd68188f317d3f9db91db0ebbb3cdb8c506c9c680a5ab04e99199e8970298c2808cb901a8a7ccedef56c1d387e92889b6efbf5a000601d40181f1aff304000601d401b3ec9fd102ae98d78901b8dac69753faceb93dc8ecdd1bfe9a9310e5a9a508d194e303ffdf9502a7e2c366acd162cbc11edb9b1e938312b6dd08b09306929f02e5b101d6b76ea133871dc1260a9b4e001a01d401e5010100001d8302000aa7278f098601eed5c9fcf39f4fc798d4a6b548fe80fbd99d47cfa0c9bfb518aa80a99ddf17efe098bfe70eccb3b2abb906d1a2ffcdf704eee6bbb993029b8bd599fd01a9edb38fcb57a7a8f6ed28b8c383db5c000601d1018ba780df04000601d101b6d683f502b0ee94cd01bab3cf9354dda3fd3e919ab11c9f8bff10f9879908daf5cf0484b8c902b088e767a4f564bc891effa71e938312ccb108b9ff0699bb02e8d501d8b36ea133c31e89260aa74e001901d1011d8201020000000aa92791098601ef83f39dfeb14fd6d189ffbb498c968fe3d347dd93e896bb18aedcdacbf117f4b1a2dce90ecf9e8393f706d2c7ea94d904efdfabdbfd029bc2ce86f301aa8eaeeac550000601d401c0afdcb504000601d4018ceff8f104000601d401b792a9fb02b1a9aaa301bad7e5fd54eddcf33e9da1ff1ca4c9d110fcac9708dcce8104859ce702b0c3e967b8fb64bc891f85a91e938312cfff08bbd1069ad502e99b01d8dd6ea133cd1e89260aa94e001a01d401f3010100001cc502000aaf2797098601f08eef819fe75084faab8acd49b6d5cc82f54886edc49bcd18bcf1eed6a71882a4c1b3ef0ed7ddf5cdb106d6b6a9e8ff04f2c9fcc4bb029ce7b8cdd501aaf1a1fbb354f6a7a9e128d7f5e6c31794d0c5c90891cae1a707dc9aecc302b8c79c8d02b2daeba501bbc4aabb559f87d53ec1b8e91cb582c711869b9108e1d7970487c9c102adb49b67f58d64bc891f97af1e938312dae908c0c7069ea302eaed01d9db6ea133eb1e89260aaf0a8309eb0983038101e701a5694d372321150f0b07050301131cc4010200001adb021903180611011711073e080102010e051ad5020300001ab5021302050e081405181215020818020a010b0112050200001a91020f041d050c1f1206191e08040401010110051a8f0203000019e3020102ab00310101000100
      (by decide) ⟨642, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_10Block65 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,false⟩,⟨1283,1,false⟩],1285,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_10Block64 (.cons rankEight1155Head1259component_10Block63 (.nil)))
      26 2003 0xa8926f1098601e4f0a3a0db894ca5b6b5c98345fedffda5db44d795a0c88317aa9fff8cc916f2b1e098810dffdfffbadf06aeb7a2d4f104d59fffe8f5028fbd8bc6fb01a2f1ba90fd53dcece78b26e493f7ed16eae3bf8307e0eab1c907cea1958102afcdc99b02a9f6cfc301b694f8dd52e6ce933cdca89f1bccefb110c7dcb708c1c7e103f8d98702a993c964f89b62cbc11ea5891e938312969f08a1b10687b502e0bb01d3bd6c9932ad1dc1260a8901b2001901d4011f8702000504f601f502000a8b26f3098601e59dddcced8b4cb4c9eef9d9468cd39bfce144e4e79b86d917aef189a9cb16f6f7deacf30e82c3ebffad06afd982c5c304d696ced58f028ff380ecc101a391e6f4a753edbd9af126ebedeaf716efa7fbd907e2afc8cb07cfe2d3f302b089efa102aab1e59901b6b98fc752f787893ce8afed1bd2ad8310cb81b508c3a09303f9bda502a9cecb658ca162cbc11eab8b1e93831299ed08a3830688cf02e18101d3e76c9932b71dc1260a8b01b4001a01d101f401000604f6019126f9098601e6a68cd1a3914ce2849b8bdb46b6acf881f3458ddd8ac2db17bce4a880d11784c9d8ebc90e8aefb1cd9706b3bea297b904d8fabb99dd029194e0dd9301a3f2ed9ea5549faeb6a32782fbc49516fcf5b1db07e6ff8dd107d4a790c902b1bee1b302abe3a69b01b7a5d48553a8b1eb3d8cc6d71be2e5f910d4f0af08c8a9a903fbe9ff02aaffd165c8b362cbc11ebd911e938312a4d708a7f9068c9d02e2d301d4e56c9932d51dc1260a9101b0001a01d101bd01000604f6019526fd098601e78181a9c7954d80ab8ded8746d293b5afff45a980ffc08717c686bcbad5178dd5d595ad0e90b78ad6b306b681e1f8dd04dae7d8f291029280cba89f01a4b3c6e4f954c0cf9def2792afaaa91785feab8707ea89bbd507d7aa8ead02b2b7adbf02acd9d1c701b7ee81d953c9a3d73da4d5f31bede19d10dbbaab08cbda8d03fdb2bb02abf5d565f0bf62cbc11ec9951e938312abf308ab9d068ed102e3df01d5b96ea132e91dc1260a9501b0001a01d40199010100001e8902000a9726ff098601e7aebbd5d9974d8fbec79ddd46e086d4878545b6d2f9fedd17cad7c6d7d717929bd3aa9f0e939af79b8106b7a3c1e9af04dbdea7deab0292b6c0cde501a4d3f3c8a354d19fd1d5279a899db3178ac2e7dd07ebced2d707d8ebcd9f02b2f3d3c502ad94e79d01b89298c353d9dccd3db0ddc11bf39eef10dedfa908cdb2bf03fe96d902acb0d76684c562cbc11ecf971e938312afc108acef068feb02e4a501d5e36ea132f31dc1260a9701ba001901d1011e8801020000000a9b2783098601e889b0adfd9b4dade5b9ff8946fbed91b59145d1f6eefc8917d3f9db91db179ba7cfd4830e98e2d0a49d06b9e781cad304ddcbc5b6df0293a2ab98f101a594cd8ef754f2c0b9a127a9bd83c71793cbe18907eed980db07dbeecb8302b3ec9fd102ae8b92c901b8dac69753faceb93dc8ecdd1bfe9a9310e5a9a508d0e3a303ffdf9502a7e2c366acd162cbc11edb9b1e938312b6dd08b09306929f02e5b101d6b76ea133871dc1260a9b01b8001a01d101e501000601d101a7278f098601ea9a8eb6e9a74e88da92a38d47cfa0c9bfb546a3e2cdf48d17efe098bfe717b6cbc4d1af0ea9b9dbbff106c1b1c0eebf04e3939ebffb0295e5eafa9501a6d6d9e2f355d6a2f08527d7d8b68317aee6cd8d07f7f88ae707e4f7c4af02b6d683f502b0ee94cd01bab3cf9354dda3fd3e919ab11c9f8bff10f987990180000501d10184b8c903000501d101a4f562cbc11effa71e938312ccb108b9ff0699bb02e8d501d8b36ea133c31e89260aa723001901d1011d8302000601d101a92791098601eac7c8e2fba94e97edcbd3e347dd93e896bb46b1b4c8b2e317f4b1a2dce917bb91c2e6a10eac9dc884bf06c2d3a0df9104e489edac9502969be09fdb01a6f786c69d55e6f3a3eb27dfb2a98d17b3ab89e307f9bda1e907e6b983a102b792a9fb02b1a9aaa301bad7e5fd54eddcf33e9da1ff1ca4c9d110fcac970180000501d101859ce703000501d101b8fb62cbc11f85a91e938312cfff08bbd1069ad502e99b01d8dd6ea133cd1e89260aa923001a01d101f301010000000aaf2797098601ebcff7e7b1af4ec5a7f7e5e54886edc49bcd46daaab7eee51882a4c1b3ef17c8e3bda4f70eb4c98dd2a906c6b8c0b18704e6edd9f0e30297bdc090ad01a7d88cf09b57eb8cebc527f6c082ab17faa6b4cd07fe8ce6ef07eafdbff702b8c79c8d02b2daeba501bbc4aabb7cdb84bd3ec1b8e91cb582c711869b910187000501ee0187c9c102a7e2c367f58d62cbc11f97af1e938312dae908c0c7069ea302eaed01d9db6ea133eb1e89260aaf2b001901ee011cc502000501ee01db021901021501021812050b0707151b090d020112051ad502030000000ad727bf098601f2dd86da99d750f4acf3b39d4a9ceea9e8c548eb91c9d49d18defa8df89718a3db98c6df0eec9688aec109e284bdefb704f9b282e4eb029ff3e9ffa501acdf8cb2e35abe80b2fd2990c5fff318d6dd99c5089cf4b39708899ba9df02c1fd958502bbfa9cdd01c197f3837cdb84bd3f98b8f91da2d3af119df8a108bcbecb04979e9902a7e2c36b868562cbc1208fd71e938313a38108e1af0683e702f5e501d2bf6ea135b31e89260ad70a8309eb0983038101e701a5694d372321150f0b07050301131ab5010100001a910206040c1305320e140e14041101070e051a8f0203000019e30201028a00310101000100
      (by decide) ⟨642, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_10Block66 (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,false⟩,⟨1277,1,false⟩],1279,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut02 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,false⟩,⟨1279,1,false⟩],1281,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut03 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,false⟩,⟨1301,1,false⟩],1303,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,false⟩],1303,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,false⟩],1261,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons hcut01 (.cons hcut02 (.cons rankEight1155Head1259component_10Block65 (.cons rankEight1155Head1259component_10Block48 (.cons (rankEight1155Head1259component_10Block31 hcut03 hcut04) (.cons rankEight1155Head1259component_10Block30 (.cons rankEight1155Head1259component_10Block29 (.nil))))))))
      29 1469 0xa912781098601e7ddf3fcb0e94d9fa6d490a346eec7c796fb458ddd8ac2db17cfc2c2b2a91784c9d8ebc90e968ea7eaff06b8cca9b0d104dcda8da3d50292eee3909b01a4f5d589dd549faeb6a327a28e94cd16fcf5b1db07ed9cb7a907d4a790c902b3b2cabb02abe3a69b01b8b7f9bd53eaf1b33dbda8bf1bf8fb9110e296d708c8a9a903feffa702aaffd16699bb639a991ebd911eab8b12a4d708a7f9068c9d02e2d301d4e56c9932d51dc1260a9101b2001a01d401f501000503a501d302000a952785098601e8b9b19c9fcd4dbde5dedfef478ac49cd5a745a980ffc08717d8ec89c78d178dd5d595ad0e9bdab8f7bb06bb91ebaad504dec8e8a7e90293dba3e3c701a5b6e2a29154c0cf9def27b1cea0c11785feab8707f0a9a08d07d7aa8ead02b4abf6e702acd9d1c701b980e0f1548bfdbf3dd5cafb1c83ff9510e8e5f308cbda8d0480c98302abf5d566c1e7639a991ec9951eab8b12abf308ab9d068ed102e3df01d5b96c9932e91dc1260a9501b4001a01d101d201000603a501972787098601e8e78fec96ff4dcd85a487d54798c2c7b4bd45b6d2f9fedd17ddc0ed91bf17929bd3aa9f0e9ec0c1bdd906bcb4cca7d704dfc095e9f3029491c48d9d01a5d7a8eeab54d19fd1d527b9aea6bb178ac2e7dd07f1efd4bf07d8ebcd9f02b4e8ccfd02ad94e79d01b9a594cb549cc3c53de1dc991c89c19710ec8dc108cdb2bf0481adf102acb0d766d5fd639a991ecf971eab8b12afc108acef068feb02e4a501d5e36c9932f31dc1260a9701b0001a01d4010503a5011da102000a9b278b098601e9c2cd8c85e34debc4aed7a147b4bf9cf2e945d1f6eefc8917e6eab4a6a3179ba7cfd4830ea48cd2ca9506befa8ea1db04e1aef0ee870294fe84e0c901a698b686df54f2c0b9a127c8eeb2af1793cbe18907f4fcbda307dbeecb8302b5e1f9a902ae8b92c901b9edfbff54bdcfd13df9fed51c94c59b10f2dcdd08d0e3a30482f7cd02ada6db66fea9639a991edb9b1eab8b12b6dd08b09306929f02e5b101d6b76c9933871dc1260a9b01b5001901d1011da002000603a501a72797098601ebd584ebd28f4ec781cec6854888b59daded46a3e2cdf48d1882e789e4cf17b6cbc4d1af0eb4f185efc906c6cad48fe704e6fb81fac30297c3c6dacd01a7dbddcffb57ed80a3e527f7aed68b17fae8e6ed07fea2f7cf07e4f7c4af02b8cdfead02b0ee94cd01bbc8b29b70000501d401c2e6891cb5d1a71186cab108daf5cf0487d4e102a9cecb67f7ad639a991effa71eab8b12ccb108b9ff0699bb02e8d501d8b36ef933c31dc1260aa73b001a01d401c1010100001cb302000aa92799098601ec82e3bbc9c14ed6a193edeb4896b3c88d8346b1b4c8b2e31887bbedaf8117bb91c2e6a10eb7d78eb5e706c7edb58ce904e7f2afbccd0297f9e784a301a7fca49c9557fe86e48b27ff8edc8517ffbc848307ffe9ac8107e6b983a102b98ad4c302b1a9aaa301bbece5f57a000501d101cef7a71cbb93a91189f1ff08dcce810488b9cf13000501d1018bc3639a991f85a91eab8b12cfff08bbd1069ad502e99b01d8dd6ef933cd1dc1260aa923001a01d101b201020000000aaf279f098601ed8bffabafd74f83ffe3e59d48c0aec8aac546daaab7eee51895ba988e9717c8e3bda4f70ec089a888c106cbd5d883ef04ead8b882eb02999cc881a501a8ddf880e358b19aa4fd2896aeedf3188db5dbc50884bcc99707eafdbff702bac0d78502b2daeba501bcda81837cdb84bd3ef3ab811ccbd9af1193e8e908e1d797048ae89902a9cecb68c885639a991f97af1eab8b12dae908c0c7069ea302eaed01d9db6ef933eb1dc1260aaf0a8b09eb0983038101e701a5694d372321150f0b07050301131c85010100001aa30204040404171a010a0e2b03011910080110051aa1020106240a021712041b18020805010105020112051a9f0205000019ff02051801191501130d2c1006010c0519fb0207040101011304011104020314020189210e060201140504000019db020102ba00370101000100
      (by decide) ⟨630, rfl⟩ (by decide +kernel)
end

theorem rankEight1155Head1259component_10_closed (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,false⟩,⟨1277,1,false⟩],1279,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut02 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,false⟩,⟨1279,1,false⟩],1281,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut03 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,false⟩,⟨1301,1,false⟩],1303,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,false⟩],1303,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,false⟩],1261,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  (rankEight1155Head1259component_10Block66 hcut01 hcut02 hcut03 hcut04)

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H3_R2.H1 := by
  change (rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1259,1,false),(1277,1,false)] 1279 2 (10^21) ∧
    rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1259,1,false),(1279,1,false)] 1281 2 (10^21) ∧
    rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1259,1,false),(1301,1,false)] 1303 2 (10^21) ∧
    rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1259,1,false)] 1303 3 (10^21)) → rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1259,1,false)] 1261 3 (10^21)
  intro hcuts
  rcases hcuts with ⟨hraw01, hraw02, hraw03, hraw04⟩
  have hcut01 := box_closedBelow_iff_raw.mpr hraw01
  have hcut02 := box_closedBelow_iff_raw.mpr hraw02
  have hcut03 := box_closedBelow_iff_raw.mpr hraw03
  have hcut04 := box_closedBelow_iff_raw.mpr hraw04
  exact box_closedBelow_iff_raw.mp (rankEight1155Head1259component_10_closed hcut01 hcut02 hcut03 hcut04)
