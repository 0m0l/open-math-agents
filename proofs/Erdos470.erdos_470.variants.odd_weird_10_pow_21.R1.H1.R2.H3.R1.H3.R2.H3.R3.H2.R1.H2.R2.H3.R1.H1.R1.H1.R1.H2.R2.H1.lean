import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R2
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
  private theorem rankEight1155Head1153component_22Block0 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1153,1,true⟩,⟨1283,1,true⟩],1993,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      29 2202 0x60d0203180a0c0a180b3506060d0e000000090706100a433215010104010c1f000b0af201c92bcc098109819caafdd306cdd985f5df0380b48ea9f101e6d2bbe5f778e89390e936f594aac720f9bfb3910b80a2cd910afdeabbdb36000601af01d5b699db01fd8ee3df01808392d34387df8d2494b2e912a582d508c4bcfd1e000a01af0188db5ab9892eeac91e938314898d0e000a01af01e9c702000801af01c901001a01af019f01000905aa019b02000fcd2bd009810983c4ccbbbf06cfb2a780fb038196eee99501e78ddc8bf3798797eded3783a28f832181faefb50b838cb1b50b80d3cfe73a000701ab01aee5e701fdcfe6fb0180a484bf4398fca1249dd7ed12a9dc8908c6d5d11d000a01ab01b0e75ab9892ef6cd1e9383148ea10e000b01ab018301000801ab01cd01001a01ab019a01020000119902000fcf2bd209810984d8dd9ab506d09ef7c6c90381c89f88e701e7abac9ef17996da9caf378aa981a1218698cdc70b84c1a3c70b828899ed40000601a801d6eb8bed01fdf0a8c90180b4bdb543a1caeb24a2aaaf12ac88e308c7e1fb1e000a01a801c4ed5ab9892efccf1e93831490eb0e000b01a801a101000801a801cf01001a01a8019801000603ff01d32bd60981098780fed8a106d1f898d1e50382aaffc88b01e7e6ccc4ed79b5def9b33798b6e5dd218ed489eb0b87ab87eb0b84f1adf936000601a801d7e3d7f901feb1abe50180d5afa143b2e7ff24abcfb312b0e29708c9facf1e000901a8019cecf95ab9892f88d31e93831495ff0f000a01a801eadd02000801a801d301001a01a8019301000509a8010fdb2bde0981098bd1c1d3f906d5aadae89d0383f0c0c6d301e8dd8d90e579f3e8b3bb37b4d2aed5219fcb82b30b8cfed0b30b8ac3d69137000601af01d9d4f09101ffb3b29d01819792f943d5a2a724be99bb12ba94ff08ceabf71e000a01af01bd915ab9892fa0db1e938314a0a70e000a01af01ebd56ea104000601af01db01001a01af01890101000001070081118302000fe12be40981098f8df3f0db06d7f0ccb987038584d1a5c901e9b5fdc9df7aa2afbf8137c9e785af21aca49ce90b919da6e90b8ee1b4a344000601a201db89e2a3028094f7870181c8bddb43ef8e8524cc918112c19b8d08d1d0f51e000901a2019df9a35ab9892fb2e11e938314a8850f000a01a201ecaf6ea73f871e891f0fe10b001901a201118202000505b6010feb2bee098106dc8fdf958d0386fbc2c3e301eaca8ea8d57aeffba7cb37ed89c0c521c1b8f3c30b98a5e1c30b95e8a6c131000701a501b7a0c103000701a5019adaa9449a96f724e3adcb12ccfacf08d78ec713000a01a501ddc15ab9892fd0eb1e938314b4f70e000b01a501c56eed03000601a501eb01001a01a501f701000502f001f502000fed2bf0098106dcfcafdadb0387acf2e3b501eae7debbd37affbdd68d37f490b2e321c5d6d1d50b99dad3d50b979cf0c734000601cc01ddf3c6c7028fc9ae830182ab939f4a88afbb24e8808d12cfa7a908d89af11e000901cb019ef1c75ab9892fd6ed1e938314b7c10f000a01cb01ede36efb04000601cb01ed01001a01cb01f401020000030203023053030a17020a000000080e03020e080218121209021918060a06031226000a09d1010ff72bfa098106e19bc2b6e10389a3e481cf01ebfbef9ac97bcd89bed73897b2edf921daeba8af0ba0e38eaf0b9ea3e2e531000601a401afcca3f701cde9cb9975dacfcf3dd485911a9989c910e8aff908ddd8c31d000901a4019fd5e55ab9892ff4f71e938314c4b30f000a01a401eef96fc104000501a4010ff702001a01a401e901000503da01db020010852c88098106e793f69e83038bfdb5df8d01edcba09fbb7cb9da84a538c8e38dcb21f8bbbbad0baad5adad0ba893e98f340006019b01b2c7cc8501cf9ebdab090009019b01b08cbb10f793cb08e5aee90b0009019b01a0e28f5ab989309f851e938314d6b90f000d019b01a33f871e891e108508001a019b01da010005078501108f2c920981038df4a6fda701eedfb0feb17d87a5ecef38ec85c8e1228dd092870bb1dde8870baf9adbad2b0006019b01b4d6c48f01d09fd881090009019b01c0c5b11181dae108eaecbb0b0009019b01a1c6ad5ab98930bd8f1e938314e3ab0f000c019b0170e9020006019b018f01001a019b01cf010100000010952c980981038f88b7dc9d01efb8a1b7ab7db5ecf8b539819a9fbb229aa9acbd0bb5fcbebd0bb3b8b9bf310006019801b5f98c9501d0ed9b9b090009019801cab4ab118885bb08ee91b90b000a01980182bf5ab98930cf951e938314eb890e000d019801933f871e891d109508001a019801c90101000010bd020010a12ca4098101f0ea82a99f7e92fb8fc139abc3ccef22b3dbe1a90bbeb9eba90bbbf3f5e32e0007019801be9ca101d288a1cf080009019801de929f1194daef08f4dbb50b0009019801a2fae35ab98930f3a11e938314fac50f000d019801e7010006019801a101001a019801bc010005019801bb020010a32ca6098101f187d2bc9d7ea2bdbe8339b2cabf8d22b7f9bfbb0bbfeeddbb0bbda8bfe9280006019201b8f4b4a301d2a28dad090009019201e1b79d1196e98d08f5e7df0b000a0192018ee95ab98930f9a31e938314fd8f0e000c01920171f53f871e891c10a309001a019201ba010005019201b7020010a72caa09817ec1c29b8739c0d8a3c922c0b4fbdf0bc2d8c1df0bc091d3f5220006018d01b9e0e4a701d2d5e4e9090009018d01e88199119b85c908f880b30b000a018d01b6f55ab9893185a71e93831582a30e000d018d01913f871e891b10a708001a018d01b60102000010b5020010a92cac098139c7df95e722c4d2d9f10bc48db3f10bc1c69dfb06aedc8a8903ba96fca901d2efd0c774b1dcef36a8a2e71aeba697119d93e708f98cdd04f88395028eef8901a3cafb5ab989318ba91e93831584ed0bcea50683e702dee901d2bf729f3f871e891a10a90a8309830981038101e701a5694d372321150f0b070503011310b40102019000370101000100
      (by decide) ⟨996, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1153component_22Block1 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1153,1,true⟩,⟨1283,1,true⟩],1847,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1153component_22Block0 (.nil))
      33 2772 0xeb72aba09811ecedbc78da512af9daad4e308acdee4ecad068fdf8e9ca102e49fcca48f01d5dfe0fc896ffba6cd9732f29d97b91ec4c4daef0a998dc0ef0a96ec9ea50994eee7a503b384c0a50386faa2b701bab8e4d96acff28f37ecf2d160000501b8019dd9b907f4b98307000901b80190d1a55ab9892bb3b71e938312ccf30beb8f0699d102dee901d8b91b000801b801b701001a01b801f301000601b801c52ac809811eecb5ca91cf12c186c68ac908b4ebda84e70695d7c283c302e6f99e81cd01d7af9280fb70e7f792e533a3cdb78b1ee294eded0aa2ffdfed0aa0dca4cf099de0dfcf03b6aacacf0389f5cac501bbedd6eb6bb7abcd38a38ad35e000501b801acbd8b07fc8fa907000901b80191ddcf5ab9892bddc51e938312def90bf6cd069fd315000501b8018b01000801b801c501001a01b801db01000601b801cb2ace09811ef99382a5e112c8d89afd8708b8a88ca1c906989db3d4ad02e88daee0c301d88882b9f57196be9eab33b8e28de51eeeee88a30aa79eb6a30aa4fa82e109a1c8b7e103b7dfbce1038b9892cb01bcbb9a856be3d6c338baa79d5e000501b201b2e7e507ffb4a707000a01b20199e15ab9892befcb1e938312e6d70bfbc306a29d02dee901dae51a000601b201220ecb03001a01b201d101010000000ecf2ad2098112cde3fe9edb08bad0addfb50699f6d4dfc902e8f08f9fe701d8c3a2dff171b5c2fbaf33c6eff2a11ef7a9c4c70aaa889ac70aa7e396ed09a48dc7ed03b8d888ed038c84c2cf01bceef1c16c819de75b000901b601b784a10881ccfb07000a01b601c1ed5ab9892bfbcf1e938312ebeb0bfee706a3f914000501b601a101000801b601cf01001a01b601cb01000a01b601d12ad4098112d0a9efefc508bbe4bebeab069ae3a5a59702e9a1bfbfb901d8e0f2f2ef71c585a9f133cdf6e4bf1efbc7a2d90aabbd8cd90aa997e0f309a5b08ff303b994aef3038cbadad101bd88dd9f6c9081b954000901b601b992bf0882d9a507000a01b601d5f35ab9892c81d11e938312eeb50c80b906a4e714000501b601bf01000801b601d101001a01b601c7010103000604b601000ed52ad8098112d5b5d3919908be8cdffc97069cbcc6b0b302ea849ffedd01d99c9398eb71e48a86f533dc84c8fb1f8482defd0aaea6f0fd0aac80f4ff09a7f59fff03ba8cfaff038da78ad501bdbcb4db6cadc8dd56000901b501bdaefb0884f1f907000901b50192fdff5ab9892c8dd51e938312f3c90c83dd06a6c302dee901dbfb1b000801b501d501001a01b501c101000505e101bf02000ed72ada098112d7fbc4e28308bfa0f0db8d069da996f68102eab5d09eaf01d9b9e3abe971f3ccb5b733e38bbb991f88a0bd8f0aafdbe38f0aadb5bf8509a997e88503bac9a185038ddda2d701bdd6a0b96cbcacaf58000901cb01bfbd990885fea307000a01cb0192855ab9892c93d71e938312f6930c85af06a7b102dee901dc991a000801cb01d701001a01cb01be010200000a130120102f01140418080b04020e1400070f900112af02000ee12ae4098112e4d8fcf69508c585c4b5db06a1c8a9d28702ecacc1bcc901dacdf48adf72c1989e813486adf6af1f9db593e90ab6e49de90ab4bcb1a309afc4d0a303bcf6dfa3038fec9ae101bed7bb8f6d869ec959000901b401ca84af088bbbf507000901b40193f6a35ab9892cb1e11e93831383850c8dc912000701b401ddaf02000601b401210ee103001a01b401ae01000805c101129d02000eed2af0098112f3fca6db9108cbfea8ef9f06a6d48cf3db02eed4e2fab501dbffd4fcd3739ea6b58d34b0d7a3e31fb6e7c8d50abfa1cad50abcf7edc741000601ad0192b1aaed01bff2c1c36ddef4b50d000901ad01d6d9e3089285f107000901ad0194eec75ab9892cd5ed1e93831392c10c97b512000701ad01dee302000801ad01ed01001a01ad019c01000506f1010ef32af6098112fbcdfbcdcf08cfbadb8c8106a999fec4c502efe8f3d9ab01dcd8c5b5cd73ccedc0d334c5ebfabd1fc3c0e38b0ac3c0a18b0ac195cbd93d000601b00193d3f2f301c0c084dd6e8b9fab0d000901b001dd84bd0895aaef07000a01b001aad95ab9892ce7f31e9383139a9f0c9cab11000701b001dfbd02000801b001f301001a01b0019301010000128b02000ef92afc098113839fd0c08d08d2f78da8e306abdff095af02f0fd84b8a101ddb1b5eec773fbb4cc9934db80d1971fd099fdc10ac7def7c10ac5b3a9eb46000601b00194f6baf901c18dc7f76eb7caa136a8a2e718d88fe90fe3af970898cfed03c3b98f21000501b00195e6eb5ab9892cf9f91e938313a1fd0ca1a112000701b001e09702000701b0010ef902001901b001128a02000502e401f102000f8b2b8e0981139a94cf97c708ddaca3ff8906b3b1c587ed02f4b9b6d58301dfbc8799b5758789eeeb359abed5a51ff6a5cce30ad4bafae30ad28cc4a140000601b401c6e8fea101f59ef1ed7c85ae8940fcdb972384b4eb11dc98ef08a2bee71d000a01b4019ba15ab9892db08b1e938313b9970cb08311000801b401a501000801b4018b01001a01b401f0010200000107008111ef02000f8d2b900981139cdac0e8b108dec0b4ddff06b49e95cdbb02f4eae6f4d501dfd9d7acb37596cc9dad35a1c5c7c31ffac3aaf50ad5efecf50ad3c18ea74a000601b001c7a5a4a701f5bfb3bb7c95e6ff4185a9e1238987ad11dec5c908a3cb911d000901b00197afa75ab9892db68d1e938313bbe10cb1d512000701b001e2c302000801b0018d01001a01b001ee010005048d01d902000f9d2ba0098113b189cdef8108e7e1bad5af06bb8399faab02f7f5e8f1e501e1c6d8c4a37692df91bd35d9fcd9b3209cb19c850ae196fe850adee5ded740000701ad0187d4d701f7c3c0ab7d99aeaf41ca9eb123ae9bbd11f1ab9908acade11c000a01ad01cfd75ab9892de69d1e938313d0b10e000b01ad01b301000801ad019d01001a01ad01d801000505b1010f9f2ba2098113b3cfbfbfeb08e8f5cbb4a506bbefeabff902f8a79991b701e1e4a8d7a176a2a1bfff35e183cbd120a0cefa970ae2cbf0970ae09aa8dd3d000601b001cbc3fadd01f7e481f97da9e7a541d2ecfb23b2edff11f3d7f308adba8b1d000901b00198e3dd5ab9892dec9f1e938313d2fb0f000a01b001e4d102000801b0019f01001a01b001d50101000011b902000fb52bb8098113cfd0a1b8f908f5d383c8b706c59ae0bdd302fcc6abedbd01e4aa9aa88b77ccfbbfd536aecfb49b20cf9685dd0af291d7dd0aefdcd79f46000601aa01d0db9d9f01fac9d3d37eded9b742b1cda923e5f9d5128dc3d108b9c1d91d000a01aa01c09f5ab9892eaeb51e938313efa90e000b01aa019b01000601aa01200fb503001a01aa01b801000501aa01b102000fbb2bbe098108f98fb5e59906c7e0d28ebd02fddabcccb301e5838ae18577fbc2cb9b36c3e48af520dbefa0930af6b0ae930af3fab5b13a000601aa01d2908fb101fbab98bd7f90849942cbb98723f3f19b1294c9df08bce6d71d000901aa019afcb15ab9892ec0bb1e938313f7870f000a01aa01e7f502000801aa01bb01001a01aa01b00102000011a702000fc32bc6098108fddff8e0f106cb9394a4f502ff9ffdcafb01e5f9cbacfd78b9cc85a336dfffd3ed20ece698db0afc83f6db0af9ccddc906aedc8a8903d481a7c901fcad9ef57fd1e7f142edf3af2486bba3129dfcc708c197ff04f88395028eef89019bccc95ab9892ed8c31e93831481af0bcea50683e702dee901e8ed6ea13f871e891f0fc30a8309830981038101e701a5694d372321150f0b070503011311a6010201ad00410101000100
      (by decide) ⟨923, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1153component_22Block2 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1153,1,true⟩,⟨1283,1,true⟩],1735,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1153component_22Block1 (.nil))
      28 1850 0x14c502000dcd29d009811cede8e6fee711a8a5a498f107efb3edc5bf05e2e1e1b2fb02cfe6cf979501c9bdc98df369c4e9abed2ffcaff1831ce49cddb509ce9a9fb509cc89c9e708d1c6fce7039a88dfe702f0c2a9cd01afdf96e364c0d1955f001a01bc01aae751a48328f4cd08001701bc01cd01001a01bc01c4010200000107008114b702000dd329d609811cfac69f92f911aff6f98baf07f2f09fe2a105e5a7d383e502d0fadff68b01ca96b9c6ed69f3b0b7b33091c4c7dd1cf0f5f7eb09d2b8f5eb09d0a7a7f908d5aed4f9039bbdd1f902f1e4f1d301b0acd9fd64ecfc8b68001901b50188e6f951a4832986d309001701b501d301001a01b501b60100050aeb010dd929dc09811d87a3d7a78b11b7c8cdfded07f6acd1ff8305e7edc4d4cf02d28ef0d58101caefa9ffe76aa1f7c2f930a6d99eb71cfdcf92a109d6d7cca109d4c5868b08d996ad8b039cf2c48b02f387b9d901b0fa9d976599a7815b001a01b801a38b51a4832998d908001701b801d901001a01b801a901010000149d02000ddf29e209811d94818fbb9d11bf9aa2f0ab07f9e9849be505eab3b6a5b902d3a381b3f701cbc89ab8e16ad0becebf30bbedf5911d8aa8acd709daf6a2d709d8e2e49d08dcfe859d039ea7b69d02f4aa81df01b1c7e0b165c5d1f764001901ce0189df9d51a48329aadf09001701ce01df01001901ce01149c02000506ad01071a0f1b06170106211209060c000a06ad01f702000df129f409811dba99b7f7d311d68fa1c7e508849e9af28b05f2858b97f702d6dfb3d0d901cdd2ebe3cf6bdc93f19130fbabf99f1db0b3fbf909e7d2a5f909e5bbfed308e8b58dd303a2c68cd302f891d9f101b3b0a9ff66cad2d95e001a01cc0193d351a48329e0f108001501cf01210df103001a01cf01f60102000002040c02316b161b170c0d010c12000801d501eb02000df729fa09811dc6f6f08be511dde0f6baa30887dacd8eed05f4cafce8e102d7f3c4afcf01ceabdc9cc96c8adafcd73190c0cff91dbd8d96af09ebf0fcaf09e9d9dce508ec9ce5e503a3fafee502f9b4a1f701b3fded9966f6fdcf5e001a01d501cfe55ab98929f2f708001401d501328f1e89220df707001a01d501ea010200000d0b140c0c0e0a1502010b0d1806060b010112180008038c01e302000dfb29fe09811dcfb595c3f111e2ecd9dbf7088a82eeccd905f6a49df3fd02d8d6a4eef301cee6fcc2c56ca9dfd9db319eceb4b51dc5c8d2d309eedae0d309ecc2f0f108eee1f5f103a4f3caf102faa0d1fb01b4b1c4d56794c4f35e001901bb018bf7f15ab98929fefb09001a01bb01fb01001a01bb01e20102000013df02000dfd2a8009811dd3d4a89ff711e5b2cbace1088b96ffabcf05f790eeb9cb02d987d58ec501cf84ccd5c36cb9a2889d31a5d5a6d31dc9e6b0e509f08fd2e509edf7baf708f084bdf703a5aff0f702fad6e9fd01b4cbb0b367a3a8c536a8a2e768000501d101e889bf03000d01d1018c8bf75ab9892a84fd1e9383128bb50bcea50683e702dee901d2bf1b000701d1010dfd02001a01d101de010200000f0904141c0c12090330021008010e14000704d10113c702000e892a8c09811ded8f98c89b11f4d5f591dd08928fe3e59305fc9cd1db9f02dbaff6ccb101d0b6adc7b76d96b09fa931cffed4871de398e5d109f8ccffd109f6b2f79b08f7d3ee9b03a899d59b02fd9bfa8901b5e6b6e767fbfeb136baecef63000501b801ed928703000e01b801849b5ab9892aa9891e93831291cd0bcea50685ef02dee901d3871a000801b8018901001a01b801c601020000000e932a9609811e82aaf694b91281b3ada5ef0897f4b7bfe10680bbe4b7a502dda6e7eacb01d1cabea6ad6de3fc87f331f3a18f9d1df8adbcab09ffd5baab09fdb9e9b908fe80d6b903aac793b902ffaaf29301b6e7d1bd68c5f0cb36e1c79518d88fe90ef7d99d07e197a171000901b8018de8b95ab9892ac7931e9383129ebf0bcea5068a9502dee901d49d1b000801b8019301001a01b801b30100050398010e9f2aa209811e9be5e6bcdd1290d6d78aeb089eed9bf9a50685c7c7d8f902dfcf89a8b701d2fc9f98a16ec18a9eff329dcabcd11e91dff1970a8892e7970a85f5a5dd0985d086dd03adb0f7dd0381f0829f01b882d7f1699ec6b7379080a95f000501e00184aed107e7a58b07000901e0018ee0dd5ab9892aeb9f1e938312adfb0bd7b7068fa902dee901d5d11b000801e0019f01001a01e0019d01010000010e0e080e020e1d040118121e010e0000000c0d1509120e0904211113010c24000a01bf010ea72aaa09811eace2b1acf5129aee9dce9308a3bddef4fd0688fa89efb102e194caa6ff01d3f2dfe4996eff93d98732b9e685c91ea2d6e9df0a8de6afdf0a8bc7cdf5098adaa6f503afa28ff50383c8e2a701b8ea86e969d9d4ff37aefbe118d88fe90f8ce7c907ebd6b303c3b98f028eef89018fb0f55ab9892b83a71e938312b8a30bddff0692e102dee901d6c96ea13f871e89220ea70a8309830981038101e701a5694d372321150f0b0705030113138f010101b500310101000100
      (by decide) ⟨867, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1153component_22Block3 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1153,1,true⟩,⟨1283,1,true⟩],1623,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1153component_22Block2 (.nil))
      27 2015 0x21d1714100713210e080a000000171c030b0520170a0f05131206010e1d000b01cf01db28de09811afbf9bc8091109795d799d70bc7b487b6f507adb8b3a2f905b2b1f2b39d02b9e8918bd301bca4f0d3e562d0a2d0bb2ceaa781d51af2fde7b308fdd3b5b308fbd4cd9102ff9be79102d8b1d0db01ced0fd9d68c1e1f936dfb3a71dc2b6bb0ef78dff67000c01cf017fb49151a483269ddb16f89d0c000701d001a3bb02000b01d001db01001a01d0010507b2016b0c19061206021013052b04011701011011000a11de010ce528e809811b919599ccaf10a3f38fade90bd0bff8d7cb07b39d86fdc705b6d1858fa302bbdf82a9ed01bdb981b2db639deeb9852d8dc9bceb1b8892be8d0984dbf08d0982dbbfaf0381c9a5af02dac0c8e501cff3c5a36993fec7378abc991dd9d3850f82edc168000d01b9018098af51a48326bbe5178aa30c000701b901a68502000b01b901e501001a01b901db01010000169f02000cf928fc09811bbbccd4e4eb10bdadffd68d0be2d7db98f707bee6aeb2e305bf8faac7af02bfcce4e6a101bfe1a2f0c764b9868a992dd48eb3971bb2bbebc10992ece5c10990e9a3eb52000601b90186a4a1eb01d2b8d5af09000501b901e0cdfd1e888c990f9aacc50b000d01b90181e0eb51a48326f7f917aeaf0c000701b901ab9902000b01b901f901001a01b9019e01020000168d02000cff298209811bc8aa8cf8fd10c4ffd4c8cb0be89285c69107c2a2e0cfc505c1d59c989902c0e0f5c59701c0ba93a9c164e7cd95df2de9a389f11bbf9585f709978bbbf709958781fd52000601ba0187d993fd01d39a9a9974b1dcef37fab9db1e9683df0fa1b2d319000e01ba019cfd51a4832789ff17b9990b000701ba01acdf02000a01ba010cff02001a01ba018c01000a08d60183298609811bd0e8b2b18910ca8bb7ea9f0bebe3ccb9cd07c4cb828db105c3aebda3b502c1c3d684bb01c0f5b3cfbd6586d1f2e32df7b0eead1bc7d0c29b0999f5a09b0997f0968948000601b60188d1e08901d3db9db509000501b6018bd6ef1e9fa8e30fa68c870b000e01b601c58951a48327968317c0b50b000701b601ade302000b01b6018301001901b601168102000601b60185298809811bd587c58d8f10ccd1a9bb890bedccaff3ab07c5df92eca705c49b8de98302c1f586a48d01c19383e2bb659694a1a52dfeb7e0cb1bcbeea0ad099baa92ad0999a4e08f48000601b601898e868f01d3fbdf8309000501b60194a5b91ea3fba50fa8b8e10b000d01b60182d98f51a483279c8517c4830c000601b60103aea503000b01b6018501001a01b601fb01000601b6019d29a009811c87fda5ddd710eb97fd85810c83b5d9a89307d3d0dbdfaf05ceb2d4acab02c6c5c99fe501c3f6c5c6a366d0b0cfbd2ed38abbb31bfed38a8509aca4ec8509aa9bd8d748000601b0018ee1ced701d781f2ab74b1dcef38fbd4b11edbd9bd0fc4d19919000e01b001c9d751a48327e49d08001705e9019d01001a01b001b901010000000da129a409811c90bbcb95e310f0a3e0a6d507d5f8fd9d9b05d08bf5b7c702c7a8a9df8901c4b1e5ec9f66efb5acc12ee1989fef1c878ec6a909af8ed0a909ad84ece349000601c9018fda9ae301d7c2f5c709000501c9018cf1c51ee4fec10fc9aacd0b000d01c90184f1e351a48327f0a109001701c901a101001a01c901af0101000015050533220303110619140202010e14000704bb0115ab02000da329a609811c94daddf1e910f2e9d1f7bf07d78d8dfc9105d0f8c5fd9502c7d9d9fedb01c4cfb5ff9d66fef7db832ee89f928d1c8baca4bb09b0c3c2bb09aeb9b6e947000601b7019096c0e901d7e3b79509000501b70195c08f1ee9d1830fcbd7a70b000e01b70185e951a48327f6a308001701b701a301001a01b701aa01000801b701159102000dad29b009811ca9f6bbbe8710ffc78a8bd107dcf1e1d6df05d597d8d99b02c9d0cb9cf501c5e3c6de9367ccc3c3cd2f8bc1cda31ca0c0fb9509b7cbfd9509b5c0a98706aedc8a890392c3ff8701d985ff9b74b1dcef39c0c9811f80edcd0fd7b6e966000d01b90185ea8751a4832894ad09001501b901200dad03001901b90115900102000001070081000db929bc09811cc3b1abe6ab118eeab3f0cd07e3eac690a305daa3bbfaef02cbf8ecdae101c795a7d08768a9d1dad92fb5eafad71cb9f3b08109c089aa8109bdfbe5ab08c4edacab0395ade3ab02eca4b9b901addce1b763acece166001a01d001e2ab51a48328b8b908001701d001b901001a01d001f30101000002020301091c1e066b0408010a260f0a15000901d001ef02000dbb29be09811cc7d0bec2b11191b0a5c1b707e4fed6ef9905db908cc0bd02ccaa9cfab301c7b2f7e38568b994899b2fbcf1ecf51cbe918e9309c1be9c9309bfb0afb108c68ff4b10395ea89b102ecdad1bb01adf6cd9563bbd0b35e001901d00186f6b151a48328bebb09001701d001bb01001a01d001ee0102000010082b030218181810080209010705011016000701bd0114d702000dc529c809811cdcec9c8ecf119e8dddd5c907eae3aac9e705dfaf9f9cc302cea18e98cd01c8c788c1fb6986dff1e52fe094a88b1cd3a5e4ed09c8c6d6ed09c6b7a1cf08ccbcdccf039897c7cf02eee9c9c501aef7e7eb6485c2cd36a8a2e718d88fe90ee889bf07e197a103c3b98f028eef890187dacf51a48328dcc5128bb50bcea50683e702dee901d2bf6ea1328f1e89210dc50a8309830981038101e701a5694d372321150f0b070503011314d6010201b6002f0101000100
      (by decide) ⟨811, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1153component_22Block4 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1153,1,true⟩,⟨1283,1,true⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1153component_22Block3 (.nil))
      24 2339 0x909131c01121e082008020e080d00090fff0118f7020004000601e50119ebd6bfc6c50fc0cdbfddc30b89c9d28bf907868bfa87cd0595c4bff4c103d8c39baed302acd9a8d7ef029bc1f6e8e530000601b5010180efb6818b06000501af013c91eec4e305001401aa0107ddfde0c505000502f6010a01a0010602f601dca982c304003f019601290c9703001a03a501f6010cbd024dc383bed3cf0c97289a098101b4b5cbcea95ec0d2a2f72afabcd5d919e38ae6cf08cdcd8ccf08cbd8f7c502ef99d9c502c9ffa09701c5ffc6c16492d2cd4300050ba001fff7a5030009028f01a4c7f3030005028f018ac551a48324d19715fdc10b0007028f01aaa5020005028f013cf31e891b0c9707001a039a01bb010400000006000602940119fcd38ab6dd0fcae586a0eb0b90ecdff2f1078adcbd83a50598f7828af903daf9cad0fb02ae9ee9d6b7029cfc9396fd01b5ac8c9aa10181c488dbf35efedbdcff3cb9aede8b46001401ce0107e38880dd050005039a010a01c401028fc9ae8301ddb9ddeb0a000501ba0101a2f8e8b5019e96f9f1018e93b6fb74b1dcef64d4b6a55abaf4b74a88afbb49e8c9f942ab992600050cda0134dcfdfb2fb192a926e5f4a50c0032018b01340c9f03001a02e101d5010cab024df5f99fa4970c9f28a209812b96d89ed119f481df9708d3a0d59708d1ab9fdd02f18af1dd02cbd8809f01c781ccf964d4b6a538000501d60193d1bd03000901d601a7b09b028eef897adadd51a48324e99f168bf913000701d601acbd02000601d6019b1e89190c9f06001901d6010caa01030000000ca328a609811a8591afeee90fcff0e9c2bf0b94bea6e6ad078d84dec191059ad0a3969503dc94e2a28f02af81ca95db029dd9a1ae8901b5e7acc09d0181eeb289a75f9de0ba833ccd8eeadf2ba4e6838d19fcbd9bbb08d68ab9bb08d494b3e907e5cd90e906aedc8a8902f283bde902ccc4b0a301c7c2d09564f5a8910184000501f3019dbec903000901f301a8e4af03000501f30182e951a48324f5a31693950b000701f301adc902000501f3013daf1e89270ca307001a01f301c5010100000301030321080d66242e090f0212000507ee010101031809010d010e07035a1e3f09011011000b088601ab28ae09811a968dfadf810fda88b085e70b9be1b4cda50791d5a1bce9059e82e5accd03decb91c4b702b0c78b94a3029f93bddca101b6dded8c950182c384e48f5fdbe9f48b2bc181cc851a8db4948308dbde828308d9e6dc8102f3f4d68102ce9d90ab01c8c4d6cd65b78be96d000501c401b198e103000901c401abccd703000501c401d38151a483258dab16a1cd0b000701c401af01000a04bd01240cab03001a01c401a501010000189702000caf28b209811a9ecca0978d0fdf9493a7bb0b9fb2fbc0e10793fdc2fad5059fdc86b7e903dfe6a995cb02b1a9ebd3c7029ff0cbf3ad01b7998db2915ffaeed18f2bcf8fb0c11a95efd0a708dec7e6a708dccff08d02f4eda28d02cf89c0af01c985d9e965d7fdd536a8a2e71ebb8578000907f10104ad80eb028eef897bfb8d51a4832599af16a8e914000701be01988f02000901be01230caf03001901be0118960102000017e302000cbd28c009811abca6a39bb70ff0fdaedda10bac90b3d4f3079c8ab8938f05a5d4ba9f8b03e485bbf1d102b483bdb18501b8e8beb78360e7bf96dd2c80bfd0931ab3bfe3a508e8ba85a508e6bff6b702f893acb702d284e8bd01cae9a58b66cb8c8f36a8a2e71cfce0dd74001101bb0187b751a48325c3bd16c28b0b000701bb019bdd02000b01bb01bd01001a01bb01e201000509ac010cc128c409811ac4e4c8d3c30ff68991fef50bafe1fac8af079eb2d9d0fb05a7addbaaa703e5a0d3c2e502b4e69df0a901b9a3dedcff6186c3f3e12c8ecdb4cf1abbfb9fc908eba3e9c908e9a98ac302f98bf8c302d2f198c101cbaaa8a766ebfdfb62000501be018685e103001101be01afc351a48325cfc116c9a70b000701be019ce102000b01be01c101001a01be01d301000506b301bf02000cc728ca09811ad1c280e7d50ffddae6f1b30bb59ca4f5c907a1ef8beddd05a9f3ccfb9103e789b6fcc302b5faaecf9f01b9fccf95f961b58affa72ca3e28ba91ac8d4b9ff08efc2bfff08edc6e8d502fac0ead502d493e0c701cc8bed91679da8dd65000501ff0193fda703001101ff01ebd551a48325e1c716d4910b000801ff01a701000b01ff01c701001a01ff01be0102000013051a30050c06012f01070c05120005120108271f0c13050b0d170105040f010e0f00071a0173051811071805130b1c0801040f010202011213000a05f6010cc928cc09811ad5e193c3db1080a0d8c29d0bb78588afa707a3839cccd305aae09dc0df03e7d782e58d02b6abdeeef101ba9a9fa8f761c4cdade92caae8fdc71accf2989108f0f7b29108eefbb2db02fafd90db02d4c9f8c901ccacaedf67ade1d362000501bb0198cfe903001001bb017dffdb51a48325e7c916d7df0c000701bb019ee902000b01bb01c901001a01bb01b701000601bb01cd28d009811ade9fb8fbe71085acbbe3f10bbad6cfa2e307a5abbe8abf05acb9becbfb03e8f29ab6a102b78ebfae9501bad5bfcef361e3d28aed2cb8f6e2831ad5add4b508f3e196b508f1e4c6e702fbf5dce702d5b6a8cd01ccedb1fb67ced3bf36a8a2e71da1f4ed0ee889bf6d000d01bb01a7e751a48325f3cd16defb0b000701bb019fed02000b01bb01cd01001a01bb01a901010000000cd328d609811aeafcf18ff9108cfe90d6af0bc090f9cffd07a8e7f0a7a105aeffb09ce503eadafdefff02b8a2d08d8b01bbaeb087ed62929996b32cce8bb8dd1ae286eeeb08f7ffeceb08f682a4f902fdaacef902d6d8f0d301cdcef6e567fffea136bcf8ff1dafecb30eeddb9774000d01be01e3f951a4832685d316e9e50b000801be01b301000b01be01d301001a01be019501010000178f02000cd528d809811aef9c83ebff108fc482a7990bc1f9dd89db07a9fc81869705afec80e2b303eba8c9d8c902b8d480acdd01bbcc809aeb62a1dbc4f52cd592aafb1ae6a4ccfd08f9b4defd08f7b6eeff02fde6f4ff02d78f88d501cdefb8b36890b79736c5c7c91db4bef50ef087f107e197a103c3b98f028eef897ef7ff51a483268bd516edb30bcea50683e703a1f501d2bf6ea1328f1e89220cd50a8309830981038101e701a5694d372321150f0b0705030113178e010201c1002d0101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1153component_22Block5 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1153,1,true⟩,⟨1283,1,true⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1153component_22Block4 (.nil))
      22 2653 0x4020c020202060c06173f2f090d00070a9d010d1a4801082b0f0203020a0b00071601060c01041a05220f1218170118010e0f000c1cf9010601d30118d794b0b0f30ee7bfb6d0c50ac9f6b9a79f12000c01c10103c3a7bde2b506000601bb01028ee4bed4d306000601b5017b8ae2a6bd05000501b00139b89ce7a505006001ab01260bd103001a03d401c9010df1024a85bd9192d90bd127d4098106ddcbb08dab04f7eabcf097029f999084b901aca8d6b5ef5aa1bfc6f12983cbb7bf18cefa87d9089c91f1d9089aa8d7f302dedba5f302bb96d7d101d2b6e3c551000503e30184c4dd1ff183b91198c1a50980d2fb0f000502a901baadf374ccf368fbf322fed11e938314ff9712000702a901979302000602a901951e891f0bd106001a03e301e40103000006021a1821030506190e06040c0d13000b10a1010602a50118dfd2d5e8ff0eeccb99f2990acdc8809adb12000c02930103c4c2d5b3c9060006028d01028fc1ccebdf0600060287017bb58bd3f105000502820139cbfcf3f905001401fd0107b48996ff05000506e6010a01f301050ccc010501ee0101bdced1b30500060ccc0196dae7db0187b895c974b1dcef5ff3fc9756988ddd4a88afbb46aab0b33f9a9b9136a8a2e7329ea2c92d92dcc326e5f4a531003501ba01350bd503001a039001b301050104040303030a2c031d0c0104030110054a9ef881bafd0bd527d8098106dff3d1cb9704f9c3ddfbb3029ffbf0c3dd01ace3f6dbeb5ac0c4a3f52991d99bfb18d7b5c3fd089efbd5fd089d91ebff02dfd3f1ff02bc8387d501d2ff919960000501d6019a9b911ffbfedd119eb5f90983dfa70f000501d601bb99ff74f4ff699fff238ad51e93831586b312000701d601989f02000601d601a91e891f0bd506001a038101d9010300001b93020009000601d80118ecb08dfd910ef49ceee4d70ad382aac7f512000c01c60103c6abb8eda706000601c0010290cda28eb106000601ba017bf4c9d7ff05000501b50139e9cd86f705001401b00107b7f0ef04004d01ab012701001b01ab011b92010dcd024ac590a9f7b30bdb27de098106e3b083e7f904fc89cfcc9d02a19081a2d301adbce794e55aef8bafbb29a6edf2d518e48edeb308a39aacb308a1afca9102e188e49102bda5cfdb01d3ebd5d752000501ed01badcdf208cb7d311a7a4f70988b1e90f000501ed01bcbc9175b19169d691239cdb1e938315919d12000701ed0199f102000501ed013ac71e891f0bdb07001a039201c90104000015031801060c3606101b0202120101011016000a09bb010601d8011985eafea5b50f83c098c9d30addf6ffa2a906eaa8e8a1bd18000601c00103c9fcffe0e306000601ba010292e4ccd3d506000601b4017cf3c5e09b05000501af013aa4edacf305001401aa0107bfc09f04004d01a501270be703001a02ee01d3010dad024b91c0faf09f0be727ea0981058195b2edf102a3b8a2e0bf01aeeec886d95bcc99c6c729d197a08918fdc1939f08abd7d99f08a9eb86b53c000604c101e3f2c8b501d5c4ded374b1dcef3ffbdffb20ada9bf11b982f30991d6ed04f8839502bf80b576a9b56ac2b523c0e71e938315a6f134000701c9019d9502000601c901831e891e0be706001a02eb01a9010300001a99020009000601cb01199fa5eecdd90f92e3c2aecf0ae8ebd3fcdd06f1a1ccdb17000701b30103cdcec6d49f06000601ad010294fbf798f906000601a7017df2c1e8b705006201a2012401001b01a2011a98010d9d024bddf1cbe98b0bf327f609810586a1968fc502a5e0c49eab01b0a0a8f8cd5ca9a7ddd329fbc0cdbd1996f3c88b08b495868b08b2a6c2d902e6dcacd902c2afeff301c1b6a9c561ead28150000501f901dfd7f903000901f90197f2bf03000501f901a1d951a48323e4f315bcc50b000701f901a0b902000601f901bf1e891d0bf306001901f9010d8c0104000019f302000a0006028a0119b0a2b9bdf10f9cfb88f1f70af08ee1e3d506f5f28fd6d918000601f20103d084f5f6c706000601ec010296b693c79106000601e6017ec794c39f05000501e1013b87cdec9705001401dc0107cc99eff105000506c0010a01d2010609ca01d8aec2f704000501c8010609ca019ac5e6d5018af1b4c774b1dcef62acb5d958b0f2f315003601b1012e0bfb03001a03aa01f201040413250206130c030402020206010110054c90e7acb9d30bfb27fe09810589d3d8a5fd02a7a6859cf301b196e9c4c55ce7b197db2a97dc96b519a7eac0d308b9e8ced308b7f8eaf102e8cdc4f102c488cffb01c2b8affd62acb5d936a8a2e71ef4ae9166000901f9019adae7028eef8977f1f151a48323fcfb15cafd13000701f901a2d102000501f9013be71e891d0bfb07001a039501f9010400000a0e1818180f08011305100701060110010112000000320418121405032210030903090129000b05f4010601d00119c9dda9e6950fac9eb2d6f30afb83b6be8906fceaf4909d058edfbbc7d103d3d6bcea8324000601ac010298cdbe8cb506000601a6017fc690cbbb05000501a1013bc2ee929305005d019c01250c8703001a02f501bb010ce5024cdd97fdb2bf0c87288a098102a9cea6dadf01b2c8cab6b95dc4bfaee72ac285c3e919c19cf5bf08c2a5fbbf08c0b4a79502ebb7a99502c6cde08701da87cbf374b1dcef36a8a2e71f93afb551000901d9019ef7a3028eef8978ea9551a48324a18715e0d113000701d901a5f502000601d901a31e891c0c8706001a02f501dd0103000019a1020009000601db0119d6bae1faa70fb3f087c9b10b80bde0eba30780a7a6acff0591a5ad98bb03d5bfa0a3e124000601b7010299d993af8706000601b101018085cecfc906000501ab013be0bea59105001401a60107d7d0f8a7050005038a0149019c01270c8d03001a03d701a0010cd3024d83b0a5eef50c8d2890098102aae2b7b9d501b3a1baefb35df386baad2ad79a9ac319cdf68ff508c6c4d1f508c4d285a702ecec9ba702c7f0a88d01c4dcfebb63c0b5ff49000503e201e7a6c703000902bb01a185c103000502bb01a6a751a48324b38d15ebbb0b000702bb01a7c702000602bb01c11e891c0c8d06001a03e201d00104000008012a0c0c3c361218090f02090e0e14000a03d1010602b90119def987b2b30fb8fbeaeb850b848fa7dedf0782cfc7eaeb0592fecea3d703d6dab7f4f502abc597f8f9029ab6a1c6933000060289010180aff7fcfd0600050283013bf49eb1e505001401fe0107da9688b306aedc8a890a000a01f401028fc9ae8301dbbcbe850a000501ea0101a2f8e8b5019ce287df018cf0eef574b1dcef63e1a7eb59d3baf94a88afbb499494d741dfab9d36a8a2e734a0d7f52efafaa726e5f4a521a0b7f91fad9b931df193d31c96c9b118d88fe917a3c5e34f002e01a7013901001b01a701198f010504030112250502020a0c060f010302010212054d9ceb9697990c912894098101b3dcdb95af5e928b97b12ae5a7feff19d6b1cc9908c9aeb69908c7bb99b302ede4e7b302c8dcd89101c59e81d763e1a7eb36a8a2e71df193d30ee889bf07e197a104a2b9d5028eef8979ceb351a48324bf9115f2d70bcea50683e703a8d301d2bf6ea13cd51e891b0c910a8309830981038101e701a5694d372321150f0b07050301130cc7010301ab00230101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1153component_22Block6 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1153,1,true⟩,⟨1283,1,true⟩],1433,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1153component_22Block5 (.nil))
      21 2844 0x1d0b0b150560241f03080707040d000503b00144040e0a1503121901040e0a061b0f011011000a06cd010601d80117e0aca49fcb06000601d2010a9780d8d6d706000c01cc0103b2aaf2f29d06000601c6010284ccf891ab06000601c00176ba9faae505000501bb0137a3dbb68d05001401b601078dfca504004d01b101270b9903001a03b301b1010f9d0247a184ecdee10b99279c09810ea09ac8f9ad06bd97dbabc304e088edd38f0294b2c98ec101a5eb92a2a756eefdb0b927be8ab8f717d8b9bbe107f4c8f5e107f2e8becb02d1c2fccb02afa9b79901cac1e4ad570005028201d58b851ed7c5c110c5e08d08d5a69304b189f702aec4cb709bcb6582cb21d6991e9383149a8f26000702820187eb02000502820137fd1e89200b9907001a03b301980103000020041c1410140b010c09220c051200070fe8010602040202222617010e201006050e0f000906b001090394010601d30117ed89dcb3dd06000601cd010a9cbb8383f106000c01c70103b493d6abfb06000601c1010285d8cdb3fd06000601bb0176f9ddaef305000501b60137c1abc98b05006001b1012601001b01b1011e85010f8b0247c79d959b970b9f27a209810ea7ec9debeb06c0d48dc8a504e2cedfa3f90295c6d9edb701a6c482dba1579dc4bbff27d39f8fd117e592d69707f8e7cc9707f7869cdd02d2f7eedd02b0cbff9f01cbaea8eb74b1dcef3cf5ccd31ee7feb710cecf8b08d9f8d504b3b6d102afe6dd70d7dd65b8dd21e89f1e938314a4f90183000701e40189bd02000601e4019b1e89200b9f06001901e4010f82010300000c050228140c2f1405020c0b0c13000a19bf010601d30117fe86a7a3f506000601cd010aa3de90eae906000c01c70103b6ca85cea306000601c101028792e9e29506000601bb0177ceb089db05000501b60137e8ebe2b305006001b101260ba703001a039a01cd010eed0247fa92f5ebdf0ba727aa09810eb283e4af9306c5a4d0c3fd04e681a1bab102978c9aebff01a7bac3a79957dbcdf68727efbad8c917f689cedf07febb94df07fcd8c4f502d4e986f502b2a4dfa701ccbf849357000501e901a0f9bb1efdf4ff10dab8b308e091ad04b6c7c902b1bef571a7f56680f52280a71e938314b3b126000701e9018bd502000601e901c31e89200ba706001a039a01e6010300000913052e0e09021120190a0000001300070ca6010000001db3020007000601d3011886c4ccdc05000701cd010aa7afd7dea506000c01c70103b7e59d9fb706000601c1010287eff7f9a106000601bb0177f8d9b78f05000501b60137fccbef8705006001b101260bab03001a038e01b2010ee1024893cde694830bab27ae09810eb78fc7d0e706c7ccf281e904e7dac2c5cd0297eefbaba301a7f5e3cd9557fad2d38b27fdc8bd8517fec58b830881a4f98307ffc1d98102d5e1d38102b3918fab01cd87b1e757000501dd01b6cfef1f88f0a310e0ad8708e39dd904b8908502b2ab8171d08166a581228cab1e938314bacd26000701dd018ce102000601dd01d71e89200bab06001a038801d9010005139f010601e201188ae3dfb8870eb9d5b9a1d10aa998bb988312000c01d00103b8b2e9888106000601ca0102889ebf84e706000601c401788dee8de905000501bf013886bbf5b105001401ba01079ad5f6870500050386010a01b001050697014201ab012901001b01ab011da5010ed50248a0ab9ea8950bad27b0098106c8e182e0df04e8c7938b9b0298a0abcaf501a893b3e093588a9581cd2884cfafa31882e2e9950882d9eb950880f6a38702d69df98702b3c7a7ad01cdabc8d174b1dcef3dc1bb891f8eadf510e3a7b108e4e3ef04b8f4a302b2e18771e48766b7872292ad1e938314be9b7d000701d2018da702000601d201e11e891f0bad06001a02fe01d2010300001cff020009000601d4011897c197cc990ec1a78e948f0aaed2e5c59d12000c01c20103ba9bccc1df06000601bc010289aa94a7b906000601b60178cdac91f705000501b10138a48c88af05006101ac01260bb303001a039601fe010ec50248c6c3c6e4cb0bb327b6098106cc9db4fdc104eb8d84dc850299b4bca9eb01a8eca4998d58b8dc8d932899e485fd188fbc83cb0886f8c1cb088594819942000601ea01d7d2eb9901ce988d8f0184adafdf44ddaf851f9ee6eb12dfa48d09e8e2931e000501ea01b4839972a09966ed9922a4b31e938314c98512000701ea018ef902000501ea0138ff1e891f0bb307001a039601bf010400001121061812180f0701011a0d09010e1400090d88011cb3020004000601d40118b0fc87f4bd0ed0cab7f98b0ab9c7ba9fd112000c01c20103bded93b59b06000601bc01028bc1beecdd06000601b60179cca89a9305000501b10138dfacaeab05006101ac012601001b01ac011cb2010e9f024992f497ddb70bbf27c2098106d39699b78504f098e7fdd9029bdcdde7d701aa9e858b815995eaa49f28c48db3b118a8eeb8b7088fb5eeb7088dcfbdbd43000601d801dabccfbd04000601dd0185b8db9b45a5dcd91fbfd8d712f3828109f38d9f140005029501b6c7bd7398bd67d9bd22c8bf1e938314ded9120007029501929d020006029501bb1e891f0bbf0600190295010e990104000001070081000b000602a70118c697e5c0db0edda7f08d9d0ac2d3abc0a712000c02950103c0f18ec08d060006028f01028daaa2a6bb0600060289017ab68fcbd50500050284013990dccdfd05001401ff0107acb9e6db05000503cd010a01f5010503cd010501f00101bc8bc7df05000703cd01bfe1a70186acea8d74b1dcef5f91a6d355bfb7f14a88afbb45e282df3ed997f536a8a2e731eacb8d2ce4a3af26e5f4a530003501bc01350bc903001a03ad01f701050404020d0a0e19010111090a0204050102120549d2c7b0c2910bc927cc098106d8faed91d304f4b7fad9df029dd3cf85f101abb295e9f759e3b68ce928e7afeec718be838f910896bea9910894d6afdb02dcea8ddb02b9bdf7c901d1a6889d62000501f101d997f51fdb8cf1118cd7fd08fabaa30f000501f101b8d5db73fcdb68b3db22e6c91e938314f0df12000701f10194fb02000601f101ed1e891f0bc906001a039c01fb010300000006000601f60118cab6f89ce10edfede1de870ac4bc8efa8512000c01e40103c1bedaa8d706000601de01028dd8e9b28106000601d8017acba4a2af05000501d301399accd4a705001401ce0107addcaee106aedc8a890a000a01c401028fc9ae8305000501bf0101bcac89ad01a2f8e8b50195d9cd850186c486d714003d01ab012d0bcb03001a039601eb010df70249dfa4e8d6a30bcb27ce098106da8efdf0c904f5a4cb9fad029e84ffa5c301abcfe5fcf559f2f8bbab28eeb6e0e518c2a0eda30897f39ba308968af9e102dda6b3e102b9f48fcb01d1ca9f8751000501eb01e4838f1fe0cac3118fd2a708fc80b90f000601eb018be17490e168c5e122eccb1e938314f4ad11000701eb0195c102000501eb0139f71e891f0bcb07001a039601f5010300001e040217010f090e09010b0d280f050a0201121800070381011bd5020004000601d30118d2f59dd4ed0ee4f9c4ffdb0ac88dd5edc112000c01c10103c2d9f1f9eb06000601bb01028eb5f7c98d06000601b5017af5cdcfe305000501b00139aeace0fb05006001ab012601001b01ab011bd4010df10249f8dfd8fec70bcf27d2098106dcb79faeb504f6fdecaac9029ee7dfe4e701ac8b86a2f15a91fd98af28fcc4c5a118cadca9c7089adcffc70898f48ded02de9effed02bae0bfcf01d292ccdb74b1dcef3ef9d9c31febc5e71195c6fb08ff8ce504f8839502b9f7ed74b8ed68e9ed22f8cf1e938314fbc90bcea50683e70396cd01d2bf6ea13a8b1e891f0bcf0a8309830981038101e701a5694d372321150f0b07050301130dea010401af00230101000100
      (by decide) ⟨716, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1153component_22Block7 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1153,1,true⟩,⟨1283,1,true⟩],1369,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1153component_22Block6 (.nil))
      19 2285 0xc2d17080c0b48020809000903e00122bd020004000602850116e185f2d69706000601ff0109e0b9b192d306000c01f90103a09390b0f106000701f301f9d8a3b6f705000601ed0171bfb381d905000501e80134fbb9f8a105001401e30106e7efb49705000506de010a01d9010506de010501d40101aeaff0eb05000606de018acca7d37cc6e2f174b1dcef5899a4ef4fa1b3a54a88afbb40d6e7eb1c003901b1013101001b01b10122bc01119f0244a391d882c50add26e009810dd3e9f880c1069abbe58bef04c6cdfdaaeb0288e9a1d9a5019ef2ade8e3539db6bcfd25eabbd5f316d9bdb3c507ca9695c507c8bf919702c3b2879702a2cfe6dd01c284b7c158000501fc018ffaf91db38ca50fed8aa108a6ecff0499caf302a1ef976bc29760e59720a1dd1e938313adeb26000701fc01f7b702000601fc01d11b83200add06001901fc01119e01040000080206051107053016280a110713000707a50114060718030c0b01120b130b330b0e000d11df010601d30116f282bdc6af06000601cd0109e7dcbef9cb06000c01c70103a2c9bfd39906000701c101fb92bfe58f05000601bb01729485dcc105000501b60135a2fa91c905006001b1012601001b01b10121eb0111830244d687b8d38d0ae526e809810dde81bec3e9069f8ca887c704ca80bfc1a3028aaee2d7ed019fe8eeb4db53dbbff7852686d79eeb16eab4ac8d07cfe9de8d07ce91b9af02c5a39faf02a4a8c6e501c39592e974b1dcef3abba7e11dc982ed0ff8f3c908ad85d7049cdbeb02a3c7af6c92af61adaf20b9e51e938313bca30183000702b801f9cf02000502b80135f91b83200ae507001a03f801f501000511df010602cc0117989ae682e506000602c60109f88bbe819906000c02c00103a883ea80b306000702ba01feb5bfcd8505000602b40173d2bfe8eb05000502af0135fbeacac305001402aa0106f8b0dce50500050490010a02a0010504900105029b0101b1d6c5e10500060490018d9ca0997ef4d6b374b1dcef59ef88ed50e1c2cf4a88afbb41f3cae13b9ceccb20000504900189b5b32aa6f29126e5f4a51dfaadcf1c9fa0851af5ebc519b0f7d71b000804900111fccec91093c0c3080005049001eba5eb0bc4e4f90acaabad0b002d01c0013f01001b01c00120c30106070403080107200f060f0c08070101100545c8d0b288af0af726fa09810df4f6bd9ba306a9c1bedded04d1d294b3e1028deb94f4cf01a1f3bfdfc954e79599d726c695a2f91790bffbaf07dcc5e1af07daead3e502c9c1f5e502a8909ef701c5dae0a367000503f9019ceccb1dfaadcf1093c0c308bafd9d04a3e1f902a7ade56dc6e562cfe520eff71e938313dce126000602c80102fec503000502c80136d31b83200af707001902c80110a10103000010101c120f0f17010a2607050c0114000b0ace010602b50117adb6c3cf8306000602af010a8197afa1ef06000c02a90103ab87e58ba506000602a30102809ea386e3060006029d0174bca79aad05000502980136ad9aea9505001402930106feddc58306aedc8a890a000a028901028fc9ae8305000502840101b2f98de701a2f8e8b5018e9dbaef7fe8e5a574b1dcef5ac1a5bb51abb4e94a88afbb42aff0e73bd384cd36a8a2e72fb4bea52acdccb726e5f4a51e95e1e91cb98be31b8ebca319c894a118d88fe917a3c5e3128d87bf10a2a4950ee889bf0cf785ad63002d01b1013d01001b01b1011fed010ff7024688a3caed890b81278409810e81d3f5afb506afa692b8bb04d5f1a78fe7028fe28692e901a387d0bebf55b4e182a126e9b7de8f17a5d4d28907e3ce9c8907e1f1c68302cbefb48302aa9f978101c78fd2b574b1dcef3bd384cd1e95e1e910a2a49508c2dc8b04a7d78f02a9bc836eab8363aa83218e811e938313eee70183000701f40181a302000601f401851b83200b8106001a03a501f6010300003803030401030803030c181817010e0a18021601141a000906cf011efd020004000601d80117cb90c6d3ad06000601d2010a8df4e7b68106000c01cc0103afa6f7e7ab06000601c6010282e494d7cd06000601c00175d0b7f9a305000501bb0136f2ab96bb05001401b6010787cfbd04004d01b101270b8f03001a038201fc010fc30246e1b1d3fa870b8f279209810e93bd90e59b06b7b387d0f504dbe9daf7890292bbd7f0a701a4d781c3b156a1b1c7ef279ae7fde117c3a4e58707edc0bb8707ebe1ccad02cf95bead02ad9abf8f01c98cf29b57000501d1019ef3831ebc91a710b6fcbb08cdc7a504ad94e102acb6ad6fb7ad64a8ad21b88f1e938314888926000701d101858d02000601d101cb1e89200b8f06001a038201be010400001edf020009000601d30117d3ceec8bb906000601cd010a91c6aea9bd06000c01c70103b0c28fb8bf06000601c1010283c1a2eed906000601bb0175fae1a6d705000501b60137868ba38f05006001b101260b9303001a03c701de010fb50246faecc4a2ab0b93279609810e98c8f486ef06b9dba98ee104ddc2fc82a502939eb8afcb01a592a1e9ad56c0b6a4f327a8f5e29d17cbe0a1ab07f0aa9fab07eecae0b902d08e8ab902ae86ef9301c9d59fef570005029601b4c9b71ec78ccb10bcf18f08d0d3d104aedd9d02ada2b96fdfb964ccb921c4931e9383148fa526000802960199010006029601df1e89200b9306001a03c701af010400000c040a18180f15030912060b0d0d010208011200000020041019070e0a0c0c210f030c030304102c000716010e05031a15022c050f0701190c0d0e0f000c0388010601d30117d7edfee7bf06000601cd010a93af91e39b06000c01c70103b18fdba18906000601c1010283efe9fa9f06000601bb01768ff5fdb105000501b601378ffba9b905006001b1012601001b01b1011ecf010fb5024787c9fcb6bd0b95279809810e9b8ee5d7d906baefb9edd704deafccc7f30293cfe8cf9d01a5aff1fcab56cff8d3b527affcd4bb17cffdffbd07f1df91bd07efffaabf02d0cab0bf02aebd879501c9f9b6d974b1dcef3cbfb4d11eccca9d10bfebb908d299e704afc1bb02add8bf6ff3bf64debf21ca951e93831492f30bcea50683e70386df01d2bf6ea137e91e89200b950a8309830981038101e701a5694d372321150f0b07050301130fa7010301b5001d0101000100
      (by decide) ⟨684, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1153component_22Block8 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1153,1,true⟩,⟨1283,1,true⟩],1309,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1153component_22Block7 (.nil))
      15 1840 0x8060724030b010216410708040a0201101100051a010e01010301030d07021a010e0a1823031c04021300100895011202e20109afacb3fbe906000c02dc01038fe491a9a306000702d601efefa3ff9505000602d0016d8484dcdb05000502cb0132f0e8cdb305001402c60106c5ca9af50500050bda010a02bc01050bda010502b70101a7c285b10500060fa3018592cae977d3dfa374b1dcef54dda3fd4c92b0ff4a88afbb3e919ab137ebacbb36a8a2e72cb0eea327f19fe126e5f4a51c9f8bff1ad0c29519b0e5d518d88fe917f7938717a3c5e310f987990f9da3b30ee889bf0c8da9db0af0abc90acaabad08f0968707fd86ad07e197a105d382b30589e19104f8839578002901c801440aa703001a03ca01d70119050210090203021009070917020b010201120541cbb6ebe2df0aa726aa098115eebcf9a0f50d8f8afbfa9305fb9ca188fd04afd8fed3b101feb48b82ff0198d2b9e8994ffab6d58724ac81c9c915e79ac5df07a4828bdf07a2b3c1f502b6d683f5029798dea701bab3cf9354dda3fd37ebacbb1c9f8bff0f9da3b307fd86ad0484b8c90296bbf567a4f55cfdf51effa71e938312ccb108b9ff05b5cd02e8d501a20006028201c31b83210aa706001a03b901eb0103000018151d441604020a04060f000803b901110202032e012a280d020213030d000d07970127bb020004001201d80109b19597b5c706000c01d2010390b1dd91ed06000701cc01f09deb8adb05000601c6016d9999b3b505000501c10132fad8d3dd05001401bc0106c6ece204004d01b7012701001b01b70127ba0113e30241d894a3f6f10aa926ac098115f2dc8bfcfb0d91d0edcafd05fcb0b1e7f304b0c5cf98ff01fee5bba2d10198f089fb975089f983c924b388bbe715ebb8a3f107a5b6fdf107a3e88bfb02b792a9fb0297cef6a901bad7e5fd54eddcf337f697d51ca4c9d10fa09ddd07feccc304859ce70296f1fb67b8fb5d8ffb1f85a91e938312cfff08bbd105b5cd02e99b01920006029b01cd1b83210aa906001a03d201dd01040000150e2728060e0604181602010c120005140109191812651101040b101708110d000703de0104040602030102021107180e0a181618020b0d011415000f0af70126e5020004001201d30109b6cfc1e2e106000c01cd0103929ac0cbcb06000701c701f1a9c0adad05000601c1016dd8d7b7c305000501bc013398a8e6db05006001b7012601001b01b70126e40113c70241feacccb3a70aaf26b2098115ffb9c4918d0d99a2c2bdbb05ffece484d504b38bc0e9e901fff9cc81c70199c8fab49150b8c08f8f24c89d92c115f891bea707a9d5d4a707a885ea8d02b8c79c8d0298f1beaf01bbc4aabb74b1dcef3896d9a31cb582c70fa98cdb08839f850487c9c10298948d67f58d5dc68d1f97af1e938312dae908c0c705b5cd02eaed01920005029d0133eb1b83210aaf070019029d0113b2010400000806040102010101181201040118152f040c020402020201181f000603c80107040404082107161a061230010e0e000b03cc0123bd020004000601e70116c7cb82adf306000601e10109d5c4dcb89f06000c01db01039cc1c9bdb506000701d501f7c0f8f1d305000601cf0170c0b6f9bd05000501ca0134c099d2a505001401c50106e0a083f305000503c9010a01bb010503c9010501b60101acece79705003d01b1012a01001b01b10123bc0111e10243d6e18789d90ad126d409810dc4c6ce9bc50693c380d2ab04c1c29a89970286c1809bb9019dc0ccf6ef52c0a8a5f125c092a8bf16c08afed907c1d8e8d907c083d4f302c0c8a2f302a08ad6d101c0abaec5580005049401cef7dd1d929ab90fdbaca5089dc7fb0494f1bf029faaf36ac9f35ff8f31ffdd11e938313989708dcb905b5cd02f4932f000602d201951b83200ad106001a049401de010400000e060502010215030412012c05111f0c020b170006180106121808040b011818062a020703060402011213000c03e7010602b20116d4a8bac28506000602ac0109daff86e5b906000c02a601039eaaacf79306000702a001f8ccce94a5050006029a0170fff4fdcb05000502950134dde9e5a305001402900106e487dc8506aedc8a890a000a028601028fc9ae8305000502810101adceac8101a2f8e8b50189fee4b97c818d9374b1dcef57e7fa8d4ef588af4a88afbb40b2d18139efb9ab36a8a2e72dffcc9329ab84b126e5f4a51da2d3af1bccc7a51aa782e518e6cfb74b003101c2013801001b01c20122fb012205020b0a020f010f010f01100907020e01120543fcf9afc68f0ad726da09810dcc98a38e830696ffb2ef8d04c4888bda810287d590faaf019e99bdafe952eeefb1b725d5a6ff9916cce4998f07c5f7bf8f07c4a1b38502c1fd958502a1ad9ed701c197f38374b1dcef39efb9ab1da2d3af0fe49ba308a29abd04979e9902a0cd856b868560af85208fd71e938313a3810bcea50683e702f5e501bd95638b35b31b83200ad70a8309830981038101e701a5694d372321150f0b070503011311bd010301c600130101000100
      (by decide) ⟨654, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1153component_22Block9 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1153,1,true⟩,⟨1283,1,true⟩],1291,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1153component_22Block8 (.nil))
      16 1859 0x806111b1557561203020a0b000903ea012ba7020004001201dd010995f1c3d3c506000c01d7010387a5ebf19706000701d101eae3c0ddc105000601cb016adbe39eef05000501c60131e6c7f4e705001401c10106b3e6aaa105000503f4014c01b7012801001b01b7012ba60115d90240999ad9c8e30a8b268e098115b388f398a10cebb8c58ec705eb82b6d88904a3e89784ed01f980e7c8830195b3d7deb54ea195c9eb23c9a18aa515abfa9fe307909dcde3078ed3b5a102b089efa10291a28e8b01b6b98fc752f7878936d3cfcf1bd2ad830ef3f2e707e7aff903f9bda50290c7a1658ca15b81a11eab8b1e93831299ed08a38305b5cd02e1810192000602d901b71b83210a8b06001a049001d3010400001d04011a18020a0c14030a190e02161400072a017204010115260c0f0807131807120e00062a0114060104130802180a0222022c0c100f00070bb00105131b01140554540407030404030e001000120fda012abb020004001201f901099babee80df06000c01f30103898ecfaaf506000701ed01ebef96809305000601e7016b9ba1a2fd05000501e20132849887e505001401dd0106b7ce82b305000503c5010a01d3010503c5010501ce0101a4dcb3d705000603c50182f6a9df75d4a4f574b1dcef0c003d01b7012e01001b01b7012aba01159f0240bfb38285990a912694098115bfe6abacb30cf38a9a818505eebee8f4eb04a6ae88d5d701fa94f8a6f901968cc897af4ecfdcd5b123deb5e0ff15b8d3ba990794bca4990792f193b302b1bee1b30292c4d69101b7a5d48553a8b1eb36f4919d1be2e5f90efce1e507ec82bb03fbe9ff0291e9b365c8b35bb7b31ebd911e938312a4d708a7f905b5cd02e2d30192000602c601d51b83210a9106001902c601159d0104000002181701130401690e190a0b0f0307031017000a049d011202b101099efdb4f49b06000c02ab01038aa9e6fc8906000702a501eccca4979f050006029f016bc5cad0b1050005029a013297f894b905001402950106ba9392bf05000504a1010a028b010507f7010502860101a59db6f305000707f701aa819b7682de8907000507f701c9a3d74b8db09d07000507f701a4d5f33789e7d107000507f701e3ab8927abca8307000507f701ede19d1aa2809f1984badf0b000507f701cdacb503000507f701dbbaab0f82d6b90ee889bf0b002d01b7013c0a9503001a03cd01f50114fb0240d8edf2adbd0a952698098115c8a4d0e4bf0cf895fda2d905f0e78ab2d704a887a9e0f301faf7d8e69d0196c7e8bdab4eeee1b2b523ecc3c5bb15c18ef6bd0797a688bd0795daa7bf02b2b7adbf0293b1869501b7ee81d953c9a3d73789e7d11bede19d0f82d6b907ef8ee703fdb2bb0292d5bf65f0bf5bdbbf1ec9951e938312abf308ab9d05b5cd02e3df01910006029601e91b83210a9506001a03cd01fa01030000210904010c0c01160202160e0a051102140412040201161c00051a011b01010114041719090d0b0f180c0204020202011415000e03d4011201dd0109a0e698adf906000c01d701038af7b2e4d306000701d101ecfaeba2e505000601cb016bdadfa78b05000501c60132a1e89ae305001401c10106bbb5dac505000503d6014c01b701280a9703001a04d201d30114ef0240e5cbaac1cf0a97269a098115ccc3e3c0c50cfadbeef3c305f1fb9b91cd04a8f3faa6c101fba98985ef0196e5b8d0a94efea3e0f723f3cab7d915c5acd4cf0798dafacf07978ef1c502b2f3d3c50293e79e9701b89298c353d9dccd3794d2eb1bf39eef0f85d0e307f0d4fd03fe96d902938bc56684c55bedc51ecf971e938312afc108acef05b5cd02e4a501910005039b0132f31b83210a9707001a04d201e901030000060104050b0c01390f1814020b0d02011016000512010604060802200f013c052e0a0c0d0005150110070e01a6040217012534020202030e1000100498011202d90109a4b7dfa1b506000c02d301038c92cab5e706000702cd01edd7f9b9f105000602c7016c8588d4bf05000502c20132b5c8a7b705001402bd0106bdfaead106aedc8a890a000a02b301028fc9ae8305000502ae0101a5fefbdd01a2f8e8b50183f7c4b576c8b3e774b1dcef53faceb94bb9db934a88afbb3dc8ecdd37aaa99f36a8a2e72bfd96e727c2e6cd26e5f4a51bfe9a931ab1c0f119939eb118d88fe917dba3fb17a3c5e310e5a9a50f8bc5b70ee889bf0bff9dbf0ae3d6950acaabad08e5eafb07f3e1a907e197a105ccb8b70583ecbd04f8839503ffdf9503cbf28703c3b98f018f002501b7014601001b01b70129910114c90240ff869ae9f30a9b269e098115d58288f8d10cffe7d2959705f4a3bccfb904aacd9bb1dd01fc8be9c5930197a0d8f6a54f9da8bdfb2481d89c9515cde890f3079bc4def30799f885d102b3ec9fd10294d3ce9b01b8dac69753faceb937aaa99f1bfe9a930f8bc5b707f3e1a903ffdf950293f7d166acd15c91d11edb9b1e938312b6dd08b09305b5cd02e5b101bd95638b33871b83210a9b0a8309830981038101e701a5694d372321150f0b070503011314c8010301bb00110101000100
      (by decide) ⟨645, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1153component_22Block10 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1153,1,true⟩,⟨1283,2,true⟩],1973,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      35 215 0x11bb0200050601b30100050601a90100053b01a30204020d24040f050f08011813050d070301011400056a01119d02150b100c301008180912010c040103011005119b02030000119b1d000506019701000506018d020100001185021a18111714180504031d03110c0511831800054301fb0100050601f70100052001ed02040d03042d03150c0e18010f090c01030702120502000010dd1b00051d01d3020f01041408071001150219490c0510d10203000010cd1800050601bf0100050601bd0100050601b90201000010b702010900430101000100
      (by decide) ⟨986, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1153component_22Block11 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1153,1,true⟩,⟨1283,2,true⟩],1801,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1153component_22Block10 (.nil))
      35 273 0x13cb02120e102b071816020607070102020e0513c70203000013b71b00050601a1020100001393020b060e0a140a12160101221b03040302100502000012f71f00050601df0100050601d50100055301cf02090708041e2616010810011813010401100512cd1600051901cb02190111041b042b191704031101010e0512c91400051901c5020a060502050a23140746120601020e0512c31400051f01c10100053a01b30205161a04140e0305010122130b090e0512af1400051b019f0201110f0c0c18080f011818030c0105041005129d02030000129702010000128d2200050601f30100051d01f10203211018741b0a0f030c08020c0511ef0203000011db0201000011d902012000450101000100
      (by decide) ⟨900, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1153component_22Block12 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1153,1,true⟩,⟨1283,2,true⟩],1657,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1153component_22Block11 (.nil))
      35 353 0x16a30200050601910201000016850213090602530514031b07030d0c0516830203000016811e00051d01bf020f08230b041612050d0e21100c0515bd1200051d01b50201000015af02041827010854170d1811140c0c0515ab020300001595021914040c0c7102051008180202150e0515933100051901f7020f1e13191005090a1f01020a0b020e0514f51400051901f30266060401040219180904030602010e0514ef1400051a01db020106010c0c018f0f0631030d0207030e0514d71500052301c90100052301bb020604090601180f080f220c00052201020101120514b90203000014ad0201000014a1023f120f170104270401181602041103011005149f2800051b01fb0218150201071118170118180409050403100513f71600051901ef0213140104041c13160310200503110e0513eb1400051b01e70213040104240319381305030905060101100513e30203000013e302011e00450101000100
      (by decide) ⟨828, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1153component_22Block13 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1153,1,true⟩,⟨1283,2,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1153component_22Block12 (.nil))
      36 327 0x19f902640a0a14041007010c210318180711011005191600054c0119c10229030401020205654806080a0607110005580119a7020100001995020a182d010101230c010d040105020e0519911b00051701fd020e22091b2103170918050b010c0518f70203000018db1800050601cb0201000018ab020e091603181f0e0f0c0414020b0c16000501a001189d0200050601e70100050601d90100054801c50212070110041c1807113017020c0517c31200054801bd021a071510041303011421010d02050e0517b9020f22182a021c11090a01010201050201100504000017af02010000179b02150904020b0c3001293502010c0517994300051901950217012904020114030514120303010e051793020300001781020c070601291520022f0d01010a010e0502000016e102010e11036413070c070101020c0516dd02034300470101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1153component_22Block14 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1153,1,true⟩,⟨1283,2,true⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1153component_22Block13 (.nil))
      36 2647 0xb812784098101e9bebfb2d09b4dfbb983ae9b4dea9590f08919febdd6ba8917adb6c3cf830fcbf1e7899f2c000701ce01d5f1a78fe702aeb493bfbb01a387d0bebf55b4e182a12b99de9bad17a5d4d28908d1f99f8907e3ce9c8902cbefb4832f000601ce01c78fd2b504000901ce0195e1e903000901ce01a7d78f02adb49b6eab8364bc89218e811e938313eee716000701ce0181a302000601ce01851b83250b8106001a01ce01f7010100001f8702000b8f2792098101ebe7b9e0f5954edecd8ff7954ecd93a0a7871a9fc4affd8717cb90c6d3ad0fdfdc9ce4d134000701cb01dbe9daf78902b1b4e1b9f501a4d781c3b156a1b1c7ef2bd0d788a317c3a4e58708dcf7e88707edc0bb8702cf95bead2f000701cb018cf29b03000901cb01bc91a703000901cb01ad94e103000501cb01b7ad64bc8921b88f1e93831488890e000701cb01858d02000601cb01cb1e89250b8f06001901cb011f86020006088301932796098101ecbca5ee92814efaf7b88c814ee9b7a4dbab1aa8fd92d9ab17d3ceec8bb90fe5b1beb5cd2a000701ce01ddc2fc82a502b2a2d393e101a592a1e9ad56c0b6a4f32be0b0b9d717cbe0a1ab08e089d8ab07f0aa9fab02d08e8ab902ae98d78901c9d59fef39000501ce01b891b51ec78ccb10bdedbd08d194e304aedd9d02adb49b6fdfb964ccb921c4931e9383148fa526000801ce019901000601ce01df1e89250b9306001a01ce01e7010100001ed902000b952798098101ece6dbf4e0b74f898ccc96b74ef7c9a6f5bd1aadd9c487bd17d7edfee7bf0fe89c8f9e8b34000701ce01deafccc7f302b2d9cc80d701a5aff1fcab56cff8d3b52be89d92b117cffdffbd08e1d2d0bd07f1df91bd02d0cab0bf02aebd879501c9f9b6d939000501ce01bfb4d11eccca9d10bfebb908d299e704afc1bb02add8bf6ff3bf64debf21ca951e93831492f326000701ce0186df02000601ce01e91e89250b9506001a01ce01d801000501ce01bb02000b99279c098101edbbc881fda34fa5b6f4aba34f93edaba9e11ab792a6e3e117e0aca49fcb0fedf1b0ef872e000701ce01e088edd38f02b3c7bddac301a5eb92a2a756eefdb0b92bf7f6c3e517d8b9bbe108e4e4c0e107f4c8f5e102d1c2fccb02afa9b79901cac1e4ad39000501ce01d58b851ed7c5c110c5e08d08d5a69304b189f702aec4cb709bcb6582cb21d6991e9383149a8f26000701ce0187eb02000501ce0137fd1e89250b9907001a01ce010509c9011e8f02000b9f27a2098101eebaea95e8c54fcff6b0cac54fbea3b1f8971ac5a7baee9717ed89dcb3dd0ff6b1a3a8c12f000701ce01e2cedfa3f902b4eca8a1a501a6c482dba1579dc4bbff2c8fbccdf317e592d69708e9bfa99707f8e7cc9702d2f7eedd02b0cbff9f01cbaea8eb74b1dcef3cf5ccd31ee7feb710cecf8b08d9f8d504b3b6d102afe6dd70d7dd65b8dd21e89f1e938314a4f964000701ce0189bd02000601ce019b1e89250b9f06001901ce011e8e02000504e701d702000ba727aa098101efe4c2b0a29d5088cb80f49d4ff6ebbae0df1ad89980a6df17fe86a7a3f51081dbe6cab92e000701cb01e681a1bab102b6c88bd4fd01a7bac3a79957dbcdf6872caeefb0db17f689cedf08efe389df07febb94df02d4e986f502b2a4dfa701ccbf849339000501cb01a0f9bb1efdf4ff10dab8b308e091ad04b6c7c902b1bef571a7f56680f52280a71e938314b3b126000701cb018bd502000601cb01c31e89250ba706001a01cb01d601000609d701ab27ae098101f0b9aebdbf8950a4f5a9898950938fbf95831ae1d1e383831886c4ccdc811087b1889bb5098eceb5eccd04e7dac2c5cd02b7b5fdaee901a7f5e3cd9557fad2d38b2cbec8e28f17fec58b8308f2f4fa830881a4f98302d5e1d38102b3918fab01cd87b1e76a000501ce01b6cfef1f88f0a310e0ad8708e39dd904b8908502b2ab8171d08166a581228cab1e938314bacd26000701ce018ce102000601ce01d71e89250bab06001a01ce01bb010100001daf02000bad27b0098101f0e3e4c48dbf50b38abd93bf50a1a1c1af953fe6a4f8f89b1ae6ae94b195108a9bd983f30aa998bb988305ae899dd6d102b7ecf69bdf01bb8e93ddb96281a8e7e731bf87dbbf1882e2e99508f4bdf2950882d9eb9502d69df98702b3c7a7ad01cdabc8d174b1dcef3dc1bb891f8eadf510e3a7b108e4e3ef04b8f4a302b2e18771e48766b7872292ad1e938314be9b019f000701ca018da702000601ca01e11e89250bad06001a01ca01ae010200001d8702000bb327b6098101f1e386d7f8e150ddc9f9b2e150cbd7c7fdcb1af4c3a8bbcb1897c197cc991092dbcbbdad07abb5a2a7c33a000701ca01a79fafadab05000c01ca0199e485fd04000501ca0108f998dacb05000601ca01d7d2eb9901ce988d8f0184adafdf44ddaf851f9ee6eb12dfa48d09e8e2931e000501ca01b4839972a09966ed9922a4b31e938314c98512000701ca018ef902000501ca0138ff1e89240bb307001901ca011d86010200001cbb02000bbf27c2098101f3e1caffcfa551b2c8f1f1a551a0c3d59ab71b90edd0d0b718b0fc87f4bd10a3dbb0b0a107b392a1d08f3b000701e001a9d699999705000c01e001c48db3b104000601e00182ceabb704000601e001dabccfbd028fc9ae830185b8db9b45a5dcd91fbfd8d712f3828109f38d9f1e000501e001b6c7bd7398bd67d9bd22c8bf1e938314ded912000701e001929d02000601e001bb1e89240bbf06001901e0011cba010200001bff020a0404100a18060c0414050118310e051bfd02030000000bcb27ce098101f5e08fa7a5e95287c7eaafe951f5afe2b7a31bad97f8e5a318cab6f89ce110b4db95a39507baefa0f8db51000801ca018d83858304000c01ca01eeb6e0e504000601ca018c83fca304000601ca01dda6b3e101d1ca9f8709000601ca01e4838f1fe0cac3118fd2a708fc80b90f000601ca018be17490e168c5e122eccb1e938314f4ad11000701ca0195c102000501ca0139f71e89240bcb07001a01ca01f3010005039101dd02000bcf27d2098101f6b4fbb4c2d552a3f292c4d55291d3e6ebc71bb6d0dbc1c718d2f59dd4ed10bab0b6f49107bdb8f6869f34000701c701acf4d0fea705000b01c70128fcc4c5a105000601c7018f95ecc704000701c7019effed01d292ccdb08000501c7013ef9d9c31febc5e71195c6fb08ff8ce510000501c701b9f7ed74b8ed68e9ed22f8cf1e938314fbc912000701c70196cd02000601c7018b1e89240bcf06001a01c701dc01020000000bd127d4098101f6dfb1bb918b52b287a6cf8b529fe5e985d91bbbad8cefd918d794b0b0f310bd9b87dccf07bedde0cd8104a0b5d4eeb502ada8b7faf90194bd9792bd4de38c8fe32983cbb7bf159b83a79b0990dee4d906aedc8a8902dedba5f301d2b6e3c50181c1b7cd3f84c4dd1ff183b91198c1a50980d2fb04f8839502baadf374ccf368fbf322fed11e938314ff970bcea50683e703979301d2bf6ea13a951e89240bd10a8309830981038101e701a5694d372321150f0b07050301131bd1010100001bbb0207180b050118081015031403190207030c0112051bb7020300001b99020100001adb020f0a160217010c060e0d0327090d010b10051ad5020300001a9f0201028e00450101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1153component_22Block15 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1153,2,true⟩,⟨1283,1,true⟩],1973,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      35 234 0x11bd0200050601b50100050601ab0100053d01a3020813011015060518160119041706070503011205020000119f02230c01180d03080d010a0c0c181e030b04011205119b02030000119b38000506019701000506018d02010000118702012201151b0611141d09030b01010e0511831a00054101fb0100050601f90100051c01ed0213080518070e2c310906030408010e0502000010dd1700051f01d302140b11083a0c01211003080b02010e0510d11400051d01cd0100051d01c1020c0b0e2018031103081418190c0510bf0203000010bf1800050601bb0201000010b702010900430101000100
      (by decide) ⟨986, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1153component_22Block16 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1153,2,true⟩,⟨1283,1,true⟩],1801,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1153component_22Block15 (.nil))
      35 271 0x13cb02180c0c15030c24220c0406010f010e0513c70203000013b91b00050601a30201000013930205080a1a120618041301170118020710100502000012f71f00050601df0100050601d50100054f01cf0217031415370a0c021206031005010e0512cd1400051701cd021a19050b0b02182c1c090c040c0512c91200051901c5021309040a2201031818260d0d01080e0512c31400052101c30100053a01b30213020401180d0a010e0a133509070108100512af1600051901a1020506120712761e0218170109020e0e05129d02030000129702010000128f2000050601f50100051f01f10210082326110501012d01020511030e0511ef0203000011db0201000011d902012200450101000100
      (by decide) ⟨900, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1153component_22Block17 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1153,2,true⟩,⟨1283,1,true⟩],1657,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1153component_22Block16 (.nil))
      35 390 0x16a502140a410203020d07042d01030c0516a3130005190193020d1705180a080618181e100101010e0516911400051901870204180b0d181503070c04220d01020e0516830203000016811a00051f01bf020b0832040c050304173102080e010e0515bd1400052101b50201000015af0201062d0304140d09012d04090c020101100515ab020300001597020c0804021811072b18050b0c041003010101120515933900051701f902301325151b130e06020502010c0514f51200051b01f30218230c0104271d0b0c03070102040702100514ef1600051b01dd02020412023804180810160407010a0401100514d71600051d01c90100051d01bd0222031404106c2c0a0e03090d0c0514b90203000014af0201000014a1020c081e0b1e1b0301181304010209010d1005149f3300051901fb02190d0a17092906013903080103010e0513f71400051701ef020c01080314240907510d02010c0513eb1200051901e7020d011c081206250b041418090a060e0513e30203000013e302011c00450101000100
      (by decide) ⟨828, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1153component_22Block18 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1153,2,true⟩,⟨1283,1,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1153component_22Block17 (.nil))
      36 1127 0x19fb02000bfb27fe098101e3ffe6b0abd34c90e7acb9d34bfff7bae3f119b0a2b9bdf116e791d8a2fb0dd7bde894fd06f5f28fd6d935000701c30196b693c79105000b01c30125f4cbf9e705000601c301b9e8ced3040006038901e8cdc4f101d8aec2f709000906c801f4ae9103000901c3019adae7028eef8977f1f151a48323fcfb15cafd13000701c301a2d102000501c3013be71e89230bfb07001a01c301fa01000603890187288a098101e5e4c5beacbf4cdd97fdb2bf4ccc9794e49519c9dda9e69516fe82ae9f870fac9eb2d6f30898b3f5c3ef30000701c60198cdbe8cb505000c01c6019ad0b2a304000601c601c2a5fbbf06ada7c08302ebb7a99501da87cbf374b1dcef36a8a2e71f93afb51f000901c6019ef7a3028eef8978ea9551a48324a18715e0d113000701c601a5f502000601c601a31e89230c8706001a01c601c30101000019a902000c8d2890098101e6d6f585acf54d83b0a5eef54cf2a781e4a719d6bae1faa71789bad99d8d0dec89cf91bb0780a7a6acff3a000701c3018cbfc2a5c705000c01c301add2cec104000601c301c6c4d1f504000601c301ecec9ba701daf490b109000901c301e7a6c703000901c301a185c103000501c301a6a751a48324b38d15ebbb0b000701c301a7c702000601c301c11e89230c8d06001a01c301a801020000000c912894098101e7a394dfad994d9ceb9697994d8bdc9fe4b319def987b2b317918af5f1910df0d3ad90d70782cfc7eaeb37000701fc018d98a1fed305000b01fc0126baa9b6d505000601fc01c9aeb69904000601fc01ede4e7b301dbbcbe8509000801fc011df193d304000901fc01a2b9d5028eef8979ceb351a48324bf9115f2d713000701fc01a8d302000501fc013cd51e89230c9107001901fc01199702000501fc01fd020905183d0a07060c17010207030b0101100518f71600051801dd02040e25018e02240a0a020c02010c0518db0203000018cd02010000000cab28ae098101eb92e2e8af834ec2a9f09d834eb0f6a2e5811a968dfadf8117c2d4b093ab0e8eb2d08bcd0791d5a1bce903e9a0e1c1e70291d99081e10185b7bdc0bf45f2b2c0a1278cdddbd71387f6c08908dbde828305dc95bf8302f3f4d68101c8c4d6cd68cc9ba536a8a2e71eb198e10ee889bf07e197a104abccd7028eef897bd38151a483258dab16a1cd0bcea50683e703afe101d2bf6ea1328f1e89230cab0a8309830981038101e701a5694d372321150f0b070503011318ad01010000189d01e200050601e90100050601db0100054801c5021206021503180f101712170102170e0517c31400057001bf020a01021f100308661d2d020417020e0517b90218311808280d09060104090204010e0504000017b102010000179d02052902331512170a02010a05179b02130122020b220348020a080301010e0517990205000017950214010a1211072e1a1305021204010e051793020300001781021404071113050a09052c0319030303070801120502000016e1021e123011050111032105080403010e0516dd020301a000470101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1153component_22Block19 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1153,2,true⟩,⟨1283,1,true⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1153component_22Block18 (.nil))
      36 3411 0x1ffb02000b812784098102dddbdf86e58f01d1ea9fb7a3894688a3caed8945f8dfe7e18317adb6c3cf8314fec2eea0810e81d3f5afb536000701d00199a6fcb9cd028fe28692e90b000b01d00122f1f4918505000601d001e3ce9c8904000601d001cbefb48301c78fd2b574b1dcef3bd384cd1e95e1e910a2a49508c2dc8b1d000501d001a9bc836eab8363aa83218e811e938313eee712000701d00181a302000601d001851b83250b8106001a01d001fa010200001f8902000b8f2792098102e198c2d3e6e101d3f58eb2a48746e1b1d3fa8746d1da90e1ad17cb90c6d3ad15999bd2c68f0e93bd90e59b3b000701cd019ed2aa8e830292bbd7f0a70b000c01cd019ea3fdcb04000601cd01edc0bb8704000601cd01cf95bead01c98cf29b09000501cd019ef3831ebc91a710b6fcbb08cdc7a50f000501cd01acb6ad6fb7ad64a8ad21b88f1e938314888912000701cd01858d02000601cd01cb1e89250b8f06001901cd011f8802000604ed01932796098102e297cce9e79d01d4c1ae8ca4ab46faecc4a2ab46eb8faee1b917d3ceec8bb915a0ebef9a930e98c8f486ef31000801d00195c9b8b702939eb8afcb0a000c01d001aafae5df04000601d001f0aa9fab04000701d0018e8ab901c9d59fef08000501d001b4c9b71ec78ccb10bcf18f08d0d3d10f000601d001a2b96fdfb964ccb921c4931e9383148fa511000801d0019901000601d001df1e89250b9306001a01d001e9010100001edb02000b952798098102e2d791f4e7bb01d4e7bdf9a4bd4787c9fcb6bd46f7e9fde1bf17d7edfee7bf15a4d3fdc4950e9b8ee5d7d93b000701d001a0f7998dd10293cfe8cf9d0b000c01d001b1a699e904000601d001f1df91bd04000601d001d0cab0bf01c9f9b6d909000501d001bfb4d11eccca9d10bfebb908d299e70f000501d001add8bf6ff3bf64debf21ca951e93831492f312000701d00186df02000601d001e91e89250b9506001a01d001da010200001ebd02000b99279c098102e3d69c8ae7f701d5b3ddd3a4e147a184ecdee147919f9be1cb17e0aca49fcb15aca49a98990ea09ac8f9ad3b000701cd01a2bab8b8850294b2c98ec10b000c01cd01bdfd81fd04000601cd01f4c8f5e104000601cd01d1c2fccb01cac1e4ad09000501cd01d58b851ed7c5c110c5e08d08d5a6930f000501cd01aec4cb709bcb6582cb21d6991e9383149a8f12000701cd0187eb02000501cd0137fd1e89250b9907001a01cd010711c6019f27a2098102e594ebabe8d101d6a68d9aa59747c79d959b9747b7af88e1dd17ed89dcb3dd15b7dcc5969f0ea7ec9debeb310007039d01a4dfa7b7d30295c6d9edb70b000c01d001d0ff9e9b04000601d001f8e7cc9704000601d001d2f7eedd01cbaea8eb74b1dcef3cf5ccd31ee7feb710cecf8b08d9f8d51d000501d001afe6dd70d7dd65b8dd21e89f1e938314a4f912000701d00189bd02000601d0019b1e89250b9f06001901d0011e91020005039e01d902000ba727aa098102e792ffd7e9c901d7becccea5df47fa92f5ebdf47ea99c4e1f517fe86a7a3f515c6fcfebea70eb283e4af9306c5a4d0c3fd3b00070883018792e9e29505000b08830123eaaceec305000501cd0107febb94df050006138301d4e986f501ccbf849374b1dcef3da0f9bb1efdf4ff10dab8b308e091ad04b7fe8702b1bef571a7f56680f52280a71e938314b3b134000701ce018bd502000601ce01c31e89250ba706001a01ce01d8010006088401ab27ae098102e89289edea8501d88aeca8a6834893cde694834883cee2e2811886c4ccdc8115cecd9b92ab0eb78fc7d0e731000701d101a9a985b6ef0297eefbaba30196f3f5ec874f85eebed927fdc8bd851b000601d10181a4f98304000601d101d5e1d38104000701d101d0bdb744ad90cd07000501d101e0ad8708e39dd904b8908502b2ab8171d08166a581228cab1e938314bacd1e000701d1018ce102000601d101d71e89250bab06001a01d101bd010100001db102000bad27b0098102e8d1cef8eaa301d8b0fc95a69548a0ab9ea8954890a9b1e287188ae3dfb88715d2b5a9bcad0eb9d5b9a1d13b000701ca01aa8ad58c890298a0abcaf501978ec5e0b14f93e7caef2884cfafa31b000601ca0182d9eb9504000601ca01d69df98701f48795810183e7da8144b9989b22eedeb710e3a7b108e4e3ef04b8f4a302b2e18771e48766b7872292ad1e938314be9b35000701ca018da702000601ca01e11e89250bad06001a01ca01b0010200001d8902000bb327b6098101d9a3abdca6cb48c6c3c6e4cb48b6b99ee2991897c197cc9915ddedd4bab30ec1a78e948f34000701d101acafc48bd70299b4bca9eb0197deb5bdaf4fbdd2efb12899e485fd1b000601d10186f8c1cb04000601d101d7d2eb9904000601d10184adafdf44ddaf8508000501d101dfa48d09e8e29307000501d101b4839972a09966ed9922a4b31e938314c98512000701d1018ef902000501d10138ff1e89240bb307001901d1011d8802000501d101bd02000bbf27c2098102ed8dbcdbecb101db888aeaa7b74992f497ddb74982d8f8e2bd18b0fc87f4bd15f4deaab6bf0ed0cab7f98b0898b3f5c3ef04b0f9a28af3029bdcdde7d70198fe94f7ab5091a9b8b528c48db3b157000601ca018fb5eeb704000601ca01dabccfbd04000601ca0185b8db9b45a5dcd922eedeb712f3828109f38d9f14000501ca01b6c7bd7398bd67d9bd22c8bf1e938314ded912000701ca01929d02000601ca01bb1e89250bbf06001a01ca010507ef011c8102000bc927cc098101dcc6da8ba89149d2c7b0c29149c29e83e2db18c697e5c0db1687e6f288c90edda7f08d9d06d8faed91d335000801c701aaa2a6bb04000c01c701d68ee3ed04000601c70196bea99104000601c701dcea8ddb04000701c701acea8d45e282df07000501c70183baf703000901c701b8d5db73fcdb68b3db22e6c91e938314f0df12000701c70194fb02000601c701ed1e89240bc906001901c7011c8002000606a501cb27ce098101dcece9f8a8a349dfa4e8d6a349cef8d2e2e118cab6f89ce1168bcf80b2cb0edfede1de8706da8efdf0c930000701ca018dd8e9b28105000c01ca01dcba97f704000601ca0197f39ba304000601ca01dda6b3e104000701ca01c486d745ee8aad07000501ca0186dff503000a01ca018be17490e168c5e122eccb1e938314f4ad11000701ca0195c102000501ca0139f71e89240bcb07001a01ca01f5010100001bdf02000bcf27d2098101ddb989d2a8c749f8dfd8fec749e8adf0e2ed18d2f59dd4ed16939f9d86cf0ee4f9c4ffdb06dcb79faeb53a000801ca01b5f7c98d04000c01ca01e991808b04000601ca019adcffc704000701ca019effed03000601ca0186f2bfeb468699c908000501ca018da9f103000901ca01b9f7ed74b8ed68e9ed22f8cf1e938314fbc912000701ca0196cd02000601ca018b1e89240bcf06001a01ca01de01000501ca01d302000bd127d4098101dddf99bfa8d94a85bd9192d949f588bfe2f318d794b0b0f3169787abb0d10ee7bfb6d0c506ddcbb08dab34000701ca018ee4bed4d305000c01ca01efbcb49504000601ca019c91f1d904000601ca01dedba5f304000701ca0189dcb54692a19707000501ca0190ceef03000901ca01baadf374ccf368fbf322fed11e938314ff9712000701ca01979302000601ca01951e89240bd106001a01ca01d2010200001bbd02000bd527d8098101deabb999a8fd4a9ef881bafd4a8ebddde2ff18dfd2d5e8ff169ed7c884d50eeccb99f29906dff3d1cb973a000701c7018fc1ccebdf05000b01c70124fc939ca905000601c7019efbd5fd04000601c701dfd3f1ff04000701c701b895c946aab0b307000501c7019798eb03000901c701bb99ff74f4ff699fff238ad51e93831586b312000701c701989f02000601c701a91e89240bd506001a01c701bc01000504d7010bdb27de098101df9de8e0a9b34ac590a9f7b34ab4cdcae39118ecb08dfd9116aa8ff382db0ef49ceee4d706e3b083e7f931000701ca0190cda28eb105000c01ca018f95b8c704000601ca01a39aacb304000601ca01e188e49104000601ca0187fdeba746cec79d22eedeb713a187e510000901ca01bcbc9175b19169d691239cdb1e938315919d12000701ca0199f102000501ca013ac71e89240bdb07001901ca011b9b010100001add02000be727ea098101e182c7eeaa9f4b91c0faf09f4b80eda4e3b51985eafea5b516c180c8fee70dc0cd9298f106eaa8e8a1bd3b000701ca0192e4ccd3d505000c01ca01b599f18304000601ca01abd7d99f06aedc8a8902e3f2c8b5028fc9ae830192b7bfe74a88afbb26e5f4a513b4e5d909c18e8f04f8839502bf80b576a9b56ac2b523c0e71e938315a6f13f000701c6019d9502000601c601831e89240be706001a01c601dc010200001aa102000bf327f6098101e2e7a6fcab8b4bddf1cbe98b4bcd8cfee3d9199fa5eecdd916d7f19efaf30dceaaac96c506f1a1ccdb8103e9a0e1c1e70294fbf798f90185b7bdc0bf45f2b2c0a125db9ea9bf1387f6c08908b495868b05dc95bf8302e6dcacd901d79de7cf68cc9ba536a8a2e71edfd7f90ee889bf07e197a10497f2bf028eef8977a1d951a48323e4f315bcc50bcea50683e703a0b901d2bf6ea13bbf1e89230bf30a8309830981038101e701a5694d372321150f0b07050301131aa0010201c900450101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1153component_22Block20 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1153,1,true⟩,⟨1283,1,false⟩],1285,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1153component_22Block9 (.cons rankEight1155Head1153component_22Block14 (.nil)))
      28 3036 0x2bdf0203000717d50102e480ccbf8e9501d5cd94a5eef347a9c3cebcf34799dc8ccfd117e396c4e9d120000617b5010ea1f3f68c9706bdfac1a8b90c000617bb010294d3c0b89306000b19f70127c2e4d19505000617d101f3e0f603000617cc010617db01ae98d703004319f7012601001c18b301de01000603a7018b268e098102e4c7a6ca90ef01d5f7caacbda947b7d8e2c7a947a7ee8ee9e317e7f2f697e315b388f398a10ea4dec6f4d506bf9fabef9b04a3e89784ed02958ab9a5890195b3d7deb54ea195c9eb27cad1a9ef15abfa9fe307f5a9eee307909dcde302b089efa167000601d501b6b98fc752f7878936d3cfcf1bd2ad830ef3f2e707e7aff903f9bda50290c7a1658ca15b81a11eab8b1e93831299ed08a38305b5cd02e18138000601d501b71b83260a8b06001a16e101b9010100002acd02000a912694098102e69bb4eb98fd01d6f6ecc0a8cb47e2989ee6cb47d2a495b89917f6888aa29915bfe6abacb30ead9eb9ae8f06c38debc3c104a6ae88d5d70296afa3ebeb01968cc897af4ecfdcd5b127e297b3fd15b8d3ba9907fa84d7990794bca49902b1bee1b371000701d201a5d48553a8b1eb36f4919d1be2e5f90efce1e507ec82bb03fbe9ff0291e9b365c8b35bb7b31ebd911e938312a4d708a7f905b5cd02e2d337000601d201d51b83260a9106001a01d201cc01000604f901952698098102e7a8e9819eb101d7cbd8cdc5b747fec2c6fbb747eec899ecbd17ffc0ecfebd15c8a4d0e4bf0eb2f3daff8b06c5d7c0d18504a887a9e0f302979d95c5d70196c7e8bdab4eeee1b2b527f1f0e5b115c18ef6bd07fd96c7bd0797a688bd02b2b7adbf67000601d201b7ee81d953c9a3d73789e7d11bede19d0f82d6b907ef8ee703fdb2bb0292d5bf65f0bf5bdbbf1ec9951e938312abf308ab9d05b5cd02e3df38000601d201e91b83260a9506001901d2012a8702000608a00197269a098102e7efc38ca18b01d7f68ed493ed488cd7db85ed47fcda9c86cf18849d9eaccf15ccc3e3c0c50eb5deabe7c906c6fcab97e704a8f3faa6c10297d48eb2cd0196e5b8d0a94efea3e0f727f9ddbe8b15c5acd4cf07fedfbfcf0798dafacf02b2f3d3c567000701d5019298c353d9dccd3794d2eb1bf39eef0f85d0e307f0d4fd03fe96d902938bc56684c55bedc51ecf971e938312afc108acef05b5cd02e4a537000611e801f31b83260a9706001a01d501e50101000029a302000a9b269e098102e8fcf7a2a6bf01d8cafae1b0d948a982839ad94898fea0baf3188dd68188f315d58288f8d10ebbb3cdb8c506c9c680a5ab04aacd9bb1dd0298c2808cb90197a0d8f6a54f9da8bdfb2889b6efbf15cde890f30881f1aff3079bc4def302b3ec9fd171000601d201b8dac69753faceb937aaa99f1bfe9a930f8bc5b707f3e1a903ffdf950293f7d166acd15c91d11edb9b1e938312b6dd08b09305b5cd02e5b138000601d201871b83260a9b06001901d20129a202000603a701a726aa098102eca593e4b6db01dac9bf89879d48fe80fbd99d48edeaadd7df18aa80a99ddf15eebcf9a0f50eccb3b2abb906d1a2ffcdf704afd8fed3b1029b8bd599fd0198d2b9e8994ffab6d58728b8c383db15e79ac5df088ba780df07a4828bdf02b6d683f567000701d501b3cf9377d3dfa307000501d5019f8bff03000501d501fd86ad0484b8c90296bbf567a4f55cfdf51effa71e938312ccb108b9ff05b5cd02e8d523000601d501c31b83260aa706001a01d501e70101000027cb02000aa926ac098102ecebedefb9b501daf3f58fd5d3498c968fe3d348fbfcaff1f118aedcdacbf115f2dc8bfcfb0ecf9e8393f706d2c7ea94d904b0c5cf98ff029bc2ce86f30198f089fb975089f983c928c0afdcb515ebb8a3f1088ceff8f107a5b6fdf102b792a9fb71000601d201bad7e5fd77eafbed08000501d201a4c9d110bdedbd07feccc304859ce70296f1fb67b8fb5d8ffb1f85a91e938312cfff08bbd105b5cd02e99b2b000601d201cd1b83260aa906001901d20127ca02000606bd01af26b2098102eebffc90c1c301dbf397a3c0f549b6d5cc82f549a6b2b6c0a718bcf1eed6a715ffb9c4918d0ed7ddf5cdb131000701d201b38bc0e9e9029ce7b8cdd50199c8fab49150b8c08f8f28d7f5e6c315f891bea70891cae1a707a9d5d4a702b8c79c8d2f000601d201bbc4aabb78b0d1cb3cb891b51cb582c710000504eb01839f850487c9c10298948d67f58d5dc68d1f97af1e938312dae908c0c705b5cd02eaed23000501d20133eb1b83260aaf07001901d20126f302000601d201d126d4098102f7f1f7cbefbd01e1c4ae93f68b4ba7bda1b48b4b96e4dbfcd9198d94b5e6d916c7cb82adf30f87f2d3bdcf31000701cb01c1c29a899702a48dbf89ab019dc0ccf6ef52c0a8a5f129ddadcabd16c08afed908aca2dbd907c1d8e8d902c0c8a2f32f000601cb01c0abaec57bbbb7b5408eba971d929ab911be8fef14000501cb0194f1bf02adb49b6ac9f364bc891ffdd11e938313989708dcb905b5cd02f4931f000601cb01951b83260ad106001a01cb01c901010000000ad726da098101e2c3d0a7e1ad4bd1fcddd3ad4bc19ae2cb8f199ba9c9f18f16d4a8bac2850f90b2c5f78931000701ce01c4888bda8102a5b2a9d08d019e99bdafe952eeefb1b729f4f3d4cb16cce4998f08b0fdc48f07c5f7bf8f02c1fd95852f000601ce01c197f3837c818d9340b2d1811da2d3af11c7fee914000501ce01979e9903000501ce01868564bc89208fd71e938313a3810e000701ce01f5e502000507fd0135b31b83250ad707001901ce0123870101000022c902000add26e0098101e3c2f2bbcccf4bfcbc99f2cf4bebd0e999c519a9beddfbc516e185f2d6970f98f2b8b0c335000701cb01c6cdfdaaeb02a6d79496ef019ef2ade8e3539db6bcfd2a8cb9ded916d9bdb3c508b5d8acc507ca9695c502c3b287972f000601cb01c284b7c104000901cb01b38ca503000901cb0199caf302adb49b6bc29764bc8920a1dd1e938313adeb16000701cb01f7b702000601cb01d11b83250add06001901cb0122c80200050399010ae526e8098101e4eccad686a74cb590ea9ca74ca498f2828d19bcb0a3b48d16f282bdc6af0fa49cfbd2bb2b000701ce01ca80bfc1a302a8b2f7cac7019fe8eeb4db53dbbff7852aabecc1c116eab4ac8d08bbfc8d8d07cfe9de8d02c5a39faf2f000601ce01c39592e904000901ce01c982ed03000901ce019cdbeb02adb49b6c92af64bc8920b9e51e938313bca316000701ce01f9cf02000501ce0135f91b83250ae507001901ce0121f70101000020cf02000af726fa098101e7eab191c88d4db4cf9efa8d4da3bb85edaf19e6efdfd3af17989ae682e50fbddcd2fee9098eceb5eccd04d1d294b3e102aca1b79eed01a1f3bfdfc954e79599d72af2bedfeb1790bffbaf08ca8cc6af07dcc5e1af02c9c1f5e502ae98d78901c5dae0a374b1dcef3cb891b51dfaadcf10bdedbd08d194e304a3e1f902adb49b6dc6e564bc8920eff71e938313dce10bcea50683e702fec501d2bf6ea136d31b83250af701b5001903960120ce010204002601010e3501090b050a020b0118022a1c2402080e0008160117020101161b1a15010c17030e1402011011000601010803f9011202c201099488e099e706000c02bc010386d8a088cd06000702b601eab4f9d1fb05000602b0016ac6cec89505000502ab0131dcd7eebd05001402a60106b2c3e29b06aedc8a890a000a029c01028fc9ae8305000502970101a3daad9f01a2f8e8b501828efae774f7b2cd74b1dcef52e6ce934ab4dab14a88afbb3cdca89f36c8e4b536a8a2e72bafd3cd26fd90ef26e5f4a51bccefb11a82fefb18e6f3bb18d88fe917b1bda917a3c5e310c7dcb70ef0f8bd0ee889bf0bea8b9563002d01c4013d01001b01c4012bcb010d07020e0e1803040325090101010e05408cbda1b4d10a89268c098115aee9e0bc9b0ce8f2d3bddd05e9eea5f99304a2fbc6bf9f01f8cfb7a8b101959687cbb74e91d39ba923c29a988715a7dcc1d1078ee8dbd1078d9eeb9b02afcdc99b0290ebf68901b694f8dd52e6ce9336c8e4b51bccefb10ef0f8bd07e5e9e303f8d9870290919b64f89b5aef9b1ea5891e938312969f08a1b105b5cd02e0bb01bd95638b32ad1b83210a890a8309830981038101e701a5694d372321150f0b070503011315e5010301c800070101000100
      (by decide) ⟨642, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1153component_22Block21 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1153,1,true⟩,⟨1279,1,true⟩],1999,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      29 1991 0x505d801a502000fcf2bce098109818b90ff9906cdccb790bd0380aeb0aab301e6cf83b38578e6acb99b36f4abbcf520f980be930b808dcc930afdd5bfb13a000601d601d5af99b101fdf0a8c90180819e994386df8724a2aaaf12a4dfdf08c4acd71e000a01d60186b15a94fd2efccf1e86ff1490eb0e000b01d601a101000801d601cf01001a01d601a4010200001b030b131404180c0c0e0202061c1414000514010c050d0c10331b021805070502040e000d0fed010fd32bd209810983b2bc9ff506cfa581c289038190e9b5a701e78a8c86b17985a4e4ef3782b3d0e12181b8ca870b82f6a0870b80bdc3ad37000601a801d6a7b5ad01feb1abe50180a282f54397f5ab24abcfb312a9b7a308c6c4bb1e000a01a801aead5a94fd2f88d31e86ff1495ff0e000a01a801eadd6df504000601a801d301001a01a8019f01000506cd010fdb2bda098109888192e1ad06d2d696a5a10382d5dbcb8f01e8809dad8979c395bc97379ec3f8b92192a8e1ef0b88c7c7ef0b868dcba537000601ab01d897eda501ffb3b29d0180e3ccad43baa1f324be99bb12b2e6ab08caf4831e000901ab019cfea55a94fd2fa0db1e86ff14a0a70f000a01ab01ebd56dfd04000601ab01db01001a01ab019501010000118f02000fe12be00981098bbc93d2b706d59b85efd30383e9b19bbd01e8d8eaaa8b79f1c9fdd537b3d0969b219efcf3dd0b8ce4c5dd0b8aa9d19f40000601af01d9cc979f028094f787018194e3b743d483a924cc918112b9e9d108ce97d91e000901af019dba9f5a94fd2fb2e11e86ff14a8850f000a01af01ecaf6ea704000601af01e101001a01af018e0102000001070081118302000feb2bea098109919ebfe49d06d9b8bfebd10385dfbff6df01e9ecbffab97abef6eae737d6e4c7e921b48991bf0b93ea97bf0b91addb9544000601a501dbf8dd9504000701a501e6df9d03000501a501e3adcb12c5c4bb08d3d3930b000a01a5019e955a94fd2fd0eb1e86ff14b4f70e000b01a501c56eed03000602cb01eb01001a01a5018201020000118102000fed2bec098106daa4e584b7038690dcbc9901ea8a84a48f7aceb380d137dde8d1df21b8a597b90b959ec1b90b92e1dd933a000601a201dcb4eb93028edcfdff0181f791cb49eae89724e8808d12c7f09d08d4df851e000901a6019eb2935a94fd2fd6ed1e86ff14b7c10f000a01a601ede36efb04000502c7010fed02001901a60111800200050589010ff72bf6098106dec29f80b5038886eb97bb01eb9dd9f4bd7b9bdfede33880fd83ad21cdb1b59b0b9ca4939b0b99e5e78931000601a601dee1b189029fa0ea9f01cd97b9cd5fe0a3b512000501a1018ecfbd10e8aff908da9abf0b000901a1019f96895a94fd2ff4f71e86ff14c4b30f000a01a101eef96fc13f871dfd1f0ff70b001a01a101f501000604f801852c84098106e4b8a3adff038adfb2fdd101ececb898977c888586c938b299c8e721eaf5def10ba692b8f10ba3d1f4fb30000601a401b2c7cc8501cecbe3c709000901a401a5c99710f793cb08e1eddd0b000901a401a0a1fb5a94fd309f851e86ff14d6b90f000d01a401a301000601a4018501001a01a401e50101000010db0200108f2c8e098106e8d5dda9fd038cd5c1d8f301ee808de8c57cd5b1f3db38d5adfab5228081fcd30bad988ad30baad5fef13a0006019e01b4d6c48f01cfcccad5090009019e01b5fbc51181dae108e7a9970b000a019e0185f15a94fd30bd8f1e86ff14e3ab0e000c019e0170e93f871dfd1e108f09001a019e01da0102000010d5020010952c940981038de997a9a101eed8dae5c77d83e6b59938eaba9897228cd68ec10bb1b588c10baef284eb340006019501b5f98c9501d099eef7090009019501bfe6c7118885bb08eacced0b0009019501a1c1eb5a94fd30cf951e86ff14eb890f000d019501933f871dfd1d109508001a019501d4010200000010a12ca0098101f089f4dfcb7de0cfb8953994d2d3db22a5feb29d0bb9ef849d0bb7aa90df2b0007019501be9ca101d1b4b7bb080009019501d3bccb1194daef08f194990b000a019501b9df5a94fd30f3a11e86ff14fac50e000d019501e7010006019501a101001a019501c7010005048f0110a32ca2098101f0a7b989a17df08bcdff399bd6ddd122aa9ab8970bbba3ae970bb8de92dd25000601bf01b8f4b4a301d1ce98f109000901bf01d6e0a11196e98d08f2a08b0b000a01bf01cddd5a94fd30f9a31e86ff14fd8f0e000c01bf0171f502000601bf01a301001a01bf01c5010100000d0202130204181c141632010c0000001101010b29121d010128070106060c24000d01c101a72ca6098101f0e2c1dccd7e8f83f9d339a9def1bd22b2d2c48b0bbe8c828b0bbbc696d924000601bb01b9e0e4a701d281dbdd09000901bb01dda7cd119b85c908f4b7ef0b000901bb01a2f5d95a94fd3185a71e86ff1582a30f000d01bb01913f871dfd1c10a708001a01bb01c10101000001090906060c481102220d0105010e000000120604200b0d0a18093b0609010101011028000a01960110a92ca809817e9ec08fbd39b0e2fbb322b6eeca850bbfc0ac850bbcfa98d706ac96f9fd03ba96fca901d29bbd937483a3db3692ccb31ae0cba3119d93e708f5c3e104f686f9028e82fd01a389d75a94fd318ba91e86ff1584ed0bcea50681b302dddd01d1eb729f3f871dfd1b10a909ff09830981038101e701a5694d372321150f0b070503011310bf0101018c00310101000100
      (by decide) ⟨999, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1153component_22Block22 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1153,1,true⟩,⟨1279,1,true⟩],1879,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1153component_22Block21 (.nil))
      27 2182 0x107008112cd02000ed72ad6098112d0c0fec1ff08bbeeffa9d1069aeaffc0d502e9a4ffe39b01d8e2ffeedd71c6929bc333ceb6e9cd1efbedd8fb0aabc9f6fb0aa9a4c8a909a997e88503b998d2a9038ddda2d701bd8ac7ed6cbcacaf5d000901b501bfbd990882e39f07000901b50192d7a95a94fd2c93d71e86ff12f6930c85af12000701b501dc9902000801b501d701001a01b501cc0102000012bd02000ee12ae0098112dd99acb5f908c1d1abbbb7069f88b9bcd302eb9b8ebebd01d9f6d5bf8b7293bf88d533f1cb9b9b1f90f9f6dd0ab2cfc8dd0ab0a8d29f09afc4d0a303bbc5989f038fec9ae101be8baefb6d869ec95e000901b101ca84af08889ed907000901b10193bb9f5a94fd2cb1e11e86ff1383850c8dc912000701b101ddaf02000706f0010ee102001a01b101bc0102000001070081000eed2aec098112ecb6c9f4a508c8c7ad9dcb06a49298d1b702edc2b9df9901dba7efb98f72f0a88bd1349be3d6df1faaa29ab90abb89c4b90ab8e0de9347000601b00192b1aaed01bfa5f7bf6ddef4b50d000901b001d6d9e3088ee68507000a01b001b3935a94fd2cd5ed1e86ff1392c10c97b511000701b001dee302000801b001ed01001a01b001a90101000012a102000ef32af2098112f48598d3bb08cc82ae8ed506a6d7889be902eed68fafc701dc80bcb691739edccd8f34b0eff4c11fb6f6aca70abfa6c2a70abcfce48d46000601ad0193d3f2f301bff39be16e8b9fab0d000901ad01dd84bd089289db07000901ad0194ef8d5a94fd2ce7f31e86ff139a9f0c9cab12000701ad01dfbd02000801ad01f301001a01ad01a00100050bcd010ef92af8098112fbd3e7b2d108cfbdaeffdf06a99bf7e69b02efe9e4fff501dcd989b39373cd918ecd34c5fc92a31fc3cabe950ac3c3c0950ac198ea873d000601ad0194f6baf901c0c0c0836eb7caa10d000501ad01cea2dd0fe3af970895adb103c284fb0f000501ad0195ab875a94fd2cf9f91e86ff13a1fd0ca1a112000701ad01e09702000701ad010ef902001901ad01129701010000000f8b2b8a09811392bfd3d09308d9eeb1d2fd06b0eac6c5b102f3a4e5f0ff01dee2f0aa9974d8aed3873585a0ebc91fe9c6f3df0ad09ab9df0acdecfbf544000601b00198de938b01c2a8ace96fbccb830d000501b501ddc9990ff6afa5089f98b303c49cdf0f000601b501def55a94fd2db08b1e86ff13b9970e000b01b501a501000802e5018b01001a01b501fd01000504be01fb02000f8d2b8c0981139584c39ac508db8287a3ab06b1d6ebde9702f3d682b6b901df80b4d3ef74e7eae8f1358ca4f5bf1fede2f9d90ad1cee3d90acfa0fdf340000601b501c5efcbf30290a9adc501c2c28e9f5ae38f973692ccb318e0ecef0ff8bdc308a0a4a503c4d8d926000501b00196f2f35a94fd2db68d1e86ff13bbe10f000a01b001e2c302000601b001210f8d03001a01b001fa0102000011e502000f9d2b9c098113a9abbfedd508e49fb4a69b06b8b995a4c702f6dfe6e28901e0ecd7a19f75e3cc97c135c4c5c4ef208fc3a9a90adcf1b3a90adac18de346000601d901c9d0bbe301f7c3c0ab7ce7b39b41b088c523ae9bbd11ea99cd08a983b51d000a01d90192e35a94fd2de69d1e86ff13d0b10e000b01d901b301000801d9019d01001a01d901e401020000171a2f06180813050901040101010e000000140b03190118141803370607020201011028000b038b019f2b9e098113abf0afb88708e5b389f6c906b9a5babdad02f79183a7c301e18a9bcaf575f388adab35cbc9cee52093dfafa30adea5dda30adbf58fe13c000601b001ca8cc9e101f7e481f97cf7e5c941b8d3d723b2edff11ecc5af08aa8fa71d000901b00198a6e15a94fd2dec9f1e86ff13d2fb0f000a01b001e4d102000801b0019f01001a01b001e1010005038b01c502000fb52bb4098113c7e5faeaad08f28bb7eac306c2ccd3ce8f02fbaebda3c101e3cf8b95a7779d9e9db93698f6bbf720c293f0e10aede5aae10aebb1a5cb40000601db01cfa1e3cb01fac9d3d37eac8fc342978e9d23e5f9d51286a6e508b6928d1d000a01db0182cb5a94fd2eaeb51e86ff13efa90e000b01db019b01000801db01b501001a01db01c4010200000e0f1801180810140201010b1c0912050101120000000c041a05101506061812180c04090e2a000a05af010fbb2bba098113cfb4c9c9c308f5c6b8dbcd06c591c398c102fcc292f3ef01e4a7d892a977cbd2def736ae82d9d920cee882cf0af282a8cf0aefcdabc53d000601aa01d0d68dc501fbab98bd7edda6cd42b0efd323f3f19b128daa8b08b9b5e31d000901aa019abec55a94fd2ec0bb1e86ff13f7870f000a01aa01e7f502000601aa01200fbb03001a01aa01bd01000502d101b302000fc32bc2098108fa958f9d8506c8c2d7fbd902fe878589d701e59de9b9817889c3b69f36ca9381b120dfd89ab70af7d3d0b70af59db3bd3a000601a701d2c6c5bd01fcad9ef57f9ef08542d39c9b2486bba31296d99308bde5ab1d000a01a7018ebd5a94fd2ed8c31e86ff1481af0e000a01a701e8ed02000801a701c301001a01a701b201000502d1010fc92bc8098108fdd0908e8f06cb87c7c68b02ff9adada8501e5f6b6b68378b7f7f7dd36df9f9f9320ecacaca50afbf0cea50af9b9b9b737000601aa01d3faefb701fd8ee3df7fd0878f42ecfdd12494b2e9129ddcb908c189811d000a01aa01cab75a94fd2eeac91e86ff14898d0e000a01aa01e9c702000801aa01c901001a01aa01ab0101000011a702000fcd2bcc098108fff7bbaeeb06cce091f7d702fffd93e4f901e6b1bf89af78d6f0a3b136eda7b2ff20f4e4b8990afed9a2990afca1bdb306ac96f9fd03d4f38bb301fdcfe6fb7ff0ebeb42fe93f5249dd7ed12a2b3fd08c3a0e504f686f9028e82fd019bf2b35a94fd2ef6cd1e86ff148ea10bcea50681b302dddd01ea836df53f871dfd1f0fcd09ff09830981038101e701a5694d372321150f0b070503011311a6010201ad00330101000100
      (by decide) ⟨939, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1153component_22Block23 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1153,1,true⟩,⟨1279,1,true⟩],1789,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1153component_22Block22 (.nil))
      25 1955 0x508f3010dfd29fc09811dc7e9ccf88311dea5e1aeb50887f9f289bb05f4e1f5e4e702d7fdfbade901ceb1fd9bbf6c8dfec5a13191ffab8f1dbdffcd8909ec97978909e9ffef8308f084bdf703a487dd8302fad6e9fd01b483a7ef67a3a8c53692ccb35f000501bb01e294eb03000d01bb018bd4835a94fd2a84fd1e86ff1284990bcea51200070ff701d1eb02000701bb010dfd02001a01bb01ed0101000013d702000e892a8809811de19aa8dff711edc2feece1088eeff3ebcf05f9ebd4f9cb02daa5a6cec501cfe39795c36ceae7c89d31bc97e6d31dd7a7f0e509f4d192e509f2b7faf708f7d3ee9b03a6f0b0f702fd9bfa8901b59df0b367fbfeb136baecef68000501bb01ed928703000d01bb018ccbf75a94fd2aa9891e86ff1291cd0bcea50685ef02dddd01d3876df531fb1dfd220e8924001a01bb01d60102000013c302000e932a9209811df6adcacbed11fa9bace0db0894d29ffdb505fe898ef5c902dc9bb5a9e701d0f6ece5f16db894b5af31dfac98a11decb48ec709fbd6e4c709f9bc84ed08fe80d6b903a99cf6ed02ffaaf29301b69ed7c168c5f0cb36e1c79518cea2dd0ef7d99d07de8af574000901d1018dafed5a94fd2ac7931e86ff129ebf0bcea5068a9502dddd01d49d1b000801d1019301001a01d101c2010200002305092a060c070201010130061313000807f50113ad02000e9f2a9e09811e8fdea6b3e11289b8ca9f87089bc8a1dfc9068392ee8aad02dec2e0cac301d2a886dff56e94fdb8ab3289c4d3e51e85dcb2a30a8490e0a30a81f490e10985d086dd03ac85cae10381f0829f01b7b9a085699ec6b7379080a963000501b80184aed107e496a707000a01b801a7e15a94fd2aeb9f1e86ff12adfb0bd7b7068fa902dddd01d5d11a000801b8019f01001a01b801ac01020000000ea72aa609811ea0d48ea3d91293cc88c8cf08a096f8a1810686c482edc502e087d2e0ab01d39e9886cd6ed2ee8fd332a5d4fbbd1e96ccca8b0a89e2888b0a87c498d9098adaa6f503adf682d90383c8e2a701b8a0a5dd69d9d4ff37aefbe165000501b8018ce7c907e8c5ef07000901b8018ef7d95a94fd2b83a71e86ff12b8a30bddff0692e102dddd01d6c91b000801b801a701001a01b8019d01000509f8010eb72ab609811ec2bfde83c912a7f3859bdf08a9b4a5a3f1068da6acb3f502e391b78bfb01d58abad3fd6fcecfbea332ddf5caed1eb8acf9db0a9584d7db0a92e4a8c90994eee7a503b1d6f2c90386faa2b701b9eeb18d6acff28f37ecf2d15f000501bc019dd9b907f1a4ff07000901bc019097c95a94fd2bb3b71e86ff12ccf30beb8f0699d102dddd01d8b91b000801bc01b701001901bc0113810101000001070081000ec52ac409811ee08df3e7bb12b9d592a4bd08b1bdfcd6b306939cb0e1bf02e5e9fef29101d6d998f7d770baf4d789338f9290a71ed5f1a3b10a9ef2fdb10a9cd0b6bb099de0dfcf03b4fbd4bb0389f5cac501bba2db876bb7abcd38a38ad36a000501e601acbd8b07f8f89d07000a01e601a3bb5a94fd2bddc51e86ff12def90bf6cd069fd314000501e6018b01000801e601c501001a01e601e901010000030a010713307818140202020d05031400051401090a02060315091e1c021b170b020b021011000b01e201cb2aca09811eece6a1dbb512c1a3e183d308b4f8fdc7bd0695e1a0abf102e6fdd4c2bf01d7b1e5f4d970e9a998c733a49eae891ee2c5b59f0aa38ffb9f0aa0ecbcb509a1c8b7e103b6affeb5038b9892cb01bbefffa96be3d6c35a000901e201b2e7e507fc9bf307000901e20191dfb55a94fd2befcb1e86ff12e6d70bfbc306a29d02dddd01dae51b000801e201cb01001a01e201df01010000060404194c5a1a3a08010b101100061201140108015703031517010c0a02010e000c03c201cf2ace09811ef5a195d3b112c6adc098b708b7a0a8e8990697b9eaddbd02e7e08dcdb301d7eceec8857188a1c49b33b2a6c1f51eeafdc1930aa5f8cf930aa3d4c0b109a48dc7ed03b7a89ab1038c84c2cf01bca3c2956c819de75a000901e001b784a107feb3d707000a01e00187b15a94fd2bfbcf1e86ff12ebeb0bfee706a3f914000501e001a101000801e001cf01001a01e001d901010000150202300a1c07011a1803090c12000501e0010720030d31042a0c040806010c0d000b01e201d12ad009811ef9becfcfaf12c8f2afe2e908b8b3feb8c70698a68ff6a302e891aa92ed01d88ab2f1db7197ddda8533b9aacbeb1eef99c78d0aa7acf98d0aa588c2af09a5b08ff303b7e4a8af038cbadad101bcbda3cb6c9081b95a000901dc01b992bf07ffbfc907000a01dc019baf5a94fd2c81d11e86ff12eeb50c80b906a4e714000501dc01bf01000601dc01220ed103001a01dc01d5010100001008070518082e280218110205010e000000010103021108305a0f0f123104020e26000a01b9010ed52ad4098112cdfc8ef7cd08badba9d9a30699fedaa7ef02e8f3e39de101d8c5bbc58771b6d685d933c7b2dfd71ef7d1d3810aaa95cd810aa7f0c6ab09a7f59fff03b8dcc4ab038da78ad501bcf0e6b76cadc8dd3692ccb318cea2dd0fbdaefb0881d7ad03c284fb028e82fd0192c3ab5a94fd2c8dd51e86ff12f3c90c83dd0681b302dddd01dbfb6df53f871dfd210ed509ff09830981038101e701a5694d372321150f0b070503011312cf010101af00290101000100
      (by decide) ⟨894, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1153component_22Block24 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1153,1,true⟩,⟨1279,1,true⟩],1671,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1153component_22Block23 (.nil))
      28 2003 0x107008115cd02000d9d299c09811bfce3eeb8e310e4bbf5bbd50bfecfafaacf07d0c9e3f89b05cc93fcbec702c5c3a1a88901c3a8adcb9f66a7b6adc12ec0bbceef1bf3bdafa909a8c7b9a909a6bf8fe351000601e4018dc2bde301d781f2ab09000501e401e4f6c51edbd9bd0fbeb7cd0b000e01e40194e351a48327e49d08001701e4019d01001a01e401cc010200000b13130518240506190b0d03080c0101100000001301040f0c0b0d181304013c07010302102a000a139a010da129a009811c859ee2b0df10e9c5d4d0b90c829fbcb9bb07d2f18f98f705cdecc6f09302c6a5dab2fd01c3e3b69ecb66c6aed9952ecec3e2db1bfbf5bb9d09abb08d9d09a9a793df49000701cf01bad9df01d7c2f5c708000501cf01f68ce91ee4fec10fc38f910b000e01cf01bcdf51a48327f0a108001701cf01a101001a01cf01c101000509890102120618145e17010630020a0d0e0e0008038001bd02000da329a209811c89bc9cacdd10ec8ac49aeb0c8487c380f107d484e4e9a505ced8ec88f902c6d6f6f8b701c480fac8a166d5eaeeff2ed5c7ecd11c8091c19709ace4b79709aadb95dd4c000601b3018ef6e7dd01d7e3b7957483a3db38fed7fb1ee9d1830fc5baf319000d01b30184d0dd51a48327f6a309001702ff01a301001a01b301bc0102000015a302000dad29ac09811c9ecfbe98d310f8e2f28ee507d9e790fb8b05d2f6a684f702c8cd85d3d901c594d098cf67a397dc912ef8dc9e9f1c959ddef909b3ea88f909b1df9fd306ac96f9fd0391a3add301d985ff9b7483a3db39a9cfd51f80edcd0fd195dd6b000d01cc0185b4d351a4832894ad09001501cc01200dad03001a01cc01a2010200001a1608100c0f04330d0306010c12000801ca018502000db929b809811cb8809a80c71188808fcd9107e0dd92dd9f05d8808599db02caf4b0f4b501c6c5ea92d3688080df8d2fa2f4d9e31caec682d509bca484d509ba97abc708c4edacab03948c81c702eca4b9b901ad97b7c363acece15e001a01ca01acc751a48328b8b908001701ca01b901001a01ca018401020000063c0c06070b2b1701190a1000070d8201158102000dbb29ba09811cbc9dd3fcc5118ac4ff97c307e1f0e8adcd05d8ecaab2c102cba5cdb9ef01c6e3aebca9688fbcf4f72fa9f8e3d91cb2e288cf09bdd8aecf09bbcbadc508c68ff4b10394c88fc502ecdad1bb01adb198f963bbd0b35f001901b80186c0c551a48328bebb09001701b801bb01001901b801158002000505e201e902000dc529c409811cd1b0f5e8bb11979dad8bbd07e7d394bfb305dd89e4aebf02cd9bdc959101c7f7848cd768dce9e2892fcd8d95a71cc7eea6b109c4de80b109c2cfb7bb08ccbcdccf0396f4d5bb02eee9c9c501aeb280876485c2cd5e001a01b901a4bb51a48328dcc508001701b901c501001a01b901e8010203000801b901cd29cc09811ce2a6ddd8b311a1b0ebb58507eca1eb80eb05e0baf991d702cee0ceaaf901c8ed95b3af699adab9b12fe99dbcff1cd8debe9909caafa89909c89fbfb308d1c6fce70398e58db302f0c2a9cd01af9985df64c0d1955a001901b90187f4b351a48328f4cd09001701b901cd01001a01b901d50101000001070081000dd329d209811ceeff8bccad11a8ffba949b07efdcebf1f505e2ffe8dc8902cff4a3fba701c9c5e2b0b169c98efaef2ffea9dae11ce5b2d08709cecca68709ccbbc5ad08d5aed4f9039a99b7ad02f1e4f1d301afe6aa8164ecfc8b65001a01b801b0ad51a4832986d308001701b801d301001a01b801c70101000014bb02000dd929d809811cfbd7b9c0a711b0ce88f3b107f397ece2ff05e5c4d8a6bb02d187f9cbd501ca9eafadb369f7c3bcad3093b5f8c31cf286e1f509d2e9a3f509d0d7cba708d996ad8b039bcde1a702f387b9d901b0b3cea36599a78164001901b80188eca751a4832998d909001701b801d901001a01b801ba01000501b801ad02000ddf29de09811d88afe7b4a111b89cd7d2c707f6d2edd48905e889c7f0ed02d29bcf9c8301caf6fcaab56aa5f7fdeb30a8c296a51cfedaf3e309d786a1e309d4f3d1a108dcfe859d039d828ba102f4aa81df01b180f2c565c5d1f75e001901b80189a8a151a48329aadf09001701b801df01001a01b801ac01020000148702000df129f009811daeb8f1908f11cf88c3f089088183f0a7a705efd896d08302d5d6d08d8d01cd80e3a1bb6bb195c2a530e7e6efcb1da4d7a9ad09e3dd9bad09e1c7e38f08e8b58dd303a19f898f02f891d9f101b2e8dfab66cad2d964001901b8018adc8f51a48329e0f109001501bb01210df103001901bb0114860102000013fb02000df729f609811dbb919f848911d6d792cf9f0884bef198b105f29d869ab502d6eaa5ddbb01cdd9b09ebd6bdfca83e330fcf38dad1db1abbb9b09e7fa999b09e5e3e98908ec9ce5e503a2d3b38902f9b4a1f701b3b683cd66f6fdcf65001a01b80198895a94fd29f2f708001a01b801f701001a01b801fa01020000000dfb29fa09811dc3cc92fc8511dbe0f1e4830886e69cb98d05f3f5d0cc8102d7ccdee8af01ce94b8f1e96bfec2afb7318afba1991db9e3c78f09eae2ed8f09e8cbed8508eee1f5f103a3cbcf8502faa0d1fb01b3e9c6b96794c4f33692ccb318cea2dd0ee294eb07de8af503c284fb028e82fd018bc0855a94fd29fefb1e86ff1284990bcea50681b302dddd01d1eb6df531fb1dfd220dfb09ff09830981038101e701a5694d372321150f0b070503011313f1010101bb00350101000100
      (by decide) ⟨835, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1153component_22Block25 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1153,1,true⟩,⟨1279,1,true⟩],1585,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1153component_22Block24 (.nil))
      26 2145 0x13181818060f022c050506010b020e000a0caf0117f902000cbd28bc09811ab1de8ff9c30fead289c8f50ba7ccf4c6af079999d5e6fb05a3c68398a703e2c4a6ece502b388c7a2a902a1c2cac1a301b89eddfaff60c0ee95e12beef7f2cf1aa8fb91c908e4f7dbc908e2feb0c302f6fd9ec302d284e8bd01cae9a58b66a293fb3692ccb31cfce0dd74001101be01d5c351a48325c3bd16c28b0b000701be019bdd02000901be01230cbd03001a01be01f801000501be01eb02000cc128c009811aba9983f1bf0fefdbe8ddd90bab9d81d59b079bc18187d705a59ecdc9f303e3df80c78902b3eb80ad9d01b8d9e6ceab60dfe6c1b52bfd8086bb1ab1b39dbd08e7e0afbd08e5e6b4bf02f7f5babf02d2f198c101cbaaa8a766c2f8d765000501be018685e103001001be017cfdbf51a48325cfc116c9a70c000701be019ce102000b01be01c101001a01be01ea010005098701d502000cc728c609811ac6f1b1e5b90ff7aab7bcef0bb0d595abbd079efc81f8e105a7e3bd94a503e5c7878ebf02b4fed5fdcb01b9b2b3cbad618e9b82f32c928ca49d1abe87afab08ebfdadab08ea82bab902f9a9e4b902d493e0c701cc8bed9166f48fe165000501d50193fda703001101d501b9b951a48325e1c716d4910b000801d501a701000b01d501c701001a01d501d4010005068d0103020810111f13110c06120e0505011010000b07d501c928c809811acb8eebe1b70ff9efa787a10bb2bd9bf2f307a08fd7c98f05a8cfe2ad8b03e694b3fbd102b5aff2c38501b9cff7f583619dd798dd2c9990ae931ac2a3b5a508edb1d7a508ebb6bcb702f9e5f2b702d4c9f8c901ccacaedf6784c28f61000501bf0198cfe903001101bf01cdb751a48325e7c916d7df0b000701bf019ee902000b01bf01c901001a01bf01cd010008098501000ccd28cc09811ad3c9dfd9b30ffef9869c850bb68da981df07a2b782e9eb05aaa8acded703e7af8dd5f502b692abcdf901ba8b80c8af61bccfc4b12ca798c1ff1acadbc19908f09aab9908ee9ec0b302fade8eb302d5b6a8cd01ccedb1fb67a5a6eb3692ccb31da1f4ed0ee294eb6f000c01bb017df5b351a48325f3cd16defb0c000701bb019fed02000b01bb01cd01001a01bb01bf010006069001d328d209811ae0a28dcdad1086c7d4fb9b0bbbc5bcd88107a5f283daf505aced9ca98903e997949dab02b7a6819ea701bae3cdc5b161eb8485ef2cbca4dfe11ad7afd38708f4b7a98708f2bac6ad02fc92b8ad02d6d8f0d301cdcef6e567d6bdf536a79aab1dafecb30ee7e4a36d000d01be01b1ad51a4832685d316e9e50b000801be01b301000b01be01d301001a01be01ab0101000017a502000cd528d409811ae4bfc7c9ab10898cc4c5cd0bbdadc39fb707a785d9aba305add9c1c1ef03e9e4c18abd02b7d79de3e101bb8191ef8761fac09bd92cc3a8e9d71adbcbd98108f5ebd38108f3eec8ab02fccec6ab02d78f88d501cdefb8b367e6f0a336afe5bd1db4bef50eea908577000c01bc017ec5ab51a483268bd516edb30c000701bc01a1f502000901bc01220cd503001a01bc01a401000807d901179102000cdb28da09811af197f5bda51090db93a4e30bc2e5d6f5d907aac0da9cad05b09eb18ca102b8eaf3b48f01bbd9deec8962a8f4dd972cd8b587b91ae89feaef08fa88d0ef08f88acea502fe82f0a502d8b1d0db01ced0fd9d689887ad36c9c6f31dc2b6bb0ef193ab6c000d01db0181a551a483269ddb16f89d0b000701db01a3bb02000b01db01db01001901db01179001020000170614050b1d1443050d0a0000001306020828160230170a050703010e23000a07bb010ce528e409811b86ab97a99b109db3c198dd0bcbedf7dae707b0a386ae9305b4bbeb889f02bae1828fb101bcedb4bcb762f6a1caa92cfbc9b9871afdac88d109818ea2d108ff8ed89b49000601b50180afb69b01cff3c5a368ea839336f4becd1dd9d3850efcee9519000c01b5017fe59b51a48326bbe5178aa30c000701b601a68502000b01b601e501001a01b601ef01010000000cf928f809811bb0d1db818710b6e49d80d10bddfeb9a58307bbe7ded1df05bcf6df809b02becd9fc5f501bf94dfdd936490fba4cd2dc1f29ca31ba7c4c495098f99c695098d96ec874f000601bd018588c28701d2b8d5af09000501bd01caae811e888c990f94a3e90b000e01bd01ad8751a48326f7f917aeaf0b000701bd01ab9902000b01bd01f901001a01bd01b10101030007038c01a102000cff28fe09811bbdaa88f58110beb2ebdfe70be3b6ccfba507bfa2dfc2e905bfbbcecacd02bfe0f596a301bfedacda9564bfafe68b2dd6feba851bb498d6830993b6c4830991b2f2814c000601cf0186bcec8101d39a9a9909000501cf01e48fb71e9683df0f9ba78f0b000d01cf0181e98151a4832789ff17b9990c000701cf01acdf02000a01cf010cff02001a01cf01a0010200001b121a0718131d120602040f03010e14000702fb01169502000d83298209811bc5e4fcecfd10c3bccaf4cb0be786da8a9107c1ca8ae3c505c19498fc9902c0c3aea19701c0a8b5adc164dea891df2de586cdf11bbcd0e1f709969f97f709949af5fd4d000701bd01b587fd01d3db9db508000501bd01f5a5db1e9fa8e30f9ffed30b000e01bd0190fd51a48327968317c0b50b000701bd01ade302000b01bd018301001a01bd01940102000001070081168f02000d85298409811bca82b6e8fb10c681babefd0be8eee0d1c707c2dde0b3f305c280be94ff02c0f4cae6d101c0c5f9d79764ede4a7c92dec8ad7e71bc0ece7f10997d3c1f10995cef7fb06ac96f9fd0387f195fb01d3fbdf837483a3db37fdf0ed1ea3fba50fa2aab507de8af503c284fb028e82fd0182a4fb51a483279c8517c4830bcea50681b303aea501d1eb6df531fb1dfd210d8509ff09830981038101e701a5694d372321150f0b0705030113168e010201c0002f0101000100
      (by decide) ⟨792, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1153component_22Block26 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1153,1,true⟩,⟨1279,1,true⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1153component_22Block25 (.nil))
      25 2638 0x1000601da0119959caf8e8d0f8cdde988bb0ae4c381f3e106eec1f5c9d518000601c20103cc96aba6cb06000601bc0102948db3caad06000601b6017dc0a38ac305000501b1013ac8d4d1db05001401ac0107c78fcfd90500050bde014901a201270bf303001a038001b3010005038001bfd58daaa70bf327f2098105849fa382e902a4eba798c701afd9fdf5915c84bbee8f29eae183c1198cedb5a708b0e7cba708aef9e78d02e5cd998d02c2afeff301c1b6a9c561c3ccd549000501de01d3b5ad03000901de0197f2bf028e82fd76f28d51a48323e4f315bcc513000701de01a0b902000601de01bf1dfd1d0bf306001a038001990103000008021424050118202a0a0406020113000b0c89010601cb0119a69296fe850f96f1a7b2830aebe39c91b906f390cc8b8d18000601b30103cecbdedb9306000601ad010295c785d0a506000601a7017e94d481cb05006201a2012401001b01a2011a8d010d9d024bf2b6c4fa8f0bfb27fa09810587d0b7e68102a6b099aeaf01b0d08f9be95cc2acc5b72a86f1ab99199dddcd8f08b6b8f38f08b4c9ef8502e7bdd18502c488cffb01c2b8affd6285968d5000050ed101e88302000a0bb0019adae7028e82fd77c28551a48323fcfb15cafd13000701cb01a2d102000501cb013be71dfd1d0bfb07001901cb010d86010300000007000601d00119bfc2f2e5f90fa68ec4f0af0af6d3c3bdfd06fa86cdeda1058cda96fae503d29bebe9ff24000601ac010297ddc0d99906000601a6017f939db49705000501a1013bab8ddccf05005d019c01250c8703001a038001d5010cf9024cbec8d8b1eb0c872886098102a8d7c4cf8b01b281a995ed5d9f95c8b32ab189e6dd19b785f0eb08bef2eeeb08bd81faf902eaa6a4f902c6cde08701d9b0c9af7483a3db3692ccb31f86f89951000901e4019ef7a303000501e401b9f951a48324a18715e0d10b000701e401a5f502000601e401a31dfd1c0c8706001a038001ea010300002101021206180b0d1402230f031613000806a20119bb020004000601d00119cc9ba0d9f30faddd93cfc50afc8bd7949f06fdc1cedeab058f9f86c59703d483f2b1b524000601ac010298e8de9dd306000601a6017fd2c28dbd05000501a1013bc8d286a505005d019c01250c8d03001a03a201ba010ce5024ce4d1e28dd90c8d288c098102a9eb9a9fb901b2d9f692ef5dcdca89f12ac69684bf19c3da82d908c38fecd908c19e80f302ebdacef302c7f0a88d01c4dcfebb6398dbab49000503a201e7a6c7030009028601a185c1028e82fd78f5f351a48324b38d15ebbb130007028601a7c7020006028601c11dfd1c0c8d06001a03a201dd0104000000060006028b0119d4d694d1ef0fb2e6f2e4a90affdbe4a38b06ffe8f9ff870590f7d0f6e303d59ecc8bd924000601e7010299c5c7a0cf06000601e1017ffcdac98105000501dc013bdcaaa28905001401d70107da9688b305000503bb010a01cd010603bb01dae4f3a904000501c3010703bb01a3c08b018cf0eef508000503bb01b9c08759d3baf949eae89748f6fbe341dfab9d13000503bb018bead9030032019c01320c9103001a03c301a9010cd5024cfe82bdf5cd0c912890098102aacdd3aaad01b394fee69b5decc2b5c52ad49e98ab19cc928ecd08c5f8c0cd08c48684ef02ecd2eaef02c8dcd89101c59e81d763b9c08749000503ce01f193d303000902a701a2b9d503000502a7019def51a48324bf9115f2d70b000702a701a8d302000602a701d51dfd1c0c9106001a03ce01d4010300001b091107301810060202060c02030e14000a03e4010602a50119e1aec2c5e90fbab5c1c3bf0b8593f7f9ad0783a3faf0910593bcc0c19503d786d2d38f02abe1a8fadb029ad0e4e58930000601f5010180bbffa2a706000501ef013bf9eecbdf05001401ea0107ddfde0c505000506dc010a01e0010606dc01dbd18cbf04000501d6010606dc019cf0e4ad018db6c4d37483a3db63ead79159ffe5ef15000506dc019b849541ffeceb07000506dc01a5cc8f2f9296f126d6b6c90b003201a7013401001b01a701198f0107040203011d0410040506010f040602051112054da48bc7d1bb0c972896098101b3edcbe39d5e9af6f7832ae9aab68d19d8e6a0bb08ca95bebb08c8a28ae902ee8794e902c9ffa09701c5ffc6c163ead7913692ccb31dfff7a55d000901fa01a4c7f3028e82fd79d9e951a48324d19715fdc113000701fa01aaa502000501fa013cf31dfd1b0c9707001a038a01c701030000160b0807173106111908050505020e0000000e0801190927050e01010317270402010301122a000a09cf010601d10119f2a4aab5e10fc4c8ffed870b8cb49297850787f2d1b1c90596edd5a4ad03d9bc8687d702ada69b90c3029c8ab6eb8101b4e3dd89f5018190b099af3c00050195013ca19f83a705005d019001250c9f03001a03c301ed010cbd024dd6ecffa1a30c9f289e09815ed8e7ceab2b85badde519e9d6b8a308cfe6e6a308cdf292e102eff7cce102cbd8809f01c781ccf964aca0c93d000503be0193d1bd03000902b301a7b09b03000502b301a9e151a48324e99f168bf90b000702b301acbd02000502b3013d9b1dfd1a0c9f07001a03be01b6010300000a0804021d13480c0507020c070413000f05890106029c0119fadf9eaddd0fc9d2df81eb0b90849fa5f1078a99fcd2a50598c69fd5f903dad6dfe1fb02ae88d49bb7029ce79fedfd01b59ee5dda10181bac8d4f35ef7dff9ff3cb4f79f8b46001401d60107e5cd90e906ac96f9fd0a000a01cc01028edcfdff01dda9beeb0a000501c20101a2b7e599019e8bacf1018ec1f08f7483a3db64cd85a55ad8bbdb49eae89749e394f942c0f0873692ccb334d98efb2fc0d08526d6b6c921c4acb71fcf88fd3f0032018b01360ca303001a02d601dd010caf024df09ddb89970ca328a209812b93c2f1d119f28ec49708d2cfba9708d0da96dd02f0efe8dd02ccc4b0a301c7c2d09564cd85a538000501cb019dbec903000901cb01a8e4af028e82fd7ad1dd51a48324f5a316939513000701cb01adc902000901cb01190ca303001901cb010cae010304000701df010cab28aa09811a8bd5869dd50fd3e69dabb30b97a4b9c3c9078ee8d393dd059bf7b4b99103dd8c9396c302afcdc6b19f029ea0f1f3f501b694f783f901828ef9cbfb5fb5d0d1a72bafd399a91a82fedbff08d8a0e1ff08d6aa9ed502f2e0a0d502ce9d90ab01c8c4d6cd658ecedd6e000501e301b198e103000901e301abccd703000501e301a1d551a483258dab16a1cd0b000701e301978b02000b01e301ab01001a01e301bd010100000c06020c0c1845031305020c08030e14000509010107008104000501c9010caf28ae09811a948ffa95d10fd8effcc0970b9af4c6d2b507918ffeb4b9059dcffeeadd03dea6ecf0e702b0afffbc93029efddaf6f101b6cfffd7a50182b99287bf5fd4c8fcfb2bbddbad951a8bb6e7f308db89b5f308d992a2d102f3d8bcd102cf89c0af01c985d9e965afb3b93692ccb31ebb85ed0ee294eb07de8af504ad80eb028e82fd7bc9d151a4832599af16a8e90bcea50681b303988f01d1eb6df531fb1dfd240caf09ff09830981038101e701a5694d372321150f0b070503011318ad010101c400290101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1153component_22Block27 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1153,1,true⟩,⟨1279,1,true⟩],1453,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1153component_22Block26 (.nil))
      19 2985 0x1dc9020004000601d401188195c29ad306000601ce010aa5899cafff06000c01c80103b78389bad506000601c2010287b585d6b306000601bc0177ddf6f8dd05000501b70137f08cebc505006101b201260bad03001a03ff01c8010eed024883c0c6cff90bad27ac09810eb3f3a7dce506c691c0cd8b04e6d18d9ef70297b0c099d901a7d0a6c2cf57e781f29127f4d2a89f17f997e4f907ffc08ef907fddda1d348000601d401d595afd301ccd9cfe50183e7da81449deff71f81f8d912cdfbcf09dfd9911e0005048801b2e18771b6d366b7872292ad1e86ff14be9b12000702cd018da702000602cd01e11dfd200bad06001a048801e40100051df6010602e101188dedf08ecd0ebbc1f6bbfb0aaac1b086a112000c02cf0103b8eb90828b06000602c9010288c0a39aed06000602c301789d9bd28305000502be01388dd1959b05001402b901079ebdce9905000a02b40102b4e9efb30500050498010602aa01b9a5f6850400060dde0192e8dda1040005029b017483a3db5db78195549cefeb49eae89744c1f8a93de1fcd73692ccb330f89f8b2c8f8ff526d6b6c91f92ab871daec5ed1c89cff91abca39318cea2dd179aa0df12d7e6d110ec96af0ee294eb0dacb7830c848ffd0ac68ef109e4eccf08e9b6b107de8af5069da29b05cedc6b00050d860104b9bd8104002501bb014401001b01bb011d9f01020403060e07090c043019071e021001100548a9c9d0abe70bb327b2098106c9ccc1be9504e995fce9a90298c495ea8701a8a8f3bfd15895b6b3cf2889dec6811885ebf6e70883dd8ce70881f9a7cd52000601e901d6c9d9cd01cdc5e8fb0184adafdf44c1f8a91f92ab8712d7e6d109e4eccf1e000501e901b4839971f2cd66ed9922a4b31e86ff14c98512000701e9018ef902000501e90138ff1dfd1f0bb307001a039501cf0103000007021303012902101610181911000609c00101070081040005038e010601d40118a79ecbf6c10ecadf93faa70ab5b1d7b2e512000c01c20103bcbb9d90f706000601bc01028ad6dea3e106000601b601799be584cf05000501b10138c8d9e8c705006101ac01260bbf03001a039401d3010eb70248f5dbe3e3c30bbf27be098106d0c2c3a0a904ee9fdbfe8d029aebc18ae301a9da8db9d558f29fb6cb28b3f781c5189f949ac3088c9788c3088ab1b3c142000601e801d9b2adc104000601e80185b8db9b458a898d1fb38fe312ebbcd509ef93cb14000501e801b6c7bd72eac167d9bd22c8bf1e86ff14ded912000701e801929d02000601e801bb1dfd1f0bbf06001a039401a90103000004020f202d0404132005080301010e14000706a9011c97020004000601d40118bcb1ede2b70ed7b7c1eea10abeb9f897f312000c01c20103bfbdfdb2d106000601bc01028cbee4eb9706000601b6017a85a299b905000501b10138f9f6ae8105006101ac01260bc903001a03830196010e930249b595c9a7a50bc927c8098106d6a4efb28f04f2bd95fa8b029ce1cfe68501aaede38a8359bfcca3dd28d78bb39318b4a0b8a508939cdaa50891b5bdb742000601d701dbdef3b704000701d701848cf303000901d701fbef8309f7dedd07000501d701b8d5db73ceb768b3db22e6c91e86ff14f0df12000701d70194fb02000601d701ed1dfd1f0bc906001a0383018b010400001c8b020009000601d90118c0cfa7deb50ed9fcb1b8d30ac0a1fedfa912000c01c70103c08baa9fe306000601c101028ced99acd506000601bb017a9aaeb79b05000501b6013983e2bbf305001401b10107addcaee105004d01ac012701001b01ac011c8a010e890249c1edf79b9f0bcb27ca098106d7b8c582bd04f3a9bb92f1029d92ecabbf01ab8ba7b3d959cf88b9c728de8fbd8918b8bcbe9f0894d1849f0892e9bf4200070ef401dc9b81b5040006028301959deea949eae89726d6b6c912ff92d909f9bac7140006029b018be173e2b568c5e122eccb1e86ff14f4ad110007029b0195c1020005029b0139f71dfd1f0bcb070019029b010e8501040000081e0a18061210020501181804090a02100000001802010633120622141205140c27000a06d1010601f60118c98a9bd6b10edf8690cdb70ac3f28bee9512000c01e40103c1a683fa8706000601de01028dca82afd106000601d8017ac4c6f2df05000501d3013997bad7d705001401ce0107b0a1beed050005039f010a01c4010509cf010501bf0101bced8cc905000609cf0195d1b1950186f2bfeb09003d01ab012d0bcf03001a038601f3010dfb0249db9ed383930bcf27ce098106d9dff0a39904f58285c4bd029df5a5b6b301abc6b0878559ee80e59b28ec97d0f518c0f4ca930897b9d8930895d1c3b102dd939db102bae0bfcf01d1bedeb77483a3db3ef9d9c31fdeebb31195c6fb08ff8ce565000501db01b9f7ed748ab168e9ed22f8cf1e86ff14fbc912000701db0196cd02000601db018b1dfd1f0bcf06001a038601f901000506b001e9020003000601dd0118cda7d5d2af0ee1cb8097e90ac5da92b5cb12000c01cb0103c1f3b0e79906000601c501028df8b6f18f06000601bf017ad9d390c105000501ba0139a1a6e5c905001401b50107b1c486f305000506b0014c01ab01280bd103001a03aa01e8010df70249e7f780f78d0bd127d0098106daf3c5f3c704f5eeaadda3029ea6c1fbed01abe3f4b0db59fdbcfb8528f39bdaeb18c590d08d0898ee828d089785c5af02ddcfabaf02bb96d7d101d1e2e6e951000501ff0184c4dd1fe4a6ed1198c1a50980d2fb0f000501ff01baadf3749eaf68fbf322fed11e86ff14ff9712000701ff01979302000601ff01951dfd1f0bd106001a03aa01f4010400000a1c1801170101a00a020a020206010e15000516011113181106010c1a0a15020118050f051011000c09ce010601d30118d5e2c9caab0ee6d4dfaccd0ac9aa9fc4b712000c01c10103c38e8ac1bd06000601bb01028ed59ff48b06000601b5017b83ebcc8505000501b00139b4ff81ad05006001ab01260bd503001a03a701d1010df1024a81a7dcdf810bd527d4098106dd9af194a304f7c6f58eef029f88fb86e101ac9efd84875a9cb5a6d92981a3eed718cdc8dc81089bd6d6810899edc9ab02dec7c7ab02bc8387d501d2aaf7cd51000503a7019a9b911fef9de1119eb5f90983dfa70f000501fc01bb99ff74c6ab699fff238ad51e86ff1586b312000701fc01989f02000601fc01a91dfd1f0bd506001a03a701e8010300001bb1020009000601fe0118e2baf7bea50eeea3ae8be30acee2b39ad912000c01ec0103c4f69188f306000601e601028fe0bdb8c506000601e0017bc390a5ab05000501db0139d2c3ab8305001401d60107b7f0ef9105000503a7010a01cc010503a7010501c70101beb0969d05000603a70196ebf9d90187fdeba77483a3db5ffef0ad56c4b8d315003901ab012f01001b01ab011bb0010dd9024aa7b0e6baef0bdb27da098106e0d5f285ad04fa8be4d9a102a09cd0d78f01acf7ca81895acae9e8972996b08cb918da9cedef089ff3d3ef089e89cfa502dffbf1a502bda5cfdb01d39790e352000503a501badcdf1fffd08f11a7a4f70988b1e90f0005028001bcbc917582a569d691239cdb1e86ff15919d12000702800199f10200050280013ac71dfd1f0bdb07001a03a501d8010400001af1020009000602820118fbebd3a6990efdc0cbca8f0ad9d2dac79d06e7cbf3e7c118000601ea0103c8c69e97df06000601e4010291f6f8c1b906000601de017cc1d9d7f705000501d9013a8dcbfeaf05001401d40107bfc09fb505000a01cf0102bfeadfe7028edcfdff0a000501c50101bff39ff101a2b7e599019886c29d01898996e37483a3db60e19ec1579d8ebf49eae89724003901a5013001001b01a5011af0010db9024af3c2f9f2cb0be727e6098104ff95c3ee8502a2c3fbf7eb01aea8e3fb8d5ba7d2eb9329c0c8c7fd18f3c591cb08a8adcfcb08a6c1db9906ac96f9fd02e2e4c59901d4efc38f7483a3db3ffbdffb20a0b4eb11b982f30991d6ed04f686f902bf80b575fa996ac2b523c0e71e86ff15a6f10bcea50681b3039d9501d1eb6df53b831dfd1e0be709ff09830981038101e701a5694d372321150f0b07050301130db8010401a900230101000100
      (by decide) ⟨726, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1153component_22Block28 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1153,1,true⟩,⟨1279,1,true⟩],1383,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1153component_22Block27 (.nil))
      23 2814 0xe020404010302182a06090e160201180e0b1213000906d40120ef020004000601d301178efaa5878906000601cd0109f48feba7cd06000c01c70103a6daceb7ef06000701c101fdcffbeea905000601bb0173a4acd58705000501b60135e6a5f4bf05006001b101260af703001a039001ee0110bf0245aceeef959b0af726f609810defafe3849f06a6feb8d3b104cfe5a181b5028cffbdc6bb01a1b2f1ddbd54c5a9a4e326b6e49cad1787a2c49b07d9bba29b07d7e0ec8902c8beb68902a8909ef701c58bed9f57000501df019ceccb1deeb3bb1093c0c308bafd9d04a287ad02a7ade56d9b8962cfe520eff71e86ff13dce126000601df0102fec503000501df0136d31b83200af707001a039001b701000811a0012097020004000601dd0117a48dc6f2ff06000601d70109fd988c8cdb06000c01d10103a9ddaed9c906000701cb01ffb882b5df05000601c501748de9e9f105000501c0013697c2b9f905001401bb0106feddc58305000503cd014c01b1012801001b01b101209601108f0245eca8d4d8fd0b81278009810dfc8890f89906ace0e4e59704d482dafdb3028ef5cca1dd01a2c6c7adeb5592d691f526d9f8cdfb179caee1fd07e0c0f3fd07dee4f5ff02caeafbff02aa9f978101c6c097997483a3db3bd384cd1e89dcdd10a2a49508c2dc8b04a5fafb02a9bc836dfeff63aa83218e811e86ff13eee70183000702b90181a302000602b901851dfd200b8106001902b901108b010400000d1a182f120205120604090106050e0000000b012b110c54110e010429071825000914f601042b03070611011602300806040402011011000c14de010601fa0117c1dbdcd6f106000601f4010a89f0ba80d506000c01ee0103adfae8d5c706000601e8010281fcf2809106000601e20175a1bfba9f05000501dd0136dcb79b9705001401d8010787cfbdad05000503a9010a01ce010503a9010501c90101b4dcd98905000703a9019983d501818badab08000503a9018ff6d903003901b1012e0b8f03001a03b501a3010fd30246c5939684d30b8f278e09810e8dea9e80f706b4eabc97d904d9f8dfaafd0291ce9487f301a495a5d1c555fefbaadb278b9593b517b9f38bd307eaaf99d307e8d183f102ce8fddf102ad9abf8f01c8bcd1f757000503b5019ef3831eaffcf310b6fcbb08cdc7a504abb6b502acb6ad6f8af164a8ad21b88f1e86ff148889260007028401858d020006028401cb1dfd200b8f06001a03b501d1010300001f85020009000602860117ca96d0ceed0600060280010a8dc0c78fc106000c01fa0103af95c2afeb06000601f4010282d9db838d06000601ee0175cbd7f5e305000501e90136f08fb6fb05001401e401078a94cdb905000503b5010a01da010503b5010501d50101b59ddca505000703b501ccc6c10181b9e6bf08000503b501b0dbb552b0b5cb07000503b50181cbc903003901b1013101001b01b1011f84010fc30246dec3f1ecc70b93279209810e92f3fd95db06b791e7b8b504dbd1a9dcc90292b0cd92e701a4d0aea4f1569df3d6af27999da7a117c2ab97c707ed97edc707ebb987ed02cf87f9ed02ae86ef9301c984e2db58000503c101b4c9b71ebaf3e710bcf18f08d0d3d104acfea102ada2b96fb2ed64ccb921c4931e86ff148fa526000802900199010006029001df1dfd200b9306001a03c101c2010400001ef5020009000602920117ceb48acaeb060006028c010a8fa8cdd6f706000c02860103afe2ef9cfd0600060280010283888fc4cb06000601fa0175e0e493c505000501f50136f9fbc4ed05001401f001078bb795bf05000509f4010a01e6010509f4010501e10101b5be9df305000609f4018fe6a7f70181d183897483a3db5bc18de352bf999d15000509f4018dceaf3cbfb4d13692ccb32ff7b7fd2b9b818313003501b101340b9503001a03b001f4010fbb0246eb9c9fe0c10b95279409810e95b8ece08d06b8a5bd88e304dcbdcef5af0292e1e9d8a101a4edf2cec756adafec9927a0a1b19717c6c79dc107eecc97c107eced89eb02cfc487eb02aebd879501c9a8eb8d57000501ff01bfb4d11ec0afa110bfebb908d299e704ade29702add8bf6fc6eb64debf21ca951e86ff1492f326000701ff0186df02000601ff01e91dfd200b9506001a03b001ba010400006e05012a12100c1d1f021401011200070aa8010d0518181812010d091f0a0804030e000c0a94011ed7020004000601d30117d6eefec2e706000601cd010a92f8dae5e306000c01c70103b0fdc8f7a106000601c1010283e4f8c7c706000601bb01768afccf8905000501b601378dd3e0d105006001b101260b9903001a038601d6010fb5024784ccfbc8b50b99279809810e9ac2cbf4f106bacce8a9bf04de9699a6fb0293c4a2e39501a5a8fba1f356cca897ed27aea9c58317ceffa9b507f1b4ebb507efd58de702d0bca3e702afa9b79901c9f0fbf157000501d501d58b851ecba69510c5e08d08d5a69304afaa8302aec4cb6feee76582cb21d6991e86ff149a8f26000701d50187eb02000501d50137fd1dfd200b9907001a038601ab01040000010700811eab02000d000601d30117e3c7acb6e106000601cd010a98b0eebc8506000c01c70103b2e5cfbed706000601c1010284f0968c8106000601bb0176caa1a8af05000501b60137ab988aa705006001b1012601001b01b1011eaa010f9d0247aad685a4a30b9f279e09810ea2919ad48706be87e99ac904e0db88f1ad0294d7f8b3c301a681c89ef556fadcd9ab27c3b5e2e517dbd3bba307f5d1e9a307f3f193e102d1f0cde102b0cbff9f01cadd95877483a3db3cf5ccd31edbd8c310cecf8b08d9f8d504b1d5e502afe6dd70aae165b8dd21e89f1e86ff14a4f90183000702950189bd0200060295019b1dfd200b9f0600190295010f950104000000070006029a0117f4bd94a6d90600060294010a9fd188d9dd06000c028e0103b59b82f39f0600060288010286a9e891f9060006028201779ed29fb705000501fd0137d2c8c1ef05001401f8010796ee9df5050005048c010a01ee0105048c010501e90101b7e2ecb101a2b7e5990191ce94dd0183a284a37483a3db5cd4d38153c499ff49eae89743f9e7c53da0f9bb3692ccb330c4dc9f2be0d6e126d6b6c91ef1c6ab1d8fd0f944003101b101360ba703001a03d501f1010ef90247ddb7bcf48b0ba727a609810eaca4d8fdcf06c2d6bfdc8104e48c9dd4c502969ceac9ab01a6f7d9c5cd57b8cdb0d327dfc68abd17ecc3d38b07fba3918b07f9c19bd902d3e185d902b2a4dfa701cbedb6cf7483a3db3da0f9bb1ef1c6ab10dab8b308e091ad04b4e5bd02b1bef570fad96680f52280a71e86ff14b3b10182000702a4018bd502000602a401c31dfd200ba706001a03d601f8010300000604040215030c0c1818100804140d090201120000002620020810051316022d03030e08290008160106121901140e0e182703060f09010e0f000c0399010601e30117fcf8889ed506000601dd010aa3a195e8c906000c01d70103b6b5dccdc306000601d101028786d194f506000601cb0177c8eadafb05000501c60137e6a0ddd305001401c1010799b3ae8105000a01bc0102b3918fab028edcfdff0a004301b2012901001b01b2011dd5010eed0247f6e898dbff0bab27aa09810eb1aeb892b306c4fdeafcdd04e5e4e886910296ffa3d49f01a7b2e298f957d7c5dca727edce9ea917f4fbdeff07fe8be4ff07fca99fd506ac96f9fd02d4d9a1d501ccb5c7b30183d0bdb74491ed911efcbd9f12cad7f909ddfda704f686f902b2ab8171a2d566a581228cab1e86ff14bacd0bcea50681b3038ce101d1eb6df538d71dfd200bab09ff09830981038101e701a5694d372321150f0b07050301130eea010301b600230101000100
      (by decide) ⟨691, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1153component_22Block29 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1153,1,true⟩,⟨1279,1,true⟩],1307,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1153component_22Block28 (.nil))
      17 2427 0x9090201014a0e07020a032002021801100000001400070afa0100000029d7020007001201e20109a0ddbdd29906000c01dc01038af4bf9bb306000701d601ecf98caa8505000601d0016bd9f9fbeb05000501cb0132a1b8f5c305001401c60106bdfaead10500050794010a01bc01050794014201b7012901001b01b70129d60114ef0240e58eafbfaf0a9b269a098115ccafbabfe50cfacfd6a6a305f1f5d5e2ed04a8eff28ce101fba79ccbcf0196e4aae0c94efdd9b8d723f3a8d3f915c598b2af0798d498af07978890e502b2f1b2e50294d3ce9b01b890eba353d98ded37aaa99f1bf384cf0f8bc5b707f3e1a903fe92f90293f7d16683e55c91d11edb9b1e86ff12b6dd08b09305b5cd02e5b101920006028701871b83210a9b06001a03be01eb01040000020402010147012d030f090c010504031016000603d0010401030119090f0c23010b0d1606151010000e17d1011201d80109abcde4fedd06000c01d201038ec4ccaa9f06000701cc01ef8fc7b2f905000601c6016cd8c3aeb705000501c10132dcc1c8ef05001401bc0106c5ca9af505004c01b7012701001b01b70128970114930241b1a0c2f78b0aa726a6098115e5e096a7d90d89ecf3e4cf05f8ebd7c58104adf9d1a1c501fdcec7ecab019895c4dacd4fdac2bbd3249dc18fbd15dec0d68b07a18e948b079fc09cd902b5da86d9029798dea701b9e99dcf54bbbc8137ebacbb1c93e9ab0f9da3b307fd86ad0482eabd0296bbf566fbd95cfdf51effa71e86ff12ccb108b9ff05b5cd02e8d50192000602e601c31b83210aa706001902e601148b010300000e07030213051505162c020b18100e000000190307020c0821071824030303042600081601060a040508240319180a240205140e000d07ac011202a90109adb5ebc69306000c02a301038f91f997b1060007029d01efbdfbf4b70500060297016cedcfcc9905000502920132e6add6e1050014028d0106c6ece2fb05000507ac010a0283010507ac010501fe0101a7e2c6ff05000607ac0184f79b9377eafbed7483a3db54cbeeaf4ca194d149eae8973e84b7ab37f697d53692ccb32ca7deb127f8fecf26d6b6c91c99a4e51acb85b719b5dc9b18cea2dd17fbe5c9179aa0df48003101b7013a0aa903001a038901f90113fd0241bdf8f0eb850aa926a8098115e9fdd0a3d70d8cb1e3af8105f9ffad95af04aee5f6baab01fdffe4b1e50198b38984a34fe9fed1bd24a4c599b315e2dcdc8507a2c2be8507a0f49ed702b69694d70297cef6a901ba8da68154cbeeaf37f697d51c99a4e50fa09ddd07feccc30483ceb30296f1fb678fd75d8ffb1f85a91e86ff12cfff08bbd105b5cd02e99b0191000601d201cd1b83210aa906001a038901fc0103000001070081000a001201d30109b2edff9cb506000c01cd010390f9ffdee706000701c701f0c999b8f105000601c1016dacf4a5bf05000501bc013383f280b705006001b7012601001b01b70127a10113d90241e481fac6f30aaf26ae098115f6d5fe97d10d9480b28e9705fdbaae86b904b1aae684dd01ff93ba829301998bd681a55098b392fb24b9d1b79515efb0edf307a6dfbbf307a590a4d102b7cabed10298f1beaf01baf9bf977483a3db3896d9a31ca9d7930fa98cdb08839f850485fa950298948d67cbd15dc68d1f97af1e86ff12dae908c0c705b5cd02eaed0192000502c00133eb1b83210aaf07001902c00113d0010300003e07031701090f020e06020b0d180e0a0e0b121900051801181602170a0a05061210080c0904100f00071601010301020d1627160a10062901010e0f000c0cd7010601fd0116becad7d3af06000601f70109d1d6eedacb06000c01f101039b9cfa9e9906000701eb01f6de96928f05000601e5017093c49fc105000501e00134ab9fecc905001401db0106e0a083f305000503ac010a01d101028edcfdff05000501cc0101acece79701a2b7e5990188fab7cb7bbbb7b57483a3db5793ddc74ec8ddb91f003901b1012f0ad103001a038c01ef0111f90243bbe086fa8d0ad126d009810dbf939afee9069188dddcc704bfdbdeaaa30285d89f9eed019d81dfc5db529fb2868525b196dfeb16b78dd38d07bed9858d07bd84c6af02bfc8acaf02a08ad6d101bfdecde957000501db01cef7dd1d86c9ed0fdbaca5089dc7fb04939ceb029faaf36a9faf5ff8f31ffdd11e86ff13989726000701db01f49301bd95638b35951b83200ad10e001a038c01f70103000023ad020009000601dd0116cba385c7a906000601d70109d78f82b0ed06000c01d101039d8580e5cf06000701cb01f7e9b3d6c905000601c50170d2e8f8e705000501c00134c8e4969f05001401bb0106e487dc8506ac96f9fd0a004c01b1012801001b01b10123ac0111db0243e1e990d5fb0ad726d609810dc6e1e9ddff0694c3decdd104c2a0cdf4d50286ebf4ef9b019ddaacc2dd52cde6c7c325c6a2fdcd16c3e1e4fb07c2f682fb07c1a0cca902c0fcd6a902a1ad9ed701c0cae6ff7483a3db39efb9ab1d96fc9b0fe49ba308a29abd0495c8cd02a0cd856adba960af85208fd71e86ff13a3810183000701e901f5e502000601e901b31b83200ad706001a039a01d60104000008591008010b030a1803090802030e14000906880122ed020004000601d30116d7fbb3bba306000601cd0109dcc796878f06000c01c701039eed87ad8506000701c101f8f4d19b8305000601bb0171928dd28d05000501b60134e6a8bff505006001b101260add03001a02ff01ec0111bd024487f29ab1e90add26dc09810dceb0b8bd950697fedfbedb04c4e5bdbf870287ffcabfc9019eb2f9bfdf52fc9b898125dbaf9baf16d0b5f6e907c79380e907c5bcd2a302c2b180a302a2cfe6dd01c1b7809557000501ce018ffaf91da7aec90fed8aa108a6ecff0497f4af02a1ef976b97a360e59720a1dd1e86ff13adeb26000701ce01f7b702000601ce01d11b83200add06001a02ff01b6010400000006000601d30116e8f19bab9b06000601cd0109e3e7b0a4e706000c01c70103a1a2bae1cd06000701c101faaea3a0fb05000601bb0171e6bec99505000501b601358dd8f7bd05006001b1012601001b01b101229901119b0244bad3d281d10ae526e409810dd8c3f6e6dd069ccdb6809304c896d2a29f0289c4bcd5b1019fa98ae6b753ba8be0a925f7bfc38716e1a68ed107cce4a8d107cb8cda9b02c4a1b89b02a4a8c6e501c2c7a1dd7483a3db3abba7e11dbd9cb10ff8f3c908ad85d7049b848702a3c7af6be79b61adaf20b9e51e86ff13bca30bcea50681b302f9cf01d1eb6df535f91b83200ae509ff09830981038101e701a5694d372321150f0b0705030113118c010301b5001d0101000100
      (by decide) ⟨653, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1153component_22Block30 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1153,1,true⟩,⟨1279,1,true⟩],1291,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1153component_22Block29 (.nil))
      15 1504 0xe0404012d01020314020c022727040f000b03e4012bf3020004001201d30109929d8996e906000c01cd01038689d8b2a306000701c701ea85e89e9505000601c1016ab1988ddb05000501bc0131d2d886b305006001b701260a8b03001a04c301f2011683023fffcbc09fdf0a8b268a098115aac3eadff50ce6a8d9d39305e8d8a8dffd04a28dc8c6b101f89db89fff0194f88893994e81f88a8723bb8884c915a3b882df078db1c8df078be880f502af90c2f50291a28e8b01b5f0a89352d5fafd36d3cfcf1bc7a8ff0ef3f2e707e7aff903f7f3c90290c7a164e3f55b81a11eab8b1e86ff1299ed08a38305b5cd02e18101910006038c01b71b83210a8b06001a04d201f9010400000f040401011404270801140202021402180c08051400000009030201090909100419181818190e2c00072c0114060504190a2f0d18022209050d000708ff01081d0e080119181105020e0a12040e001104d5011202c0010997d59ced8b06000c02ba010387f1def9d906000702b401eb9185e2cf05000602ae016af0bce78105000502a90131f09cb08905001402a40106b7ce82b305000504dc010a029a010504dc010502950101a4dcb3d705000704dc01c28a8b75d4a4f507000504dc018792874aefe8f949eae8973cf495e336f4919d13000504dc01c0d8d9279c8ca707000504dc01d7dbad1a8d9bcf18facdd318cea2dd17c487b1179aa0df10ce9d9b0efce1e50ee294eb23002d01c6013c01001b01c6012b83010d05020206171a01060901160a050101100540a5d4c9fbcd0a912690098115b79c98d3ef0cedf7a8b2a905ec93a9d18704a4d2b890e301f9b18df0ad0195d0d5909b4eb0accbc523d094a2ab15b08c94cd0791cec6cd07908486ef02b0c4ecef0292c4d69101b6dcc1a95387928736f4919d1bd7dbad0efce1e507ec82bb03fa9fab0291e9b3659fef5bb7b31ebd911e86ff12a4d708a7f905b5cd02e2d301a1000602fa01d51b83210a9106001a04b101c101030000040203010301181a2409010b0d16021915000704b101020b0b021305018b020201141c08050108031213000516011e03010130190a0e090f16090d020e000816010308051601270604141a020e160a0201100012001007b5012abd0200040012029501099ba5a9fbf706000c028f0103898cb8d3fd060007028901ebedeee5cb0500060283016b9ad5a2c505000501fe013283f4cbed05001401f90106ba9392bf0500050495010a01ef01028edcfdff05000501ea0101a59db6f301a2b7e5990182f5ccf77682de897483a3db53a7f6e34b8db09d49eae8973d8c9baf3789e7d13692ccb32bd1eefd27abca8326d6b6c93b003501b701350a9503001a03dd01bc01159f0240bf85a5e3c10a952694098115bfd78ccbeb0cf38187c78d05eebad4f1e304a6ab82c2af01fa93c6fba101968bdde3c74ecfa4f79923de9cb69715b8c4a0c10794b79ac10792ec8aeb02b1bd88eb0293b1869501b7a4d28d53a7f6e33789e7d11be2d2a10f82d6b907ef8ee703fbe7970292d5bf65c7eb5bdbbf1ec9951e86ff12abf308ab9d05b5cd02e3df0191000602a601e91b83210a9506001a03dd019e01040000100434150e030a090f16020b010109031016000514010405154b18471202292202020d0a0e0006140126150b02090f0a040a18301602010e0f000509010107008104000d0399011201dd01099d8db0c3ad06000c01d7010389d9e5c18f06000701d101ec9ca3a78905000601cb016bafe1c0a705000501c601328de0d9df05001401c10106bbb5dac506ac96f9fd0a004c01b7012801001b01b7012a990115930240cbddd3d7bb0a972696098115c3f4c6c7e90cf5c5f791bf05efceaac29104a797a7db9501fac4e3c0db0196a9a28d9d4edee18d8323e5a0c08d15bce0a6bb0795ebc4bb0794a08ce902b1f996e90293e79e9701b7c8dabf53b8a9913794d2eb1be88ddb0f85d0e307f0d4fd03fccb8d02938bc565dbe95bedc51ecf971e86ff12afc108acef05b5cd02e4a501bd95638b32f31b83210a9709ff09830981038101e701a5694d372321150f0b0705030113158c010301bb000f0101000100
      (by decide) ⟨645, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1153component_22Block31 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1153,1,true⟩,⟨1279,2,true⟩],1973,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      35 281 0x11c70200052f01c10235070b170b030f08011c080a01020e0511bf0205100404290209282b11010209010e0504000011b52a00051d01af0214070702170a0f0606371d190c0511ad1200052101a90100053501a7021f01300406120e071b13050212010301100511a51600053901a3020d05040c2f1e013c02010b010c050200001199150005060191020100001185021405121e120718181804010f04010e0511830203000011832000050601f70100050601e90100050601dd0100050601d70100050601cb0100050601c90201000010c5020103191a010f09071018140504090b01100502000010c30204071429181813040117011701010e0510c1021d02191c17090d0201210f0b020205051005044600430101000100
      (by decide) ⟨986, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1153component_22Block32 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1153,1,true⟩,⟨1279,2,true⟩],1801,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1153component_22Block31 (.nil))
      35 277 0x13d90200050601c70100051d01b1021c151a01300f0918050d05020c0513ad0203000013a10201000013851e0005019401ed02351012080119100a02080c010c0512eb1200057701e302080d0204012a061008070f0218160f0405010101141700051801dd02120a04280416021601010612180d0b1100071801d9021a1008300e080e0c1703080301030701101300051401d3020d0307230c161d03172604080c0502000012cf020f050429032e0119180311050c0512cd2600051f01bf0100051f01ad021a30101605030101320d010403020e0512ab0203000012a31a000506019b0201000012810700050601ff0100050601e70201000011e5021e20140409220b11010202090b010e05021900450101000100
      (by decide) ⟨900, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1153component_22Block33 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1153,1,true⟩,⟨1279,2,true⟩],1657,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1153component_22Block32 (.nil))
      35 368 0x16b70201000016a50212011703041008291f260a010c0516a31900051b0199020e0404110913010430131d0d00056d01100516950203000016930204040b02091c2f1918020a0505010101100516911f00051b01d1021d170804140414110318041e02040c01100515cf1600053701c7021208020b0d141c1502101d04020703010a02120502000015c1021c0c061a0711140417011714050d05020401120515bd3200051f01a702010000158902100306063e1705180b0c0c0204080e05158502030000158502062a147e180c0907050908030c0515813100052301ed0100054f01d9021309040418040c07011818080f0118020c0b120514d71800051701cb022d27041015040101340f06010c0514c91200051501bf0212184d05230b0606020d0a0514bd0203000014b102010000148b1c00051b01ff0208012f012609010709090a0513fd0203000013f50201000013f102100b1118080c1c18130305010d080e0513ef02033100450101000100
      (by decide) ⟨828, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1153component_22Block34 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1153,1,true⟩,⟨1279,2,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1153component_22Block33 (.nil))
      36 386 0x1a9302190d0f18180414120b05020a02010e051a8f1500052101dd0100052101c10201040109210702165e18022f0109030d100519bb0203000019af0201000019950220011104065010160205070209020e0519913500055f01f30213021e0301030214781a1a020c09100005028b0118e3021604112a0c011812080c030304010e0518e1027007190f08011818060e03010b0d050d0601120518df0205000018c302120701090f46020e0a15051501010e0518c10203000018b302120c020202181301040c2e0707180217100518b10221050b0134140b0d0d0109020c0518af0205000017ff0212044a070506030d0e18030905060101100517fb018c00052701f10100050601db0100053a01d302180c160d052504022a07050d03010201100517cf1600051901c502011e061101060d160718180c0c010e0517c30203000017b11a00050601a902010000179502070c10210e061c120501180212050e0517930203000016f5020231120f13052b0302020b0803010e05023200470101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1153component_22Block35 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1153,1,true⟩,⟨1279,2,true⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1153component_22Block34 (.nil))
      36 2742 0xb812780098101e884b7a580834dbda8c6ee834dac92b7808119e9e2ecfa8117a48dc6f2ff0fbfbba7e2e72c000701cb01d482dafdb302acc395c5a301a2c6c7adeb5592d691f52af7a7d385179caee1fd08cb87f78107e0c0f3fd02caeafbff2f000611be01c6c0979904000501cb0187fccd1e89dcdd10b0dc9508caa48b04a5fafb02abc4836dfeff63ec81218e811e86ff13eee726000701cb0181a302000601cb01851dfd250b8106001901cb0120a102000601cb018f278e098101eaabc581b2ad4e9fedd1a4ad4e8ec1d5e68f1a8acf9b8c8f17c1dbdcd6f10fd395f6d4892a000701cb01d9f8dfaafd02afc1b1818d01a495a5d1c555fefbaadb2badf4dbcb17b9f38bd308d5fddf8f07eaaf99d302ce8fddf102ad9abf8f01c8bcd1f739000501cb019ef3831eaffcf310b6fcbb08cdc7a504abb6b502acb6ad6f8af164a8ad21b88f1e86ff14888926000701cb01858d02000601cb01cb1dfd250b8f06001a01cb01ad01020005138601932792098101eaffedc0aeb94ebc81afd8b94eaacf95ba931a9480bac89317ca96d0ceed0fd8e6d6aba52a000701ce01dbd1a9dcc902b0aecb929901a4d0aea4f1569df3d6af2bbdc1cbdf17c2ab97c708d98d8f9307ed97edc702cf87f9ed02ae86ef9301c984e2db39000501ce01b4c9b71ebaf3e710bcf18f08d0d3d104acfea102ada2b96fb2ed64ccb921c4931e86ff148fa526000801ce019901000601ce01df1dfd250b9306001901ce011f8d010100001eff02000b952794098101ebaa81dfecbf4eca8b9ef2bf4eb8d5f5a4951a98d98aa69517ceb48acaeb0fdbcf8696f335000701ce01dcbdcef5af02b0e5989adf01a4edf2cec756adafec992bc5a883e917c6c79dc108dad4e79507eecc97c102cfc487eb02aebd879501c9a8eb8d39000501ce01bfb4d11ec0afa110bfebb908d299e704ade29702add8bf6fc6eb64debf21ca951e86ff1492f326000701ce0186df02000601ce01e91dfd250b9506001a01ce01fe010200001ee102000b992798098101ebfeaa9ee8cb4ee69efda6cb4ed4e3b4f8991aa28aa9e29917d6eefec2e70fe19fe5ee8f34000701cb01de9699a6fb02b1d2b2abeb01a5a8fba1f356cca897ed2bd4f4f3fd17ceffa9b508dde4979907f1b4ebb502d0bca3e702afa9b79901c9f0fbf139000501cb01d58b851ecba69510c5e08d08d5a69304afaa8302aec4cb6feee76582cb21d6991e86ff149a8f26000701cb0187eb02000501cb0137fd1dfd250b9907001a01cb01e001000607f7019f279e098101ecfce6fda2dd4f90bccaf4dd4efef7d4b69f1ab09498fc9f17e3c7acb6e10fe9d8f5b0f92a000701ce01e0db88f1ad02b2f699c5bd01a681c89ef556fadcd9ab2beca89c9b17dbd3bba308e2bb9f9f07f5d1e9a302d1f0cde102b0cbff9f01cadd95877483a3db3cf5ccd31edbd8c310cecf8b08d9f8d504b1d5e502afe6dd70aae165b8dd21e89f1e86ff14a4f964000701ce0189bd02000601ce019b1dfd250b9f06001901ce011eb3010100001dfb02000ba727a6098101eea5b7fb9af54fc8e487dcf54fb792d3dea71ac2f6d7f4a717f4bd94a6d90ff4fab4dfb10987ace1eaa504e48c9dd4c502b4d0cde7d501a6f7d9c5cd57b8cdb0d32c8bc1fcc317ecc3d38b08e8d9ffa707fba3918b02d3e185d902b2a4dfa701cbedb6cf7483a3db3da0f9bb1ef1c6ab10dab8b308e091ad04b4e5bd02b1bef570fad96680f52280a71e86ff14b3b101a0000701ca018bd502000601ca01c31dfd250ba706001a01ca01fa01000501ca01df02000bab27aa098101eef9e0ba97814fe4f7e691814fd3a093b2ab1acca7f7b0ab17fcf8889ed50ffacb94b6cd07a0b9b7eaa334000701ca01a3e6959a8b05000c01ca01edce9ea904000601ca01ebe9afab04000601ca01d4d9a1d501ccb5c7b30183d0bdb74491ed911efcbd9f12cad7f909ddfda71e000601ca01ab8171a2d566a581228cab1e86ff14bacd11000701ca018ce102000601ca01d71dfd240bab06001a01ca01de01000501ca01d102000bad27ac098101efa3f4d9d5874ff381d5ab874fe1a6f39cad1ad180c78ead188195c29ad30ffdb3c4a29b07a1dd9f83f534000701ca01a499d2f2cd05000b01ca0127f4d2a89f05000601ca01edb187ad04000601ca01d595afd301ccd9cfe50183e7da81449deff71f81f8d912cdfbcf09dfd9911e000501ca01b2e18771b6d366b7872292ad1e86ff14be9b12000701ca018da702000601ca01e11dfd240bad06001a01ca01d0010200001da902000bb327b2098101f0a2b1b88f99509d9fa2f999508bbb92dab31adf8ab6a8b3188dedf08ecd1085ecd3e58507a5c8d4d0eb3a000701c701a5b48bfc9305000c01c70189dec68104000601c701f2888fb304000601c701d6c9d9cd01cdc5e8fb0184adafdf44c1f8a91f92ab8712d7e6d109e4eccf1e000501c701b4839971f2cd66ed9922a4b31e86ff14c98512000701c7018ef902000501c70138ff1dfd240bb307001901c7011da802000604db01bf27be098101f29faaf583bd50f1dabe95bd50dfe3d1d6bf1afb9e94dcbf18a79ecbf6c11096def2ead907ad9fbfead730000701ca01a7e8fe8f9f05000c01ca01b3f781c504000501ca0108fbb69fbf05000604db01d9b2adc1028edcfdff0185b8db9b458a898d1fb38fe312ebbcd509ef93cb1e000501ca01b6c7bd72eac167d9bd22c8bf1e86ff14ded912000701ca01929d02000601ca01bb1dfd240bbf06001a01ca01db010100001c9f02000bc927c8098101f3f29092b9db51b88bea97db51a685b0e8c91b92d9a3b2c918bcb1ede2b710a4e8e284df07b3d2c3eaf13a000701ca01a9eab2c9e905000c01ca01d78bb39304000601ca01839cd7c907acb9e6db02dbdef3b70e000701ca01848cf303000901ca01fbef8309f7dedd07000501ca01b8d5db73ceb768b3db22e6c91e86ff14f0df12000701ca0194fb02000601ca01ed1dfd240bc906001a01ca019e010200001c9302000bcb27ca098101f49ca4b1f7e151c695d9b1e151b48c90d2cb1b97b1f390cb18c0cfa7deb510a7d191f0ad07b4f6ab84c33a000701c701aa9df0a2ab05000c01c701de8fbd8904000601c70184e4afcb07addcaee102dc9b81b502aca7ef8101959deea949eae89726d6b6c912ff92d909f9bac728000601c7018be173e2b568c5e122eccb1e86ff14f4ad11000701c70195c102000501c70139f71dfd240bcb07001901c7011c9201020000000bcf27ce098101f4f0ccf0f3ed51e2a9b7e5ed51d099d0a6cf1ba0e392cccf18c98a9bd6b110ada1f1c7c907b7bdf9b7e738000701cd01ab84ebd3af05000b01cd0128ec97d0f505000601cd0187f3dfcf04000601cd01dd939db101d1bedeb709000501cd013ef9d9c31fdeebb31195c6fb08ff8ce510000501cd01b9f7ed748ab168e9ed22f8cf1e86ff14fbc912000701cd0196cd02000601cd018b1dfd240bcf06001a01cd01fb01000501cd01ef01000501d9010bd527d4098101f5ef89cfadff528cc785b3ff51faadefe4d51baeed81e6d518d5e2c9caab10b5db818ab307bba9af84dd049d83e9b1cd02ac9fa4dcf50193c6ee99954da58f878b2981a3eed7158a8fdf83098ccae7d506ac96f9fd02dec7c7ab01d2aaf7cd0180da9da53f9a9b911fef9de1119eb5f90983dfa704f686f902bb99ff74c6ab699fff238ad51e86ff1586b30bcea50681b303989f01d1eb6df53aa91dfd240bd509ff09830981038101e701a5694d372321150f0b07050301131bd9010100001bb701c800050601f7020100001abb02010900450101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1153component_22Block36 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1153,1,true⟩,⟨1279,2,false⟩],1281,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1153component_22Block35 (.nil))
      29 2878 0xa832682098102e0928ea98d8f01d3a4bbe5bb8946c6bae9858946b6e9a1e98317c293cdd7831599ce82effd0e8e8be1e7b506b4f9db80bb049edcb3e3990291d39eaae9019481f6ecc14dc487b2df278bf2868f1592c7eaf707e8e3ce830787e0a0f702ada08afd69000601d501b4e086cb5294b1c536a8a2e71bb1bb970ee889bf07e197a103f4e3f1028eef896493fd5ab9891e93831e86ff128bb5089cbb05b5cd02dee938000601d5018f1b83260a8306001901d5012da3010100002cad02000a892688098102e1e4f3c6c3ad01d4a2f8c3f59b46f0d8b6d39b46e0fdc1a78917d09dbcf18915a6a6b0e3f70e96c4f1aa9f06b8e590cdb104a1a1a3adcb0292f785c4bb0194dac3e9c34df2bbf49d27a3a5aead159f9bfce507edbad689078bfd9ee502aed4b4f772000701d201cc9fe152c5c8cf36c8e4b51bc1edc50ef0f8bd07e5e9e303f78fd30290919b64cff75aef9b1ea5891e86ff12969f08a1b105b5cd02e0bb37000601d201ad1b83260a8906001a01d201ac01000604fc018b268a098102e2ab95a5d5b701d4cd8ce3b3a146fee2a5eda146ef84a1918b17d4f68ccf8b15aac3eadff50e99ada195ed06ba88f7e78304a28dc8c6b10293add2cd810194f88893994e81f88a8727ab8be6b715a3b882df07ef82ae8b078db1c8df02af90c2f567000601d501b5f0a89352d5fafd36d3cfcf1bc7a8ff0ef3f2e707e7aff903f7f3c90290c7a164e3f55b81a11eab8b1e86ff1299ed08a38305b5cd02e18138000601d501b71b83260a8b06001901d5012c85010100002b9702000a912690098102e3fdfac38bd501d5cbc9c1edb347a8fff3bbb3479998c0cf9117e2fffbe99115b79c98d3ef0ea1e6b0d8d706bdf4adb3f904a4d2b890e30294d1b9e6d30195d0d5909b4eb0accbc527c2bf8ed515b08c94cd07f3d9b6910791cec6cd02b0c4ecef72000601d501b6dcc1a95387928736f4919d1bd7dbad0efce1e507ec82bb03fa9fab0291e9b3659fef5bb7b31ebd911e86ff12a4d708a7f905b5cd02e2d338000601d501d51b83260a9106001901d5012b96010200002acf02000a952694098102e58abe81afe901d69ff280e9bf47c593d1efbf47b5a680a39517ecb19ba59515bfd78ccbeb0ea7b790aff306c0bbfbe79d04a6ab82c2af0295bed3f7df01968bdde3c74ecfa4f79927d28bfee915b8c4a0c107f6e8e6950794b79ac102b1bd88eb72000701d201a4d28d53a7f6e33789e7d11be2d2a10f82d6b907ef8ee703fbe7970292d5bf65c7eb5bdbbf1ec9951e86ff12abf308ab9d05b5cd02e3df37000601d201e91b83260a9506001a01d201ce01000609f201972696098102e5d0dfe0c1f301d6ca86a0a7c547d39dc189c547c3ace08d9717f189eb839715c3f4c6c7e90eaa9fc09bc106c1dfe380ef04a797a7db950295f5a180a50196a9a28d9d4edee18d8327d9f2b6f315bce0a6bb07f8b0be970795ebc4bb02b1f996e967000601d201b7c8dabf53b8a9913794d2eb1be88ddb0f85d0e307f0d4fd03fccb8d02938bc565dbe95bedc51ecf971e86ff12afc108acef05b5cd02e4a538000501d20132f31b83260a9707001901d2012aab02000601d2019b269a098102e6dda39ee68701d79eaedfa3d147efb19fbdd147dfba9fe19b17fabb8abf9b15ccafbabfe50eaff09ff2dd06c4a7b1b49304a8eff28ce10296e2bb91b10196e4aae0c94efdd9b8d727e9bfa78715c598b2af07fbbfee9b0798d498af02b2f1b2e567000601d201b890eba353d98ded37aaa99f1bf384cf0f8bc5b707f3e1a903fe92f90293f7d16683e55c91d11edb9b1e86ff12b6dd08b09305b5cd02e5b138000601d201871b83260a9b06001901d20129e702000601d201a726a6098102ea82edd9d2c301d99ba89c97f548c3ecbad9f548b3e2dedda71896cee8f3a715e5e096a7d90ec0e2bef8b106cbfe9ccdff04adf9d1a1c50299aa89c4d5019895c4dacd4fdac2bbd32898a5f7c315dec0d68b0884edfea707a18e948b02b5da86d967000601d201b9e99dcf77d3dfa308000501d20193e9ab03000501d201fd86ad0482eabd0296bbf566fbd95cfdf51effa71e86ff12ccb108b9ff05b5cd02e8d523000601d201c31b83260aa706001a01d201a701000609ee01a926a8098102eac98fb8e4cd01d9c5bcbbd5fb48d1f6a9f3fb48c1e9bec7a9189ba7b8d1a915e9fdd0a3d70ec3caeee3ff06cda283e7d104aee5f6baab0299e0d6cd9b0198b38984a34fe9fed1bd28a08cafcd15e2dcdc850886b5d6a907a2c2be8502b69694d767000701d5018da68177eafbed07000501d50199a4e510b0dc9507feccc30483ceb30296f1fb678fd75d8ffb1f85a91e86ff12cfff08bbd105b5cd02e99b2b000601d501cd1b83260aa906001901d50128890101000027b102000aaf26ae098102ec9bf4d69aeb01dac3f99a908d48fc93f7c28d48ebfdde85af18a9b1a7ebaf15f6d5fe97d10ecc83fea6e93c000701d501b1aae684dd029b84bde6ed01998bd681a55098b392fb28b7bfd7eb15efb0edf3088b8cdeaf07a6dfbbf302b7cabed12f000601d501baf9bf9778b0d1cb3c87fccd1ca9d79310000504f501839f850485fa950298948d67cbd15dc68d1f97af1e86ff12dae908c0c705b5cd02eaed23000501d50133eb1b83260aaf07001901d50127b00102000023fd02000ad126d0098102f5c6b2a7ce9501e090d1b1aef34aebbbd9fcf34adaf0bb8fd118f993f3a9d116becad7d3af0efbf2abcc973c000701d201bfdbdeaaa302a2a4dbf893019d81dfc5db529fb2868529bc8d919516b78dd38d08a5cfb6d107bed9858d02bfc8acaf2f000601d201bfdecde97bbbb7b53ff4efa31d86c9ed11b792db14000501d201939ceb03000501d2019faf63ec811ffdd11e86ff1398970e000701d201f49301bd95638b35951b83260ad10e001a01d201fc01000603a001d726d6098102f79997c584b301e18f8e8fe9854b95d9a7cb854b8584dacdd719879de2c3d716cba385c7a90f84abbb8f8131000701ce01c2a0cdf4d502a3c8c391e5019ddaacc2dd52cde6c7c329d3c0b9b316c3e1e4fb08aaa6bed707c2f682fb02c0fcd6a92f000601ce01c0cae6ff7c818d934098f7d51d96fc9b11c0fddd14000501ce0195c8cd02abc4836adba963ec81208fd71e86ff13a38116000701ce01f5e502000601ce01b31b83260ad706001901ce0123b90101000022f902000add26dc098101e28dcaeea3974bbff6f599974baf98fa8bdd1995a7d1dddd16d7fbb3bba30f8ce4cad1eb35000701d201c4e5bdbf8702a4ecaaabb7019eb2f9bfdf52fc9b898129eaf3e1d116d0b5f6e908aefdc6dd07c79380e902c2b180a32f000601d201c1b7809504000901d201a7aec903000901d20197f4af03000501d20197a363ec8120a1dd1e86ff13adeb0e000701d201f7b702000601d201d11b83250add06001a01d201f801020000000ae526e4098102fb8583df82f901e3b69bec9baf4bf89eb281af4be7b3f9b3e519a88a90d5e516e8f19bab9b0f98868a80a338000701cb01c896d2a29f02a6c6decdcf019fa98ae6b753ba8be0a92a8a8dc1f916e1a68ed108b59ca6e507cce4a8d102c4a1b89b2f000601cb01c2c7a1dd04000901cb01bd9cb103000901cb019b848702abc4836be79b63ec8120b9e51e86ff13bca316000701cb01f9cf02000501cb0135f91b83260ae507001901cb0122a502000501cb010af726f6098101e6b1d287c9e54cf6f79aebe54ce5f0d7edf719d2a7dea3f7178efaa587890fb1b1b8c8e10987ace1eaa504cfe5a181b502aab2949ac501a1b2f1ddbd54c5a9a4e32ad0a7bad31787a2c49b08c3a1bef707d9bba29b02c8beb68902aca7ef8101c58bed9f7483a3db3c87fccd1deeb3bb10b0dc9508caa48b04a287ad02abc4836d9b8963ec8120eff71e86ff13dce10bcea50681b302fec501d1eb6df536d31b83250af709ff09830981038101e701a5694d372321150f0b070503011320f9010101c800370101000100
      (by decide) ⟨640, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1153component_22Block37 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1153,2,true⟩,⟨1279,1,true⟩],1973,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      35 325 0x11c90200053101c102140401072a061c0d071816020c050701100511bf020304073e026417011c130509020e0e0504000011b72c00051f01af0218011133041007012b05030d05040e0511ad1400051b01ab0100053501a70218100813232522070c010a0511a51000054101a302240e090104181418170307030405010101130006018d011199020005060193020100001187020e0b2d031717011207170109080205011019000717011185023404182e01010b05190707120c0511831300052301f90100050601e90100051d01df02051b1c0a0a1118041b1403020c0510dd0203000010d71800050601cb0100050601c90201000010c502040f040114150407111b1712070306070801120502000010c30203020203040f0918602c0410081c080d100510c102081411040318040f1b0118011701030607091205044c00430101000100
      (by decide) ⟨986, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1153component_22Block38 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1153,2,true⟩,⟨1279,1,true⟩],1801,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1153component_22Block37 (.nil))
      35 366 0x13db0207220c0a02230101014701010c0513d91300052101c70100052101b1020b0803021404180a0a15072b05090c04100513ad0203000013a302010000138522000501c001ed021321041107081f070119040d03071105100512eb16000501c001e3020705180c18280818110a060c01030e1100051c01dd02441c150312060d0a0118070c0502070b02010101141700054301db021b050c01200312040217310b0b030e0512d9026b192001111b05010b06081803060f01100504000012d3021105101d05021206300b0b05060e0101100502000012d102660f290a1815030a0d12070e0a010e0512cf020b0b1a11041717050903010c0c0512cd0205000012c16e00053a01ad020b0805180a0e180e03072f0103140101100512ab1600051901a50219050218181f0b100509140319010e0512a302030000129b0201000012812000050601ff0100050601e90201000011e502090c0c18231c091d0403080301010e05021900450101000100
      (by decide) ⟨900, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1153component_22Block39 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1153,2,true⟩,⟨1279,1,true⟩],1657,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1153component_22Block38 (.nil))
      35 424 0x16b90201000016a702192f0115051225150d0206010c0516a31900051b019b021e0d031a0c0a02070c1d181802070d0310051695020300001695021b03191325111719051102010c0516912d00051a01d302018c0412060b0d11072c04030708070e0515cf1500056101c70206180b080508091b1c13030704100e0502000015c302180e1008106713060c240a0f0c0515c1020f081e29050217190207060a0c0515bd0205000015a902010000158b02120a0416020b0d062703180b070602070c04120515850203000015850201081c0c0b1401040d0b1c1d0f010e0515817500051f01ed0201000014db0218130f0d010b252f0106030708010e0514d71a00051901cd020e1e0a1908180518170901020b030e0514c91400051b01bf02441c0701101811071818020808040102100514bd1600051701b302020c01232c040824040711010c0514b102030000148b0201000013ff0205022f011811071008110b1103010e0513fd3100051701f7020809370711141725080701010c0513f50203000013f302060f0508100b0d1814010201180b0b0209070108140513ef02033300450101000100
      (by decide) ⟨828, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1153component_22Block40 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1153,2,true⟩,⟨1279,1,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1153component_22Block39 (.nil))
      36 1369 0xbfb27fa098101e3a4e893d48f4bf2b6c4fa8f4be1cdb19c8519a69296fe8516e791d8a2fb0f96f1a7b2832c000d01c30195c785d004000c04d20125f4cbf9e705000601c301b6b8f38f040006038901e7bdd18501d7d89783090009069501e88302000a04d2019adae7028e82fd77c28551a48323fcfb15cafd13000701c301a2d102000501c3013be71dfd230bfb07001901c3011a9502000604d201872886098101e588ebfdb3eb4cbec8d8b1eb4cadced4bbf919bfc2f2e5f916fe82ae9f870fa68ec4f0af2a000d08a00197ddc0d99905000c01c6019ad0b2a304000601c601bef2eeeb06aae2f7ff02eaa6a4f901d9b0c9af7483a3db3692ccb31f86f8991f000901c6019ef7a303000501c601b9f951a48324a18715e0d10b000701c601a5f502000601c601a31dfd230c8706001a01c601dd0101000019c302000c8d288c098101e5faedf2a3d94ce4d1e28dd94cd3cfa68bf319cc9ba0d9f31789bad99d8d0dec89cf91bb06fdc1cedeab3a000701c9018cbfc2a5c705000c01c901add2cec104000601c901c38fecd904000601c901ebdacef301da9ce2c509000901c901e7a6c703000901c901a185c1028e82fd78f5f351a48324b38d15ebbb13000701c901a7c702000601c901c11dfd230c8d06001a01c901c20102000019b10208000501c301972896098101e7b8f18ab3bb4da48bc7d1bb4d92fb83bbe919e1aec2c5e9179cc3a0ef970df7c1fa8fc10783a3faf09130000701c3018e9db1c4a505000c01c301cdabd2f304000601c301ca95bebb04000601c301ee8794e901dbd18cbf09000801c3011dfff7a504000901c301a4c7f3028e82fd79d9e951a48324d19715fdc113000701c301aaa502000501c3013cf31dfd230c9707001901c301199701010000000c9f289e098101e8d0f3d0f3a34dd6ecffa1a34dc5d19afbe119f2a4aab5e117abe3da979f0e80d5b68df90787f2d1b1c93800070288018fcef0f6bd05000b02880126e6d9a39b050006028801cfe6e6a3040006028801eff7cce101c781ccf909000902880193d1bd030009028801a7b09b028e82fd7aa9e151a48324e99f168bf9130007028801acbd0200050288013d9b1dfd230c9f07001a028801f5010005028801e502011305110b0838031c160a0518e10210050505010a0e160614180e22090709100518df0205000018c5020301220502031604027830030d020601100518c102030000000caf28ae098101eb80f8ddf2f34ebcafeec0f34eaafdc9fbd11a948ffa95d117caa4cce7af0e92fcae8ae907918ffeb4b976000701c60192b1efdaed05000c01c60199b4c3eb04000601c601db89b5f304000601c601f3d8bcd101c985d9e909000801c6011ebb85ed04000801c60104ad80eb028e82fd7bc9d151a4832599af16a8e914000701c601988f02000b01c601af01001a01c601b501010000188102000cbd28bc098101ed8afd99a2c94f959aafecc94f83d4b38bc33993fae0defd1ab1de8ff9c30fead289c8f5089591c4d6db03e7ddc297b30294e8bed2d70185829dd7eb45d6c0a7f527c5e4b0b11380a8e7fd08e4f7dbc905dc95bf8302f6fd9ec301cae9a58b68cc9ba53692ccb31cfce0dd0ee294eb07de8af503c284fb028e82fd7cd5c351a48325c3bd16c28b0bcea50681b3039bdd01d1eb6df531fb1dfd230cbd09ff09830981038101e701a5694d372321150f0b070503011318800102000017f101cd00050601db0100053801d502050c1a2004181722070102060c0517cf1200051b01c702100a02180b240116020b1f06030a0903100517c30203000017b11c00050601ab02010000179702120e230c0d0c17240a02040112010101100517930203000016f70215011c0b05201e12150305040e020e05023400470101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1153component_22Block41 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1153,2,true⟩,⟨1279,1,true⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1153component_22Block40 (.nil))
      36 3407 0xb812780098102dcd097b6a0fb01d196c1a0c6fd45eca8d4d8fd45dceb8aecff17a48dc6f2ff14fec2eea0810dfc8890f89933000701cd0199a6fcb9cd028ef5cca1dd0b000b01cd0122f1f4918505000601cd01e0c0f3fd04000601cd01caeafbff01c6c097997483a3db3bd384cd1e89dcdd10a2a49508c2dc8b1d000501cd01a9bc836dfeff63aa83218e811e86ff13eee712000701cd0181a302000601cd01851dfd250b8106001901cd0120a302000614ef018f278e098102e08bc9c3f0b501d3a0c5dbf6d346c5939684d346b5c1f3fcf117c1dbdcd6f115999bd2c68f0e8dea9e80f731000701d0019ed2aa8e830291ce9487f30b000c01d0019ea3fdcb04000601d001eaaf99d304000601d001ce8fddf101c8bcd1f709000501d0019ef3831eaffcf310b6fcbb08cdc7a50f000501d001acb6ad6f8af164a8ad21b88f1e86ff14888912000701d001858d02000601d001cb1dfd250b8f06001a01d001af010100001f9102000b932792098102e18aa0fed0a101d3ecc6ff96c746dec3f1ecc746ceecffdced17ca96d0ceed15a0ebef9a930e92f3fd95db3b000801d00195c9b8b70292b0cd92e70a000c01d001aafae5df04000601d001ed97edc704000701d00187f9ed01c984e2db08000501d001b4c9b71ebaf3e710bcf18f08d0d3d10f000601d001a2b96fb2ed64ccb921c4931e86ff148fa511000801d0019901000601d001df1dfd250b9306001a01d00190010200001f8102000b952794098102e1c9ccdc809701d492c7d0e6c146eb9c9fe0c146dbc2c5cceb17ceb48acaeb15a4d3fdc4950e95b8ece08d3b000701d001a0f7998dd10292e1e9d8a10b000c01d001b1a699e904000601d001eecc97c104000601d001cfc487eb01c9a8eb8d09000501d001bfb4d11ec0afa110bfebb908d299e70f000501d001add8bf6fc6eb64debf21ca951e86ff1492f312000701d00186df02000601d001e91dfd250b9506001901d0011f80010200001ee302000b992798098102e2c8a496e08301d4dec8f486b54784ccfbc8b546f4edd1ace717d6eefec2e715aca49a98990e9ac2cbf4f13c000701cd01a2bab8b8850293c4a2e3950b000c01cd01bdfd81fd04000601cd01f1b4ebb504000601cd01d0bca3e701c9f0fbf109000501cd01d58b851ecba69510c5e08d08d5a6930f000501cd01aec4cb6feee76582cb21d6991e86ff149a8f12000701cd0187eb02000501cd0137fd1dfd250b9907001a01cd01e20100060889019f279e098102e486a7aeefe501d5d0cae8f6a347aad685a4a3479aeea2fce117e3c7acb6e115b7dcc5969f0ea2919ad48731000703a001a4dfa7b7d30294d7f8b3c30b000c01d001d0ff9e9b04000601d001f5d1e9a304000601d001d1f0cde101cadd95877483a3db3cf5ccd31edbd8c310cecf8b08d9f8d51d000501d001afe6dd70aae165b8dd21e89f1e86ff14a4f912000701d00189bd02000601d0019b1dfd250b9f06001901d0011eb5010100001dfd02000ba727a6098102e683d6a4afbd01d6e8cdafb68b47ddb7bcf48b47cdc4babcd917f4bd94a6d915c6fcfebea70eaca4d8fdcf06c2d6bfdc8142000707fc0186a9e891f905000b07fc0123eaaceec305000601d001fba3918b04000612fd01d3e185d901cbedb6cf7483a3db3da0f9bb1ef1c6ab10dab8b308e091ad04b7fe8702b1bef570fad96680f52280a71e86ff14b3b134000701d1018bd502000601d101c31dfd250ba706001a01d101fc01000501d101e102000bab27aa098102e782addf8fa901d7b4ced2d5ff47f6e898dbff47e6efc69cd517fcf8889ed515cecd9b92ab0eb1aeb892b335000701ca01a9a985b6ef0296ffa3d49f0196f3f5ec874f85eebed927edce9ea91b000601ca01fe8be4ff04000601ca01d4d9a1d504000701ca01d0bdb74491ed9107000501ca01cad7f909ddfda707000601ca01ab8171a2d566a581228cab1e86ff14bacd11000701ca018ce102000601ca01d71dfd250bab06001a01ca01e001000501ca01d302000bad27ac098101d7dacfa4a5f94883c0c6cff947f3c58c8cd3188195c29ad315d2b5a9bcad0eb3f3a7dce52e000701d101aa8ad58c890297b0c099d901978ec5e0b14f93e7caef27f4d2a89f1b000501d10107ffc08ef905000601d101d595afd304000601d10183e7da81449deff708000501d101cdfbcf09dfd99107000501d101b2e18771b6d366b7872292ad1e86ff14be9b12000701d1018da702000601d101e11dfd240bad06001a01d101d2010200001dab02000bb327b2098102e8ffdcd4cf8101d8ccd19995e748a9c9d0abe74899c5dddccd188dedf08ecd15ddedd4bab30ebbc1f6bbfb3b000701c701acafc48bd70298c495ea870197deb5bdaf4fbdd2efb12889dec6811b000601c70183dd8ce704000601c701d6c9d9cd04000601c70184adafdf44c1f8a908000501c701d7e6d109e4eccf07000501c701b4839971f2cd66ed9922a4b31e86ff14c98512000701c7018ef902000501c70138ff1dfd250bb307001901c7011daa02000604e201bf27be098101dab0d582f5c348f5dbe3e3c348e5c780fcc118a79ecbf6c115f4deaab6bf0ecadf93faa7089591c4d6db04b0f9a28af3029aebc18ae30198fe94f7ab5091a9b8b528b3f781c54c000601ca018c9788c304000601ca01d9b2adc104000601ca0185b8db9b458a898d22eedeb712ebbcd509ef93cb14000501ca01b6c7bd72eac167d9bd22c8bf1e86ff14ded912000701ca01929d02000601ca01bb1dfd240bbf06001a01ca01dd010100001ca102000bc927c8098101dbeed89b85a549b595c9a7a549a4f2deacb718bcb1ede2b71687e6f288c90ed7b7c1eea106d6a4efb28f3a000801d101bee4eb9704000c01d101d68ee3ed04000601d101939cdaa504000601d101dbdef3b704000701d101848cf303000901d101fbef8309f7dedd07000501d101b8d5db73ceb768b3db22e6c91e86ff14f0df12000701d10194fb02000601d101ed1dfd240bc906001a01d101a0010200001c9502000bcb27ca098102eef7e9b58e8901dc94d8ecd59f49c1edf79b9f49b1c8a49cb518c0cfa7deb5168bcf80b2cb0ed9fcb1b8d306d7b8c582bd41000701c7018ced99acd505000c01c701dcba97f704000601c70194d1849f04000601c701dc9b81b504000601c701959deea9040008069f0112ff92d909f9bac708000601c7018be173e2b568c5e122eccb1e86ff14f4ad11000701c70195c102000501c70139f71dfd250bcb07001901c7011c9402000604d801cf27ce098101dce0da8ff59349db9ed3839349caf3affcb118c98a9bd6b116939f9d86cf0edf8690cdb706d9dff0a39930000801c701ca82afd104000c01c701e991808b04000601c70197b9d89304000701c701939db103000601c70186f2bfeb45ea9fbd08000501c70185da8503000901c701b9f7ed748ab168e9ed22f8cf1e86ff14fbc912000701c70196cd02000601c7018b1dfd240bcf06001a01c701fd01000604d801d127d0098101dd86dae1c58d49e7f780f78d49d7c8f5ecaf18cda7d5d2af169787abb0d10ee1cb8097e906daf3c5f3c730000701ca018df8b6f18f05000c01ca01efbcb49504000601ca0198ee828d04000601ca01ddcfabaf04000701ca0189dcb545f6a2a307000501ca0188fddb03000901ca01baadf3749eaf68fbf322fed11e86ff14ff9712000701ca01979302000601ca01951dfd240bd106001a01ca01f1010100001bdb02000bd527d4098101ddd2dc84e5814a81a7dcdf8149f0f481ccab18d5e2c9caab169ed7c884d50ee6d4dfaccd06dd9af194a33a000701c7018ed59ff48b05000b01c70124fc939ca905000601c7019bd6d68104000601c701dec7c7ab04000601c70187b895c9468ea7ef22eedeb7138fc58710000901c701bb99ff74c6ab699fff238ad51e86ff1586b312000701c701989f02000601c701a91dfd240bd506001a01c701da01000504d4010bdb27da098101dec4ddf9d4ef4aa7b0e6baef4a96f4d39ca518e2baf7bea516aa8ff382db0eeea3ae8be306e0d5f285ad31000701c7018fe0bdb8c505000c01c7018f95b8c704000601c7019ff3d3ef04000601c701dffbf1a504000601c70196ebf9d904000901c70199b08903000901c701bcbc917582a569d691239cdb1e86ff15919d12000701c70199f102000501c7013ac71dfd240bdb07001901c7011bb901010000000be727e6098101e0a8e1e3b4cb4af3c2f9f2cb4ae2f5f6bc9918fbebd3a69916c180c8fee70dc0cd9298f106e7cbf3e7c138000701ca0191f6f8c1b905000c01ca01b599f18304000601ca01a8adcfcb06ac96f9fd02e2e4c599028edcfdff0192b7bfe749eae89726d6b6c913ad868d09c18e8f04f686f902bf80b575fa996ac2b523c0e71e86ff15a6f13f000701c6019d9502000601c601831dfd240be706001a01c601f9010100001abd02000bf327f2098101e28ce5cd94a74bbfd58daaa74baef799dc8d19959caf8e8d16d7f19efaf30dceaaac96c506eec1f5c9d503e7ddc297b302948db3caad0185829dd7eb45d6c0a7f525db9ea9bf1380a8e7fd08b0e7cba705dc95bf8302e5cd998d01d6c7f5bb68cc9ba53692ccb31ed3b5ad0ee294eb07de8af50497f2bf028e82fd76f28d51a48323e4f315bcc50bcea50681b303a0b901d1eb6df53bbf1dfd230bf309ff09830981038101e701a5694d372321150f0b07050301131abc010201c900450101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1153component_22Block42 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1153,2,false⟩,⟨1279,1,false⟩],1281,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1153component_22Block41 (.nil))
      29 2882 0x2da902000a832682098102bdb9d4bbd5f101bebc998a99f73fccea88cff73fbeddd8ddfd1599ce82effd138ea3e7c9830cdc959ba9cb0898b3f5c3ef049edcb3e39901f6d8c68a97019481f6ecc14dc487b2df239ef7dcf11592c7eaf70787e0a0f7078697f8fd02ada08afd028fc9ae8301b4e086cb76000501d501a8a2e71bb1bb970ee889bf07e197a103f4e3f1028eef896493fd5ab9891e93831e86ff128bb5089cbb05b5cd02dee92f000601d5018f1b83260a8306001901d5012da802000501d501b102000a892688098102bef7d7d3e5d301bfae9aff89e53ff2f392abe53fe4deaaadf715a6a6b0e3f71399dc92c7890ce3e3ea88e1089da7bee7cd04a1a1a3adcb01f7ec9bdac50194dac3e9c34df2bbf49d23b483fad3159f9bfce5078bfd9ee5078ab3fef702aed4b4f70290ebf68901b5cc9fe175000501d501c8e4b51bc1edc50ef0f8bd07e5e9e303f78fd30290919b64cff75aef9b1ea5891e86ff12969f08a1b105b5cd02e0bb2f000601d501ad1b83260a8906001a01d5010506d4012c8b02000a8b268a098102bfb783b195c901bfd49bd0d9df3fffcbc09fdf3ff1b3f09df515aac3eadff5139dc4a0f18b0ce6a8d9d393089ef8d79e9704a28dc8c6b101f89db89fff0194f88893994e81f88a8723bb8884c915a3b882df078db1c8df078be880f502af90c2f50291a28e8b01b5f0a89376000501d501d3cfcf1bc7a8ff0ef3f2e707e7aff903f7f3c90290c7a164e3f55b81a11eab8b1e86ff1299ed08a38305b5cd02e1812f000601d501b71b83260a8b06001901d5012c8a010200002b9b02000a912690098102c0f586c9a5ab01c0c69dc5c9cd40a5d4c9fbcd4097b4c1edef15b79c98d3ef13a8fccbef910cedf7a8b2a908a3eca0c1f504a4d2b890e301f9b18df0ad0195d0d5909b4eb0accbc523d094a2ab15b08c94cd0791cec6cd07908486ef02b0c4ecef0292c4d69101b6dcc1a968cc9ba536f4919d1bd7dbad0efce1e507ec82bb03fa9fab0291e9b3659fef5bb7b31ebd911e86ff12a4d708a7f905b5cd02e2d301b0000601d501d51b83260a9106001901d5012b9a02000501d501d302000a952694098102c1f3de84859701c1929ee8e9c140bf85a5e3c140b0dfcdcdeb15bfd78ccbeb13b0cce8c3950cf38187c78d08a78ed1af8904a6ab82c2af01fa93c6fba101968bdde3c74ecfa4f79923de9cb69715b8c4a0c10794b79ac10792ec8aeb02b1bd88eb0293b1869501b7a4d28d75000501d50189e7d11be2d2a10f82d6b907ef8ee703fbe7970292d5bf65c7eb5bdbbf1ec9951e86ff12abf308ab9d05b5cd02e3df2f000601d501e91b83260a9506001a01d501d2010200002ab102000a972696098102c2b389e1b58d01c1b89fbab9bb40cbddd3d7bb40bdb593bde915c3f4c6c7e913b4b4f6ed970cf5c5f791bf08a8dfe9e5d304a797a7db9501fac4e3c0db0196a9a28d9d4edee18d8323e5a0c08d15bce0a6bb0795ebc4bb0794a08ce902b1f996e90293e79e9701b7c8dabf68cc9ba53794d2eb1be88ddb0f85d0e307f0d4fd03fccb8d02938bc565dbe95bedc51ecf971e86ff12afc108acef05b5cd02e4a501af000501d20132f31b83260a9707001901d2012ab002000606bc019b269a098102c3b1e19c94f901c284a0ddd9af40e58eafbfaf40d6e09f9de515ccafbabfe513bc8593c19b0cfacfd6a6a308ac829ad2e704a8eff28ce101fba79ccbcf0196e4aae0c94efdd9b8d72da7d491bd15c598b2af0798d498af07978890e562000601cd01b2f1b2e501b890eba376c8b3e73db0a3e11bf384cf10decfc908e2a91c00060ba40193f7d16683e55c91d11edb9b1e86ff12b6dd08b09305b5cd02e5b11b000601cd01871b83260a9b06001901cd0129eb02000601cd01a726a6098102c6ade7ccb4bd01c3e8a4c7b98b41b1a0c2f78b41a2e1c2bdd915e5e096a7d913d2f5e9bda70d89ecf3e4cf05f8ebd7c58103f6fdfbbfbb01fdcec7ecab018996dbeeb347edb69bad249dc18fbd53000601cd01a18e948b04000601cd01b5da86d904000601cd01d3dfa33df8b4c51c93e9ab10f2a5cd08ecd0d313000601cd01bbf566fbd95cfdf51effa71e86ff12ccb108b9ff05b5cd02e8d51a000601cd01c31b83250aa706001a01cd01ab0100050ba4010aa926a8098102c6ed93a9e4b301c48ea599898541bdf8f0eb8541afb788add715e9fdd0a3d713d6ddf7e7a90d8cb1e3af8105f9ffad95af03f7dfcb94d501fdffe4b1e50189b1abe2dd47fbafa7c324a4c599b354000601d001a2c2be8504000601d001b69694d704000501d00177eafbed3e84b7ab1c99a4e510f5c9a308eeac13000604ed0196f1fb678fd75d8ffb1f85a91e86ff12cfff08bbd105b5cd02e99b1b000601d001cd1b83250aa906001901d001288d0101000027b502000aaf26ae098102c8ab96c1f49501c580a78df8f341e481fac6f341d5b7d9fdd115f6d5fe97d113e296a2e5af0d9480b28e973c000601cd0103fa84ba94a301ff93ba8293018a819bbfdb48a59acc8524b9d1b7951c000601cd01a6dfbbf304000601cd01b7cabed101f487958178b0d1cb3ea8bfdd1ca9d79310ffb4a508f3bf1c000601cd0198948d67cbd15dc68d1f97af1e86ff12dae908c0c705b5cd02eaed1b000501cd0133eb1b83250aaf07001901cd0127b4020006039d01d126d0098102d0dffdf5a2eb01ca86b1f9c88d43bbe086fa8d43ace5fdedaf16becad7d3af14a38096afd10dbf939afee931000701d001878084bcdd0285d89f9eed018dc5e9f9a54a92a59afb25b196dfeb1b000601d001bed9858d04000601d001bfc8acaf01bfdecde909000501d001cef7dd1d86c9ed0fdbaca5089dc7fb0f000501d0019faaf36a9faf5ff8f31ffdd11e86ff13989712000701d001f49301bd95638b35951b83250ad10e001a01d001ff0101000023bd02000ad726d6098102d29e818db2cd01caf8b3eeb7fb43e1e990d5fb43d2e6cfbda916cba385c7a914aeb8c1add70dc6e1e9ddff3b000701cd0189a4f3bcab0286ebf4ef9b018e95d9d6a34abc90bfbd25c6a2fdcd1b000601cd01c2f682fb04000601cd01c0fcd6a901c0cae6ff7483a3db39efb9ab1d96fc9b0fe49ba308a29abd1d000501cd01a0cd856adba960af85208fd71e86ff13a38112000701cd01f5e502000601cd01b31b83250ad706001901cd0123bc020006039d01dd26dc098102d3dc84a5c2af01cbeab5e3a7e94487f29ab1e943f8e7a18da316d7fbb3bba314b9f0ecabdd0dceb0b8bd9531000701d0018bc9e2bbf90287ffcabfc9018ee5c9b3a14ae5fbe3ff25dbaf9baf1b000601d001c79380e904000601d001c2b180a301c1b7809509000501d0018ffaf91da7aec90fed8aa108a6ecff0f000501d001a1ef976b97a360e59720a1dd1e86ff13adeb12000701d001f7b702000601d001d11b83250add06001a01d00105039d0122a902000ae526e4098102d5d9b39b828701cd82b8a9e7d144bad3d281d144abbdb8cd9b16e8f19bab9b14c991a5d3e50dd8c3f6e6dd36000701cd018ed0a190e10289c4bcd5b1018fd08984c94b9de094d725f7bfc3871b000601cd01cce4a8d104000601cd01c4a1b89b01c2c7a1dd7483a3db3abba7e11dbd9cb10ff8f3c908ad85d71d000501cd01a3c7af6be79b61adaf20b9e51e86ff13bca312000701cd01f9cf02000501cd0135f91b83250ae507001901cd0122a801020000000af726f6098102da93bce3b1ad01cfd8be88b79b45aceeef959b459dbfadbd89178efaa5878914ebbaa6cdf70defafe3849f089591c4d6db0495beee8fcb028cffbdc6bb0185829dd7eb45d6c0a7f522d29b8cd31380a8e7fd07d9bba29b05dc95bf8302c8beb68901c58bed9f7483a3db3b9ceccb1deeb3bb1093c0c308bafd9d04b7fe8702a7ade56d9b8962cfe520eff71e86ff13dce10bcea50681b302fec501d1eb6df536d31b83250af709ff09830981038101e701a5694d372321150f0b070503011320fb010101d100370101000100
      (by decide) ⟨640, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1153component_22Block43 (hcut03 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1153,1,false⟩,⟨1289,1,false⟩],1291,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1153,1,false⟩],1291,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1153,1,false⟩],1281,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons hcut04 (.cons hcut03 (.cons rankEight1155Head1153component_22Block20 (.cons rankEight1155Head1153component_22Block19 (.nil)))))
      30 2685 0xa89268c098102bff7adf2d78701bffae8ab9ad1408cbda1b4d13ffea2e3de9b15aee9e0bc9b1399dc92c7890ce8f2d3bddd089da7bee7cd04a2fbc6bf9f01f8cfb7a8b101959687cbb74e91d39ba923c29a988715a7dcc1d1078ee8dbd1078d9eeb9b02afcdc99b0290ebf68901b694f8dd73000501d201c8e4b51bccefb10ef0f8bd07e5e9e303f8d9870290919b64f89b5aef9b1ea5891e938312969f08a1b105b5cd02e0bb2f000601d201ad1b83260a8906001a01d201e301000604f9018b268e098102c0b6f2fdd7a501c0a0f8989ae340999ad9c8e3408afdb2dea115b388f398a1139dc4a0f18b0cebb8c58ec7089ef8d79e9704a3e89784ed01f980e7c8830195b3d7deb54ea195c9eb23c9a18aa515abfa9fe307909dcde3078ed3b5a102b089efa10291a28e8b01b6b98fc771000501d501d3cfcf1bd2ad830ef3f2e707e7aff903f9bda50290c7a1658ca15b81a11eab8b1e93831299ed08a38305b5cd02e1812f000601d501b71b83260a8b06001901d5012bbd010100002ad102000a912694098102c1f5c29ed7ff01c193a7df9b9940bfb382859940b18d9fdeb315bfe6abacb313a8fccbef910cf38a9a818508a3eca0c1f504a6ae88d5d701fa94f8a6f901968cc897af4ecfdcd5b123deb5e0ff15b8d3ba990794bca4990792f193b302b1bee1b30292c4d69101b7a5d48568cc9ba536f4919d1be2e5f90efce1e507ec82bb03fbe9ff0291e9b365c8b35bb7b31ebd911e938312a4d708a7f905b5cd02e2d301b0000601d201d51b83260a9106001a01d201d001000604f901952698098102c2f4ccb4d8bb01c1dfc7b99bbd40d8edf2adbd40cac2bddebf15c8a4d0e4bf13b0cce8c3950cf895fda2d908a78ed1af8904a887a9e0f301faf7d8e69d0196c7e8bdab4eeee1b2b523ecc3c5bb15c18ef6bd0797a688bd0795daa7bf02b2b7adbf0293b1869501b7ee81d971000501d20189e7d11bede19d0f82d6b907ef8ee703fdb2bb0292d5bf65f0bf5bdbbf1ec9951e938312abf308ab9d05b5cd02e3df2f000601d201e91b83260a9506001901d2012a8b02000604f40197269a098102c3b491bfd8d901c285d7a69bcf40e5cbaac1cf40d79d8cdec515ccc3e3c0c513b4b4f6ed970cfadbeef3c308a8dfe9e5d304a8f3faa6c101fba98985ef0196e5b8d0a94efea3e0f723f3cab7d915c5acd4cf0798dafacf07978ef1c502b2f3d3c50293e79e9701b89298c368cc9ba53794d2eb1bf39eef0f85d0e307f0d4fd03fe96d902938bc56684c55bedc51ecf971e938312afc108acef05b5cd02e4a501a5000501d50132f31b83260a9707001a01d501e90101000029a702000a9b269e098102c4b39bd5d99501c2d1f7809bf340ff869ae9f340f0d2aaded115d58288f8d113bc8593c19b0cffe7d2959708ac829ad2e704aacd9bb1dd01fc8be9c5930197a0d8f6a54f9da8bdfb2da7d491bd15cde890f3079bc4def30799f885d16c000601cd01b3ec9fd101b8dac69776c8b3e73dc8ecdd1bfe9a9310e5a9a508e5ea1c000606b80193f7d166acd15c91d11edb9b1e938312b6dd08b09305b5cd02e5b11b000601cd01871b83260a9b06001901cd0129a602000609d801a726aa098102c7b0ba97dac901c4b6d68e9cdf41cbb6ebe2df41bcf284def515eebcf9a0f513d2f5e9bda70d8f8afbfa9305fb9ca188fd03f6fdfbbfbb01feb48b82ff018996dbeeb347edb69bad24ac81c9c953000601cd01a4828bdf04000601cd01b6d683f504000601cd01d3dfa33e919ab11c9f8bff10f9879908f0968713000601cd01bbf567a4f55cfdf51effa71e938312ccb108b9ff05b5cd02e8d51a000601cd01c31b83250aa706001a01cd01eb01000601cd01a926ac098102c7efffa2dae701c4dce5fb9cf141d894a3f6f141c9ccd3defb15f2dc8bfcfb13d6ddf7e7a90d91d0edcafd05fcb0b1e7f303f7dfcb94d501fee5bba2d10189b1abe2dd47fbafa7c324b388bbe7530006039e01a5b6fdf1040006039e01b792a9fb04000501cd0177eafbed3e9da1ff1ca4c9d110fcac9708f1f2c914000501ce0196f1fb67b8fb5d8ffb1f85a91e938312cfff08bbd105b5cd02e99b1b000601ce01cd1b83250aa906001901ce0127cd01010000000aaf26b2098102c9aecec3dbc101c5cf95c29da741feacccb3a741efdcc0df8d15ffb9c4918d13e296a2e5af0d99a2c2bdbb39000601d10103fa84ba94a301fff9cc81c7018a819bbfdb48a59acc8524c89d92c113dbcd898d07a9d5d4a706aedc8a8902b8c79c8d01f48795810185f9f9e142c7e2e922eedeb711869b9108f7888f4a000501d00198948d67f58d5dc68d1f97af1e938312dae908c0c705b5cd02eaed1b000501d00133eb1b83250aaf07001901d00126f70101000023cd02000ad126d4098102d1e6e4fedfbf01cad7a2ff9fd943d6e18789d943c7e0ffdff316c7cb82adf314a38096afd10dc4c6ce9bc53c000701d001878084bcdd0286c1809bb9018dc5e9f9a54a92a59afb25c092a8bf1b000601d001c1d8e8d904000601d001c0c8a2f301c0abaec509000501d001cef7dd1d929ab90fdbaca5089dc7fb0f000501d0019faaf36ac9f35ff8f31ffdd11e938313989708dcb905b5cd02f4931b000601d001951b83250ad106001a01d001cc01020000238b02000ad726da098102d3a5b49fe09901cbc9d2c6a08f43fcf9afc68f43edf0ece08516d4a8bac28514aeb8c1add70dcc98a38e833b000701d00189a4f3bcab0287d590faaf018e95d9d6a34abc90bfbd25d5a6ff991b000601d001c5f7bf8f04000601d001c1fd958501c197f38374b1dcef39efb9ab1da2d3af0fe49ba308a29abd1d000501d001a0cd856b868560af85208fd71e938313a38112000701d001f5e501bd95638b35b31b83250ad70e001901d001238a0102000022cb02000add26e0098102d4e483c0e0f301ccbc828da0c544a391d882c5449480d9e09716e185f2d69714b9f0ecabdd0dd3e9f880c13c000701cd018bc9e2bbf90288e9a1d9a5018ee5c9b3a14ae5fbe3ff25eabbd5f31b000601cd01ca9695c504000601cd01c3b2879701c284b7c109000501cd018ffaf91db38ca50fed8aa108a6ecff0f000501cd01a1ef976bc29760e59720a1dd1e938313adeb12000701cd01f7b702000601cd01d11b83250add06001901cd0122ca020005039d010ae526e8098102d6e297ece1eb01cdd4c1c1a18d44d687b8d38d44c6eb95e0af16f282bdc6af14c991a5d3e50dde81bec3e932000701d0018ed0a190e1028aaee2d7ed018fd08984c94b9de094d72686d79eeb1b000601d001cfe9de8d04000601d001c5a39faf01c39592e974b1dcef3abba7e11dc982ed0ff8f3c908ad85d71d000501d001a3c7af6c92af61adaf20b9e51e938313bca312000701d001f9cf02000501d00135f91b83250ae507001901d00121f90101000020d102000af726fa098102db9e85cfe3f901d0abd096a2af45c8d0b288af45b99adce0e517989ae682e514ebbaa6cdf70df4f6bd9ba30898b3f5c3ef0495beee8fcb028deb94f4cf0185b7bdc0bf45f2b2c0a122d29b8cd31387f6c08907dcc5e1af05dc95bf8302c9c1f5e501c5dae0a374b1dcef3b9ceccb1dfaadcf1093c0c308bafd9d04b7fe8702a7ade56dc6e562cfe520eff71e938313dce10bcea50683e702fec501d2bf6ea136d31b83250af70a8309830981038101e701a5694d372321150f0b070503011320d0010201d4003d0101000100
      (by decide) ⟨640, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1153component_22Block44 (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1153,1,false⟩,⟨1163,1,false⟩],1165,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut02 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1153,1,false⟩,⟨1277,1,false⟩],1279,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut03 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1153,1,false⟩,⟨1289,1,false⟩],1291,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1153,1,false⟩],1291,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1153,1,false⟩],1155,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons hcut01 (.cons hcut02 (.cons (rankEight1155Head1153component_22Block43 hcut03 hcut04) (.cons rankEight1155Head1153component_22Block42 (.cons rankEight1155Head1153component_22Block36 (.cons rankEight1155Head1153component_22Block30 (.nil)))))))
      43 1038 0x282f4dcc230f0900900060d01ffb680f430d5cb0700060d01fced938430c5e90700060d01f9f3efa830b6970700060d01f5e4b9f130a1c00700060d01f2c6ebb23082ef0700060d01f0c8fdc82ff80600072701ee9ca8cd2fe9d80700060d01ecd693e02fdadc0700060d01eb929dfc2fd5e10700060d01e7e0bcbe2fc6f90700060d01e3da8e8b2fa9d10700050d0101dedb85a12f91c3040600890c000701d70102e19f8a8880d301d3f98684e6e546e2d9ea88e546d38281ccf717cbc8ce82f715a28ca8a8890e93dee281e106b7c2acc6cf04a0b5d4eeb50292c0e497c50194bd9792bd4de38c8fe3279bc595d3159b83a79b07ebf49df7078aca859b02ae98d78962000501d80101b5a8b49f52b5a3b109000503e101bcb6bb030009029901f6acad030005029901bc8902001e0299012601001c029901a30101000000002d8f02000b001202aa01098afceef99106000c02a4010383d4a4fddb060007029e01e8cc96989d05000602980169dce796d305000502930131aba7ceeb050014028e0106aedc8a8906ac96f909000b028401028edcfdff05000501ff0101a2f8e8b501a2b7e59901818de09174b1dcef7483a3db5294b1c54a88afbb49eae8973ca0829936a8a2e73692ccb32b84cadb26e5f4a526d6b6c91bb1bb9719e9939d43003101c8013601001b01c8012d8e0105122503050201050506100206020401010112053fccea88cff70a83268209811599ce82effd0cdc959ba9cb05e489d29ec5049edcb3e39901f6d8c68a97019481f6ecc14dc487b2df239ef7dcf11592c7eaf70787e0a0f7078697f8fd02ada08afd028fc9ae8301b4e086cb5294b1c536a8a2e71bb1bb970ee889bf07e197a103f4e3f1028eef896493fd5ab9891e93831e86ff128bb5089cbb05b5cd02dee901a3000602a9018f1b83210a8306001a03e001c7010400001103012e05150e0d02160e1006060403150006300107020201010214010318020a07050e0a140418191415000516011406050418141d160d0b020e0a0513011011000d039d012c99020004001201dd010990b582cfb306000c01d7010385bcabc59106000701d101e9d7b3dcd705000601cb016a9c8beff905000501c60131c8ebf8c105001401c10106b2c3e29b06ac96f9fd0a004c01b7012801001b01b7012c98011691023ff2f392abe50a892688098115a6a6b0e3f70ce3e3ea88e105e7c4d38fcf04a1a1a3adcb01f7ec9bdac50194dac3e9c34df2bbf49d23b483fad3159f9bfce5078bfd9ee5078ab3fef702aed4b4f70290ebf68901b5cc9fe152c5c8cf36c8e4b51bc1edc50ef0f8bd07e5e9e303f78fd30290919b64cff75aef9b1ea5891e86ff12969f08a1b105b5cd02e0bb01bd95638b32ad1b83210a8909ff09830981038101e701a5694d372321150f0b0705030113168c010401bb00490101000100
      (by decide) ⟨577, rfl⟩ (by decide +kernel)
end

theorem rankEight1155Head1153component_22_closed (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1153,1,false⟩,⟨1163,1,false⟩],1165,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut02 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1153,1,false⟩,⟨1277,1,false⟩],1279,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut03 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1153,1,false⟩,⟨1289,1,false⟩],1291,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1153,1,false⟩],1291,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1153,1,false⟩],1155,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  (rankEight1155Head1153component_22Block44 hcut01 hcut02 hcut03 hcut04)

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R2.H1 := by
  change (rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1153,1,false),(1163,1,false)] 1165 2 (10^21) ∧
    rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1153,1,false),(1277,1,false)] 1279 2 (10^21) ∧
    rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1153,1,false),(1289,1,false)] 1291 2 (10^21) ∧
    rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1153,1,false)] 1291 3 (10^21)) → rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1153,1,false)] 1155 3 (10^21)
  intro hcuts
  rcases hcuts with ⟨hraw01, hraw02, hraw03, hraw04⟩
  have hcut01 := box_closedBelow_iff_raw.mpr hraw01
  have hcut02 := box_closedBelow_iff_raw.mpr hraw02
  have hcut03 := box_closedBelow_iff_raw.mpr hraw03
  have hcut04 := box_closedBelow_iff_raw.mpr hraw04
  exact box_closedBelow_iff_raw.mp (rankEight1155Head1153component_22_closed hcut01 hcut02 hcut03 hcut04)
