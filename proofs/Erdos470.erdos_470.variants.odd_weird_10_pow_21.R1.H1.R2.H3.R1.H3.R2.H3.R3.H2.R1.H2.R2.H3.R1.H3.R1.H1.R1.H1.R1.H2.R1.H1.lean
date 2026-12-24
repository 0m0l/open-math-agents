import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
  private theorem fangEightIntervalAt1321component_02Block0 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1459,1,true⟩],1611,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      27 2160 0xccd2ba3098614f3a094dea909c082fde58706fbe086f4e30395abd4ccad01f39a99949b7fb2a5c7c539f3f9e6ab22df95f0cd0bcab1faef0a908e84850995c290ff03b084d6d703879685d502839cb48152000601df019e819127a3aae515ab8bf90b96c9a705ce98b313000501df018fd1d775d1ab25f3cd22a4b316defb0f000701df01b98702000601df01812299210ccd06001a01df01bf01010000050a04030107123c0c18240306040e000000040203020201183921063c0251211026000c0bbe010cd32ba9098614fd99f7b9f709c4c5fc8ed906ff88d2bdfd0396ecd484f301f48dff9cc57feef9bfdb3a8fc2eeb522efdba8d30bcff3e2f10a94f7939b0999f0f0e103b1d2b1890388d0a5cb028497ea9f51000601b701c3a18f27b684bb15b5a0a70b9bf2b905d0eead13000601b701968975d1ab2685d322a4b316e9e50e000701b701bad902000601b7019f2299210cd306001a01b701b701000502e501b502000cd52bab09861580c2c3839109c686fbc79f07809696abdb0397acfec2b501f4b4cbf4d301808395bd8d3a98db9be322f59d90d50bd1df85c70a96c4edcd099bab90d703b296f9ef03898eb09d0284c0fca955000601ae01cfd6b927bca2ad15b8d1e10b9dd5bf05d1e0ab13000601ae01acef75d1ab268bd522a4b316edb30e000701ae01bb9f02000601ae01a92299210cd506001a01ae01b4010006049401db2bb1098609cac9f9f0f10783bee1f4f50398edfdfafb01f5a8b1fcfd0180bfe9b5a33ab4a4a3ed2385e2c8db0bd7a0edc90a9badfce3099fd9f0b903b3e4d4a1038ac8d0930285bcb2c74b000501b1014ef4f6b727cefc8315c2e68f0ba2fed105d4b6a514000501b10190f1a175d1ab269ddb22a4b316f89d0f000701b101bcf102000601b101c72299200cdb06001a01b101ad010100000ea102000ce52bbb098609d28ef78bcf078982b599cb039bafd2aec501f6e9b1b5c30181a4f5a89d3ae29e86d323a1abd0e50be0b99af70aa3b2c0dd09a6fd908703b6bbc09f038cff85ad02878a8cf955000501b5014fb3818927ee91bd15d3ddb10babedef05d8f09b14000501b50191e39f75d1ab26bbe522a4b3178aa30f000701b501bfcf02000501b5013ff92299200ce507001a01b501a00100080492010e8902000cf92bcf098609e198f1c18b079489dbe2f703a0b2fb95d901f9ebb0a6cf0182ef8d8e913bbe91cc9f23d8bde0f90bf2e9f5d30ab3bbc8d109b5c3cfa303bbe9989b0391ebefe1028aa5c1dd50000601ae01af96ad28acbcb115f5cbf50bbdccab05e1e412000608e10193c79b75d1ab26f7f922a4b317aeaf0f000701ae01c58b02000601ae01dd2299200cf906001a01ae018801020000000cff2bd5098609e5dbefeadd0797b2a7ac9103a1f3face9f01fadf96aef90183abe186a73bd9dad4a923e98398ff0bf8abddd50ab8a4d7e709b9f2af8503bdb6f2cd0393a68fd7028ba0f7fb52000601af01d4b6ab28bf968715ffe0a30bc2f5bd05e4ba8113000601af018bcd75d1ab2789ff22a4b317b9990e000701af01c6dd02000501af0140fb2299200cff07001901af010e81010104000701af01fd02000d832bd909860799cdaf87cd03a2f4cfc9a301fbacafdf950183d499818b3bec8baf8523f486e9830bfc82a3810abbc08ccb09bce6eef103bec084990394a2a4fb028bf39c8f49000601af01eda0ff28cbd1eb1686c3970bc6bbc905e69dfd13000601af01b99975d1ab27968322a4b317c0b50e000701af01c7e902000601af018f22991f0d8306001a01af01fc01000501af010700810dfb02000d852bdb0986079adaf2f5ab03a3b4fa86e501fbd2fcb7a30183e8b4febd3bf5a3dcb323f9c8d1850bfdedc5d70abd8de6fd09bea18ee703bf84ccff0394e0afcd028c9cae990197d1ecb750f9d6a928d1efdd1689f4d10bc89ecf05e78ffb66000501db0194cfff75d48f279c8522a4b317c4830f000701db01c8af02000501db01419922991f0d8507001a01db01fa01020000010301010101230c0113040160050e02023103120301160000001f120c0c2d010114051309080a0101011030000b0380019d2bf3098607a7fda19a9303a9b8f7e8fd01ffa294d8cb0185db84df953ce3c7fcdb24bbdeb19d0c93f4e5df0ad0b2a3d509cfdc8def03c5bbb6c7039ac9afa502908a87917bd6839f49000501a101ef93a703000901a101aac1b903000501a10196e1c777acd727e49d22a4b317efab0f000701a101cef702000601a1019122991f0d9d06001a01a101df01010000000da12bf7098603aab9cce48101ffefae88e7018683bcd9f93cf5f8d7b724c6e281a10c97cbab8b0ad3cdd8b909d2d0cddb03c6c4c893039bc5c4c90290dcaba57bfbb6cb46e1f6ef26faf3f352000a01d9018fed02000601d9018f9377d0e327f0a122a4b317f6c70e000801d9018301000601d901a522991e0da106001a01d901db01010000060f01011407182406020101011917010f030101010201011800000073040111291e03020101070c0613040118011234000a02dc010da32bf9098603aaf9f7a1c3028095fae0f5018697d8d7ab3cff9184e524cca3e9a30c99b6cde10ad59bb2eb09d48aedd103c78990f9039c83cf9b029185bdaf7c8e90a1440005019e0180e499030009019e01acf787030005019e0197a5f977e2e927f6a322a4b317fa950f0007019e01d0c9020006019e01af22991e0da306001a019e01d9010100000dcf02000dad2c8309860281d6fa99bb0186fce4caa53dad8ae7cb24e7ecf1ad0ca2cefb8f0add9ff6e509dbae8d9f03c9dffcf7039eba84b50292d397e17cebd0cf46e1f6ef279e95d713a6ac870a8dfed905b0fb8902e0f481019897f778bd872894ad22a4b3188c9b0da6ed06edd703d3a701efaf7db142e122991d0dad0bb30aa90983038101e701a5694d372321150f0b07050301130dce010200000dc3021714080b020201051a01070603010e050201b700330101000100
      (by decide) ⟨805, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_02Block1 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1459,1,true⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_02Block0 (.nil))
      29 2376 0xfc702000bf32ac9098620f1fbfed5d113ddfdcc809708fc9696f4b906c9ff99aadd02fedcdcfc9301e5d19e97a578a4babcfb36d6b1ed9520e784a7f30af7d6e2d109c7e5a0bb08d484f4c10397f78ae902f1aca6eb01f4e186bf5b000501bc0149efa1af258ae9db1492dac70ac6e09905a68f8d14000501bc0187cfe96baed923e4f322a4b315bcc509e1ab069ad503a0b918000601bc01bf1efb220bf306001a01bc01c6010005079301b902000bfb2ad1098621888acbe8a913eb9ffaa4ff09829a94d6d106ceb5a8e1d50380de86f29b01e6ebd0f7dd78f5aab2c336fb93a2cd20fd8bc7fb0aff83eda909ce9c8a8308d9edf499039a89ae8102f3a4d1b301f685cee75a000601b301a0f6d725a3e1a314a0a0af0acdecb105a9d78513000501b30188ab816bf6f123fcfb22a4b315cafd09e7f3069ad503a2d118000501b3013be71efb220bfb07001a01b301b801000511cd010c872add098613ff93bfdc9b098ba091a9f506d586bff4890383e085e3a701e8d39d88b179eed2a2ef37b2a5b2e1219e96b8870b8a87bdad09d7eea8af08e2cbb3dd039da4e2e502f699919f01f7fcbba351000501b7014aebb6d325c994cf14b4c98b0ad8bed505af82f914000504a40189b3e56ce39524a18722a4b315e0d109f1df069ad503a5f518000601b701a31efb210c8706001a01b701a501000802ea01000c8d2ae3098614898da2b7e9098fe38fd3c706d8af8bbda30385a1859bed01e9c78390db7aaba69b8537cdeebaeb21aedbf08d0b8fc9a5af09dcd7b7c508e6fa93bf039ef2bd9702f7d3b19501f8f7f1c152000601b30190d6d125dbeea514beddb90adde7e705b1d8f302f6d6bf0189f89775d1ab24b38d22a4b315ebbb27000701b301a7c701d8dd71c33cc11efb210c8d0e001a01b3019b0100060bf601912ae70986148fdeb9ca9d0992e58ec4d306daca9398df0386a1da96f101ea949cc0f77ad3de95e937e09f95c721b9dfc0910b939feadb09dff2eca908e9eed3ab039ffbcee302f8cfc6b901f9ca95d550000601ba01a9c1a525e8aa8914c5c0ad0ae1adf305b3bcef02f7d2ab018aa5e375d1ab24bf9122a4b315f2d727000701ba01a8d302000601ba01d51efb210c9106001a01ba01950100080bf6010f8d02000c972aed09861499d89ca5eb0997a88ceea506ddf2dee1f90387e2d9cfb701eb8882c9a17b90b28dff37fbe89dd121caa4f8970b98e1d2dd09e4dbfbbf08ee9db38d03a1c9a99502fa89e6af01fac5cbf355000501b6014bcee1a325fb83df14cfd4db0ae6d78505b692e914000501b6018aea9575d1ab24d19722a4b315fdc10f000701b601aaa502000501b6013cf31efb210c9707001a01b6018c010200000f8102000c9f2af5098614a6facacad3099dac8ad0bd06e2a8ee98f10389e483c5bf01eca2b5a9d97be1a283c738a0c9d38921e0ac989f0ba08eddb509eb92e58708f486b2e503a3dbccad02fc8290f701fbea949b5a000601b60180b6cb2693fba714dd9ac30aede39d05b9dae113000601b601c5ad75d1ab24e99f22a4b3168bf90e000701b601acbd02000601b6019b1efb210c9f06001901b6010f8002000501b601fb02000ca32af9098614adcbe1dd8709a0ae89c1c906e4c3f5f4ad038ae4d8c0c301ecefced9f57c89d9feab38b2faade521ebafe8a30ba3e5a2e109eeae99eb08f6faf2d103a4e4ddf902fcfea69b01fcbcb8af54000601b60199a19f26a0b78b14e3fdb70af1a9a905bbbedd13000501b6018bf2f975d1ab24f5a322a4b31693950f000701b601adc902000601b601af1efb210ca306001a01b601fa01000501b601ef02000cab2b81098614baee9081ef09a6b287a3e106e8fa85aba5038ce682b6cb01ee8a81baad7cdac9f3f338d7dbe39d2281b788ab0bab92adb909f4e583b308fce3f2a903a6f7819102fef6d0e301fde180d754000601b601caf6c726b9aed314f1c39f0af8b5c105bf86d513000601b601ce9175d1ab258dab22a4b316a1cd0e000701b601afe102000601b601d71efb210cab06001a01b601ee010200000ee902000caf2b85098614c1bfa794a309a9b48694ed06eb958d86e1038de6d7b1cf01eed79aeac97d8381eed738ea8cbdf9228cbad8af0baee8f2e509f880b89708ffd8b29503a88092dd02fff2e68701feb3a4eb5a000501d4014ce3e19b26c5eab714f8a6930afbfbcd05c0ead114000501d4018cfbdd75d1ab2599af22a4b316a8e90f000701d401b0ed02000501d4013deb1efb210caf07001a01d401e8010200001f010101010a0f30181107150101010f030103010101161c000701de010ed502000cbd2b93098614d8dbb894d909b3fb82a0d706f2f3e886f30391a980e09d01f0e5b3d3ab7e90c5dcb539aab6fbbb22b387b0bd0bbbd7e5bf0a83a0b0f50989f091cf03abe090a70383a5b0c50280d3a3b155000601dd01bad6c126f1bbd5159080a90b88b0f705c788c313000601dd019ba775d1ab25c3bd22a4b316c28b0e000701dd01b4d702000601dd01b11efb210cbd06001a01dd01d4010200000d3e150318080b040304060903010e00000013032604082803051602181003060e26000a04a7010cc12b97098614dfaccfa78d09b6fd8191e306f58eefe2af0392a9d5dba101f1b2cd83c77eb8fdd79939bce7d69722be8b80c10bbfaeaaeb0a86bbe5d9098ce4d1bb03ace9a1f30384a1c5e90281a5c7c551000601b301d3c19526fdf7b91596e39d0b8bf78305c8ecbf13000501b3018ec8f375d1ab25cfc122a4b316c9a70f000701b301b5e302000601b301c51efb210cc106001a01b301cf01010000000cc72b9d098614e9a6b282db09bbbfffbbb506f8b7bbabc90393ead593e701f2a6b38bf17ef5d1cfaf39d8b0dea122ced0b8c70bc4f092ed0a8ba4f4ef099193b19d03aeb6fca50385dbe5df0282a0fde357000501ba014df8e1932790d18f15a0f7cb0b91a09505cbc2b914000601ba018da575d1ab25e1c722a4b316d4910e000801ba01b501000601ba01e31efb210cc706001a01ba01c701010000010700810ec502000cc92b9f098614eccefdcbf509bd80fef3fb06f9c4ff99a70394aaffd1a901f2ccffe3ff7f89edcce139e1c98bcf22d492a0c90bc6dbb5c30a8cf2cfa10992cdd19303aefbc58b038699f0b10282ca8fed0197d1ecb74e8596bd2796ef8115a4a9850b93839b05ccb4b702e0f481018fa48b75d1ab25e7c922a4b316d7df0da6ed06edd703b7fb01efaf7db13eed2299210cc90bb30aa90983038101e701a5694d372321150f0b07050301130ec4010201bd00370101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_02Block2 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1459,2,true⟩],1583,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 256 0xeeb0200053f01d7020f01010401010106120c3802010113051519010214050ed51a00053501d10245030c0c1008111802020201181805100301121500053901c90100051b01c702132128262304010119010a050ec5020300000ec11600051e01b90213021b080c2d0402012114060a01010210050200000eb71900050601af0100050601a3010005060189020100000e830700052501ff02150a0201011009080e2d0201010130130202010114050dfd020300000dfb2000051a01e1020f221a0c160130010d010a010c0f00052001dd0100052001db022c1c14041c1103181b06090d000601010112050200000dd1020100000dc302011000430101000100
      (by decide) ⟨791, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_02Block3 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1459,2,false⟩],1461,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_02Block2 (.nil))
      34 165 0x10a902110201033002010e1b070c0c17010b0a0301120510a70203000010951f00051e0191021014181812100b0231020c0102050201100502000010890201000010851f00050601ff0100050601f30100051c01dd021503180e0a18172b0302010513010e050200000fc91700050601bb0100050601a701000506019d01000506019701000506018d020100000f810700050601fb020100000ef102010900430101000100
      (by decide) ⟨730, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_02Block4 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,2,true⟩,⟨1459,1,true⟩],1583,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 285 0xeeb0200053701d70204101701701f3407040802010c050ed51200053501d10268050a011818160216020b0d0e0307090f01121500053901c90100051b01c7020d0415201942120607010a050ec51000054901c10100051e01b9020b0204010101182c621608080c18091010050200000eb71900050601af0100050601a3020100000e8b026b080201011401082408171930010e050e89020300000e832000055001ff021504040d0a34080d0330080803010101010212050dfd1800051701fd020a121b2410181c0c050101020c050dfb020300000de1021306031810140c0814181f0208080e2800052001dd0100052001db021c1408102504072f0107020304050101010112050200000dd1020100000dc502012300430101000100
      (by decide) ⟨791, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_02Block5 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,2,false⟩,⟨1459,1,false⟩],1461,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_02Block4 (.nil))
      34 205 0x10a902130d1816022d0201181a040b020101010102120510a70203000010951f0005220191021b192905020d010201020202012907090703020414050200001089020100001087020e070101091d39022f1207010c0510853400055901ff0100050601f30100051a01dd020710071a0f2e023a010601080c050200000fc91500050601bb0100050601a701000506019d010005060197020100000f8f021904092009191302010101181816020110050f8d020300000f832200050601fd020100000ef102010900430101000100
      (by decide) ⟨730, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_02Block6 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1453,1,true⟩],1609,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 2468 0x10700810ecf02000cc92b99098614e1d2a0b7ab09b882bda4e506f5f0e092b90392d694b6f701f1cda5ede17ec6fbb9bf39c3959a9122c1f38fd70bc0d1859d0a87ca86ff0992cdd19303ad98d7d5038699f0b10281c281b359000601b3018596bd27829f9f15a4a9850b93839b05c9bba913000501b3018ed8d57593b525e7c92292ad16d7df0f000701b301b7fb02000501b3013eed2287210cc907001a01b301ce010006079501cd2b9d098614e89ff8c9f709bb82f0fed906f88ad2edfd0393d6a5d4f301f29a96ccc57eef9e8fdb39d5bc9eb522ccf0f8d30bc4a5d2f10a8ae3e39b0995c290ff03aea1a18903879685d5028293fa9f50000601b3019e8191278ed4bb15ab8bf90b96c9a705cb9ead13000601b30186897593b525f3cd2292ad16defb0e000701b301b98702000601b301812287210ccd06001a01b3010612e6010cd32ba3098614f294bce5e909bfc3bec5c706fbb1bef7a3039596bfc1ed01f38dbfdadb7fabd2918539f0f6e4eb22ddadd68d0bc9e4c7af0a8fcaadc50999f0f0e103afee8f970388d0a5cb02838eefc151000601b601c3a18f27a1a4a515b5a0a70b9bf2b905cdf2f313000601b601ca977593b52685d32292ad16e9e50e000701b601bad902000601b6019f2287210cd306001a01b601c101000505dd01bf02000cd52ba5098614f5bba8ef8f09c183d8b2c106fcbeb8a5850395d6c890eb01f3b3f88a8d7fbfe3bc9339fa8aa6fd22e2eccacb0bcbceee990a91979bd3099bab90d703b0b2b3f103898eb09d0283b7ebf754000601c801cfd6b927a7bef315b8d1e10b9dd5bf05cee4b513000501c8018fe0f17593b5268bd52292ad16edb30f000701c801bb9f02000601c801a92287210cd506001a01c801be010200001212781904191e0607060a1000070ff0010eb702000cdb2bab098614ffafed8b8109c5c4a5f9af06ffe5a4aeab039796e1fde501f4a7a198a37ffc97bdbd3a95c4edb322f3a9a8850bd18de2d70a95fde5fd099fd9f0b903b1ffa1ff038ac8d0930284b2e19955000501b1014ef4f6b727ba8edd15c2e68f0ba2fed105d1b8fb14000501b10190a4ff7593b5269ddb2292ad16f89d0f000701b101bcf102000601b101c72287210cdb06001a01b101b6010200000eab02000ce52bb5098609cd85a79a910785a68393950399d78d88db01f5e7bb859d0180e0ee95833ac3a6b88d238ee3eebb0bdaa1a4e90a9dfe8cc309a6fd908703b4d4d9c1038cff85ad0285ffcfa755000501ae014fb3818927d993e315d3ddb10babedef05d5f0c514000501ae019196c17593b526bbe52292ad178aa30f000701ae01bfcf02000501ae013ff92287200ce507001a01ae01aa01000502df010cf92bc9098609dc87a9dbd50790a7c0dce9039ed7e39ec701f8e7eedf910182aa9bc48f3b9ee9cdc123c5d8fba70becc8a98d0aadfed9cf09b5c3cfa303b9ffc8c50391ebefe1028999abc34c000601b101af96ad28979def15f5cbf50bbdccab05dedfd913000501b10192f9c57593b526f7f92292ad17aeaf0f000701b101c58b02000601b101dd2287200cf906001a01b10191010100000e8b02000cff2bcf098609e0c7f7a2c30793ceace68f03a097fd8bc101f9db97eda70182e6cfc5b93bbaa493f723d695d8e10bf2879dcb0ab2e5a3f909b9f2af8503bbccb6d30393a68fd7028a94a0e555000601ae01d4b6ab28a9edd915ffe0a30bc2f5bd05e1b49f13000601ae01bdd3759dfd2789ff2292ad17b9990e000701ae01c6dd02000501ae0140fb2287200cff07001a01ae018a01000606da01832bd3098609e3c8aafcb70795e89fc1d303a1988ea9bd01faa888cc8b01838ef29bd53bcccb989b23e193c1dd0bf5dbeb9f0ab5ff809509bce6eef103bcd580870394a2a4fb028ae699d14b000601ae01eda0ff28b6a2f51686c3970bc6bbc905e397a313000501ae0193eb8775c2892796832292ad17c0b50f000701ae01c7e902000601ae018f2287200d8306001a01ae018501000606cd01852bd5098609e588c4e9b10796f598efb503a1d896f8bb01facec0fbbd0183a383c6e33bd5dedaad23e6d2b69b0bf7c692890ab7cbeea309bea18ee703bd99a4e10394e0afcd028b8f968701978283a950f9d6a928bcbdc31689f4d10bc89ecf05e488e564000501aa019481e175d48f279c852292ad17c4830f000701aa01c8af02000501aa0141992287200d8507001901aa010e83010100000de902000d9d2bed098607a490c994cd03a7d8feaca301fe9be5b495018594d3cc8b3cc3c8f48524a8c5ac830c8dc1e4810acae697cb09cfdc8def03c3ccdd99039ac9afa5028efaeb8f7b94f6c154000501aa01dad8b903000901aa01aac1b903000601aa01929977acd727e49d2292ad17efab0e000701aa01cef702000601aa019122871f0d9d06001a01aa01e801000501aa01e502000da12bf1098607a6aabbf09103a8d98fca9f01fee8d692f90185bcf6a2a73cd5eff8a924b3c394ff0c9196b1d50acdfff3e709d2d0cddb03c4d5a6cd039bc5c4c9028fcce3fb7bba96954d000501aa01e6b2ed03000a01aa018fed02000601aa01bfcd77d0e327f0a12292ad17f6c70e000801aa018301000601aa01a522871f0da106001a01aa01e4010200000de302000da32bf3098607a7b7b59df303a99998999d01ff8f8ec2ab0185d187cdb53cdf83babb24b98289bd0c9380d8bf0acfcce1f509d48aedd103c599cba7039c83cf9b028ff5e0b17bcce5ff46bcd6f126eca0875b000901a101acf78703000501a10196d6a777e2e927f6a32292ad17fa950f000701a101d0c902000601a101af22871f0da306001a01a101e201020000000dad2bfd098603abd9c3a4930280cfa8afa50186b5dea4fb3d8ce5859524d4bccff30c9c949ad10ad7cd88bb09dbae8d9f03c7ef82e9039eba84b50291c2cebf7ca9f5914a000501950189c289030009019501b0fb8903000501950197c7e978bd872894ad2292ad188c9b0f0007019501d3a702000501950142e122871e0dad07001a019501d7010006019501b92c8909860187aec6a7cf3dc3da928124f5b68ae70ca79283cd0ae19a9d8f09e48bcce303cb88df8503a1aec4a10293b8b9837d99d48d370005019501acd1a5030009019501b5e6a5030006019501d08579a9ab28b8b92292ad18a1ef0e0007019501d6cb0200060195019d22871c0db906001a019501cb0100050195010dbb2c8b09860187c2d7d2dd3dccedd49324faf4ffa50ca8fcaab70ae2e78b9d09e5c5ecd903cbcd83df03a1eccef30293e1b5b97daca3f746bcd6f127b2bebf139c97d90a88d5c705b6cdbf02dfba9f0198e6df79bbb128bebb2292ad18a5bd0da6ed06ea8903d79101eeb17cef43a722871c0dbb0bad0aa90983038101e701a5694d372321150f0b07050301130dc90101019200370101000100
      (by decide) ⟨804, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_02Block7 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1453,1,true⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_02Block6 (.nil))
      31 2261 0x1070081000bf32ac3098620e0d3f4eccf13d3cbf9a7c908f7b9e5d7e706c6c3fde2c302fd93a1f2cd01e4d8adf7fb77e591fbe536b9cdfe8b20d5e1feed0af1f5ffcf09c2e188a508d484f4c10396a0adb702f1aca6eb01f3e09ba15c000501bc0149efa1af24f7a7851492dac70ac6e09905a3aa9314000601bc0188b76baed923e4f32292ad15bcc509e1ab069ad503a0b917000601bc01bf1efb220bf306001a01bc01d101000510a501c502000bfb2acb098620f6d6effff713e0e7a9cce108fdbacd8bcf06caf7e399cb02ff93c4aec501e5f28fb5c378b5d7a89d36de9c86d320ebddd0e50af99f9af709c994c0dd08d9edf4990398b1c09f02f3a4d1b301f5848cf95a000601bc01a0f6d7259091bd14a0a0af0acdecb105a6f09b13000502f20187e39f6bf6f123fcfb2292ad15cafd09e7f3069ad503a2d101d8dd71c33be71efb220bfb24001a01bc01c401000501bc01b102000c872ad709862197dba8dcf313f4d0b284c50986bbe899ab06d1c5bbac97038293f888b901e7d8e1d1ef79aebfaaf137959193bf218cd78bd90b849d83f309d2e1d5b108e2cbb3dd039bcb9cbb02f699919f01f6f9f7bd5a000501b6014aebb6d325b5b19114b4c98b0ad8bed505ac99a702f59cdd0188ebbb7593b524a1872292ad15e0d128000701b601a5f502000601b601a31efb220c8706001a01b601b001000501b601a702000c8d2add098613fec4f6a0b7098afcb5e09906d4eca7b5bd0383d491f5b301e8cc8ae08579eaf3ac9b37b0cbd9f5219d93e9930b89dbf8b109d7c89fdb08e6fa93bf039d988ac902f7d3b19501f7f4ecdf54000601b60190d6d125c880fb14beddb90adde7e705aeeded13000601b601afc97593b524b38d2292ad15ebbb0e000701b601a7c702000601b601c11efb210c8d06001a01b601a601000501b601a102000c912ae10986148592ceb383098dfce9ba8d06d7869a91810384d4a393af01e998fbbee97a939682b737c2f2de9921a891d28f0b8db0c68509dae1fbf708e9eed3ab039ea0d3fd02f8cfc6b901f8c6e5cb54000601b601a9c1a525d4b69714c5c0ad0ae1adf305b0d0f113000501b60189dcfd7593b524bf912292ad15f2d70f000701b601a8d302000601b601d51efb210c9106001a01b601a00100050386019702000c972ae70986148f8792cef50992bdb780fb06daad869aa7038694bd80a901ea8ca4ccff7acfca83e137deada4cf21b8ceafc90b92efbac309dfc8c6a108ee9db38d039fedc28b02fa89e6af01f9c1daed54000501d0014bcee1a325e7868114cfd4db0ae6d78505b3a5b714000601d001a18b7593b524d1972292ad15fdc10e000701d001aaa502000501d0013cf31efb210c9707001a01d00196010200001e12081004140b0602020201180c0c100801121800070384010f8b02000c9f2aef0986149ca2c2f48d0998be9eb4e306dee0ebd1af038894dfbca101eba6868ac77ba08fb0993882fbad9721ceca81c10b9a98d5eb09e5fbfed908f486b2e503a1fed4f302fc8290f701fae5ccc555000601b60180b6cb25fff0b914dd9ac30aede39d05b6ebbf13000501b6018afbf37593b524e99f2292ad168bf90f000701b601acbd02000601b6019b1efb210c9f06001a01b6018a010200000f8502000ca32af3098614a2f09b86d9099bbed28ed706e0fadeacf3038994f0da9d01ebf2f6e9ab7bc8b286b53895a2b1bb21d9c7eabd0b9deda3bf09e995daf508f6faf2d103a3879ea702fcfea69b01fbb7c5b15a000601ce0199a19f268ca5d514e3fdb70af1a9a905b8cec313000501ce018ba9a77593b524f5a32292ad1693950f000701ce01adc902000601ce01af1efb210ca306001901ce010f84010200000119090f24030403011918080904010316000901ce01f902000cab2afb098614b08bcbabf109a1bfb9c2bf06e5aec3e3fb038b9593969501ed8cd8a6f37c98f7b2ed38b9f0ba8321efc3bcb50ba596bee709efc993ad08fce3f2a903a598b18f02fef6d0e301fcdbb78954000601ce01caf6c726a5908d14f1c39f0af8b5c105bc94cb13000601ce01848f7593b5258dab2292ad16a1cd0e000701ce01afe102000601ce01d71efb210cab06001a01ce01f801020000030202020201055b5b0203470c0b0e0d1016000704c7010ef302000caf2aff098614b6d9a3bebd09a4bfed9cb306e7c8b6bfbf038c95a4b49101edd9c985d77cc19a898938cc97bea721fac1a5b10ba8eb8cbb09f2e2efc908ffd8b29503a6a0fac302fff2e68701fdadaff555000501b6014ce3e19b26b1c5a914f8a6930afbfbcd05bdf7cf14000501b6018cb1c37593b52599af2292ad16a8e90f000701b601b0ed02000501b6013deb1efb210caf07001a01b601f2010200000edf02000cbd2b8d098614cde997ffc709af81a2978906efa387ffed038fd5e0dd8301efe6d3d1b57dce93b6eb398ca08da522a0f9d4e30bb5d39ca109fdfcf2ab0989f091cf03a9fefbb90383a5b0c501ffcc96ef5a000601b301bad6c126dcffcb159080a90b88b0f705c4929d13000601b301d0b97593b525c3bd2292ad16c28b0e000701b301b4d702000601b301b12287210cbd06001a01b301de01020000000cc12b91098614d4b6f0929309b281d5f0fd06f1bcfadbb10390d5f1faff01f0b3c4b0997df6b68d87399ec791c922abf7bddf0bb9a7e9f50a8196cec7098ce4d1bb03ab87c4ed0384a1c5e902809e8fdb57000601dd01d3c19526e9b4e71596e39d0b8bf78305c5f5a113000501dd018dfded7593b525cfc12292ad16c9a70f000701dd01b5e302000601dd01c52287210cc106001a01dd01d9010100000f0a0431061216010116071003190e0000000f0201010f0846010119131b02010e26000a01ba010cc72b97098614deabb4ae8509b6c2a3b7eb06f4e3e6e4d70392968be7f901f1a6edbeaf7eb2ea8eb139ba81d7ff22bcb49b990bbee6deb30a85fd98f1099193b19d03acd4b2fb0385dbe5df02819984fd01978283a94df8e19326fc84d115a0f7cb0b91a09505c8c9e702dfba9f018ec1fb7593b525e1c72292ad16d4910da6ed06ea8903b7b501eeb17cef3ee32287210cc70bad0aa90983038101e701a5694d372321150f0b07050301130ed1010101b000350101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1321component_02Block8 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1453,2,true⟩],1585,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 182 0xee10200050601db0100053d01d30221010101142311070d0101012c0203020a0b010114050200000ed1021a0701310802021b160209080402010110050ecf3200052b01cb0100050601c30100050601c10100051f01b9020405040318062a1107080c1c11080e050eb7020300000eab1a000506019301000506018d010005060187020100000e850700050601eb0100050601e50100050601e30100050601d90100050601cd020100000dcb02010900430101000100
      (by decide) ⟨792, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_02Block9 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1453,2,true⟩],1461,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_02Block8 (.nil))
      36 214 0x10b50208112f2c0201010c0d15010101020c0305010101141800052c01a101000506019d010005060195020100001091026c1e1e1503090602070f1a06010d05050101120502000010892100050601ff0100050601e90100050601d30100050601c50100050601b30100050601a90100050601a3010005060199020100000f8d021d060d020749010118180c0209020e050f8b020300000f87020100000efb0206020302010901a70f0101041202610e050ef9020300000ef5020602073004146e0901230c0c0d010e050ef302035500450101000100
      (by decide) ⟨730, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_02Block10 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,2,true⟩,⟨1453,1,true⟩],1585,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 184 0xee10200050601db0100053b01d3020203140418180d081b150c0404010401010112050200000ed102192b240409040202011802270105030110050ecf3000052f01cb0100050601c30100050601c10100052301b90211040202030e221c0d04010218180808050412050eb7020300000eab1e000506019301000506018d010005060187020100000e850700050601eb0100050601e70100050601e30100050601d90100050601cd020100000dcb02010900430101000100
      (by decide) ⟨792, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_02Block11 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,2,true⟩,⟨1453,1,true⟩],1461,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_02Block10 (.nil))
      36 226 0x10b5020a2a301502011c100d100a0e00052a01a101000506019d010005060195020100001093020b041932080b02021108071a0a0203011005020000108b1f00050601ff0100050601e90100051d01d5023a1c130118120314050101010c050fd31200053b01c70100050601b30100050601a90100050601a3010005060199020100000f8d020d040401160e3b1b15030d0301020202010112050f8b020300000f87020100000efb020c010404011a11303105010d03010302010212050ef9020300000ef502260307291d1a020b0201010202040e050ef302035c00450101000100
      (by decide) ⟨730, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_02Block12 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,false⟩,⟨1453,1,false⟩],1455,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_02Block7 (.cons fangEightIntervalAt1321component_02Block9 (.cons fangEightIntervalAt1321component_02Block11 (.nil))))
      20 1654 0xb0a01cf020103000601ec0110cd02000bb32a8309861fb0bc9bd28f12e9f0f6fe8908c7b3aab9a706a3a5d2aa8302ed918e938d01db8aa28bbb72e0e798a53494ddb9cb1fa684efad0ab7aca58f098fc5c4e508a5bcf78103859796f702e1e9d2ab01e9c18de10197d1ecb74deb84cb23b0d3c5159d98c30b8fa59d06b7b9ad038495e50181b1f775d1ab66ed9922a4b32292ad14c98509aceb069ad5038ef90194000501ec0138ff1efb230bb307001a01ec01cc010200000e02090f0a1107130515030c0c18020c0a01120000000f150f06031818170114041b09070501102c000b06a601bf2a8f09861fd1c0d4af8b12fdd9ffb5ed08d0b4c5c78306a9f3aabccf02f091c1ed8101dcf0f4a7e773d9cf9af934cbd2c6b71fc6feaaa10ac2aa8e8b099992d9b908ae9ab6c50388b0f39302e4de929701ebb6f8a50198f1bed34ebcfdb723d5f39915b3c58f0b9affd106be9ca10387aeb90182ba9376cd9767d9bd22c8bf2292ad14ded909b6d7069ad503929d018f000601c001bb1efb230bbf06001a01c001b301000a02fc01c92a9909861fed84aea79d138e9c9be4ab08d7f5c6e7e506afb489a1b902f2d1ecf7f701deb18e94e174bea5f2bf34f9b491911fe2b8f0d70acbbdd09d09a192ffff08b5bdd693038b86aad502e794c7b101ed83e6b30199f6c3954f81a29123f4f89f15c694f90ba4e0a706c3eed7038a82ff0183abd577b4b168b3db22e6c92292ad14f0df09bef1069ad50394fb018f000601bc01ed1efb230bc906001a01bc019f01000604e601cb2a9b09861ff2c58d8c871391c387edd108d9b5e0d4df06b0c182cf9b02f391f5c6f501ded7c6c49374d2b79dcd3582c7d3a31fe7f7e5950acda7f78709a2dfee8d08b6f7f689038bcacfaf02e7d2d28301edace2e9019a9190ef4f8ef6a323fb92ed15c9f1db0ba6da8506c4ff95038ac78d0183c2af77c98368c5e122eccb2292ad14f4ad09c0c3069ad50395c1018f000501c00139f71efb230bcb07001a01c0019b0101000001070081000bcf2a9f09861ffdc6cad5db139890e0809d08dcb694aed306b2daf5aadf02f49286e4f101dfa4b7a2f774fad9f3e93594eed7c71ff2f5ce910ad0fcc4db09a5f9caa908b9ecb5f5038cd398e302e8cee7a701edfedbd5019ac6aca34faa9ec72487c88915d1ab9f0baacdc106c7a091038bcfa90183efe377f2a768e9ed22f8cf2292ad14fbc909c3e7069ad50396cd019a000601ea018b1efb230bcf06001a01ea0193010100000c240a0905181305180e09010b01010404020101140000000b024115010a0230031401010c2a000a05f6010bd12aa10986208387a9bac5139bb7cc89c308ddf6ae9bcd06b3e7eed8c102f4d28fb3ef01dfcaefd2a9758eeb9ef7359e8299d91ff8b4c2cf0ad2e6ebc509a7c6b8b708bba6d5eb038d97bdbd02e98cf1f901eea7d88b019ae0f9fd4fb7f2d9248de2d715d588810bacc79f06c8b0cf038c93b7018486bd7886f968fbf322fed12292ad14ff9709c5b9069ad50397930190000601bc01951efb230bd106001a01bc018f01010000000bd52aa50986208e88e7849913a285a49c8f08e0f6e1f5c106b681e1b48502f5d2a0d1eb01e097e0b18d75b78df59335b0a99dfd2083b2abcb0ad6bbb99909aae094d308be9b95d7038ea086f102ea89879d01eef9d0f7019b9695b14fd39afd249a97f315dcc1c50bb0badb06cad1cb038d9bd30184b3f178b09d699fff238ad52292ad1586b309c8dd069ad503989f0196000601bb01a91efb230bd506001901bb011087010100000ffd02000bdb2aab0986209ecb83b2d713abf9e8b88108e5b7afbcaf06b9a8cdbdab02f792babee501e18b89bfa375f3c1f6bd35cbe3e4b32093ef89850adbfaadd709afc6defd08c2c9f5b9038fecf4ff02ebc3a79301eff4c6996d86b79748daa1b724ace7dd13ea898f0ab1bbd10598d7fb79000501bc0184f7ff69d691239cdb2292ad15919d09cdd3069ad50399f118000501bc013ac71efb220bdb07001a01bc01fc010200000fe702000be72ab7098620bfcfbc8fd313bfe2f0efe508eeb8caca8b06bff6a5cff702fa92ee98d901e2f1dbdbcf76eca9f9913682d8f19f20b4e8c3f90ae6f896d309b993f3d108cba7b4fd039386d19b02eeb7e6ff01f1eab0dd01978283a949a4e1b324d287b113feb1eb0abc8df5059e818702dfba9f0186809b6ac2b523c0e72292ad15a6f109d7bf069ad5039d9501d8dd71c33b831efb220be70bad0aa90983038101e701a5694d372321150f0b07050301130fe6010201bf00250101000100
      (by decide) ⟨727, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_02Block13 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1451,1,true⟩],1611,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 2350 0xecd02000ccd2b9b098614e4cac4c39109b9adc2879f06f6ee96ebdb03938f9682b501f1efc0b4d37ed8f0fd8d39cba7dbe322c6e4d0d50bc2a1c5c70a8980adcd0995c290ff03add5b9ef03879685d50281e6bca955000601ba019e81912787e2ad15ab8bf90b96c9a705caa0ab13000501ba018eecef74fee325f3cd228cab16defb0f000701ba01b98702000601ba01812281210ccd06001a01ba01cc01020000010700810ec502000cd32ba1098614eebda99f8f09bdedaa82c106fa94b8b5850394cf8e80eb01f2e2d59a8d7f959aac9339e6ddb6fd22d79ebacb0bc7dfbe990a8de68bd30999f0f0e103afa283f10388d0a5cb0282e19bf75e000601b301c3a18f279aaef315b5a0a70b9bf2b905ccf4b513000601b301b0f174fee32685d3228cab16e9e50e000701b301bad902000601b3019f2281210cd306001a01b301c401000602e901d52ba3098614f1e3cae8b909bfada280f706fba198f89303958f8baafd01f38986e6cb7fa9a8919539efefaadb22dcdcb39d0bc9c9bbdf0a8fb2d5d5099bab90d703afe69cc703898eb09d02838a919150000601b601cfd6b927a0c8b515b8d1e10b9dd5bf05cde5e313000501b6018fc7c774fee3268bd5228cab16edb30f000701b601bb9f02000601b601a92281210cd506001a01b601c101000502e401bb02000cdb2ba9098614fbd6afc4b709c3ed89fc9906fec7bac1bd0396cf83a9b301f3fc9bcc857fe5d1c09b3a8ba585f522ed969d930bcf87b4b10a9498b3db099fd9f0b903b1b2e6c9038ac8d093028484f0df54000501ae014ef4f6b727b394fb15c2e68f0ba2fed105d0b9ed14000601ae018bc974fee3269ddb228cab16f89d0e000701ae01bcf102000601ae01c72281210cdb06001a01ae01ba01000602df01e52bb3098609cbace1f4a70784879d918303998ef5fc8d01f5bc93cabb0180ca96b9a53ab8fec8cb2388cbf8ad0bd899a88f0a9c97a5e509a6fd908703b487e1f7038cff85ad0285d1bae14b000501b1014fb3818927d294c515d3ddb10babedef05d4f0d314000501b10190fcf774fee326bbe5228cab178aa30f000701b101bfcf02000501b1013ff92281200ce507001a01b101ad010100000e9502000cf92bc7098609daac91e4c3078f86e2b08f039e8edba1c101f8bc83c7a7018293a0abb93b94b1cdf723bfb7aee10beabd8fcb0aac9589f909b5c3cfa303b9b1d8d30391ebefe10288eacee555000601ae01af96ad289093d915f5cbf50bbdccab05ddde9f13000501ae0192dfd374fee326f7f9228cab17aeaf0f000701ae01c58b02000601ae01dd2281200cf906001a01ae019401000504a6010cff2bcd098609deebf9dfe50792ad83f9b9039fced39ff701f9af98ace10182cfc9dabf3bafe7a99123cff198d70beffb889d0ab0fae7ff09b9f2af8503bafea2d50393a68fd70289e5aeb34c000601c701d4b6ab28a2e09f15ffe0a30bc2f5bd05e0b2a913000601c701a3d5759dfd2789ff228cab17b9990e000701c701c6dd02000501c70140fb2281200cff07001a01c7018d010100001a010311061918050e1d2d02010113000808a3010e8902000d832bd1098609e1ebe9dcd10794c6c4ffd503a0cecdf49b01f9fbfbc5dd0182f7e5a4c33bc28b90cd23daed89fb0bf3cf83a90ab493fc8309bce6eef103bc86d4810394a2a4fb028ab798e750000601b101eda0ff28af93a31686c3970bc6bbc905e2958513000601b101d18175c289279683228cab17c0b50e000701b101c7e902000601b1018f2281200d8306001a01b10188010200000e8702000d852bd3098609e3abe1db870795d3a5c2e303a18ecb9ead01faa2ad929b01838bf389c53bcb9d84ab23e0ab82cd0bf5b980ef0ab5e0c68509bea18ee703bccaecd70394e0afcd028ae08e810196e7b5cf50f9d6a928b5ace562000901a701e386b303000501a70193e7d775d48f279c85228cab17c4830f000701a701c8af02000501a70141992281200d8507001901a7010e8601020000000d9d2beb098607a2ecabe88b03a78eab988501fdef80a8830184fd98c5dd3cb8f3f19324a292aaa50c8bb0e3b70ac8f7be9d09cfdc8def03c2fd94df039ac9afa5028ecb8cb97aff9cf751000501a701d3efbf03000901a701aac1b903000501a70195f7df77acd727e49d228cab17efab0f000701a701cef702000601a7019122811f0d9d06001a01a701eb01000601a701a12bef098607a585eceea703a88ea5eca901febbe3c0ff0185a5b48fe13ccb97d8cf24ad8e9bc90c8f84dec30acc90d2a109d2d0cddb03c485c68b039bc5c4c9028f9cf6ed7ba4b68349000501a701dfc7eb03000a01a7018fed02000601a701a58b77d0e327f0a1228cab17f6c70e000801a7018301000601a701a522811f0da106001a01a701e7010006049001a32bf1098607a692cdb1b503a8cea396bb01fee2958dbd0185b9c1f4e33cd4a9ccad24b2cc949b0c90eedc890acddd9ca309d48aedd103c4c9dee1039c83cf9b028fc5ec877bb782c946b0a1c726e5b48151000901a401acf78703000501a40196bbe177e2e927f6a3228cab17fa950f000701a401d0c902000601a401af22811f0da306001a01a401e5010100000ddb02000dad2bfb098603ab8e95e9950280a28d8bf301869e86eded3d82838f8324ce81efb50c9a80cfe70ad5dc8ead09dbae8d9f03c79eda8f039eba84b5029192b6897c9481a74d000501c50182d0ef03000901c501b0fb8903000501c50197ad8f78bd872894ad228cab188c9b0f000701c501d3a702000501c50142e122811e0dad07001a01c501da01020000062f121a2c0405070b01030101010e0000001e1237050a0c02062802070b05020e26000a02b7010db92c870986028288b6d6e7018796d9cbf93db8eec5b724eef5c3a10ca4fcc18b0adfa7cab909e48bcce303cab7ee9303a1aec4a1029387f5a57d83cccb3e0005019501a5d9f3030009019501b5e6a5030006019501b59379a9ab28b8b9228cab18a1ef0e0007019501d6cb0200060195019d22811d0db906001a019501cd0100050195010dbb2c8909860187aae7b0fb3dc280b99524f4b3bbf30ca6e6bed10ae0f494bb09e5c5ecd903cafc86e903a1eccef30293b0eabf7d96999146b0a1c727abc6891398e69f0a86f2c105b6cdbf02defca90198cbe979bbb128bebb228cab18a5bd0da6ed06e8ef03d79101ee877cd943a722811c0dbb0bab0aa90983038101e701a5694d372321150f0b07050301130dcb0101019200350101000100
      (by decide) ⟨805, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_02Block14 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1451,1,true⟩],1499,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_02Block13 (.nil))
      35 2710 0x108102000bdb2aa909862098f3fce4b113a8c5caefb708e3f18ae19906b89798fabd02f6d0aea0b301e0e3b5ad8575dedeff9b35c2ab96f5208e99f4930ada88d1b109adf3b2db08c2c9f5b9038fa6bbc902ebc3a79301efcaa3df6cf39bf148daa1b724a6b3fb13ea898f0ab1bbd10597e2ed73000501d00184e0c969d691239cdb228cab15919d09cdd3069ad50399f118000501d0013ac71efb220bdb07001901d001108001020000041d1304011477011c170d0d0c13000714b2010feb02000be72ab5098620b9f2ccc1d513bcab94a7b308ecf0dad7dd06bee3dc8d9102f9d09e9d9f01e2c9def7f976d7b1dda735f996cda920af8dc7ff0ae584c2d509b7beeee708cba7b4fd0392bfcfcd02eeb7e6ff01f1bfe2fb5b000601b901a4e1b324cbcd8713feb1eb0abc8df5059d8b8113000501b90185e8cd6ac2b523c0e7228cab15a6f109d7bf069ad5039d9518000601b901831efb220be706001a01b901ea01000505e9010bf32ac1098620daf19c9ef913d090dddfaf08f5f0aacea106c5b09f9fe502fcd08e9a8b01e4b088c2ed77d084bbb336b08283dd20d0819beb0af080b3f909c18aaaf308d484f4c10395d8e3d102f1aca6eb01f3b5a29757000501bd0149efa1af24f0e6931492dac70ac6e09905a2b39514000502fa0186f0d16baed923e4f3228cab15bcc509e1ab069ad503a0b918000601bd01bf1efb220bf306001a01bd01d501000901bd010bfb2ac9098620f0f0a6dd9113dda9e484d708fbf08ac7f906c9e3a1ac9d02fed083c2d301e5c9cef4e578a0bbcfbb36d4c9d2d520e5f8feb30af7a8aa9109c7bcd2fb08d9edf4990397e9c6a902f3a4d1b301f4d8f6ff57000601bd01a0f6d72589cc9b14a0a0af0acdecb105a5f8cd02f2a9990187cba974fee323fcfb228cab15cafd27000701bd01a2d101d8dd71c33be71efb220bfb0e001a01bd01c701010300060ea001000c872ad509862191eef6bab513f18fadbcd30984efdabebd06d0afe4bef10381cff3bfbf01e7aff8bfd979998eadc7378bb589892186ecd29f0b82a49bb509d1888f8708e2cbb3dd039b82daad02f699919f01f6ceb69b58000501b6014aebb6d325aee5a714b4c98b0ad8bed505aba0e114000501b60188d3ad74fee324a187228cab15e0d10f000701b601a5f502000601b601a31efb220c8706001a01b601b301000502e901ab02000c8d2adb098613fb829298d10989afc2b9df06d3d686889b03838febbdf501e8a38da59379d5b7dccd37a6eae4a32197a6bc950b87e2948709d5eded8d08e6fa93bf039ccfa4af02f7d3b19501f7c995e954000601b30190d6d125c1b1ed14beddb90adde7e705adf4eb13000601b30197af74fee324b38d228cab15ebbb0e000701b301a7c702000601b301c11efb210c8d06001a01b301aa01020000000c912adf09861481ced5aba5098cafb2b6cb06d5efc78eb703848fe6929901e8eff0be8f79fdd3a6d137b98ecbdf21a2a2adb90b8bb68f9309d987819108e9eed3ab039dd7d5db02f8cfc6b901f89b809d57000601b601a9c1a525cde4f114c5c0ad0ae1adf305afd7c713000501b60189c4db74fee324bf91228cab15f2d70f000701b601a8d302000601b601d51efb210c9106001a01b601a3010100000f9b02000c972ae50986148bc1ba87a30990ef9ab1ed06d995e8d7e10385cfde90cf01e9e385a3c97ab9fcd5d737d4c4a6f921b2dc97af0b90f487e509ddecdf9708ee9db38d039fa49fdd02fa89e6af01f995dfeb5a000501b6014bcee1a325e0b1b714cfd4db0ae6d78505b2abd114000601b60188dd74fee324d197228cab15fdc10e000701b601aaa502000501b6013cf31efb210c9707001a01b6019a01000501b6018f02000c9f2aed09861498dac0accb0996eefaabc506ddc8eae4990387cfd3b99701eafccbd5c17b8ab3e9df37f98bf5f121c8d3f9f70b989bfdfd09e49f879f08f486b2e503a1b582b502fc8290f701fab9b4d354000601b60180b6cb25f997bf14dd9ac30aede39d05b5f18913000501b6018ae3b574fee324e99f228cab168bf90f000701b601acbd02000601b6019b1efb210c9f06001a01b6018e010200000f8902000ca32af10986149fa783bf9f0999eeeaa8b106dfe2abeab50388cfce8dbb01ebc9aeeebd7bb2cfb3e3388bafddad21d3cfeb9b0b9beff98909e7b89ba308f6faf2d103a2bdb3e102fcfea69b01fb8b9f875a000601b60199a19f2685cac314e3fdb70af1a9a905b7d3e513000601b60190e174fee324f5a3228cab1693950e000701b601adc902000601b601af1efb210ca306001901b6010f8802000501b601fd02000cab2af9098614acc089e4c7099feecaa28906e495adf6ed038acfc3b68301ece2f5a0b57c8386c7eb38aff7aca521e9c7cde30ba397efa109edeac3ab08fce3f2a903a4ce96b902fef6d0e301fcaef3ef54000601b601caf6c7269eb0cb14f1c39f0af8b5c105bb999d13000501b6018bebb974fee3258dab228cab16a1cd0f000701b601afe102000601b601d71efb210cab06001a01b601fc01000501b601f702000caf2afd098614b38cccf79b09a2eeba9ef506e6aeeefd89038bcfbe8aa701edafd8b9b17caba291ef38c29b93e121f4c3bf870ba6ebeaad09f183d7af08ffd8b29503a5d6c7e502fff2e68701fd80dea354000501b6014ce3e19b26aae3cf14f8a6930afbfbcd05bcfbf914000501b6018c98e574fee32599af228cab16a8e90f000701b601b0ed02000501b6013deb1efb210caf07001a01b601f601000501b601e302000cbd2b8b098614ca98b7f8c109adae8293ef06ee8892d2eb038f8fabb1a501efbcb3d0e37db882d4fd398298bdf3229af58bc50bb3d1d99709fc9bddbd0989f091cf03a9b3f4bf0383a5b0c501ff9f92d954000601b601bad6c126d6969d159080a90b88b0f705c395bb13000601b601b7bf74fee325c3bd228cab16c28b0e000701b601b4d702000601b601b12281210cbd06001a01b601e2010200000edd02000cc12b8f098614d0e4fb8b9509b0adf290db06f0a1d3d98703908fa685c901f08996e9df7de09e9f813994bca5af22a5f0fce90bb7a5d4a309ffb4f1c1098ce4d1bb03aabca5eb0384a1c5e901fff0fd8d5a000601ba01d3c19526e2c9a11596e39d0b8bf78305c4f89713000501ba018de4eb74fee325cfc1228cab16c9a70f000701ba01b5e302000601ba01c52281210cc106001a01ba01dc01000501ba010700810ed502000cc72b95098614dad7dfe79309b4edda8bfd06f3c7f5a2b10391cf9e83ff01f0fcabcf997e9cc7ce8739aff280c922b6aae6df0bbce3ccf50a849acfc7099193b19d03ac88efed0385dbe5df0280ebdcdb58000501db014df8e19326f595e715a0f7cb0b91a09505c7cca114000601db01a8ed74fee325e1c7228cab16d4910e000801db01b501000601db01e32281210cc706001a01db01d401020000010e0a2f45040d0605010a00000017030d0a0218181203022110021302021024000a01ba010cc92b97098614ddfe81b0bd09b6add28ab306f4d4d5e5bf03928f9bae9101f1a2dd9bd77eb0d5b38939b983f4a722bbe8dfb10bbecdcabb0a85e799c90992cdd19303accd88c3038699f0b1028194d1f50196e7b5cf4e8596bd26fbafa915a4a9850b93839b05c8bdcf02defca9018ebfc374fee325e7c9228cab16d7df0da6ed06e8ef03b7fb01ee877cd93eed2281210cc90bab0aa90983038101e701a5694d372321150f0b07050301130ed1010101b0003d0101000100
      (by decide) ⟨749, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_02Block15 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1451,2,true⟩],1585,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 224 0xee50200050601df0100053d01d702080f03010b0a04180414160101181107180112050ed51800053901d3020103031107161703140201012d100901010112050200000ecf1b00051f01c702211809182305022c0c0b010103010e050ec51400053b01c30100050601bb0100050601af01000506019701000506018f020100000e8b020d1e0118121901010101190e07031403010112050e89020300000e892400050601ed0100050601e90100050601e70100050601db020100000dcf0208040101011801940d02050b110819040810050200000dcd02012200430101000100
      (by decide) ⟨792, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1321component_02Block16 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1451,2,true⟩],1461,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_02Block15 (.nil))
      36 147 0x10b90200051e01a50201180e08027417040514160205070c01100502000010a1190005060199010005060195010005060105470110830200051d01ed020a1f180f391203010208040d0c050feb020300000fd71800050601c90100050601b50100050601ad0100050601a501000506019d01000506018f020100000f890700050601fd020100000ef902010900450101000100
      (by decide) ⟨730, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_02Block17 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,2,true⟩,⟨1451,1,true⟩],1585,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 226 0xee50200050601df0100054101d7020d06070f17041817011818060e010101010112050ed51800053d01d302150405010118070f021008120102031821080202030116050200000ecf1f00051f01c7020f0101150a073a07172a020203010e050ec51400053601c30100050601bb0100050601af01000506019701000506018f020100000e8b0207021b01a403190a08020402170c050e89020300000e891f00050601ed0100050601e90100050601e70100050601dd020100000dcf023d04020212020718170e0404031818090802050114050200000dcd02012500430101000100
      (by decide) ⟨792, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_02Block18 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,2,true⟩,⟨1451,1,true⟩],1461,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_02Block17 (.nil))
      36 220 0x10b90200052201a50208030219110617021601101e0201090403010701140502000010a11d0005060199010005210197021605052a0101180f02050101102015041005109502030000108f0201000010832200051f01ed02090f150d25040631020e040201020e050feb1400052301d70100053e01cb020b040201022f01771009070b04021810080112050fc91800051b01b7021e010104140e0a25040202010218300110050fb5020300000fad1c00050601a701000506019d010005060191020100000f8b0700050601ff020100000ef902010900450101000100
      (by decide) ⟨730, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_02Block19 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,false⟩,⟨1451,1,false⟩],1453,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_02Block14 (.cons fangEightIntervalAt1321component_02Block16 (.cons fangEightIntervalAt1321component_02Block18 (.nil))))
      17 1598 0x10df020c02060848111f12040101090403010202010102141800073f011d01020a0e1503280302031818020b04010301031415000e3d01df0201290403166216011306090d07040c010201120502000010d302030203020119090c110a5f160102121c1902120510d102030035000801fb011a07030a25191f070802010c0000001c0a17010f01811b210b020a1b000501010706bb0100000bad29fb09861f9ab9a0bee712dcd5c6d8f108c1b2c385bf069ef1ecf2fb02eb90ebd79501d9f0c0cdf37290a1ebed33f08fb1831f90899db50ab08389e70989928cad08a18e979f038386848f02e0afb2b501e89d9c8901978283a94db4b4832397e98d158ea5bb0b87bea506b487f3038285ad0180d78f7593b566b7872292ad228cab14be9b09a7f5069ad5038da70192000601d501e11efb230bad06001a01d501dd0100050391010219024305180e080c0c010b000a03a50110d102000bb32a8109861faaf8c8adb912e6c8abb4ef08c5f2ab80e106a2988ebca502ecd0e3d5cb01dae3d5b3ad72cccb9af3348bc58c9d1fa0c387ab0ab5c182b9098df7eab308a5bcf7810384d2ce9102e1e9d2ab01e997fbd70197d1ecb74ddda99d23aab5d31599b9e50b8daabb06b7b9ad0383d1b301819b9175d1ab66ed9922a4b3228cab14c98509aceb069ad5038ef90194000501bc0138ff1efb230bb307001a01bc01d001020000000bbf2a8d09861fcbf7988add12faadf4eceb08cef1faf7a506a8e4d1cef902efd0d3d2b701dcc9fefea173c59df8ff34c2b0c2d11fc1b6db970ac0bcf3dd0997c3a6bf08ae9ab6c50387ebe29502e4de929701eb8dbaf30198f1bed34eaf93d123cfcedf15afe2b90b9982e706be9ca10386e9bf0182a39576cd9767d9bd22c8bf228cab14ded909b6d7069ad503929d0196000601e801bb1efb230bbf06001a01e801b701010000090804031404180a0c0e0c181802160110000000030b0208101718192c10030801010e28000a07bb010bc92a9709861fe7b68598bb138aed9cdbbd08d6b1d2efb306aea4b49ebf02f290c6a59101de89f6fcd774a9e2f28934f08a85a71fdcecb6b10ac9cee7bb099fc298c908b5bdd693038ac0ddc302e794c7b101ecda84f50199f6c3954ef3aca723eecea915c2aeff0ba2e1e106c3eed70389bdc9018394c377b4b168b3db22e6c9228cab14f0df09bef1069ad50394fb0190000601c001ed1efb230bc906001a01c001a301000a02fc01cb2a9909861fecf5e7e881138e93bea4e708d7f1caede906afb194e1cd02f2d0c3cfa301deb0a8c99574bdf0d78b34f99bf9851fe2aaaf830acbb8e58109a18ee2cb08b6f7f689038b84f69902e7d2d28301ed82fa8f019a9190ef4f80fe8523f4e7eb15c68b8d0ba4db9306c4ff95038a81cb0183ab9977c98368c5e122eccb228cab14f4ad09c0c3069ad50395c1018f000501bc0139f71efb230bcb07001a01bc019f01000602fc01cf2a9d09861ff7f5ad878d1394e081b7bb08daf1baead506b1cad5e7e902f3d0bea3c701defd8be29174e68ca18f358bbfe0c11feda6a0a70acf8ce08d09a4a7f6cf08b9ecb5f5038c8da7c502e8cee7a701edd4e4c3019ac6aca34f9ca1c124819aef15cdc3a90ba8cdf706c7a091038b89cf0183d8c577f2a768e9ed22f8cf228cab14fbc909c3e7069ad50396cd018f000601c0018b1efb230bcf06001a01c001970101000001070081000bd12a9f09861ffdb58fd6d3139886a380e508dcb1b2e98b06b2d7b6aaf702f490bbcdd901dfa3bdaecf74fa9a86913594d1d49f1ff2e498f90ad0f6ddd309a5f4c0d108bba6d5eb038cd1c09b02e98cf1f901edfdd9dd019ae0f9fd4fa9f39f2487b4b115d19fb70baac7a906c8b0cf038bcdd10183ef9b7886f968fbf322fed1228cab14ff9709c5b9069ad5039793019a000601bc01951efb230bd106001a01bc019301000501bc010bd52aa309862088b4d4f5df139ed2e693b908dfb1a2e5f706b4f0f7b19302f590b6a1fd01dff0a0c7cb75a2b5d09535a6f5bbdb1ffde08a9d0ad4cad8df09a98dd4d508be9b95d7038dd9f1c702ea89879d01eecfc491019b9695b14fc596db2493e7b515d8d7d30baeba8d06cad1cb038cd5d501849cc778b09d699fff238ad5228cab1586b309c8dd069ad503989f01d8dd71c33aa91efb230bd50bab0aa90983038101e701a5694d372321150f0b0705030113108b010101b900210101000100
      (by decide) ⟨726, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_02Block20 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1447,1,true⟩],1621,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      26 2091 0xec902000cd52b9f098614eab48edb8d09bc80b59de306f8e6da9eaf03948091dfa101f2b3a49fc77efcb1bb9939dbb9b29722d0bc84c10bc5bed6eb0a8be9c9d9099bab90d703aecdedf303898eb09d0282aedbc555000601b601cfd6b92792dbb915b8d1e10b9dd5bf05cbe8bf13000601b60194f374d5bf268bd52280a716edb30e000701b601bb9f02000601b601a921f5210cd506001a01b601c8010200000ec102000cdb2ba5098614f4a3b4b7a309c0bed281ed06fc8be6e7e10395bfc680cf01f3a690b3c97fb8c5c5d739f6e5b6f922e0f087af0bcafad7e50a90cdcf97099fd9f0b903b099efdd038ac8d0930283a98feb5a000501ae014ef4f6b727a5a1b715c2e68f0ba2fed105cebbd114000501ae018fd8dd74d5bf269ddb2280a716f89d0f000701ae01bcf102000601ae01c721f5210cdb06001a01ae01c001020000000ce52baf098609c7fbd7a8d30781c9d18cdf0397fec7e2f101f4e5c4d4f701809ce781e93aa4aee9c722fc9c8c910bd489aedb0a98c9d8a909a6fd908703b2edf2e3038cff85ad0284f591d552000501ae014fb3818927c4968915d3ddb10babedef05d2f0ef14000501ae0190c9e374d5bf26bbe52280a7178aa30f000701ae01bfcf02000501ae013ff921f5200ce507001a01ae01b3010005038a010cf92bc3098609d6f5e1f69f078cc5a5d6db039cfccba7b501f7e4ad97d30181e5a9fa8d3affc1cee323b2f495d50be6a6dcc70aa8c1eacd09b5c3cfa303b895f8ef0391ebefe102888d95a94c000601dc01af96ad2881ffad07000901dc01dbdbab03000601dc01abef74e7eb26f7f92280a717aeaf0e000701dc01c58b02000601dc01dd21f5200cf906001a01dc019b010100001501081220180d032e01080b040101011000000002030201012f010c601b010e1a100217102a000a04bd010cff2bc9098609dbb3fedaa9078feab2a08d039ebbffc8e301f8d799abd50182a1be84cb3b9aedd3c523c3a898c30bebe2ddc10aada5f08b09b9f2af8503b9e1fad90393a68fd7028987c9cf4c000601ae01d4b6ab2894c5ab07000901ae01deaebd03000501ae0192efd9759dfd2789ff2280a717b9990f000701ae01c6dd02000501ae0140fb21f5200cff07001a01ae019301000604b601832bcd098609deb2e79d850792838ffbd9039fbbcd89d701f9a3e1b9810182c9cbb69f3bad8b81b123cea09ab70befb5b3bd0ab0bdf3df09bce6eef103bae9fbf50394a2a4fb0289d997934b000601b101eda0ff28a0f3ff07000901b101e090c903000601b1019cf575c2892796832280a717c0b50e000701b101c7e902000601b1018f21f5200d8306001a01b1018f010100000e8d02000d852bcf098609dff29bbeb307938fbee9bf039ffbb3ea9101f9ca85bfd70182ddd28f893bb699d8a723d3dc9bb10bf19edebb0ab289f5c909bea18ee703bbadfcc30394e0afcd028a81fdf50196b29a9b50f9d6a928a78ba962000901d701e181cf03000501d70193b3c375d48f279c852280a717c4830f000701d701c8af02000501d701419921f5200d8507001901d7010e8c010200001b040203180c32010401010101010612080d030c0b02160000000a0335180c041806200c06010c2d000b05cd019d2be7098607a0a3f18f8703a5f984efc901fd95b68fdf0184cea2b9813ca3c9ebaf2495aca6e90c878ee2a30ac59a8bc109cfdc8def03c1de83eb039ac9afa5028debcf8d7ad3e9e349000501a701c69dcb03000901a701aac1b903000601a701c2eb77acd727e49d2280a717efab0e000701a701cef702000601a7019121f51f0d9d06001a01a701f101000601a701a12beb098607a2bcceead303a6f8d2b0bd01fde1fe9d8b0184f6afead53cb5e7999b24a0a4a8dd0c8ae1b89f0ac8b28f9509d2d0cddb03c2e68587039bc5c4c9028ebd9cd17af8f5df49000501a701d1f1e703000a01a7018fed02000501a70195f08777d0e327f0a12280a717f6c70f000801a7018301000601a701a521f51f0da106001a01a701ed010006049a01a32bed098607a3c8fdd8b903a7b8b990f701fe88a2a3e101858ab6c3bf3cbef5f09124a5e0a9d70c8ccae39d0ac9fe90ff09d48aedd103c3aa85d5039c83cf9b028ee683b37b8bbbdd49000501a401d7dbf503000901a401acf78703000601a40186d577e2e927f6a32280a717fa950e000701a401d0c902000601a401af21f51f0da306001a01a401eb010100000de102000dad2bf7098603a9f7baf39901ffc7d6c58f0185eed7ffd13cecbfa2df24c18caeb90c95d9ba930ad1fa9a9109dbae8d9f03c5fe88db039eba84b50290b2859d7be899d34697b6f326f4eebb55000901cf01b0fb8903000501cf0196f7db78bd872894ad2280a7188c9b0f000701cf01d3a702000501cf0142e121f51e0dad07001a01cf01e001020000120b24012f0109270303100101010e0000001a0203010201190a02053302010118180c040301020101011830000a02bd010db92c8309860281adaeed930186e78094cd3da397aca324e1f4b4950ca0d1bc870adbc2a58d09e48bcce303c9968caf03a1aec4a10292a6ede97cd7bdc73e0005019b0197eb8f030009019b01b5e6a5030005019b0197ffaf79a9ab28b8b92280a718a1ef0f0007019b01d6cb020006019b019d21f51d0db906001a019b01d3010005019b010dbb2c8509860281d3d2f3e90186fb86edb73daca6839924e7b0b58f0ca2bae7850add8ea6f709e5c5ecd903c9da8cfd03a1eccef30292cfd4cb7cea83c54697b6f3279dd59d139283ab0a83acb505b6cdbf02de80bd019895fd79bbb128bebb2280a718a5bd0da6ed06e6bb03d79101edb37cad43a721f51d0dbb0ba70aa90983038101e701a5694d372321150f0b07050301130dd101010198002d0101000100
      (by decide) ⟨810, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_02Block21 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1447,1,true⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_02Block20 (.nil))
      32 2342 0x100e18180c1b0403020f021a0205160f000512ce011905031317111f0101010c0c18030c0a1011000b12ca01872ad1098621869691f5b913ea8da4acef0981d7bf88e106ce84b6e4a50380c7eaadcb01e6dea69bad78eeacb2f336f7fcf49d20fb97dfab0afeb2cab909cdd582b308e2cbb3dd0399f1d69102f699919f01f5f7b3d756000501b3014aebb6d325a1cdd314b4c98b0ad8bed505a9afd514000601b301a39174d5bf24a1872280a715e0d10e000701b301a5f502000601b301a31efb220c8706001a01b301bb01000601b3018d2ad7098613f3fcca8985098695dbeceb06d1a9c3add70382879ecef901e7d192afaf79aac0bdb13793a8f8ff218bcbe2990b83eecbb309d2b987f108e6fa93bf039bbdd7fb02f7d3b19501f6f1e7fd50000601b30190d6d125b493d114beddb90adde7e705ac82e713000501b30188e6fb74d5bf24b38d2280a715ebbb0f000701b301a7c702000601b301c11efb210c8d06001a01b301b101000601b301912adb098613fac6e39be9098994c4afc706d3c2a189a3038386ec8fed01e89ddabcdb79d2cdef8537a5c6a6eb2196c3e48d0b87c1a1af09d5d18bc508e9eed3ab039cc5d99702f8cfc6b901f7c3b5c150000601b301a9c1a525c0c2a514c5c0ad0ae1adf305ade4f313000601b301949774d5bf24bf912280a715f2d70e000701b301a8d302000601b301d51efb210c9106001a01b301ab01000601b301972ae109861484b688f7ff098dd2e193d106d6e7add2d50384c6a0b19b01e990c6d0dd7a8ee1f9c337c0f2abcd21a6f7e6fb0b8cfda2a909dab5918308ee9db38d039e91db8102fa89e6af01f8bde9e750000501b3014bcee1a325d388a314cfd4db0ae6d78505b0b88514000501b30189d88174d5bf24d1972280a715fdc10f000701b301aaa502000501b3013cf31efb210c9707001a01b301a101000601b3019f2ae909861491cabb9dc70993d0b2998906db98e989ed0386c5bbb38301eaa9d6ebb57adefcdceb37e5ad87a521bce7eae30b94a2cea109e0e598ab08f486b2e503a0a1ddb902fc8290f701f9e184ef50000601b30180b6cb25ebe5cb14dd9ac30aede39d05b3fc9d13000601b301b2b974d5bf24e99f2280a7168bf90e000701b301acbd02000601b3019b1efb210c9f06001a01b3019501000601b301a32aed0986149894d4b0ab0996cf9adbe506ddb1c6e5b90387c588f3f701eaf69ef8e17b878a8ebf37f7cab59121c7dfecd70b97f5a49d09e3fd9bff08f6faf2d103a1a9ded502fcfea69b01fab2d2b350000601b30199a19f25f8949f14e3fdb70af1a9a905b5dea913000501b3018adfd574d5bf24f5a32280a71693950f000701b301adc902000601b301af1efb210ca306001a01b3018f01000601b301ab2af5098614a5a986d5f3099cccebe19d06e1e3829cd10389c4a3f5df01ec8faf93b97bd7a4f1e7389c8590e921ddcff0bf0b9f9ad09509eaada3a708fce3f2a903a3b9e18d02fef6d0e301fbd5edbb50000601b301caf6c72690f1c714f1c39f0af8b5c105b9a2c113000601b301ba8d74d5bf258dab2280a716a1cd0e000701b301afe102000601b301d71efb210cab06001901b3010f8302000601b301af2af9098614abf39fe8d7099fcbd4a3f906e3fbdff89d038ac3f1b6d301ecdbf7a0e57bffb2a3bb38aea2bed521e8c7f2b30ba2eda69109edc5a6fb08ffd8b29503a4c1e2a902fff2e68701fca7baff50000501b3014ce3e19b269da09b14f8a6930afbfbcd05bb84cd14000501b3018be7a974d5bf2599af2280a716a8e90f000701b301b0ed02000501b3013deb1efb210caf07001a01b301fd01000601b301bd2b87098614c2f6f7eab509aa87c28dbb06ebd2a7f8e7038e82c0d9e901eee7f3cfbf7d8be191a138ee899f8f228eebf9890bafced38309f8d9b3e10989f091cf03a89de6cb0383a5b0c501fec58aad50000601b301bad6c126c8c3c1159080a90b88b0f705c19bf713000601b30185cb74d5bf25c3bd2280a716c28b0e000701b301b4d702000601b301b121f5210cbd06001a01b301e901000601b301c12b8b098614c9c190fd9909ad86aad09706edeb85d4b3038f828e9add01efb4bbdceb7db3eec2f53980a6ccfb2299e3fafd0bb3a1a8ff09fbf1b7b5098ce4d1bb03a9a5e7e70384a1c5e901ff96d7f150000601b301d3c19526d4f2951596e39d0b8bf78305c2fe8313000601b301b2e774d5bf25cfc12280a716c9a70e000701b301b5e302000601b301c521f5210cc106001a01b301e301000505f9010cc72b91098614d3b0b6d9af09b1c4c7b4a106f190929de50390c1c2bc8b01f0a7a7f0ed7df082cdb3399bd2d1dd22aa97fdeb0bb8dda9f90a80d5bcf3099193b19d03aaf1e9d10385dbe5df0280918c9751000501b6014df8e19326e7b89315a0f7cb0b91a09505c5d19514000501b6018df6d174d5bf25e1c72280a716d4910f000801b601b501000601b601e321f5210cc706001a01b601db010100000ed902000cc92b93098614d6d5c3a2e109b383fbd5cf06f29cc18bcb039181a99cc501f0cdcbf7c37e8489a69d39a4e1a8d322afd3fee50bbac6d4f70a82a1bedd0992cdd19303abb5ea9f038699f0b10280b9f2f95a000601b3018596bd26edcfbd15a4a9850b93839b05c6c29b13000601b3018d9f74d5bf25e7c92280a716d7df0e000701b301b7fb02000501b3013eed21f5210cc907001a01b301d801020000000ccd2b97098614dd9fdcb5c509b682e498ab06f4b59ee797039280f6ddb901f19a9484ef7eac96d7f139b6fed6bf22bacc80d90bbe99aaf30a85b9c2b10995c290ff03acbdebbb03879685d502818bc0bd57000601dd019e819126f9fe9115ab8bf90b96c9a705c8a4a713000601dd01babb74d5bf25f3cd2280a716defb0e000701dd01b98702000601dd018121f5210ccd06001a01dd01d30101000001030a272a0103011306270202020301100000000941010c1c071101071818010c26000a01ba010cd32b9d098614e78f8291db09bac180fcb506f7daabb0c90393c0aafee701f28d8098f17ee8aae2af39d2aadba122cb8083c70bc3d5abed0a8a9dc7ef0999f0f0e103ae89eda50388d0a5cb028285f4e30196b29a9b4ec3a18f278cc48f15b5a0a70b9bf2b905caf7b902de80bd018efea574d5bf2685d32280a716e9e50da6ed06e6bb03bad901edb37cad3f9f21f5210cd30ba70aa90983038101e701a5694d372321150f0b07050301130ecb010101b000370101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_02Block22 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1447,1,true⟩],1455,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_02Block21 (.nil))
      25 2069 0x1030116020c0304030116160502060e02011200000017610c180e010903080a010101010e25000b0ff701b329fd09861f9ff1a1e48d12dff794a2bb08c2f0ac8fd5069ffd86e0e902ebd08edac701da96bc839172a493a08f33f994b1c11f95bfb7a70ab1eabd8d098adcb5cf08a5bcf7810383c9bcc502e1e9d2ab01e8c5d7c30197d1ecb74dc1f2c1239df9ef1591fca90b89b4f706b7b9ad0382c8cf0180edc575d1ab66ed9922a4b32280a714c98509aceb069ad5038ef9018f000501ea0138ff1efb230bb307001a01ea01d9010005088e01040146024301030d0101010402030e000603a60103042f1607131a171501040c0c000f03a801bf2a8909861fc0e49fc28112f3d5dfdae708cbece5d7e906a6c79ff3cd02eecef79da301dbfc94ab95739cbbb58b34afecbb851fb6a7bd830abce2bf810994a4c0cb08ae9ab6c50386e1c09902e4de929701eabac08f0198f1bed34e93c08523c385eb15a89d8d0b95899306be9ca10385dfcb0181f59976cd9767d9bd22c8bf2280a714ded909b6d7069ad503929d018f000601bc01bb1efb230bbf06001a01bc01bf01000604e801c92a9309861fdc99b2faf713848f9ec9e108d3a9eafecf06ac858a98cb02f18df8ffc501ddbbc8ccc37480dcf19d34ddb5edd31fd1d3c1e50ac5f195f7099ca0c9dd08b5bdd6930389b5c39f02e794c7b101ec86c1f90199f6c3954ed7c0d323e1fabd15bae38b0b9ee4d506c3eed70388b2dd0182e69f77b4b168b3db22e6c92280a714f0df09bef1069ad50394fb018f000601ec01ed1efb230bc906001a01ec01ab01010000172c01030f1d020101013d0801011300060afb0110051314211601012d06090803020e0f000501010701c20100000bcb2a9509861fe1d79d9ff51387b4ab939308d4e99f9ffd06ad91b986b102f1cddfdfff01dde1ecd3997494e3ca8734e6c4c4c91fd78fc2df0ac7dac0f5099deccbc708b6f7f6890389f9c3ed02e7d2d28301ecafa8db019a9190ef4ee58dc923e891e715bebdf10ba0ddaf06c4ff950388f6c70182fced77c98368c5e122eccb2280a714f4ad09c0c3069ad50395c10192000501c00139f71efb230bcb07001a01c001a70101000001070081000bcf2a9909861fecd2f1e9f1138dfec4a5f708d7e887e2d906afaa96e1fd02f2cdada0f301deaeb4e0c574bcf0fbdb34f8e1f2b51fe287c4d30acbad96f109a184cf9b08b9ecb5f5038b81c58902e8cee7a701ed80f69f019ac6aca34f80a7b523f4c0bb15c5f3bd0ba4cee306c7a0910389fe9b0183aa8977f2a768e9ed22f8cf2280a714fbc909c3e7069ad50396cd019a000601bc018b1efb230bcf06001a01bc019f01000509a2010bd12a9b09861ff290dc8eef1391a3d0efa908d9a7bc848706b0b6c5cfe302f38d9481ad01ded4d8e79b74d0f7d4c53581f0c9ab1fe7c3c5cd0acd96c1ef09a2d0d18508bba6d5eb038bc5c5d702e98cf1f901eda9dd81019ae0f9fd4f8df4ab23fad7e515c9cea30ba6c7bd06c8b0cf038ac2850183c0d77886f968fbf322fed12280a714ff9709c5b9069ad50397930190000601d101951efb230bd106001a01d1019b0101000019090c100c300a2f0a060a100007069901109502000bd52a9f09861ffd8cb0d8eb1397edea828d08dca6a4c6e306b2cfa3abaf02f48ce1c2a101dfa1a0f4c774f985869935948df7971ff2bbc7c10ad0e997eb09a5e8d4d908be9b95d7038ccdc6f302ea89879d01edfbaac5019b9695b14fa98e97248786b915d183ef0baab8f106cad1cb038bc9d90183edf378b09d699fff238ad52280a71586b309c8dd069ad503989f0194000601bb01a91efb230bd506001a01bb019401020000108902000bdb2aa50986208dc5efc7e513a1dd8fdea308e0e4c1aaed06b5f4aff4e102f5cc95e3cf01e0948d88c975b59990d735afb9fbf92082efcaaf0ad6a598e509aaccda9708c2c9f5b9038e99c8dd02ebc3a79301eef5deeb6ccce5a548daa1b72499ccb713ea898f0ab1bbd10595f8d178000501bc0184b1dd69d691239cdb2280a715919d09cdd3069ad50399f118000501bc013ac71efb220bdb07001901bc011088010200000ff302000be72ab1098620aeb8eda5d913b5bbdb96cf08e9e0faf38106bcbec987c502f8cafea6ab01e1f9e5b0cd76adc1a5d335e69285bd20a3d7d08b0ae19d9ad909b494e59308cba7b4fd0391b1ccb102eeb7e6ff01f0eac7b761000601b901a4e1b324bed8b313feb1eb0abc8df5059b9ef502de80bd0185b9b16ac2b523c0e72280a715a6f109d7bf069ad5039d9501d8dd71c33b831efb220be73c001a01b901f201020000000bf32abd098620cfabeb83cd13c99aa6cefb08f2ddb4bb9506c388e29aa902fbc9e6e98701e3dfbdd8d177a5e9bacf369cea8f8120c4bfd5e70aec959ccd09bddcf08f08d484f4c10394c9d08502f1aca6eb01f2dfb0835d000501e50149efa1af24e3e4af1492dac70ac6e09905a0c59902f0b1c10186c18574d5bf23e4f32280a715bcc528000701e501a0b902000601e501bf1efb220bf306001a01e501dd0101000023180130170f06041308011202010e000000040904050730130401182803020201011028000a01c0010bfb2ac5098620e5a39497c513d6aed8f4c308f8db85c0cd06c7ba9dd1c102fdc981eaef01e4f8cdf3a977f6849df736c1a4ead920daafd9cf0af3bac8c509c48cf7b708d9edf4990396d9d2bd02f3a4d1b301f482cb8b0196b29a9b4aa0f6d724fcc1d714a0a0af0acdecb105a489b102f2a99901879bbd74d5bf23fcfb2280a715cafd0da6ed06e6bb03a2d101edb371c33be71efb220bfb0ba70aa90983038101e701a5694d372321150f0b07050301130fcf010101b600290101000100
      (by decide) ⟨727, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_02Block23 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1447,2,true⟩],1585,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 196 0xeeb0200050601e50100050601dd0100050601db0100050601d50100052001cd0208060a0c03171909080302013d0207010102121500053401cb0100050601c30100050601b501000506019d010005220195021106131e090f060d01010101012f0d010802010114050200000e91020100000e8f2300051e01f302220101180a0203093018180d0103071100072a01ef0100050601ed0100050601e1020100000dd502641101011f102d01020119180c010b0110050200000dd302012100430101000100
      (by decide) ⟨792, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1321component_02Block24 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1447,2,true⟩],1461,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_02Block23 (.nil))
      36 213 0x10c102713601181108000525010e1c060d08010201120900052601ad0100052601a90246011306170514090602030d0005090111070d0801010101180502000010a10f000506019d020100001097020c0b031818180f021d020a0d19010e05109502030000108b2000050601f50100050601df0100053401d102180e08061413020101210c01030d0b01101300051601bd02182e1005020318070e0201050e060e050200000fb31700050601ad0100050601a3010005060197010005060191020100000f85020100000eff02010f00450101000100
      (by decide) ⟨730, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_02Block25 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,2,true⟩,⟨1447,1,true⟩],1585,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 183 0xeeb0200050601e50100050601dd0100050601db0100050601d50100051c01cd02180101150323091c1811060610040e1100052c01cb0100050601c30100050601b501000506019d0100051a0195020502040b1102305d55050a0d000620010e91020100000e8f0800051a01f30207230d2a06161a08010807010c0f00052c01ef0100050601ed0100050601e3020100000dd5020d180717013018150306020104040202030112050200000dd302012300430101000100
      (by decide) ⟨792, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_02Block26 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,2,true⟩,⟨1447,1,true⟩],1461,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_02Block25 (.nil))
      36 280 0x10c3020809050315032f01151b0710110203020101120510c102010202020202010c0e1502090801077519140f10142f00052f01af0100054c01ab020a302538020108020304020203010e0510a90210050401182b0403070604063a100e0504000010a30214030101010d0b1503250407410301010102120510a14100051f019f0201000010970202020329151b07071115130601020e05109502030000108b2000050601f50100050601df0100053e01d1020403220c1a0e050203181809030103010701121500051e01bd020f050a0101071118181402010139070102020101010116050200000fb31f00050601ad0100050601a3010005060197010005060191020100000f85020100000eff02010f00450101000100
      (by decide) ⟨730, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_02Block27 (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,false⟩],1461,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,false⟩],1449,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_02Block19 (.cons fangEightIntervalAt1321component_02Block12 (.cons hcut01 (.cons fangEightIntervalAt1321component_02Block5 (.cons fangEightIntervalAt1321component_02Block3 (.cons fangEightIntervalAt1321component_02Block1 (.nil)))))))
      26 1492 0x1b04030216020e142501260f110101011011000703a70110a702000bbf2a9509861fe29d899c951387de9f90f308d4fca5b69d06ad9fb585d102f1d48cbcdf01dde5d4a4b97496e380e734e7b8d1e91fd7d597bf0ac7f1dd95099e80f2a708ae9ab6c5038a80a68d02e4de929701ecb3b0bb0198f1bed34ee6bae923e8e0c715beed910ba0f68f06be9ca10388fda70182ff8d76cd9767d9bd22c8bf22a4b314ded909b6d7069ad503929d0194000601bc01bb1efb230bbf06001a01bc01a601020000000bc92a9f09861ffdefa9d3c31398a998fef508dcc1a2d0fb06b2e388aaa702f495e0f0a901dfa6d3dcff74fbeef3e13595b2b4cf1ff39e9fc90ad18a8ac309a685b6a108b5bdd693038cd7928b02e794c7b101ee818aed0199f6c3954fab83cf2487f68115d1c6e70baadbf906c3eed7038bd3a10183f18b77b4b168b3db22e6c922a4b314f0df09bef1069ad50394fb0196000601ea01ed1efb230bc906001a01ea0193010100003c0a010f04060a0e180f04051818020c0a011200000012050109220812160102023e080329000c07e001cb2aa109862083b2fcf899139bd1e4c88f08de82a289c106b3f0cc988502f4d68badeb01dfcda0b58d75908af193359ecae1fd1ff8e087cb0ad2f5ad9909a7d390d308b6f7f689038d9bdaf102e7d2d28301eeaa9cf7019a9190ef4fb8defd248e93f315d5a5c50bacd6db06c4ff95038c97d3018487f177c98368c5e122eccb22a4b314f4ad09c0c3069ad50395c1018f000501bc0139f71efb230bcb07001a01bc018f01000507dc010bcf2aa50986208ebaa3c1c513a2a2fbdac308e184a0facd06b68bd3f3c102f5d6e0a8ef01e09ab9e5a975b8c2ebf735b0fbbcd92083e3d7cf0ad6cbf2c509aaeec5b708b9ecb5f5038ea4ecbd02e8cee7a701eefcc18b019ac6aca34fd495d9249acfd715dce3810bb0cc9f06c7a091038da0b70184b5bd77f2a768e9ed22f8cf22a4b314fbc909c3e7069ad50396cd0190000601c0018b1efb230bcf06001a01c001870101000001070081000bd12aa709862093fdf6e69b13a5cbc7a3dd08e2c5a0b39306b79997e19f02f6978ae6b101e0c186bdb775ccdee9a935ba93ea872089a5bfd10ad8b7959b09acbc9fe908bba6d5eb038ee9b5a302e98cf1f901efa5d395019ae0f9fd4fe1f18724a0edc915e0c1df0bb2c78106c8b0cf038de4e90184cca37886f968fbf322fed122a4b314ff9709c5b9069ad5039793019a000601bf01951efb230bd106001901bf011083010100000ffd02000bd52aab0986209f859dafc713ac9cdeb69108e5c79fa49f06b9b49fbcdb02f797dfe1b501e18e9fedd375f596e48d35ccc4c4e32094a98fd50adc8ddac709afd7d4cd08be9b95d7038ff2c6ef02ea89879d01eff7f7a9019b9695b14ffda7e324ada9ad15e7ff9b0bb6bcc506cad1cb038eedcd0184f9ef78b09d699fff238ad522a4b31586b309c8dd069ad503989f019a000601bf01a91efb230bd506001a01bf01fc010200000ff102000bdb2ab1098620afd0979dc913b696c191df08ea8a9dcdf106bcdceb85f502f8d8df99fb01e28285f5fd76b1eadca335e88dcced20a4eec7db0ae1cfc2c909b4c0e3e308c2c9f5b90391c0a1a102ebc3a79301f0f3adc7019be5febf50a6b9ed24c0838315f39bb50bbcaceb06ce83850390bae30185bea178ee9369d691239cdb22a4b315919d09cdd3069ad50399f10199000501e2013ac71efb230bdb07001a01e201f00102000014090433161702012204070203170e0000000d1e0404182e0101152e010301010e26000a01bf010be72abd098620d0e68af9cd13ca8a86c8fb08f3909aa19506c3ae8298a902fbdade8b8701e3e9d286d177ab92cccf369f9fdd8120c5f9b7e70aecd392cd09be93828f08cba7b4fd0394dbd68502eeb7e6ff01f2ea9a836eb0a38d49a4e1b324e5b6af13feb1eb0abc8df505a0e39902e0f4810186c7856ac2b523c0e722a4b315a6f109d7bf069ad5039d9501d8dd71c33b831efb220be70bb30aa90983038101e701a5694d372321150f0b07050301130fdb010101b5002b0101000100
      (by decide) ⟨724, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_02Block28 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1439,1,true⟩],1639,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      24 1801 0x2010b24022a0401190810070e010201100000000201361b0d141e02030e05010c21000a05e9010cf92bbb098609d0898299d70787c2aca3f3039ad8abb39d01f6b580b8ab018189bd97b53ad5e1d0bb2399ede3bd0bddf9f6bf0aa19babf509b5c3cfa303b5deb9a70391ebefe10286d2a2b14c000a01b101e5d6d503000901b101d7d5c303000501b10191c4a774e7eb26f7f921e89f17aeaf0f000701b101c58b02000601b101dd21dd200cf906001a01b101a7010100000ea102000cff2bc1098609d4c488cfb1078ae58eedb5039c96d89abb01f7a79ba9bd0181c5a6d8e33af0faa8ad23aa96989b0be3b288890aa5fc80a309b9f2af8503b7a9aae10393a68fd70287cc808755000501ae01050bc101f88fc303000901ae01daa6e503000601ae0187e1759dfd2789ff21e89f17b9990e000701ae01c6dd02000501ae0140fb21dd200cff07001a01ae01a001020000000d832bc5098609d7c0e29ded078cfca5f3e1039d95cbb4cf01f7f3ad9fc90181ed97d9d73b838ae2f923b586bbaf0be78293e50aa991e39709bce6eef103b8b0cbdd0394a2a4fb02889d93eb52000a01ae0184b5b703000a01ae0187d102000601ae01b4dd75c28927968321e89f17c0b50e000701ae01c7e902000601ae018f21dd200d8306001a01ae019b010006038301852bc7098609d8ff8f858b078e87f1b6f7039dd58581d901f899b69acf018281909a913b8c93809f23babeccf90be8ea99d30aaadcd4d109bea18ee703b8f49c9b0394e0afcd0288c5dddd0195c7e3b345e5e1cb288ac8b158000901d501dcf802000604d70192cb9b75d48f279c8521e89f17c4830f000701d501c8af02000501d501419921dd200d8507001901d5010e99010100000c49130401080814070401031513000505fb0102030202011704380b0218180507070410000e05fb019d2bdf0986079b92fbdcff03a3ceb89ed101fbe2a1df970183f0b69fc93bf8f5dfe723fbe09ff10bfecadffb0abddfa68909cfdc8def03bf9fe283039ac9afa5028cacd4b579fd83bb49000501a701aaf9e303000901a701aac1b903000501a70194d98377acd727e49d21e89f17efab0f000701a701cef702000601a7019121dd1f0d9d06001a01a701fd01000605f501a12be30986079daa92e3ab03a4cdabb8e501fcaeb3d5a3018498a7a0bd3c8b869ab32486d0c3850c829aebd70ac0f588fd09d2d0cddb03c0a782ff039bc5c4c9028cfde8997aa1f59749000501db01b6c5df03000a01db018fed02000601db0185ff77d0e327f0a121e89f17f6c70e000801db018301000601db01a521dd1f0da106001a01db01f901010000060103012e7a10030302011502010f09050d060114000000230b071318280302020118060c160201052e000d02f901a32be50986079eb5dea6c103a58ce585ef01fcd4bcd0a90184ac9fe0f73c948eb7d9248c88d4cf0c8482f1c50ac2bffab709d48aedd103c0ead3bd039c83cf9b028da6b28b7ab4ae8549000501a401bcabdd03000901a401acf78703000501a401959cbd77e2e927f6a321e89f17fa950f000701a401d0c902000601a401af21dd1f0da306001a01a401f7010005048e01ed02000dad2bef098603a7ca8587a101fe92e9b7c701858ffaa3993cc1b7ca9724a7a1acc10c8d8b8eeb0acab6b1d909dbae8d9f03c3bce5f3039eba84b5028ef1a3c57b90caab47000501cf01d9a9d303000901cf01b0fb8903000501cf01968cf378bd872894ad21e89f188c9b0f000701cf01d3a702000501cf0142e121dd1e0dad07001a01cf01ec0102000003010515030f0f251d120b0e05010e000000170503034a0a0806160216080a03020227000e02e801b92bfb098603aac6ded5dd01fff79f99eb018687cda5f53cf7e8f9fb24c7f295fd0c97fbb1ff0ad3f7dab509e48bcce303c6d2c8e703a1aec4a10290e4def17bff9fbf45e5e1cb26fc8dc74b0009019b01b5e6a5030006019b0193e779a9ab28b8b921e89f18a1ef0e0007019b01d6cb020006019b019d21dd1e0db906001a019b01df01000502dc010dbb2bfd098602809da894f101869bc5e6af3d80f197a124cdaaa7c70c99e3b7ed0ad5c2cbef09e5c5ecd903c79699a503a1eccef302918da8e37c91d8ad3e000501c10181f3c503000901c101b6cdbf03000501c10197aaa579bbb128bebb21e89f18a5bd0f000701c101d79102000601c101a721dd1d0dbb06001a01c101dd010100000d010119181e1217191401040c000000110c060613281a030207121204010d0b01011228000a019c010dc52c8709860186ffa0a8d13dae9aa9df24e8c2ffb90ca2ebd5930addb9839109ece98ca703c9e8abdb03a4a3848d01fc9582bb7cedf4d345e5e1cb279ef1bb1384bdc309fca09d05bad1c102dc88e501989adb7a95cf28dcc521e89f18b7c30da6ed06e1d303d9ef01ec8b7bd543d921dd1c0dc50b9f0aa90983038101e701a5694d372321150f0b07050301130dd30101019200270101000100
      (by decide) ⟨819, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_02Block29 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1439,1,true⟩],1561,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_02Block28 (.nil))
      26 2256 0xc9f2ae109861483aab0ffbf098d93a1f49106d6b8e5d5950384b18ba6db01e983ed979d7a888ec38337bdefaa8d21a58fccbb0b8cafeee909d9f1bac308f486b2e5039dfb93c102fc8290f701f8b0a5a752000601df0180b6cb25d181e314dd9ac30aede39d05b092c513000601df01d0c17482f724e99f21e89f168bf90e000701df01acbd02000601df019b1efb210c9f06001a01df01a3010100000f1817230b0a080702010a0000000103020101490c090201200e021206011024000f0dca01a32ae509861489eff692c309908ffbc2cd06d8cffcdbc10385affec0ef01e9cfff8da97aafffc3f737cfffe4d921afffefcf0b8ffffac509dd879db708f6faf2d1039f82b4bd02fcfea69b01f981b98b50000601b30199a19f25dda7d714e3fdb70af1a9a905b1f3b113000501b30189fdbd7482f724f5a321e89f1693950f000701b301adc902000601b301af21dd210ca306001a01b3019d010006039501ab2aed09861496fb80b8cb099689aedfc506dcfeaae8990387ade4f59701eae8a2f9c17affe1c5df37f4a0d9f121c5e0b5f70b97a091fd09e3b2e39f08fce3f2a903a190f6b502fef6d0e301faa3e0d350000601e201caf6c725f5f3bf14f1c39f0af8b5c105b5b58913000501e2018ad7b57482f7258dab21e89f16a1cd0f000701e201afe102000601e201d721dd210cab06001a01e20191010100002e010908081827040302181802030e06100000000c010305200f0103018c011404151a0101102b000a0edc010caf2af10986149dc0c5cbcf09998688ae8106df95c1eec50388acd88fab01ebb4b4efcd7ba7d2c6d33886b194bd21d0d0d98b0b9af09dd909e6c8c69308ffd8b29503a29897b102fff2e68701faf4f4b751000501b3014ce3e19b268299b314f8a6930afbfbcd05b795f514000501b3018b84b17482f72599af21e89f16a8e90f000701b301b0ed02000501b3013deb21dd210caf07001901b3010f8b02000601b301bd2aff098614b4b3f7ce9d09a3bac280d306e6e6d2c4df038be8ebaaf101edbef3ccf77cb39e89e938c5eae1c721f6d9d4910ba7c8c6db09f1d4e0a90989f091cf03a5f1cae30383a5b0c501fd90f9d550000601b301bad6c126ad9e89159080a90b88b0f705bda8ef13000601b301a1e37482f725c3bd21e89f16c28b0e000701b301b4d702000601b301b121dd210cbd06001a01b301f701010000000cc12b83098614baf9bce1a109a6b79bcf8f06e8fde9cb8b038ce7dec58501ee8b85c3837cdb8f8add38d7fb9c932281c9f7a50bab98d2b709f4eac39d098ce4d1bb03a6f8ebdf0384a1c5e901fde28db957000601b601d3c19526b9c3fd1596e39d0b8bf78305bf89db13000501b6018ccedf7482f725cfc121e89f16c9a70f000701b601b5e302000601b601c521dd210cc106001a01b601f1010005098601e902000cc72b89098614c4e1e4bde709aaf2a284e906eca0cc94cd038ea68baca301eefda0b4957d96f8cc8b38f393f4852291f2ac830bb0d0e48109f9cb97cb099193b19d03a8c3dd990385dbe5df01fedbeb8f54000501b6014df8e19326cbfceb15a0f7cb0b91a09505c1dafd14000601b60192997482f725e1c721e89f16d4910e000801b601b501000601b601e321dd210cc706001a01b601e8010005038401e702000cc92b8b098614c884c787a909acb0ceec8706edac97d7e3038ee5c4f9ad01efa3a9af9b7daaf18cc538fc9c91ab2297aabdcd0bb2b8e9ef09fb9689850992cdd19303a987add7038699f0b101ff84b58154000601ce018596bd26d28fe515a4a9850b93839b05c2cbb313000601ce01a8d77482f725e7c921e89f16d7df0e000701ce01b7fb02000501ce013eed21dd210cc907001a01ce01e60102000078150317010e0a090c03181811040202101600070392010ee102000ccd2b8f098614ceca8c9aad09afada8bac306efc3aede8f038fe4b893c101efefbba5a77dd2e28db9398eaccbf722a29ae0e10bb688f5cb09feabebf90995c290ff03aa8eced303879685d501ffd5c8e555000601b6019e819126deb5d915ab8bf90b96c9a705c4ac9f13000501b6018dd5d37482f725f3cd21e89f16defb0f000701b601b98702000601b6018121dd210ccd06001a01b601e0010200000ed902000cd32b95098614d8b2b3f6f309b3e8aef09d06f2e691a7d10391a2e4fadf01f0e1d696b97e8ecbcee739a9c5a3e922b2c395bf0bbbc187950a838cc0a70999f0f0e103abd9c08d0388d0a5cb0280cfa6bb5a000601df01c3a18f26f0eec715b5a0a70b9bf2b905c6fdc113000601df01998d7482f72685d321e89f16e9e50e000701df01bad902000601df019f21dd210cd306001a01df01d8010200001212131d5d0309010302040301020e00000023150d30020d2402110102030c24000501010701b90100000cd52b97098614dbd596c0b509b5a6dbd7bb06f3f1dceae70391e29ec7e901f187df91bf7ea2c48fa139b2cdc18f22b7fba7890bbda98d830a84d7b1e1099bab90d703ac9d90cb03898eb09d0280f7f0ad53000601b701cfd6b926f781c115b8d1e10b9dd5bf05c7edf713000601b701afcb7482f7268bd521e89f16edb30e000701b701bb9f02000601b701a921dd210cd506001a01b701d50101000001070081000cdb2b9d098614e5bdbe9cfb09b9e1e28d9506f794bfb4a90393a0cbaf8701f1f9fa82d17edeadd0cf39cde6998122c8a3dbe70bc2e19ecd0a89b8868f099fd9f0b903ade88285038ac8d0930281f1ce835b000501b6014ef4f6b72789baaf15c2e68f0ba2fed105cabf9914000501b6018ef3857482f7269ddb21e89f16f89d0f000701b601bcf102000601b601c721dd210cdb06001a01b601cd010100000ec102000ce52ba7098614f5ebab8cc509c199c291ab06fcceb984970395ddebb0b901f3b8a6e9ef7fc28892f139fb8fabbf22e3bcb3d90bcbe9bbf30a91aebdb109a6fd908703b0ba94bb038cff85ad0283bcbfbd0195c7e3b34fb3818927a899911384bdc309fca09d05cef1a702dc88e5018fe3bb7482f726bbe521e89f178aa30da6ed06e1d303bfcf01ec8b7bd53ff921dd210ce50b9f0aa90983038101e701a5694d372321150f0b07050301130ec0010201b900310101000100
      (by decide) ⟨780, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_02Block30 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1439,1,true⟩],1453,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_02Block29 (.nil))
      31 2821 0xbad29ef09861ef9b4e7e1eb12c8ecbea18d08b8b1a7f7e30698a494e0af02e890b7fda101d889eeb1c77197b9e99933b99aa4971eef8fe2c10aa585a0eb08ffc4f7d908a18e979f02ffeca7f302e0afb2b501e6a7b1c501978283a94ce2bb9722f2c9b914f7f8ef0afbe3f106b487f302feecd97fcef37593b566b7872292ad21e89f14be9b09a7f5069ad5038da70190000601bf01e11efb230bad06001a01bf01f701000503b701eb02000bb329f509861f89e2d4d1b512d2d4e5fdd308bcecaeadbd069bc6f7a9f102e9cee4e4bf01d8fc89a2d971d3a3aac733d4b2fc891effb8979f0aaabdb2b50984a5cc8708a5bcf7810381b799ad02e1e9d2ab01e7a18f9b0197d1ecb74d8b8589238582a7158381b10b81c9ef06b7b9ad0380b787018092ad75d1ab66ed9922a4b321e89f14c98509aceb069ad5038ef90193000501f80138ff1efb230bb307001a01f801ea01020000150201012f0118090604052d0102020c050201010101160000000b0d1813050f09170118160203060307020201011434000501010611f2010000000bbf2a8109861faabeaeb0c912e6a5b5b6df08c5e2bb98f106a28cbcbcf502eccbbeb2fb01dae0bf84fd72caf6ada3348ae4abed1fa08980db0ab5add5c9098de6f4e308ae9ab6c50384ccfca102e4de929701e994cac70198f1bed34ddc98ed23a9f483159992b50b8d95eb06be9ca10383cbe3018199a176cd9767d9bd22c8bf21e89f14ded909b6d7069ad503929d0193000601bf01bb1efb230bbf06001a01bf01d101000508f001bd02000bc92a8b09861fc5e08ebfef12f6d3a2a6a908cd9a9b9d8706a7c6b68ce302ef88deb4ad01dc9eebec9b73aed0efc534b88dbeab1fbba1d8cd0abeb5f2ef0995ddac8508b5bdd69303879f8ed702e794c7b101eadfbc810199f6c3954e9fe9ab23c8d2e515abcba30b96eabd06c3eed703869d85018289d777b4b168b3db22e6c921e89f14f0df09bef1069ad50394fb0193000601bf01ed1efb230bc906001a01bf01bc01000501bf01b902000bcb2a8d09861fcb9a888fdd12f9f684efeb08ced8c884a506a8d281cff902efc89881b701dcc4f4e7a173c2c9afff34c195dbd11fc0d9ea970ac09df8dd0997a89dbf08b6f7f6890387e2df9502e7d2d28301eb8885f3019a9190ef4eadacd123cee5df15afa3b90b98e1e706c4ff950386e0bf0182a09577c98368c5e122eccb21e89f14f4ad09c0c3069ad50395c10193000501bf0139f71efb230bcb07001a01bf01b801000501bf01b102000bcf2a9109861fd68dfbafb91380bbca82ef08d1d5a1d2e106aae998d6a502f0c78b9bcb01dd9186ddad73eabab0f334d3a6969d1fcbca8dab0ac3ee84b9099abe80b308b9ecb5f50388ea809102e8cee7a701ebd999d7019ac6aca34ec8b39d23db8bd315b6d3e50b9cd0bb06c7a0910387e7b30182cd9177f2a768e9ed22f8cf21e89f14fbc909c3e7069ad50396cd0193000601bf018b1efb230bcf06001a01bf01b001000501bf01ad02000bd12a9309861fdbc7f4ffa71383deacccb108d393ceb9ff06abf4e499bb02f186c4e8d501ddb78fd8b373feb2f1ad34dcaeb3c31fd1829ef50ac5d68aa7099c88f1ed08bba6d5eb0389add0cf02e98cf1f901ec81e3c9019ae0f9fd4ed5f6c323e19ecd15baabfb0b9ec7e506c8b0cf0388aaed0182e3cf7886f968fbf322fed121e89f14ff9709c5b9069ad50397930193000601bb01951efb230bd106001a01bb01ac0102000010a502000bd52a9709861fe6bbe89f83138aa3f1dfb508d690a888bb06ae8bfb9fe702f285b882e901de83a1cebf74a6a3f2a134eebeee8f1fdbf2c2890ac9a69683099f9ed4e108be9b95d7038ab4f1cb02ea89879d01ecd2f7ad6bc8cdc348b581b923edc4c113dff4e10aac92bf058fd2f778000504c5018390cb699fff238ad521e89f1586b309c8dd069ad503989f01d8dd71c33aa91efb220bd524001a01b901a40100050bef010bdb2a9d09861ff6e9d58ecd13948c99bbfb08dacbaebe9506b1aedde9a902f3c3e4ea8701def5bcbfd174e28db3cf3589d7c6811fec9af6e70acedea7cd09a3ffa98f08c2c9f5b9038bffe38502ebc3a79301edccd58357000501bc0148daa1b723fffdaf13ea898f0ab1bbd10592a49902eacab90183d4857482f7239cdb21e89f15919d28000701bc0199f102000501bc013ac71efb220bdb07001a01bc019901010000108302000be72aa909862097c5aeede113a7dce8f58708e3c1bba9c906b7f4a2fcad02f6c0beb8c301e0d9f2a1f575d9e0b6ab35c088f5e5208cebe0a30ad9cecae109adc0d1eb08cba7b4fd038f95c5f902eeb7e6ff01efc090af60000601d001a4e1b324a4ef8b13feb1eb0abc8df50597c6dd02edbdfd0184daf97482f723c0e721e89f15a6f127000701d0019d9501ec8b71c33b831efb220be70e001901d0011082010200000703040118461a1101011d010c13000708eb010fed02000bf32ab5098620b8a188ccf513bbadb8ae9308ecb7c894fd06beb9e88fb102f9bd9886ff01e2bea8849976d1b3b98735f6baa5c920adbcc9df0ae4beedf509b781fac708d484f4c10392aba8ed02f1aca6eb01f1b3cbdb5b000501bc0149efa1af24c9e0e71492dac70ac6e099059ce9a114000501bc0185e1ed7482f723e4f321e89f15bcc50f000701bc01a0b902000601bc01bf1efb220bf306001a01bc01ec01000501bc01df02000bfb2abd098620ce88ef8cad13c8b8c2d49b08f2b0fbb1f506c2e8969c8902fbbafebba701e3d6cbf0b177a195baef369adb9ae120c39d90870aebdf85ad09bdadc0af08d9edf4990394b9eae502f3a4d1b301f2d5f3a35a000601bc01a0f6d724e2accf14a0a0af0acdecb105a0aaf913000501bc0186bbe57482f723fcfb21e89f15cafd0f000701bc01a2d102000501bc013be71efb220bfb07001a01bc01de01000501bc01cb02000c872ac9098620eee4c8ebc113dc89928da708fba7889da906c9addbaf8d02feb7d889e301e5bb81d2d57898e8bdcb36d18ccac520e3edf9c30af6cfa8c109c6eee98b08e2cbb3dd0397cfcdd902f699919f01f4c9aecf5a000501bc014aebb6d325879eab14b4c98b0ad8bed505a5cdbd14000501bc0187c2d97482f724a18721e89f15e0d10f000701bc01a5f502000601bc01a31efb220c8706001a01bc01ca01000502fc01c102000c8d2acf098620ff92b5db8b13e5f1b9e9ed08ffe28ed38306ccd0bdf8cf02fff684f18101e6ad9cc3e778d4d1fef936eca5a2b720f496aea10afc87ba8b09cbcfbdb908e6fa93bf03999abf9302f7d3b19501f5c38ca55a000601c00190d6d12599d79914beddb90adde7e705a89edf13000601c00186937482f724b38d21e89f15ebbb0e000701c001a7c702000601c001c11efb220c8d06001a01c001c001020000010700810fbb02000c912ad30986218a86a8fae713ecb6fefcf10982dee8a1bf06cee7d4fefb0380f4f88b9501e6f9aeb9f378fcc2ffed36feb5dd8320ff86d1b50affd7c5e709cee5a0ad08e9eed3ab039aa1e08f02f8cfc6b901f694a08964000601b601a9c1a525a5fd8d14c5c0ad0ae1adf305a9ffcb13000601b601b38f7482f724bf9121e89f15f2d70e000701b601a8d302000601b601d51efb220c9106001a01b601ba010200000fb102000c972ad9098613f69fa6d9b7098799eed79906d28ab7c8bd0382b3a4f2b301e7ebc9ab8579b8acc19b3799ceb4f5218faf86930b858fd7b109d3c5f4db08ee9db38d039becd1c902fa89e6af01f78dfddf0195c7e3b34bcee1a325b8b5fb14cfd4db0ae6d78505acd0ed02dc88e50188f6c97482f724d19721e89f15fdc10da6ed06e1d303aaa501ec8b7bd53cf31efb210c970b9f0aa90983038101e701a5694d372321150f0b07050301130fb0010201b9003b0101000100
      (by decide) ⟨726, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_02Block31 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1439,2,true⟩],1599,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 255 0xef30200050601eb0100050601e70100052701e30204010101110601300b0602020201180b0a030908070116050ee1020300000edb2200051c01d702170607061230111f13020308050c0e1100052401cf0100050601c30100051e01a9021307060e1c2b1805180408010306010210050200000ea319000506019d020100000e9b0700052001ff02153f1206130101010101181106050907041300072001fb0100052001f9021508050111041c18090807111807090c1200082001ed0100052001e10222010c0409181815020117011c0907010313000620010ddf020100000dd50239081f17011f0208060104141517010201011205021e00430101000100
      (by decide) ⟨799, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1321component_02Block32 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1439,2,true⟩],1473,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_02Block31 (.nil))
      36 165 0x10bf0200050601bb0100050601b30100050601af0100050601a701000506019b0201000010850700051d01ef021a124c0208060309040b03050c050fed020300000fe11800050601cd0100050601c30100050601bb0100050601b30100050601a50100051c019f020610010c0d471907110c010803010e050200000f93020100000f8d02010118122f0402190e1701060101010210050200000ef902013700450101000100
      (by decide) ⟨736, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_02Block33 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,2,true⟩,⟨1439,1,true⟩],1599,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 244 0xef30200050601eb0100050601e90100051f01e30205040619142d0501010b251701010e050ee1020300000edb1a00051c01d70204071810050f190901013009010f0e1100052401cf0100050601c30100051e01a9026d0407170118181503151b060308061100060186010ea302000506019d020100000e9b0700052001ff020637181008180c0504030702070105011200082001fb0100052001f9020a1008250402020318070a07030904070101121500051c01ef0100051c01e1027106312d0101010b090418090f010e050200000ddf020100000dd50209075c1815010101050a0101040101021005023100430101000100
      (by decide) ⟨799, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_02Block34 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,2,true⟩,⟨1439,1,true⟩],1473,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_02Block33 (.nil))
      36 188 0x10bf0200050601bb0100050601b30100050601af0100050601a701000506019b0201000010850700051f01ef02160d1113033230050705020201030e050fed1400052d01e10100050601cd0100050601c30100052101bd020f0c1d16022c0201010410151a02030110050fbb020300000fb31c00050601a70100051e019f020d1f0e081a130210092309010101030110050200000f93020100000f8d02191f1134020114250206010303010e050200000ef902013700450101000100
      (by decide) ⟨736, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_02Block35 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,false⟩,⟨1439,1,false⟩],1441,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_02Block30 (.cons fangEightIntervalAt1321component_02Block32 (.cons fangEightIntervalAt1321component_02Block34 (.nil))))
      13 451 0x11890200194201202e020d0404032a0f0103040104020110110016440111870200050601ff0100050601fb0100050601ed0201000010d3021a040302010c1b030501181701321102010312051c0008038b010e0384010ba729e909861ee986faf2a112bf8496c4c708b3f6a1c289069581b296ed02e6d28b968301d797d3c0b570dbd0a7eb339e81cca51edee7ade30a9fcd8fa108fae4a3ab089cdfb7bd02fea1b6b902def592bf01e5add3ef0196b29a9b4cb9f1a522e090cb14ecf0ad0af5fdf306b0d6b902fda2ab7f8bb974d5bf6680f52280a721e89f14b3b109a2ff069ad5038bd5018f000601be01c31efb230ba706001901be0111850101000010fd02000bab29ed09861ef3faee91fd12c5c9dbd7cb08b6f2fb90c5069798c99d9902e7d0feb09701d7e3e5b6c17183c1a8df33b09286f11ee9d7d0f70aa39d9afd08fdfa869f089fd3f7a902ffa8d7b502dff1a7e301e5fee7d30196e7b5cf4cd4f7f122ecb6bf14f4a0d90af9ecc706b2f7b502fea99f7fb8b574fee366a581228cab21e89f14bacd09a6a3069ad5038ce101d8dd71c338d71efb230bab0b9f0aa90983038101e701a5694d372321150f0b070503011310fc010201c2000d0101000100
      (by decide) ⟨720, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_02Block36 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1433,1,true⟩],1615,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 2342 0xee302000cd32b8f098614cdacf9a2e509aee5f1a78b06ef8efde0f7038fccd0b7d901efe196d4cf7dcba4a091398af99a9f22a095c2f90bb5b1ebd309fddfdad10999f0f0e103a9f59e9b0388d0a5cb01ffc6abdd55000601ba01c3a18f26dc8eb107000a01ba01828702000601ba01cd9b73c5812685d321d69916e9e50e000701ba01bad902000601ba019f21cb210cd306001a01ba01e201020000010700810ee102000cd52b91098614d0cdfcacb309b0a3b8c2dd06f099fee49103908be8969f01f0878ba6f97ddf928ea73993fccca922a5cae0ff0bb798f5d509ffa9dfe7099bab90d703aab8cacd03898eb09d01ffeedffb5e000601b601cfd6b926e29e8707000901b601c4f28103000501b6018de3cd73c581268bd521d69916edb30f000701b601bb9f02000601b601a921cb210cd506001a01b601e00100050b9101d902000cdb2b97098614dab185c99d09b4dc8e95d306f3bb81eddf0391c9afb1f101f0f8e99df77e9adbd8e939af86e2c722b5eabb910bbcce93db0a8487efa9099fd9f0b903ac82cfe3038ac8d0930280e7fcd554000502fd014ef4f6b726f4cd8908000901cf01c7c1ef03000501cf018ea6e373c581269ddb21d69916f89d0f000701cf01bcf102000601cf01c721cb210cdb06001a01cf01d8010200000a16121818120201031602180b04040101041218000710a4010ecb02000ce52ba1098614ead694f9a309bc8ff29fed06f8f286fde1039485a68acf01f2b6b0b9c97efe80ffd739dc97dcf922d0f4d1af0bc5d1c5e50a8bfa899709a6fd908703aed3addd038cff85ad0282b281eb75b9d258000601ae01939bb703000901ae01cbf1d103000501ae018f96dd73c58126bbe521d699178aa30f000701ae01bfcf02000501ae013ff921cb210ce507001a01ae01ca01000502df010cf92bb5098609caf7bab4a10783e0919de50398fd93bc8b01f5b1bef0ed0180c4cbcdb33ab6b9d1dd238788fdeb0bd7d8a9f90a9bdebcf309b5c3cfa303b3f4e9d10391ebefe10285c68c974c000a01b101d0b89303000901b101d4d19503000501b10190f6d174e7eb26f7f921d69917aeaf0f000701b101c58b02000601b101dd21cb200cf906001a01b101b101000505b401ab02000cff2bbb098609cfb090879707878194a7b3039abadad7dd01f6a39ce7eb0181809597f53ad1c3e7fb2397a8d7fd0bdd8dc7ff0aa0bcccb509b9f2af8503b5beeee70393a68fd70286bfa8f14f000a01ae01e2e79503000901ae01d7a18303000601ae01b9e7759dfd2789ff21d69917b9990e000701ae01c6dd02000501ae0140fb21cb200cff07001a01ae01aa01000606d701832bbf098609d2ab9ebebb07899796ade7039bb98a94e901f6ef868cbf0181a7f0f4a13ae3cacc8f23a29394890be0dbdc830aa3d0d6e109bce6eef103b6c5c7cb0394a2a4fb02879091ad4b000a01ae01ef86c103000a01ae0180f702000601ae01e6cb75c28927968321d69917c0b50e000701ae01c7e902000601ae018f21cb200d8306001a01ae01a501000601ae01852bc1098609d3e8e5da8d078aa297b181039bf8a1f3af01f794fadee90181bbdee2b73aeccdfe9923a7c8b28f0be2c2e6850aa59adbf709bea18ee703b788f3fd0394e0afcd0287b8c5cb0194f7faa5500005098801f5969703000901a701d9f0f103000501a70191fcfd75d48f279c8521d69917c4830f000701a701c8af02000501a701419921cb200d8507001a01a701a301010000000d9d2bd909860797a6a3d7b903a1eebee1f701fadbf2bae10183aa858cbf3bd8f6d79123e8c79ad70bf897de9d0ab89399ff09cfdc8def03bdb188d5039ac9afa5028b9db8b379bbf6dd50000501aa0196bef503000901aa01aac1b903000601aa0189d577acd727e49d21d69917efab0e000701aa01cef702000601aa019121cb1f0d9d06001a01aa0187010100000e8302000da12bdd09860799bca5dded03a2ecee9f8301fba7dbdfb50183d1e0e8eb3beafdbba523f3b1d6e30bfbe5f2a10abba7a4ab09d2d0cddb03beb7e1b9039bc5c4c9028beea0ef79e0d4e153000501aa01a284d903000a01aa018fed02000601aa01b6b977d0e327f0a121d69917f6c70e000801aa018301000601aa01a521cb1f0da106001a01aa0182010200000e8102000da32bdf0986079ac7a6e18703a3ac85fdc901fbcdd0b1df0183e5ced7813bf480edaf23f8e6f4e90bfdccfca30abcf1a9c109d48aedd103befb8deb039c83cf9b028c96d58d79f383e353000501a701a7e7cb03000901a701acf78703000501a70194cceb77e2e927f6a321d69917fa950f000701a701d0c902000601a701af21cb1f0da306001901a7010e8001020000000dad2be90986079ffeabf18903a5e7fcd6a701fd8b97cdb10184c8f3fdef3ca191e7e12493f18b870c86d0aead0ac4e3c3af09dbae8d9f03c1cbebe5039eba84b5028de0daa37aceeeed51000501a401c4d68503000901a401b0fb8903000501a40195bce578bd872894ad21d699188c9b0f000701a401d3a702000501a40142e121cb1f0dad07001a01a401f5010100000de902000db92bf5098603a8e38b8dcb01feeed3bbad0185c08792f33cd7a6949d24b4b0bfab0c91baeab90ace9fe2b309e48bcce303c4dff69103a1aec4a1028fd393d77bbd88f94d000501a401e7a7b103000901a401b5e6a503000601a401c39179a9ab28b8b921d69918a1ef0e000701a401d6cb02000601a4019d21cb1e0db906001a01a401e801000501a401e702000dbb2bf7098603a9a2a2ec9101ff94c88dd70185d3f581893ce0a9c6a724b9e5ddb10c93a1f4bb0acfe9e7c909e5c5ecd903c5a3a2c303a1eccef3028ffbc7f57bcfb7fb45c0c1cd26ed8aa34f0009019e01b6cdbf030005019e0196d9c379bbb128bebb21d69918a5bd0f0007019e01d791020006019e01a721cb1e0dbb06001a019e01e6010200000ddd02000dc52c8109860280d28fa9a90186b79aa7f73d8dbac0d924d4eff3cf0c9ca5a6c50ad7dc81b709ece98ca703c7f480bd03a4a3848d01fc9582bb7caba38545c0c1cd2789f8dd12faa99509f6f78b05bad1c102dacf830197c9bd7a95cf28dcc521d69918b7c30da6ed06de8503d9ef01eb8d7b9343d921cb1d0dc50b990aa90983038101e701a5694d372321150f0b07050301130ddc0102000015010101111f181201030101060309061807110114000000010712231d2010020508050d0c01c800090d010dd302010400390101000100
      (by decide) ⟨807, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_02Block37 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1433,1,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_02Block36 (.nil))
      29 2411 0x403010c1626015a19030218200b0204100008069d010feb02000bfb2ab7098620bcd593a3fb13bdfff1fbfd08edd1b3e6f306bfaad0d3ff02f9f0bbf7d101e2dd8aae9776e1c2b0c935fde3fee720b1ef98f10ae5fab2fb09b8a5f78908d9edf4990392e1fd8302f3a4d1b301f1d4b1b55b000601bc01a0f6d724cedce914a0a0af0acdecb1059dc48f13000501bc0185f48373c58123fcfb21d69915cafd0f000701bc01a2d102000501bc013be71efb220bfb07001a01bc01ea0100050ab901d702000c872ac3098620dd9fb2848713d1c684b5d108f6c2df8cdf06c5ecd6e79b02fcebcaaef501e4c0c69c9377d8d5c5cd36b3f8aba320d2aecd950af0e4ef8709c1e2968d08e2cbb3dd0395f687af02f699919f01f3c6eae95a000501c0014aebb6d324f3baed14b4c98b0ad8bed505a2e3eb14000501c00186faaf73c58124a18721d69915e0d10f000701c001a5f502000601c001a31efb220c8706001a01c001d601000907c301cd02000c8d2ac9098620edc4c1b48d13dba98dd2bb08fafbb4dfd506c98dd9f0e902fea991cac701e5b2a4939178949f908f36cf82c1c120e2cea7a70af69a8d8d09c6c0a5cf08e6fa93bf0397c08cc502f7d3b19501f4c087c35a000601b90190d6d12585e9ef14beddb90adde7e705a5b3d913000601b901bdc573c58124b38d21d69915ebbb0e000701b901a7c702000601b901c11efb220c8d06001a01b901cc01000608f301912acd098620f8b2cbd49113e1eb93e5d708fdf6c396f906cba3dbf79d02ffa7c187d301e5fe8db7e578bbfaecbb36e189a5d520edb8e3b30af9e8a19109c9d4affb08e9eed3ab0398c6e5a902f8cfc6b901f590efff56000601e101a9c1a52592899b14c5c0ad0ae1adf305a793cd13000501e10187eaa973c58124bf9121d69915f2d70f000701e101a8d302000601e101d51efb220c9106001a01e101c5010100001104031840010202020b2103010e0a0210000000120403030a210718130302151b150301102a000b0a9e01972ad3098613ebce9d82c10982af98e9ef06cec4df80eb0380e588a3a501e6efebaee378f7c4b6fd36fc93bbf320fdd8bdc50aff9dbf9709ceb2bfbd08ee9db38d039a90eabf02fa89e6af01f68a8cd950000501b3014bcee1a325a4b89d14cfd4db0ae6d78505a9e3bb14000501b30188adbf73c58124d19721d69915fdc10f000701b301aaa502000501b3013cf321cb210c9707001a01b301bb010006078c019f2adb098613f8d2a9a8f90988a5b5d8b706d2f0e38dd30382e1e79dbd01e887bdf88b79c6fbefd537a0a1849b2193adb5dd0b86b9e79f09d4dad49508f486b2e5039c9e9c8702fc8290f701f7abddd150000601b60180b6cb25bcf6f514dd9ac30aede39d05ada3a313000601b601878773c58124e99f21d699168bf90e000701b601acbd02000601b6019b21cb210c9f06001a01b601af010100000fa902000ca32adf098613ff94afbc95098ba0c48fdb06d586e594870383e096dac901e8d3a79cdf79eed7cc8137b2a7e8af219e97f1e90b8a87fba309d7eedec108f6faf2d1039da4f4eb02fcfea69b01f7fcc68d5a000601ba0199a19f25c996a114e3fdb70af1a9a905af839713000501ba0189b3eb73c58124f5a321d6991693950f000701ba01adc902000601ba01af21cb210ca306001a01ba01a801020000010700810f9d02000cab2ae70986148c98bbe2cd099196e0fea306d9b2e9a0ef0385dcf5d4e101e9eaf9e6877abe8f84d937d6b5b0d721b3ecea810b91a4a3ab09de96f39908fce3f2a9039fb2a6b302fef6d0e301f99e97855e000601b601caf6c725e1d4f914f1c39f0af8b5c105b2c2ff13000601b6018db373c581258dab21d69916a1cd0e000701b601afe102000601b601d721cb210cab06001a01b6019c010200000f9702000caf2aeb09861492dac1f5e9099491efb5c706dbc8eba7a30386dba591ed01eab6e38adb7ae5eae18537e8bc94eb21bed7a68d0b94f2b7af09e1aafdc508ffd8b29503a0b8ff9702fff2e68701f9eeffc15a000501b3014ce3e19b25edf4a514f8a6930afbfbcd05b4a2f314000501b3018aba9773c5812599af21d69916a8e90f000701b301b0ed02000501b3013deb21cb210caf07001a01b3019601000605fb01bd2af9098614a9c1d7b98b099ec0e1f78506e395f2bdd9038a95cba7d701ecc093cb817bf0ebe49f38a7d3f3b121e4cbf8b70ba1c3fdbd09ecb1a1df0989f091cf03a490b5f50383a5b0c501fc89ed9350000601b301bad6c12698e1ff159080a90b88b0f705bab2c913000501b3018bd6f573c58125c3bd21d69916c28b0f000701b301b4d702000601b301b121cb210cbd06001901b3010f8102000505fb010cc12afd098614b083ddcca709a1bbf0aea906e5abf4c48d038b93fae4e301ed8bfcefd57c98c7c0cb38b9dad7c521efb6b4c30ba59291c109efc5ac8b098ce4d1bb03a5978ed90384a1c5e901fcdad5cf51000601df01d3c19526a581ab1596e39d0b8bf78305bc92bd13000601df0183d973c58125cfc121d69916c9a70e000701df01b5e302000601df01c521cb210cc106001a01df01fb01010000161b18180b08020102320406060103010101120000000b03356c21010116011a0a0f0c28000a04a3010cc72b83098614b9e6e6e99109a5f4c6819f06e8ccf7cddb038cd1c280b501edfddae6d37cd4918b8d38d4e4ede321ffd68ed50baac7afc709f4a3bbcd099193b19d03a6e193ef0385dbe5df01fdd3f2a951000501b6014df8e19326b7b0ad15a0f7cb0b91a09505bee2ab14000601b601c6ef73c58125e1c721d69916d4910e000801b601b501000601b601e321cb210cc706001a01b601f3010100000ef102000cc92b85098614bd87e9f2df09a7b28d9cf106e9d7f8d0f5038d90d9defb01eea3cfb8fd7ce7fef9a338dde89fed22858bacdb0bacaeb9c909f5edc0e30992cdd19303a7a4c0a1038699f0b101fdfca6c75a000601b3018596bd26bdc08315a4a9850b93839b05bfd2a513000501b3018cdda173c58125e7c921d69916d7df0f000701b301b7fb02000501b3013eed21cb210cc907001a01b301f001020000000ccd2b89098614c3c9f085fb09aaad9bd49506ebedfad7a9038e8f899c8701eeefb8ddd17d8fdad5cf38efef8481228ff5e8e70baffccdcd09f981cb8f0995c290ff03a8ab998503879685d501fecd8f830194f7faa54e9e819126c9dfaf12faa99509f6f78b05c1b29902dacf83018d8a8573c58125f3cd21d69916defb0da6ed06de8503b98701eb8d7b933f8121cb210ccd0b990aa90983038101e701a5694d372321150f0b07050301130eeb010101b600370101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_02Block38 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1433,2,true⟩],1603,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 181 0xef50209490c013b04010307010a050200000ef31400050601ed0100050601e50100050601e10100050601d90100052501cd0209080501010a05090c0c1814020101181811060214050ecb020300000eb32000050601ab0100050601a70100050601a5010005060189010005060185020100000e810700050601f70100050601eb0100050601e70100050601dd020100000dd502340d0303010f0914040426010203180c0405030d0b011605022100430101000100
      (by decide) ⟨801, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_02Block39 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1433,2,true⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_02Block38 (.nil))
      36 210 0x10c70200050601bf0100050601bb0100050601b30100050601a70201000010910219013216100403011a17010216010e05108f1a00051f01fb0100051f01ed02110202022b2f08012f0d060303010e050feb1400051f01d90100051f01cf0214161435020318240203040101020e050fcd1400054501c70100052001bd02040201093f1204140617010c01040501010112050200000fb11b00050601ab0100051f019f02130d010201182e140102031e0b200e050f9d020300000f99020100000f83020100000efd02012800450101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1321component_02Block40 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1433,1,true⟩],1435,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_02Block37 (.nil))
      27 2459 0x80b0318021808020d010a0b02310c010b11000516011c030e0c031304042a0201260a0e080101011213000a14f5010b9f29db09861ec2f1a7c39f12a890e4c1f908a9c1e7efb7068db0a1c0d302e395f7fabd01d58d94e38b6fd084e4d532dec7ff9b1eb8deb2dd0a92f4e69f08efd889950896f6b7e502fac8838702dcfce7f701e391ced10195c7e3b34bdb9a9b22b58bf514d387930ae8bacd06ac94c102f9ca957dee877482f765b8dd21e89f21d69914a4f9099cb7069ad50389bd018f000601bb019b1efb230b9f06001a01bb01a501000608ff01a729e309861ed8cdbc83a712b594f0e8b108afb884ddff0691dca5cdbb02e592d6f4d501d6a4e7acb3709fbc9dad3382d5c7c31eceb3aaf50a9a918ea708f6809ded089cdfb7bd02fcd5b4cf02def592bf01e4b39fc90196b29a9b4c918ac322cdcacd14e1dffb0af093e506b0d6b902fbd6ed7ec7cf74d5bf6680f52280a721d69914b3b109a2ff069ad5038bd5018e000601be01c31efb230ba706001a01be019301010000118b02000bab29e709861ee3bbc6a3ab12bbd6f6fbcd08b2b39395a30693f2a7d3ef02e69186b1e101d6f0d0d18770c797f9d93394dcabd71ed99de7810a9ddfa2ab08f994a899089fd3f7a902fddc8db302dff1a7e301e58488850196e7b5cf4cac82d722d9e9f914e98caf0af480b106b2f7b502fcdd997ef4b374fee366a581228cab21d69914bacd09a6a3069ad5038ce10198000601bb01d71efb230bab06001a01bb018a01000604ce01ad29e909861ee8f2cbb3ad12bef7fa859b08b3f0dab0f50694fda8d78902e6d09e90a701d796c5a3b170db85e7ef339ddfdde11eded385870a9fc6acad08fadeadaf08a18e979f02fe9fb9e502e0afb2b501e5acbca301978283a94cb9bee122dff9cf14ece2c90af5f6d706b487f302fda0af7f8ae57593b566b7872292ad21d69914be9b09a7f5069ad5038da7018e000601be01e11efb230bad06001901be0111850101000010f902000bb329ef09861ef997dae3b312c8db83a28508b8a9b083eb06989eabe0d702e88de5abf901d888a39aaf7196cfb2b133b8e9f3ff1eeef2df990aa4fbcab308ffbcbcf108a5bcf78102ffe9befb02e1e9d2ab01e6a5d8fd0197d1ecb74ce1f2ff22f2a8d114f7e5970afbd9c906b7b9ad02fee9f17fcdfb75d1ab66ed9922a4b321d69914c98509aceb069ad5038ef90199000501d50138ff1efb230bb307001a01d501050dc101050328060301167a140c0e17030d000a0ab301df02000bbf29fb09861f99e1f9c3bf12dca195dbd908c19adba9d7069ee0b1f3f302eb88f3e39d01d9ebdf88ab728de2c7b533eefea0bb1f8fb293bd0aafe686bf0988f8dbf508ae9ab6c50382fdc9a702e4de929701e89892b10198f1bed34db2dbbb239786d5158deab30b879fad06be9ca10381fcf50180d4a776cd9767d9bd22c8bf21d69914ded909b6d7069ad503929d01d8dd71c339bb1efb230bbf019f001a01b801de0100050bec010bc92a8509861fb4f59393c912ecc6a58bdf08c8cebfb3f106a497b783f502edc4eabbfb01dba9a6a3fd72f187eea3349c8f9aed1faabca9db0ab8e9b8c90990eaf5e308b5bdd6930385cea7a102e794c7b101e9e297c76aa0ff8947eac1bd23b5d58313cbcc850aa1c09b0587d5a502e69d930181c4a173c58122e6c921d69914f0df0183000701b80194fb02000601b801ed1efb220bc906001a01b801c901000602f401cb2a8709861fbaac98a3cb12efe7a895ad08ca8c86cfc306a5a2b8878f02ee84829ac101dbcf9af6a77384f5dcb934a592ccf71faff1c7e10abad0c2cb0992b4faf908b6f7f689038691d3d302e7d2d28301ea8acbe56ab3ae8b47f6f6e723bbe4d913cefdbf0aa3a3a10588c59f02e6db890181dad373c58122eccb21d69914f4ad0182000701bc0195c102000501bc0139f71efb220bcb07001a01bc01c501000a02f401cf2a8b09861fc59aa2c3cf12f6a9aea8c908cd879586e706a7b8ba8dc302ef82b1d7cd01dc9b849afb73acd1b8e534b799b18b1fbadc83ed0abe9ed6cf0995c985a508b9ecb5f5038798acb702e8cee7a701eadbb4a16ad88c8f488fe1bb23c8848513d5e0b30aa6e9ad058aa59302e7d6f5018287b773c58122f8cf21d69914fbc90182000701b80196cd02000601b8018b1efb220bcf06001a01b801bd01010000000bd12a8d09861fcad1a7d3d112f9cab1b29708cec4dca2b906a8c3bb90dd02efc1c9b69301dcc0f8eda573c0bfa6fb34c09ce3951fc091a1f30ac085e0d10997938abb08bba6d5eb0387dbd8e902e98cf1f901eb83e8bf6aeabb91489c96e523ce93db13d991ed0aa8ccb3058b958d02e894eb01829de973c58122fed121d69914ff970189000701bd01979302000601bd01951efb220bd106001a01bd01b901000a01bd01d52a9109861fd5bfb1f3d513808cb7c5b308d1bfead9dd06aad9bd979102f0bff8f39f01dd8ce291f973e89b83a734d2a3c7a91fcafbddff0ac3d3f4d5099aa794e708be9b95d70388e2b1cd02ea89879d01ebd4d0fb56000601bd01b581b923dab38713dff4e10aac92bf058cf58102e990d70182cacd73c581238ad521d6991586b327000701bd01989f02000601bd01a91efb220bd506001a01bd01b10101000001070081000bdb2a9709861fe5e4c1a3db1389efc0e29d08d5f8c0acd306adfac0a0df02f1fdc08ef101ddfec088f774a3e4cde934edadddc71fdb9bb8910ac98992db099f85a4a908c2c9f5b9038aacb6e302ebc3a79301eccdedd561000501d20148daa1b723ece28913ea898f0ab1bbd1058fc4ef02eacab901838de373c581239cdb21d69915919d28000701d20199f101eb8d71c33ac71efb220bdb0e001a01d201a50101000004024b1501011906020e021602010e14000702fd01108f02000be72aa309862086aee083e7139db5d39bf108dee9ebd2bf06b4bcc6b3fb02f4f8cec69501dfe1fbf6f3759af7e2ed35a3c28a831ffbdaecb50ad3f3cee709a8c1c3ad08cba7b4fd038dc0c18f02eeb7e6ff01eec0a7895b000601bc01a4e1b32491c08d13feb1eb0abc8df50594e4cb13000501bc0184948f73c58123c0e721d69915a6f10f000701bc019d9502000601bc01831efb220be706001901bc01108e010200000ff902000bf32aaf098620a6f8fee3f313b0fbe5d5c508e7db96f8ab06bafeccc79702f7f3dcfdb901e1c5b7e4ef76928af7f135d9d6b6bf209c9aa0d90adede8af309b1fde2b108d484f4c10390d4cbbb02f1aca6eb01f0b2e0bd0194f7faa549efa1af24b69e911492dac70ac6e099059a84a702dacf8301859abb73c58123e4f321d69915bcc50da6ed06de8503a0b901eb8d7b933bbf1efb220bf30b990aa90983038101e701a5694d372321150f0b07050301130ff8010201c000330101000100
      (by decide) ⟨717, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_02Block41 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,2,true⟩,⟨1433,1,true⟩],1603,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 204 0xef5021906010b0d0f051a19191f020c040e050200000ef31800050601ed0100050601e50100052101e30209150418180b02040608190d0310080110050ee11600051f01db0100051f01cd020b0c0115140401013305090107010e050ecb020300000eb31a00050601ad0100050601a70100050601a5010005060189010005060185020100000e830700050601f70100050601eb0100050601e90100050601dd020100000dd5021504040101010c4702040401010c0d16010109070302010101011a05022500430101000100
      (by decide) ⟨801, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_02Block42 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,2,true⟩,⟨1433,1,true⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_02Block41 (.nil))
      36 241 0x10c70200050601bf0100050601bb0100050601b30201000010a902201525140a01040318180e05140005010101120510a7020300001091020a0e0e091910060101350804030201021005108f2000052301fb0100052301ed020a0f032f16190101180a0b010101020f070112050feb1800052101d90100052101cf020d08010911162f031617030d0405020110050fcd1600054501c70100051e01bd0201050301030444300e090a08050f000524010200000fb10500050601ab01000521019f02073e111003020201150311170601010110050f9d020300000f99020100000f83020100000eff02012a00450101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_02Block43 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,false⟩,⟨1433,1,false⟩],1435,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_02Block40 (.cons fangEightIntervalAt1321component_02Block39 (.cons fangEightIntervalAt1321component_02Block42 (.nil))))
      17 148 0x11a9020821604701070f3113060206010e01011014000567019701000b67018901000d6701100a18220c021713170402030e090e0f00086901cd01001e690111a9020c02030402134e1812060d0407010e05020000119518000506018d0201000011870700050601fb0201000010e10211051a11040f0518020202240c010e0b100510df0203000010cb020124001f0101000100
      (by decide) ⟨717, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_02Block44 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1429,1,true⟩],1629,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      28 2070 0x15011b060c062704010103270c08010a0102120000000c040303012c0505131003051816020c060301010101162d000a0bb5010ce52b9d098614e39db0ecb709b8dee7d49906f6b4baf9bd0392f4f7f1b301f1dfe1c4857ed0d1c89b39c7c7fdf522c4c4e5930bc1c1ccb10a88acbbdb09a6fd908703adb9bec9038cff85ad0281d5d8df758fd654000601b101859cfb03000901b101c9f102000608a7018ee3c973b3af26bbe521ca95178aa30f000701b101bfcf02000501b1013ff921bf210ce507001a01b101d1010100000eb902000cf92bb1098609c7c18ac5fd07819ed4c4b10397eb83c1ff01f4d9e8c199018096d59c873aa1c9d2c922fac5e4df0bd3c1f6f50a988b9dc709b5c3cfa303b2d989ed0391ebefe10284e8d2db55000a01b101c2a3e703000901b101d2cea103000501b10190c2ed74e7eb26f7f921ca9517aeaf0f000701b101c58b02000601b101dd21bf200cf906001a01b101b801000506f601b102000cff2bb7098609cbf89581db0784bec2ce870399a88780c901f5cb9de6df0180d289c2813abcca92af238adfd7e90bd8f59da30a9ce7d4c109b9f2af8503b4a2c6eb0393a68fd70285e1c48d4f000a01ae01d4cca103000901ae01d59d9703000601ae0185eb759dfd2789ff21ca9517b9990e000701ae01c6dd02000501ae0140fb21bf200cff07001a01ae01b001020000000d832bbb098609cef29bfeef0786d3e1a9eb039aa689aaa501f696ebffe30180f9d785fd3acecabcf32395c6a4c50bdcc28c970a9ffacebd09bce6eef103b5a8efbf0394a2a4fb0286b28fd952000a01ae01e0e79d03000901ae01d6fcbb03000601ae01b2bf75c28927968321ca9517c0b50e000701ae01c7e902000601ae018f21bf200d8306001a01ae01ab01000601ae01852bbd098609d0af9fbdb90787deb0d7dd039ae58abf9301f6bcd38ca501818dbde7fb3ad7cad295239af9caf30bdea8c3d10aa1c48bbb09bea18ee703b5ec83e90394e0afcd0286dab5bf4b000a0b9401e6f4db03000901a701d7ec8d03000501a70191c8e975d48f279c8521ca9517c4830f000701a701c8af02000501a701419921bf200d8507001a01a701a90100050b94010d9d2bd509860794dde8feb503a0d998b9bb01fa82a8a2bd0182fb8effe33bc3ccd1ad23dbe1979b0bf3f5dd890ab4b5e7a309cfdc8def03bc91f7e1039ac9afa5028abdfb877990c3c94a000501c20188ed8103000901c201aac1b903000501c20193d4e177acd727e49d21ca9517efab0f000701c201cef702000601c2019121bf1f0d9d06001a01c2018d010100001d01181231020101050d010613050c0d101600070384010e8902000da12bd909860796f387da9903a1d79ae39701facdf6bbc10183a2dcc3df3bd5ccfbf123e6c7e3f70bf7c2cbfd0ab7c8e19f09d2d0cddb03bd98a0b5039bc5c4c9028b8ec6d379b594bd4e000501aa0194aed503000a01aa018fed02000601aa0181b577d0e327f0a121ca9517f6c70e000801aa018301000601aa01a521bf1f0da106001a01aa0188010200000e8702000da32bdb09860797fdd7888b03a2969bf88501faf3ddc8830183b6c3a5dd3bdecd919323ebfb8aa50bf9a983b70ab9929e9d09d48aedd103bddbb4df039c83cf9b028bb6ecb979c7bcf753000501d9019a8fbf03000901d901acf78703000501d9019497df77e2e927f6a321ca9517fa950f000701d901d0c902000601d901af21bf1f0da306001901d9010e8601020000070405181824050301020a01231a01011000000010030815120618060a030301010f260d03020101142f000b05b901ad2be50986079db2e3edc503a4d1a1e0ab01fcb0e186cd018499c58fd33c8bcdfbbd2486fbca8b0c82a998d90ac181cf9309dbae8d9f03c0ab9ab1039eba84b5028d80a9b77aa3879949000501a401b6f3d103000901a401b0fb8903000501a4019587b178bd872894ad21ca95188c9b0f000701a401d3a702000501a40142e121bf1f0dad07001a01a401fb010100000def02000db92bf1098603a7cba8ddbf01fe93cbd1d9018590addbc73cc1cefb8924a7afb09f0c8d8fe5b50acababd8709e48bcce303c3be94ad03a1aec4a1028ef28c9b7b90f9f54d000501a401d9b8cd03000901a401b5e6a503000601a4018dad79a9ab28b8b921ca9518a1ef0e000701a401d6cb02000601a4019d21bf1e0db906001a01a401ee01000501a401ed02000dbb2bf3098603a88aa9f2ad01feb9b2de9b0185a494bdc53ccacf90ab24ace2d6cd0c8ef69cef0acc83fa8509e5c5ecd903c481a8d703a1eccef3028f9ab2817ba3a2af470005019e01df99b7030009019e01b6cdbf030005019e0196a3d779bbb128bebb21ca9518a5bd0f0007019e01d791020006019e01a721bf1e0dbb06001a019e01ec010200000de302000dc52bfd098601fff6b69ce501868796a7bb3cf7cffad524c7e396b30c97f6b2910ad3f3aafb09ece98ca703c6d18ea903a4a3848d01fc9582bb7bfeecd145a7d6f926fbfdc94f000901c201bad1c103000601c20193a97a95cf28dcc521ca9518b7c30e000701c201d9ef02000501c20143d921bf1d0dc507001a01c201e201020000180f0e0106091b1f040703040c0000001a0110060218081c0603020111070c1311011228000a019d010dcd2c8509860186d6b1afb33d9bd0cfdd24ddb0afeb0c9f908ff90ada999ef309f2d28bff03c8dddfd103a69baed502928586970194c2def145a7d6f9279380f112f3c6a109f3b0ff05bdeea902d9d3970197ecd17adde728f4cd21ca9518c5fb0da6ed06dbd103dc8701eab97ae7448121bf1c0dcd0b950aa90983038101e701a5694d372321150f0b07050301130dd901010193002f0101000100
      (by decide) ⟨814, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_02Block45 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1429,1,true⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_02Block44 (.nil))
      28 2401 0x52702016e2325040a0c0a0b000501fe011a0107021e3f031817011003010102021011000b01ea01912ac9098620ecd08dbaad13dae3a1d69b08fadbd58ff506c8f6b5f28902fe9ec785a701e5abf7b6b17890f5b4ef36cdc180e120e1da9a870af5f3b3ad09c69ebaaf08e9eed3ab0397b4e8e502f8cfc6b901f4b9a5a356000601ea01a9c1a52584e6cf14c5c0ad0ae1adf305a5a0f913000601ea01b9e5739bdd24bf9121ca9515f2d70e000701ea01a8d302000601ea01d521bf220c9106001a01ea01cd01010000230b01011206181d0a03010301010810100a14010101160000000a0303012905030f01980130010c2d000a12ee010c972acf098620fcefb3eadb13e4c2ebf39d08ff92dfcbd306cc96a3fbdf02ffdbcac3f101e69dacdbf778cca9dae936e8c1c0c720f1f48d910afba6d9db09cafaf1a908ee9db38d0398fea5e302fa89e6af01f5b296d557000501b6014bcee1a325978f8914cfd4db0ae6d78505a7efef14000501b60187fce3739bdd24d19721ca9515fdc10f000701b601aaa502000501b6013cf321bf220c9707001a01b601c3010005068601b702000c9f2ad7098613f1c2a499f5098586edc5fb06d0c0e1b3a70381d7cf97a901e7b4c98dff799bc4e2e1378cc295cf2187c1a6c90b82c0b7c309d1a0e5a108f486b2e5039b8af78b02fc8290f701f6d3aded54000601b60180b6cb25afc58114dd9ac30aede39d05abaeb713000501b60188d68b739bdd24e99f21ca95168bf90f000701b601acbd02000601b6019b21bf210c9f06001a01b601b6010200000fb102000ca32adb098613f88280ada1098880f4c38f06d2d6808f8b0382d5d1c18501e88097a78379c392a6dd379ec2c0932192a7f3a50b868da6b709d4b3df9d08f6faf2d1039c919fdf02fcfea69b01f7a3f9b95a000601b30199a19f25bbdffd14e3fdb70af1a9a905ad8ddb13000601b30182df739bdd24f5a321ca951693950e000701b301adc902000601b301af21bf210ca306001a01b301b001000604d001ab2ae30986148581b8d3f9098df582bdb706d780bdc6d30384d1d694bd01e997b3d98b7a92adaed537c2c3959b21a7f58cdd0b8da7849f09dad9d39508fce3f2a9039e9df18702fef6d0e301f8c590d150000601e701caf6c725d495f514f1c39f0af8b5c105b0cca313000501e70189dc87739bdd258dab21ca9516a1cd0f000701e701afe102000601e701d721bf210cab06001a01e701a301010000161a180a0e090f181501010109030105010301021400000010030d10182107030517011d060e0e2c000501010705d80100000caf2ae70986148bc194e7a50990ef89bacb06d995dca2b70385cfd8be9901e9e381f28f7ab9faf2d137d4c3bfdf21b2dbd9b90b90f3f39309ddeccd9108ffd8b295039fa499db02fff2e68701f995dc9d53000501b6014ce3e19b25e0b0f114f8a6930afbfbcd05b2abc714000501b6018a88db739bdd2599af21ca9516a8e90f000701b601b0ed02000501b6013deb21bf210caf07001a01b6019d010100000f8902000cbd2af5098614a2a097aaff099b9aa1f0d106e0e087e3d5038988e0d09b01ebebd3c9dd7bc4caa0c33893c4d4cd21d8c2e5fb0b9dc0f7a909e8eef8830989f091cf03a2faa8810383a5b0c501fbafe4e75a000601b301bad6c1268b8fa3159080a90b88b0f705b8b98513000601b301a581739bdd25c3bd21ca9516c28b0e000701b301b4d702000601b301b121bf210cbd06001a01b3018801000605da01c12af9098614a8dff3beab099e94a8ede506e2f5a6bfb9038a86e2f9f701ecb7a1e2e17bec97e4bf38a5c4ff9121e3a9b2d70ba18de69d09ec81f1ff098ce4d1bb03a480d0d50384a1c5e901fc80b0b350000601b601d3c1952697aa9f07000901b601ba98a903000501b6018bd1d5739bdd25cfc121ca9516c9a70f000701b601b5e302000601b601c521bf210cc106001901b6010f83010100000efb02000cc72aff098614b2bfbddbad09a2cbb3a9c306e69594c98f038bc3e6b8c101eda8d788a77ca7cc8ab938c0c5bef721f3c3a5e10ba6c18ccb09f0dea8f9099193b19d03a5ca8dd30385dbe5df01fcf9a1e55b000501b7014df8e19326a9d2d908000901b701bce79f03000601b70194d3739bdd25e1c721ca9516d4910e000801b701b501000601b701e321bf210cc706001a01b701fa010203000601b701000cc92b81098614b5dfabe58309a488b6e88d06e79fe3f781038c82e7cdaf01edcebe94e97cbbb2ecb738c9c5d49921f8f6cc8f0ba8a7c48509f2a7e5f70992cdd19303a68da1fd038699f0b101fda1c7cb52000601ba018596bd26afe09707000901ba01bdd6f103000601ba01aafd739bdd25e7c921ca9516d7df0e000701ba01b7fb02000501ba013eed21bf210cc907001a01ba01f701010000010700810ef302000ccd2b85098614bc9f87f8af09a782bde5a106e9b582d2e5038d80e9f78b01ee9a8caded7ce380b0b338dbc5fedd2283dd98eb0babf4b2f909f5badff30995c290ff03a793cad103879685d501fdf293975e000601b3019e819126bbfb9307000901b301bfb69503000501b3018cd7d1739bdd25f3cd21ca9516defb0f000701b301b98702000601b3018121bf210ccd06001a01b301f201020000000cd32b8b098614c5fed295b109abb9c8a0ff06ecd4f0dcbb038ebdedb5d501ef8bc1d3b37d9eb4d6ad38f6c6bec32293f78bf50bb1a7d9a709fa9796ed0999f0f0e103a8dd87cf0388d0a5cb01feeb84c957000601b301c3a18f26cea3cd07000a01b301858b02000601b3019acf739bdd2685d321ca9516e9e50e000701b301bad902000601b3019f21bf210cd306001a01b301e901000601b301d52b8d098614c99ec09f8709acf6cbdfc906eddfc08aad038efceecac301efb1a8dff57db29bb8ab38ffc6d3e52299aab2a30bb38e90e109fbe0d3eb099bab90d703a9a09bf903898eb09d01ff93aaaf0194c2def14ecfd6b926d4b18b5d000901b201c2f4dd03000601b201b0f9739bdd268bd521ca9516edb30e000701b201bb9f02000601b201a921bf210cd506001a01b201e701000501b2010cdb2b93098614d2fe8abc8909b1add69ba706f0ffae94830390b9f2898d01f0a2de85bb7dedcfdea5399ac793cb22a9c4a5ad0bb8c1b78f0a80bd8ae5099fd9f0b903aae9d8f7038ac8d09302808c9be174b48ccf45a7d6f926e6d9c512f3c6a109f3b0ff05c5c3d302d9d397018df3f7739bdd269ddb21ca9516f89d0da6ed06dbd103bcf101eab97ae73fc721bf210cdb0b950aa90983038101e701a5694d372321150f0b07050301130edf010101af00350101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_02Block46 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1429,1,true⟩],1451,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_02Block45 (.nil))
      31 2664 0xbab29e309861ed8bc81849f12b58ab3e8f908afb3a398b70691d8e6cdd302e5918bddbd01d6a3edb88b709efcafd53382b8c49b1ecea1f5dd0a9a8ba79f08f5fb9495089fd3f7a902fcd3dc8702dff1a7e301e4b29dd10196e7b5cf4c90df9b22cdb6f514e1d4930af08dcd06b2f7b502fbd5957ec78774fee366a581228cab21ca9514bacd09a6a3069ad5038ce10190000601be01d71efb230bab06001a01be019301010000118f02000bad29e509861eddf18de9d912b8aaa1f2cf08b0f0a6d7810692e3b5fbc502e5d08cf2ab01d6c9d4c4cd70b2e391d3338bb8d9bd1ed3d59c8b0a9bf1ded908f7c4d19308a18e979f02fd96f0b102e0afb2b501e4dac3b701978283a94c9e96bd22d3c4b314e5a9850af2839b06b487f302fc98937eddb17593b566b7872292ad21ca9514be9b09a7f5069ad5038da70198000601bf01e11efb230bad06001a01bf018e010203000801bf01b329eb09861eee90b49a8712c289ec8fd108b5a7b192df069683a4859b02e78d90b0f501d7bb89ea9370ee97b7cd33a6b999a31ee3ef8f950aa1a5858708fca1888d08a5bcf78102fee0adaf02e1e9d2ab01e5d3b4e90197d1ecb74cc6bca322e5eced14f0a7db0af7e48506b7b9ad02fde18d7fa0af75d1ab66ed9922a4b321ca9514c98509aceb069ad5038ef901d8dd71c338ff1efb230bb3019a001901bc01110100050dd20101070081000bbf29f709861f8ecf80fae312d5c980c9d508be95c68a9b069cc38098c702ea8797ae8901d99df4b59f71e58083c133dcba98ef1f84a2f5a90aac8bd1e30985d9f68108ae9ab6c50381f3a7ab02e4de929701e7c597cd699fb9a347acb6eb238abde113bad4e30a98d0fd0581bfd702e3e7c50180a6ab739bdd22c8bf21ca9514ded90188000701cf01929d02000601cf01bb1efb220bbf06001a01cf01e701010000691f0817011305182f0118010c12000704e10110d302000bc92a8109861fa9d8c0f68512e5e8a6fa8308c5c6d7c38d06a1f88cfe8102ecc29d96af01dadaf7f3e972c881edb73489bb83991f9fa3b58f0ab58be785098dc9a6f708b5bdd6930384c38cfd02e794c7b101e98ed4cb69fb83c547eac1bd23a9819713cbcc850aa1c09b0585edf102e69d93018195fd739bdd22e6c921ca9514f0df0187000701bb0194fb02000601bb01ed1efb220bc906001a01bb01d201000501bb01cf02000bcb2a8309861faf8dcddbbf12e9889583d908c783db81d706a382dcabf302ed819eab9d01db80df80ab72dbe8cfb53492bb98bb1fa4d6dbbd0ab6f29ebf098f92e3f508b6f7f689038586a1a702e7d2d28301e9b6fab16a8dabff47f6f6e723af8ed513cefdbf0aa3a3a10586ddc302e6db890181aca7739bdd22eccb21ca9514f4ad0186000701bb0195c102000501bb0139f71efb220bcb07001a01bb01ce0102000010c702000bcf2a8709861fb9f7e7a6b312efc7f1978508c9fde1feeb06a597fb87d702edffa0d4f901dbccad99af7383b693b134a4bbc2ff1fafbda8990ababf8db30992a5ddf108b9ecb5f503868cc9fb02e8cee7a701ea87c5fd6ab1fcf3488fe1bb23bba9d113d5e0b30aa6e9ad0588bce702e7d6f50181d8fb739bdd22f8cf21ca9514fbc9018c000701ea0196cd02000601ea018b1efb220bcf06001a01ea01c601020000130518090c02161501020201182502040105120000002102012b0517011701051316010102140102122e000a0ad7010bd12a8909861fbfacf48bed12f2e7dfa0db08cbbae5bdb506a6a2cab5c902eebea1e9e701dbf294a5f173979cf5af34adbbd8a11fb4f0cec70abca5c4ed0993ef9aef08bba6d5eb0386cfdea502e98cf1f901eaafebe36ac4a5ad489c96e523c1b78f13d991ed0aa8ccb30589acb902e894eb0181efa5739bdd22fed121ca9514ff970183000701b901979302000601b901951efb220bd106001a01b901c101000604ae01d52a8d09861fca978dd6e112f9a7bbb48708ceb4ecbac906a8b7e991ad02efbca493c301dcbde2bef573beeab9ab34bfbc82e51fbfd79ba30abff2b3e109978294eb08be9b95d70387d686f902ea89879d01eb80b7af56000601bc01b581b923cdd28b13dff4e10aac92bf058b8bdd02e990d701829bf9739bdd238ad521ca951586b327000701bc01989f02000601bc01a91efb220bd506001a01bc01b90101000010af02000bdb2a9309861fdab6b4878f13838785d18908d2ebf6f6a706abd7d79b8302f0f9a7d28d01ddaf97e4bb73fa9edfa534dabcc2cb1fcff18ead0ac5a5da8f099bdecbe508c2c9f5b903899fc3f702ebc3a79301ebf9a8e160000501b90148daa1b723dffac513ea898f0ab1bbd1058ddad302eacab90182def7739bdd239cdb21ca9515919d28000701b90199f101eab971c33ac71efb220bdb0e001a01b901ae01020000000be72a9f09861ffaf580e7eb1396c69a8b8d08dbda8bede306b297b3aeaf02f3f3aecfa101df9282afc774f187ab993590bdc2971ff0a4f4c10ad08ca6eb09a597b9d908cba7b4fd038cb2bdf302eeb7e6ff01edeb8bc55d000601b901a4e1b32484cbb913feb1eb0abc8df50592f8bf13000501b90183e4f3739bdd23c0e721ca9515a6f10f000701b9019d9502000601b901831efb220be706001a01b9019701000506aa010bf32aab0986209bb3cdc8c713aa85aec59108e4c8a0e59f06b8d78fc1db02f6edb5ccb501e0f4ecfad375e7eff78d35c6bec1e32090d8dad50adaf2f3c709aed0a7cd08d484f4c1038fc5b7ef02f1aca6eb01efdceea957000501bc0149efa1af24a99cad1492dac70ac6e099059896ab14000501bc0184eaef739bdd23e4f321ca9515bcc50f000701bc01a0b902000601bc01bf1efb220bf306001901bc011081010100000ff302000bfb2ab3098620b18880deaf13b784e6ebe908eabcaedfc706bd81ccf9a302f8e9ba9fed01e28c89acdb76b78aff8535eabf96eb20a6a5f48d0ae28cd1af09b4f69bc508d9edf4990391d2899702f3a4d1b301f0fe85c161000601bc01a0f6d724c1d2a514a0a0af0acdecb1059bd4f313000501bc0185c497739bdd23fcfb21ca9515cafd0f000701bc01a2d102000501bc013be71efb220bfb07001a01bc01f2010200000fdf02000c872abf098620d1c6cdbf8b13cac3fba5ed08f3aac3d78306c3c1a98ccf02fbe3c19d8101e3eef3f7e777adf3caf936a0c096b720c6d9daa10aecf39e8b09beaf89b908e2cbb3dd0394e5839302f699919f01f2efe8a560000501f9014aebb6d324e6a39914b4c98b0ad8bed505a0f2df14000501f90186ca93739bdd24a18721ca9515e0d10f000701f901a5f502000601f901a31efb220c8706001a01f901de010200006608070101011818180c0c052b0c01080301120000001b0007100101013d060302015004060302010c060302013c060302031106201a000a01c0010c8d2ac5098620e1e5f3efb913d4a3c5c2ef08f7e1ce92e106c6e19796a502fda0c4dbcb01e4e0a99dad77e9a7f0f336bbc0d69d20d6f3cdab0af2a6c4b909c38bc0b308e6fa93bf0396aec09102f7d3b19501f3e8d9d70194c2def14b90d6d124f8cbd314beddb90adde7e705a3c1d502d9d39701878d91739bdd24b38d21ca9515ebbb0da6ed06dbd103a7c701eab97ae73cc121bf220c8d0b950aa90983038101e701a5694d372321150f0b07050301130fd3010101b600350101000100
      (by decide) ⟨725, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_02Block47 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1429,2,true⟩],1603,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 195 0xefd0200050601f90100050601f30100050601eb0100050601e90100050601e10100051c01d3020a070501011848171303030d040810000555010eb90200050601b30100050601ad0100050601ab01000506018f020100000e8b020302061405180612130203181419030110050e89020300000e892200051c01fd02182a060905030202031817010d0c0e050200000df11700050601ef0100050601e3020100000ddb02340805041b18181302030c0306031106010d0b011405021f00430101000100
      (by decide) ⟨801, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1321component_02Block48 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1429,2,true⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_02Block47 (.nil))
      36 197 0x10d10200050601c90100051c01c5020305010111061918420f040902010e0502000010bd1700050601b10100050601990201000010830700050601f50100050601e10100054e01d502150601180a02052808060118071e010b101300051401cf0215030e041235070a290e07010e00064201c50216040101161a210d012b06090301020205010101141700052601b90100050601b30100050601a50100051a019f0215050248090a01040604330c0c050200000f8b020100000f8502011d00450101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_02Block49 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,2,true⟩,⟨1429,1,true⟩],1603,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 215 0xefd0200050601f90100051f01f502020a0133183808010402011107010e050ef31400056301eb0100050601e90100050601e10100051e01d30202040433100867010c010205350c0311000657010ebb0200050601b30100050601ad0100050601ab01000506018f020100000e8b021801010a1e082b02022c07120201010110050e89020300000e892200051e01fd02130105191404180b061b04070e0c0f0110050200000df11900050601ef0100050601e3020100000ddb02060102040101022a08195e171725070107011205021d00430101000100
      (by decide) ⟨801, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_02Block50 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,2,true⟩,⟨1429,1,true⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_02Block49 (.nil))
      36 187 0x10d10200050601c90100051c01c50205020e09121807180202050d010f000601880110bd0200050601b10100050601990201000010830700050601f50100050601e10100054201d702022c0415281c09070d030a0d00051401cf02072608020d6320390c0102010c0f00051601c502121f281c01030e14070709020d011000062801b90100050601b30100050601a70100051c019f020d0406052b012a061503210806020e050200000f8b020100000f8502011f00450101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_02Block51 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1429,1,false⟩],1431,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_02Block46 (.cons fangEightIntervalAt1321component_02Block48 (.nil)))
      18 660 0x11c1020704194901180e070111020301010102100511bf0203000011b11d000506019f0100050601950100050601910201000011830700050601e90201000010d50215060116060c1f01114509020c0510d302031a000e01011204e501690c02010e0a15031303020c0c18150318011213000704c00111bf02000aa929d109861ea7de8df3951297ebd591f308a28e83e59d0687f99cb0d102e0da81a1df01d3cfcdc7b96eecdfbde732b1b784e91e9dd49cbf0a89f1b49508e7e5efa70892c7d88302f7f7a58d02dbc2c88101e1c7c9bb0194f7faa54b97ede92296bdc714c0d8910adeeb8f06a8e38702f6faa77cfe8d73c5816582cb21d69921ca95149a8f0997c1069ad50387eb0193000501bb0137fd1efb230b9907001a01bb01be01000502fd010b9f29d709861eb7fdb4a3c312a1cb9faef508a6c58ea0fb068b998abaa702e29784e0a901d4c182ecff6fa893e3e132ccb7c4cf1eadee8fc90a8fa4dac308ecc2a6a10896f6b7e502f9c0e28b02dcfce7f701e2c0baed0195c7e3b34bc093cf22a8e68114cbd6e70ae4cbf906ac94c102f8c3a17dc18b7482f765b8dd21e89f21ca9514a4f9099cb7069ad50389bd018f000601c2019b1efb230b9f06001a01c201af0101000001070081119d02000ba729df09861ecdd1e7b9ab12aecad7d5cd08acb99c9ba3068fc3c7f1ef02e49389b3e101d5d89f9f876ff7aeebd932f0b899d71ec3bba9810a96beb8ab08f2e89a99089cdfb7bd02fbcdb3b302def592bf01e3e1d2850196b29a9b4bf5f0d722c19bf914daaaaf0aeca2b106b0d6b902facf997e9ab374d5bf6680f52280a721ca9514b3b109a2ff069ad5038bd501d8dd71c338c31efb230ba70b950aa90983038101e701a5694d372321150f0b0705030113119c010201c500110101000100
      (by decide) ⟨715, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_02Block52 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1427,1,true⟩],1623,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      27 2195 0xee302000cdb2b91098614cfa4ccf5bf09afd6ba9e9106efe1c4a795038ff293b4db01eff7d8b99d7dd789e1833990a7ac8d22a3b19abb0bb6bb88e909fed7d8c3099fd9f0b903aa9d9dc1038ac8d09301ffdeaba7749f9fa959000501de01dfdfe303000901de01c4c4c503000501de018ddac173878b269ddb21c49316f89d0f000701de01bcf102000601de01c721b9210cdb06001a01de01e2010200000f01010f1c2015010101181812030202100000000f110210060421030c150201480127000b0cf2010ce52b9b098614dfc0fee68109b786a2aeaf06f595d4f7ab0392ace0e4e501f1b4ba89a37eb9f9ecbd39bda08eb322beacef850bbfb9cfd70a86c5d4fd09a6fd908703acecc6ff038cff85ad0281a7c49974fad99755000506e701fe9ddd03000901ad01c8f1fb03000501ad018ec9ff73b3af26bbe521c493178aa30f000701ad01bfcf02000501ad013ff921b9210ce507001a01ad01d50100050ce1010cf92baf098609c5e5f2ceeb06fffdf697d70397a1fbc4f901f4adfda9af7fffda83b13a9791d2ff22f4a498990bd1b6ddb30a96a1cdf109b5c3cfa303b28b99fb0391ebefe10284b9f5fd4b000a01b101bb99d103000901b101d1cce703000601b101a8fb74e7eb26f7f921c49317aeaf0e000701b101c58b02000601b101dd21b9200cf906001a01b101bb01000502df01b502000cff2bb5098609ca9c97befd07839d99e1b10398dedd94ff01f59f9ea6990180bb83d7873ab28da7c92384bb97df0bd6e987f50a9afd98c709b9f2af8503b3d4b2ed0393a68fd70285b2d1db4f000a01ae01cdbee703000901ae01d49ba103000501ae0190ebed759dfd2789ff21c49317b9990f000701ae01c6dd02000501ae0140fb21b9200cff07001a01ae01b40100050dd8010d832bb9098609cd95dadf890785b286e7ed0399dcc8f58301f5eadef9b50180e2ca8eeb3ac48ab5a5238f9fece30bdab5a4a10a9e8fcaab09bce6eef103b4dac3b90394a2a4fb0286838eef4c000a01b101d9d7cb03000901b101d5fa9d03000601b10198b975c28927968321c49317c0b50e000701b101c7e902000601b1018f21b9200d8306001a01b101af010100000ead02000d852bbb098609ced2bcaf8f0786bcbdab8b039a9bbee58501f690bfa3830180f6adaadd3acd88fc932394d297a50bdc9bb2b70a9fd8e39d09bea18ee703b59dcbdf0394e0afcd0286abadb955000a0af901dfe3fd03000901aa01d6e9db03000501aa0191aedf75d48f279c8521c49317c4830f000701aa01c8af02000501aa01419921b9200d8507001a01aa01ac01000501aa019102000d9d2bd309860793b9cbd1f303a08ec5a59d01f9d5c396ab0182e3d3f9b53bb8f7cebb23d5ae95bd0bf1e4dcbf0ab2c78df509cfdc8def03bbc2afa7039ac9afa5028a8e9cb178fae9ff4d000501aa0182848703000901aa01aac1b903000601aa01baa777acd727e49d21c49317efab0e000701aa01cef702000601aa019121b91f0d9d06001a01aa0190010200000e8d02000da12bd709860795ceb8d8af03a18cb185a101faa183e9c701838b9ab1993bcaf4dc9723e092eac10bf5b0f8eb0ab5d9bfd909d2d0cddb03bcc8bff3039bc5c4c9028aded9c5799fb4ab53000501dd018dc3d303000a01dd018fed02000601dd01e6f377d0e327f0a121c49317f6c70e000801dd018301000601dd01a521b91f0da106001a01dd018c01020000122703180612120401010e0a12010401071001180005180116010101160212120c0e040301010130040f05011415000b02f901a32bd909860796d8ef9bcd03a1cba6f5a301fac6e4939501839efdcd8b3bd3f3a38523e5c595830bf79787810ab7a2d8cb09d48aedd103bd8bc899039c83cf9b028b86f88f79b1d9c149000501aa0193a3b903000901aa01acf78703000501aa0193fd9977e2e927f6a321c49317fa950f000701aa01d0c902000601aa01af21b91f0da306001901aa010e8902000505af01ff02000dad2be30986079c8cffebe303a485f4a5ad01fc83c5e39b018481edd8c53c80ec85ab2480c0e9cd0c8095cdef0abf90d58509dbae8d9f03bfdaf1d7039eba84b5028cd091817a8d93af4d000501c901b082b703000901c901b0fb8903000501c90194ecd778bd872894ad21c493188c9b0f000701c901d3a702000501c90142e121b91f0dad07001a01c901fe010200000201431207052108020503160c0000000c070648180a26040e02010101020e24000a04fd010db92bef098603a6ffb7c5b901fde687dcef0184f8c0fff13cb6e3aebf24a0eee8d90c8afaa2f30ac8c7eab109e48bcce303c2eda3bb03a1aec4a1028ec1c8bd7afaf2b344000501a101d2c19b03000901a101b5e6a503000501a10195f2bb79a9ab28b8b921c49318a1ef0f000701a101d6cb02000601a1019d21b91e0db906001a01a101f101000601a101bb2bf1098603a7beadb5bb01fe8be886bd01858ca49be33cbfe1f5ad24a6a1939b0c8ce0b1890aca9183a309e5c5ecd903c3b0abe103a1eccef3028ee9e7877b8d97c9430005019b01d8a181030009019b01b6cdbf030006019b0188e179bbb128bebb21c49318a5bd0e0007019b01d791020006019b01a721b91e0dbb06001a019b01ef01010000000dc52bfb098601ffc8c9d6c30185ef94a79d3cecdad7d324c19ce7e50c95def7f70ad1feffdd09ece98ca703c5ffd59f03a4a3848d01fc9582bb7be8d1b7459ba1cf26f4ffff4c0009019901bad1c103000501990196f89f7a95cf28dcc521c49318b7c30f0007019901d9ef02000501990143d921b91d0dc507001a019901e5010100000ddd02000dcd2c8309860186bea196e53d90d4f38b24d6e691ed0c9cf7b0cf0ad8a3e3a509f2d28bff03c88bf6b703a69baed50291d3faa10194a89197459ba1cf278bff9712f094e709f1cdf905bdeea902d995a10197d1b77adde728f4cd21c49318c5fb0da6ed06dab703dc8701ea8f7ad1448121b91c0dcd0b930aa90983038101e701a5694d372321150f0b07050301130ddc0102019c00330101000100
      (by decide) ⟨811, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_02Block53 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1427,1,true⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_02Block52 (.nil))
      32 2519 0xfe302000c872abd098620cbda9b9ccd13c782f6ddfb08f1deb5fc9506c2abd29fa902fb9fbcd48701e3c68ae5d17798c2cdcf3696e48c8120c0efa0e70aeafab5cd09bcd5c38f08e2cbb3dd03949cc18502f699919f01f2c4a7835b000501b9014aebb6d324dfd7af14b4c98b0ad8bed5059ffa9914000601b901b28573878b24a18721c49315e0d10e000701b901a5f502000601b901a31efb220c8706001a01b901e201000607ad018d2ac3098620dbf6cd8d8f13d0e0e1bb8908f694daeca706c5caf5e98302fcdc9ea48d01e4b7abe2bb77d3eca1a536b1dfe0cb20d186a0ad0af0ace08f09c1b18de508e6fa93bf0395e5d9f702f7d3b19501f3bd82e156000601b90190d6d124f1fcc514beddb90adde7e705a2c8d313000501b90186f4f773878b24b38d21c49315ebbb0f000701b901a7c702000601b901c121b9220c8d06001a01b901d701000601b901912ac7098620e6deeeadbb13d79fa8cebd08f98e9e8cb306c7dfe2efbf02fdda8a849101e582ecb5d777fbb2d98936c3dceea720dbeaf5b10af3f8fcbb09c4c3bfc908e9eed3ab0396ebeac302f8cfc6b901f48dbff556000601b901a9c1a524fe95a914c5c0ad0ae1adf305a4a7cf13000601b901a1c373878b24bf9121c49315f2d70e000701b901a8d302000601b901d521b9220c9106001a01b901d101000605ee01972acd098620f6fba09dfd13e0fd93abcb08fdc4c2fcc506caff86b99902ff96ebd49701e5f48db2c178b6dcacdf36ded8c2f120ec81f4f70af9aba6fd09c99f8a9f08ee9db38d0398b583b502fa89e6af01f5869bd356000501c8014bcee1a32590babf14cfd4db0ae6d78505a6f68914000501c80187e4b573878b24d19721c49315fdc10f000701c801aaa502000501c8013cf321b9220c9707001a01c801c70100050ee601084072062d031701010a0a000805ec01bb02000c9f2ad5098613edfaa1d2b30983b7c9bcdd06cfa8e0c691038192c3949f01e78b8ed8f97985e99ca73782d2dea92181cb9eff0b80c3dfd509cfc3ede708f486b2e5039ac1a4cd02fc8290f701f6a795fb54000601ba0180b6cb25a8ec8714dd9ac30aede39d05aab48113000601ba01bdcd73878b24e99f21c493168bf90e000701ba01acbd02000601ba019b21b9210c9f06001a01ba01ba01020000010700810fb502000ca32ad9098613f4b8e8e5e70986b18cdce906d1bdcdcccd038290aef4a301e7d6cfac9579adafd48b3794cfec85218caff4830b848ffc8109d2d69fcb08f6faf2d1039bc7b59902fcfea69b01f6f7d38f5e000601b30199a19f25b584eb14e3fdb70af1a9a905ac92fd13000501b30188ea9973878b24f5a321c4931693950f000701b301adc902000601b301af21b9210ca306001a01b301b4010006079e01ab2ae109861481b5f78ccf098ca4939d8106d5e7a7d9c503848c86b4ab01e8edd0d2cd79fcbcc3d337b8ca87bd21a1f99e8b0b8ba8b4d909d8fb839308fce3f2a9039dd3d6b102fef6d0e301f898cdb750000601b301caf6c725cdb6b314f1c39f0af8b5c105afd0f513000601b301c3b173878b258dab21c49316a1cd0e000701b301afe102000601b301d721b9210cab06001a01b301a7010006079e01af2ae509861487f4bea083098f9dd6bd8d06d7fc94e081038589f294af01e9b991a5e97aa482fbb737cac7959921acddf38f0b8ef4d18509dc8db4f708ffd8b295039ed9e6fd02fff2e68701f8e98acb50000501cc014ce3e19b25d9cf9714f8a6930afbfbcd05b1aff114000501cc0189effd73878b2599af21c49316a8e90f000701cc01b0ed02000501cc013deb21b9210caf07001a01cc01a10101000001021808030d24071d180c090312000907b4010f8d02000cbd2af30986149ecfb7a3f90999c781edb706dfc592b6d30388c2aba4bd01ebc1b3c98b7baeb9bed53889bd859b21d2be9cdd0b9bbfb49f09e78de3950989f091cf03a2afa1870383a5b0c501fb82e0d155000601b601bad6c12684a5f507000901b601b7bca303000601b6018c8773878b25c3bd21c49316c28b0e000701b601b4d702000601b601b121b9210cbd06001a01b6018c010200000f8702000cc12af7098614a58dfeb7ad099cc0c58dc306e1d9ffbd8f0389c09784c101ec8cf49ca77bd5fff6b9389bba92f721dda2f1e10b9f8bd0cb09eaa094f9098ce4d1bb03a3b5b1d30384a1c5e901fbd39de55a000601b601d3c1952690bed907000901b601b99b9f03000601b601b8d373878b25cfc121c49316c9a70e000701b601b5e302000601b601c521b9210cc106001901b6010f86010200000eff02000cc72afd098614aeebe994bb09a0f6e9fdd506e4f9a386e9038afcf8d4c701ecfe9599917c91a9ca8f38b6b5e7c121edb9f1a70ba4bdfb8d09eefbdfcf099193b19d03a4fecac50385dbe5df01fccbf9c35b000501b3014df8e19326a2e3ef08000901b301bbe9d903000501b3018bfbc573878b25e1c721c49316d4910f000801b301b501000601b301e321b9210cc706001a01b301fe01000505fb010cc92aff098614b28b8cde9509a2b3cbcddb06e683d9ca87038bbbeec4c901eda3f5c2df7ca58ce68138bfb4aeaf21f2ec9be90ba6a489a309f0c4f8c10992cdd19303a5c1d2eb038699f0b101fcf4988d51000601b3018596bd26a8f0a107000901b301bcd99703000601b30191eb73878b25e7c921c49316d7df0e000701b301b7fb02000501b3013eed21b9210cc907001a01b301fb01010000000ccd2b83098614b8c9d3f1c909a5ad8eede706e898c6d0c3038cb9daa4cd01edefb695fb7cccd39de538d1b1bc8b21fdd0f0ed0ba9f0a5cf09f3d7aaa50995c290ff03a6c7e3b703879685d501fdc4d5a10194a891974e9e819126b5898564000901e001beb89303000501e0018cbeb773878b25f3cd21c49316defb0f000701e001b98702000601e0018121b9210ccd06001a01e001f5010100000f020202010130220604020216110719010212000000020302050c3713041626010705010e2a000a02ee010cd32b89098614c2a7beced709a9e3b3ddf906ebb7ea9a9d038df6bbf4d301eee0d792e57d87fcf1bb38ecad90d5228de7f0b30bafa2d09109f8b2f4fb0999f0f0e103a890fca90388d0a5cb01febdb0ff73d68ad155000501b501c7ae9b03000a01b50186cd02000601b50181a973878b2685d321c49316e9e50e000701b501bad902000601b5019f21b9210cd306001a01b501ed010100000eeb02000cd52b8b098614c5c6e298b109aba095adff06ecc2a0ddbb038eb5b1e4d501ef86b7bcb37d9be08dad38f5abd7c322939a9af50bb188dea709f9fc8ded099bab90d703a8d484cf03898eb09d01fee5cfc973e8afe7459ba1cf26cdbacd12f094e709f1cdf905c1f68b02d995a1018d97cf73878b268bd521c49316edb30da6ed06dab703bb9f01ea8f7ad13fa921b9210cd50b930aa90983038101e701a5694d372321150f0b07050301130eea010201b800390101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_02Block54 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1427,1,true⟩],1449,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_02Block53 (.nil))
      27 2325 0x119902000bab29e109861ed2fc9eb4d912b1e4929fcf08adf3ab9a810690cc868ac502e4d18eb3ab01d5fdbbebcd708aeecad332f9a6d0bd1ec8e3fd8b0a98a1a9d908f4aeca93089fd3f7a902fc8fc3b102dff1a7e301e489a8b70196e7b5cf4c838dbd22c79db314ddf8850aee949b06b2f7b502fb91937eb0b174fee366a581228cab21c49314bacd09a6a3069ad5038ce10193000601bb01d71efb230bab06001a01bb019801000602f501ad29e309861ed8b0af84ef12b583b5e9a908afb08cea870691d6bccde302e59084a3ad01d6a39c959b709ed1e6c53382a597ab1ece96a7cd0a9a87b7ef08f5f7e38508a18e979f02fcd2cbd702e0afb2b501e4b1c78101978283a94c90c2ab22cda9e514e1cca30af089bd06b487f302fbd4857ec6d77593b566b7872292ad21c49314be9b09a7f5069ad5038da701d8dd71c338e11efb230bad019a001a01ba019301010000118702000bb329e909861ee8cce0f5b112bee1a0c6b708b3e6b1da990694f5e097bd02e6cce5f3b301d794bd928570d9fbba9b339da0ebf51edeada7930a9fb9e2b108fad3addb08a5bcf78102fe9be4c902e1e9d2ab01e5aaa2df689eecf146e1f6ef22dfcefb13a6ac870a8dfed904fbafed02e0f4817f89c973878b22a4b321c49314c985018b000701b8018ef902000501b80138ff1efb220bb307001901b80111860200060add01bf29f509861f8985c4d6b512d29cf680d308bcd2fbbabd069bb4a7aaf102e9c6a993bf01d8f6ff8bd971d0cee1c733d39895891efedba69f0aaa9eb7b509848ac38708ae9ab6c50381ae96ad02e4de929701e79bda9b698ccbf547acb6eb238499a713bad4e30a98d0fd0580cce102e3e7c501808fad73878b22c8bf21c49314ded90182000701bb01929d02000601bb01bb1efb220bbf06001a01bb01eb0101000010d702000bc929ff09861fa48a97e7a312e2b9a7f19508c482e3cadb06a0e8b7fb8702ec80f6c3c901dab3e0dbdf72b3beed81348090f7af1f99d6fae90ab39cfea3098bf8bfc108b5bdd6930383fdbfeb02e794c7b101e8e4f38d69e885e347eac1bd23a2d7a113cbcc850aa1c09b0584fa9702e69d930180feeb73878b22e6c921c49314f0df018c000701d30194fb02000601d301ed1efb220bc906001a01d301d6010200001a05051602140301131c1824060403011016000804c801d302000bcb2a8109861fa9bea8b7b912e5d8cbbaef08c5bfc59ae106a1f2eebea502ecbfecb3cb01dad9c185ad72c7a288f334898fbe9d1f9f89a5ab0ab5838cb9098dc1d8b308b6f7f6890384c0c89102e7d2d28301e98d91d769faaaf947f6f6e723a8e3d313cefdbf0aa3a3a10585e9d502e6db890181959173878b22eccb21c49314f4ad0186000701bb0195c102000501bb0139f71efb220bcb07001a01bb01d201000501bb01cb02000bcf2a8509861fb4a6c9d7e512ec9792cea308c8b988baed06a487dbc4e102edbdd893cf01dba581d8c972eee8c0d7349b8ccbf91fa9edfaaf0ab8cfa8e50990d48a9708b9ecb5f50385c6d8dd02e8cee7a701e9ddceeb6a9ef5a5488fe1bb23b4fcb713d5e0b30aa6e9ad0587c8d102e7d6f50181c1dd73878b22f8cf21c49314fbc90186000701bc0196cd02000601bc018b1efb220bcf06001a01bc01ca0102000010c702000bd12a8709861fb9dadaa7fb12efb6b697fd08c9f5ea8af306a5929287ff02edfcce83d101dbcae282977382cbdcc934a48b92e71fafa0a4f10abab5b6fb09929da38908bba6d5eb038689e18302e98cf1f901ea85edb560000601d2019c96e523bb88e913d991ed0aa8ccb30588b88f02e894eb0181d88373878b22fed121c49314ff9727000701d201979302000601d201951efb220bd106001a01d201c601020000140c1505120615033906020205010e14000801ce01bf02000bd52a8b09861fc4c2fbc8a712f5f4fdabb108ccefadaaff06a7a6ff8ebb02eefab9e3d501dc96a2d5b373aa9294ad34b688a0c31fba84f9f50abe81d3a70995afd4ed08be9b95d703878ff1cf02ea89879d01ead6aac95a000601ce01b581b923c7a1cd13dff4e10aac92bf058a978b02e990d7018284cf73878b238ad521c4931586b327000701ce01989f02000601ce01a91efb220bd506001a01ce01be01020000132b34050106360704020a100007039f0110b302000bdb2a9109861fd4dfadb8e912ffd2e888bf08d1a5d29b9106aac6a2d89502f0b79bb3db01dd87c3d29d73e5bbe88334d183f58d1fca9bf9bb0ac3b3fde9099a8b9fc308c2c9f5b90388d98ac102ebc3a79301ebcf86a75b000501b90148daa1b723d9c6e313ea898f0ab1bbd1058ce5c514000501b90182c7c173878b239cdb21c49315919d0f000701b90199f101ea8f71c33ac71efb220bdb0e001a01b901b201000504f0010be72a9d09861ff5989199ed13938ebdc2db08da929bfbb506b184e9ebc902f3b0ded3e701deea85cbf174dc8f8faf3586fb9ea11feac9f8c70ace98d2ed09a3c2b4ef08cba7b4fd038bebbca502eeb7e6ff01edc0bde357000601e501a4e1b323fe918f13feb1eb0abc8df5059282b913000501e50183cda573878b23c0e721c49315a6f10f000701e5019d9502000601e501831efb220be706001a01e5019b010100001401031402021814130403011905070c021712000000020101011e200960171a240d0c28000a0392010bf32aa909862095d0f4faf113a6ca92fcf708e2fee5dbd906b7c3b0fefd02f6aaa1f3f301e0ccc7c5c575d2e2b6db35bcf2c7b5208af7f7d30ad8fda7f109acf9ca9b08d484f4c1038efdee8902f1aca6eb01efb1f59f57000501d20149efa1af24a2dbbb1492dac70ac6e09905979fad14000501d20184d38973878b23e4f321c49315bcc50f000701d201a0b902000601d201bf1efb220bf306001901d201108501010000030202081102181618012a0718010e15000701c1010ff702000bfb2ab1098620aba1b7bbc913b3c7a1a3df08e8f1ec9bf106bbed8b8bf502f8a5f9b3fb01e1e3c8ebfd76a1efa6a335e0ece2ed20a0c1a1db0ae095e0c909b39eade308d9edf49903918a8fa102f3a4d1b301f0d2efc70194a891974aa0f6d724bb8d8314a0a0af0acdecb1059adda502d995a10185aca173878b23fcfb21c49315cafd0da6ed06dab703a2d101ea8f7ad13be71efb220bfb0b930aa90983038101e701a5694d372321150f0b07050301130ff6010201ba002f0101000100
      (by decide) ⟨724, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_02Block55 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1427,2,true⟩],1603,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 177 0xf810200050601fd0100050601f70100051801ef02023c29072602010c12020a0d00052201ed0100050601e50100051c01d702020b0c6d100d070f2102060d02021000063a01bd0100050601b50100050601b10100050601af01000506019301000506018d020100000e8b0201041a180c041108100f15100b010e050200000e811d00051a01f302050101172d080f0203300d0c0c050200000df11500050601e7020100000ddf02010900430101000100
      (by decide) ⟨801, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1321component_02Block56 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1427,2,true⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_02Block55 (.nil))
      36 250 0x10d50202061709112f01300e03040201010e0510d31500052501cd0100050601c90100053c01c1021d042902080e08021107181815040e0510bf1400051d01b5020d0202010130191601190c02040302011504120510b302030000109d02010000108702021b150311073b06070513010c050200000ff902050102180e0802080e47030216010e050ff74b00053501e50100050601d90100050601d30100050601c90100052301bd020b0b04042c0c0c1302032d01010c0602020412050fbb1800052b01b50100050601a90100050601a3020100000f8f0210015808050101120611071107010e050f8d020300000f8902012200450101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_02Block57 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,2,true⟩,⟨1427,1,true⟩],1603,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 190 0xf810200050601fd0100050601f70100051a01ef021325080e02161a18061a01100c0f00052401ed0100050601e50100051e01d70218260a070d0201191403010904040701101300053a01bd0100050601b70100050601b10100050601af01000506019301000506018d020100000e8b0204020203140441020520090709100e050200000e811d00052201f3026b06050119181c0f0101030b0904150304050f0114050200000df11d00050601e7020100000ddf02010900430101000100
      (by decide) ⟨801, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_02Block58 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,2,true⟩,⟨1427,1,true⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_02Block57 (.nil))
      36 281 0x10d502020e5e021118010806020c030c0510d31300052701cd0100050601c90100053e01c1020d041c10090c0d011302023115010201100510bf1600051d01b502010101010114042d036d0801020a0e180217120510b302030000109d02010000108702070f01021818180c070202011e0a010601090f0114050200000ff9023f01110513050127090413030c050ff75100053501e50100050601db0100050601d30100050601c90100053e01bd023a0707180a0e2a030102130525040501010112050fbb1800051b01b7020f3d18080e012f01050904010401010110050fb51600052901a90100050601a3020100000f8f026d0402050c0c1818110601072203040f090112050f8d020300000f8902012600450101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_02Block59 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1427,1,false⟩],1429,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_02Block54 (.cons fangEightIntervalAt1321component_02Block56 (.nil)))
      19 818 0x11cf0200052301c502150e0118161a0a0e06121802120101010101120511c30203000011b71e00050601a301000506019b0100050601970201000011890700050601ef0201000010d9020109001b01010801da01cd02000b9529cb09861e97bee7c2e7128e8c8af4f1089dd6f9a9bf0684d9aea6fb02df9cfde39501d2de98a1f36eb1ab97ed3296b6c5831e8dbaa9b50a84be8de708e389b8ad088fd3989702f6ade88f02dac6b2dd01e0ced8890194c2def14aefc8832284958d14b5d9bb0ad98aa506a6c28b02f5b1ad7cbb8f739bdd64debf21ca9521c4931492f309949d069ad50386df0192000601da01e91efb230b9506001a01da01cc010200001a080a101502012902020217021503020f030104141a000704bc0111c302000b9929cf09861ea2a788e3931294cad288a508a0d0bcc9cb0686ee9badb702e09ae9c39901d3a9d8f58f6ed8f1cfd132a8b3d2df1e989efeb90a888aaa9308e69bea910892c7d88302f7b3f8db02dbc2c88101e19f959d0194f7faa54b8ab1df2290adf114bd81f70adcf4e906a8e38702f6b7917ce7db73c5816582cb21d69921c493149a8f0997c1069ad50387eb0193000501be0137fd1efb230b9907001a01be01c20102000011b502000b9f29d509861eb2c3bad3d5129ea8bce5b308a586e1b9dd068a8dbef79102e1d7cb939f01d49af9f1f96f949ba3a732c3afa7a91ea8b5fdff0a8dbcd4d508eaf7b4e70896f6b7e502f8fd91cd02dcfce7f701e297f0fb0195c7e3b34bb2d0a922a2d38714c7fed10ae2d4cf06ac94c102f7ffe77daacd7482f765b8dd21e89f21c49314a4f9099cb7069ad50389bd0198000601bb019b1efb230b9f06001a01bb01b401020000000ba729dd09861ec893fd94ad12aba5cb8c9b08aaf9e7f9f5068eb799848902e3d3a2d3a701d5b1fb98b16fe3a892ef32e7a9c2e11ebdffa8870a94d58dad08f19c98af089cdfb7bd02fb89b2e502def592bf01e3b8eba30196b29a9b4be8a3e122bb84cf14d6cfc90aeaa9d706b0d6b902fa8baf7e83e574d5bf6680f52280a721c49314b3b109a2ff069ad5038bd501d8dd71c338c31efb230ba70b930aa90983038101e701a5694d372321150f0b070503011311a1010101be00110101000100
      (by decide) ⟨714, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_02Block60 (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,false⟩],1461,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,false⟩],1429,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_02Block43 (.cons fangEightIntervalAt1321component_02Block35 (.cons (fangEightIntervalAt1321component_02Block27 hcut01) (.cons fangEightIntervalAt1321component_02Block22 (.cons fangEightIntervalAt1321component_02Block24 (.cons fangEightIntervalAt1321component_02Block26 (.cons fangEightIntervalAt1321component_02Block51 (.cons fangEightIntervalAt1321component_02Block50 (.nil)))))))))
      19 533 0x11c1020b071f151b1104020118110402011009100511bf0203000011b31d000506019f010005060197010005060191020100001185020c0d4810040619070e01011305020e05118302031c00094701d50204191309010f0a1502011810080d0408100510d3020318001601011b2c011d02121c03171231050a070701010e0f000f2a01ed0100050601e90201000010db020d020341070c0c23060915020c050217000c03850110eb02000bab29f509861f89f9f8d09512d2e2e1fcf308bcf2db8a9d069bcbcba9d102e9d0f3d8df01d8fdabe8b971d3f8bce733d4d9d5e91effcfb3bf0aaac591950984acaea7089fd3f7a90381b9ba8d02dff1a7e301e7a2bcbb0196e7b5cf4d8bbee923859cc7158391910b81d28f06b2f7b50380b9a70180938d74fee366a581228cab2280a714bacd09a6a3069ad5038ce10194000601bc01d71efb230bab06001a01bc01ea01020000000bad29f709861f8fb7e2f59312d687eec6a508beb28fabcb069cd7fa97b702ea90dab99901d9a3cfef8f71e7ff95d133dde8acdf1f858bb4b90aacaebc930985f8b09108a18e979f0381fdbadb02e0afb2b501e7cba39d01978283a94d998bdf238bb3f11586ebf70b83cae906b487f30380fd910180a9db7593b566b7872292ad2280a714be9b09a7f5069ad5038da701d8dd71c338e11efb230bad0ba70aa90983038101e701a5694d372321150f0b070503011310e5010101bf00190101000100
      (by decide) ⟨714, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_02Block61 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1423,1,true⟩],1609,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 2746 0xf8302000cc92afb098614aae2ced0b9099f89f598f706e3cbc4f093038aadfcb2fd01eccee49ecb7bf8c0d99538ab91e2db21e6d7bb9d0ba29d93df09ecff9dd50992cdd19303a4aab4c7038699f0b101fc99b99172d1b19f59000501b5019b90b503000a15d401dde302000501b5018bdfc772dde725e7c921b88f16d7df0f000701b501b7fb02000501b5013eed21ad210cc907001901b5010f8202000501b501fd02000ccd2aff098614b19eebe3fd09a282b0fef306e5dfcecbff038babbaffd101ed9a89e6977c9ff8f8c938bd88b6e721f1b8a0f10ba5e88afb09f090bf890995c290ff03a5b0958303879685d501fce9d9b572f5eebb58000501b501a7a4e903000901b501bcbc8f03000601b5018c8372dde725f3cd21b88f16de0d000815bb01b98702000601b5018121ad210ccd06001a01b501fc01000505d201f502000cd32b85098614baf997c1a309a6b78ad7ed06e8fddd95e1038ce7d8f2cf01ee8b8291c97cdb8da7d738d7fab4f92281c9b9af0bab98bde509f4eab1970999f0f0e103a6f8e5dd0388d0a5cb01fde289eb73accaa558000501b601b9c3b703000a01b60189d102000601b601cedd72dde72685d321b88f16e9e50e000701b601bad902000601b6019f21ad210cd306001a01b601f401000906fe010cd52b87098614be97a68b8509a7f3a8caeb06ea87e283d7038da6b898f901eeb0d4f5af7ceee9b7b138e0f5deff2286f9ec990bacfdf9b309f6b381f1099bab90d703a7bbd5fb03898eb09d01fe8a99fd73bee8f355000501b201bfcdd103000901b201bff8e703000501b2018ce4fb72dde7268bd521b88f16edb30f000701b201bb9f02000601b201a921ad210cd506001a01b201f101000506fa010cdb2b8d098614c7f1d1e8ab09aca882a3e506eda5f0cdb9038ee2d68bf701efa1cda0e17da9fde6bf38fbe7dd9122978b84d70bb2aeac9d09fb8cf3ff099fd9f0b903a984a6d5038ac8d09301ff82cab373f5c4dd55000501b501d1ec9f03000901b501c2c6020006119e018da7d572dde7269ddb21b88f16f89d0f000701b501bcf102000601b501c721ad210cdb06001a01b501e9010100000edd02000ce52b97098614d8889ad99509b3d597e2db06f2d888f38703919cb2cbc901f0ddeb93df7e8ccab58139a8d0afaf22b1fd82e90bbba9d6a30a82f887c109a6fd908703abd2d7eb038cff85ad0280cb9b8d74d0dd5d00060fe901f09fa103000901b001c6f29703000501b0018e96eb73b3af26bbe521b88f178aa30f000701b001bfcf02000501b0013ff921ad210ce507001a01b001dc01000501b001c302000cf92bab098609c2afc2e0c706fdbcb9bea303968febcaed01f3d6a6f9db7fd1e3d2853a82a1d3eb22e7e0ff8d0bcda0aaaf0a92ceaec509b5c3cfa303b0efba970391ebefe10283dcbcc14e000a01b101ad85a503000901b101cfc9f303000501b1018ff59774e7eb26f7f921b88f17aeaf0f000701b101c58b02000601b101dd21ad200cf906001a01b101c201000506e601bb02000cff2bb1098609c6e49cb9c10780dac888850397cc89bdeb01f4c79fa58d01808cf881933a9d93d1fd22f7f297cb0bd2d0dd990a97a8a0d309b9f2af8503b2b88af10393a68fd70284d4ecf74f000a01b201bfa3f303000901b201d297b503000601b201b7f1759dfd2789ff21b88f17b9990e000701b201c6dd02000501b20140fb21ad200cff07001a01b201ba0102030006048701000d832bb5098609c9dcd89fbd0782eed1e3f10398c9c88abf01f592c4ecd90180b4b0a0c73aaf8aa6892382d2fd9f0bd69bd4b50a9ab9c28709bce6eef103b3bdebad0394a2a4fb0285a58d9b4d000a01ae01cbb8a703000901ae01d3f5e103000601ae01e4ad75c28927968321b88f17c0b50e000701ae01c7e902000601ae018f21ad200d8306001a01ae01b501000601ae01852bb7098609cb98f692bb0783f8d6d1e7039988a7b0e901f5b897d0bf0180c88cb0a13ab885d08f238883b0890bd88190830a9c8292e109bea18ee703b480dbcb0394e0afcd0285cd9dad4b00090aa80127d1c2c104000901a701d4e4f703000501a70190facb75d48f279c8521b88f17c4830f000701a701c8af02000501a701419921ad200d8507001a01a701b301000607eb019d2bcf09860790f190f8ef039ef99efce101f8fbf8fe870182b4ddecd93ba3cdc8d723c8c892810bedc2dbab0aaee9db9909cfdc8def03baa39eb3039ac9afa50289aedf8578cfb6eb49000501ae01f4b29303000901ae01aac1b903000601ae0185b377acd727e49d21b88f17efab0e000701ae01cef702000601ae019121ad1f0d9d06001a01ae019701010000010700810e9302000da12bd309860793859ad4db039ff6ddc9b501f9c79ec5d30182dc968c8d3bb5c49ce323d3a8f7d50bf18dd2c70ab1fafccd09d2d0cddb03bba8feef039bc5c4c90289feffa978f3f4874582b6fb25ffedcf5f000a01aa018fed02000601aa01b1ef77d0e327f0a121b88f17f6c70e000801aa018301000601aa01a521ad1f0da106001a01aa0192010200000e9102000da32bd5098607948f9fc2d103a0b5bcefdf01f9ecf1a9b90182eff29be73bbebfc6e923d8d9aabf0bf2f38e950ab3c3cda709d48aedd103bbebef8d039c83cf9b028aa78fbb798692d553000501a70185cbad03000901a701acf78703000501a70193c88d77e2e927f6a321b88f17fa950f000701a701d0c902000601a701af21ad1f0da306001a01a7019001000602cb01ad2bdf09860799c1b7e89f03a2ef99afb101fba98f9cb70183d2beeaa93beba8998723f3cba8d10bfbeeb89b0abbaee0e909dbae8d9f03bebaa0a3039eba84b5028befe09579e1abdb49000501a401a2a08303000901a401b0fb8903000501a40194b7a378bd872894ad21b88f188c9b0f000701a401d3a702000501a40142e121ad1f0dad07001901a4010e85020005058201f902000db92beb098603a5e7d595ad01fd8afff39b0184c8e7c8c53ca18c95ab2493edd9cd0c86cf9def0ac4e2c58509e48bcce303c1cbc1d703a1aec4a1028de0c1817acee3af47000501a101c4d2b703000901a101b5e6a503000601a101bcd779a9ab28b8b921b88f18a1ef0e000701a101d6cb02000601a1019d21ad1e0db906001a01a101f801020000000dbb2bed098603a6a6b4bbd701fdb0d2d7810184dcc3d89f3caa87bfb124999e8cb70c88b4d9bd0ac6ab95df09e5c5ecd903c28eb1f503a1eccef3028e88d1937ae181fd4a000501a101cab09503000901a101b6cdbf03000501a10195d2f579bbb128bebb21b88f18a5bd0f000701a101d79102000601a101a721ad1e0dbb06001a01a101f501000601a101c52bf7098603a8e090fba901feecf0c9ff0185bf90a6e13cd6f091cf24b4908ac90c91b083c30ace96a9a109ece98ca703c4dce38b03a4a3848d01fc9582bb7bbc9b83430005019c01e784eb030009019c01bad1c1030005019c0196c28b7a95cf28dcc521b88f18b7c30f0007019c01d9ef020005019c0143d921ad1e0dc507001a019c01eb01010000000dcd2bff0986028083bbd99701868e80e5c93cfaddb9e724c9d1d5f10c98c5f1fb0ad4b8ec8909f2d28bff03c6e8a48303a69baed50290f1e2b50193f2f5e34582b6fb26fdfbe312e9b1f309ee87ed05bdeea902d899b501979b837adde728f4cd21b88f18c5fb0da6ed06d88303dc8701e9bb7aa5448121ad1d0dcd0b8f0aa90983038101e701a5694d372321150f0b07050301130de3010100000ddd020b01041719200f01030204010102030110050dd9020301ba00430101000100
      (by decide) ⟨804, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_02Block62 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1423,1,true⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_02Block61 (.nil))
      28 2241 0x504b6010bf32aa50986208a8bc3dfc5139fd3dbecc308dfebefc8cd06b59bf3f9c102f5a3fac2ef01dffbfcdba975a8c7b5f735a9dad2d91fffb6b1cf0ad59290c509a9cc8fb708d484f4c1038deedabd02f1aca6eb01eedc838b57000501b90149efa1af2495d9d71492dac70ac6e0990595b1b114000601b901a3bd72dde723e4f321b88f15bcc50e000701b901a0b902000601b901bf1efb220bf306001901b901108d02000504b6010bfb2aad0986209fd4a4f5fd13accc9693cb08e5dce794c506b9c487b19902f79ef7dc9701e192c7eac175f7b7f4df35cdc7faf12094f7fcf70adca7fefd09afeed29f08d9edf499038ffa9bb502f3a4d1b301effcc3d357000601c001a0f6d724ae82bf14a0a0af0acdecb10598ee8913000501c00184fcb572dde723fcfb21b88f15cafd0f000701c001a2d102000501c0013be71efb220bfb07001a01c001ff010009069f01eb02000c872ab9098620c081b6d7d113c080edce9708eec69ac6b906c080a4c4dd02fa97b3c29301e2f4b8c1a576ede0d2fb3683abf79520b59aadf30ae788e4d109b9a2b6bb08e2cbb3dd03938bbce902f699919f01f1eda4bf5a000501bd014aebb6d324d2bfdb14b4c98b0ad8bed5059e898d14000601bd0181e972dde724a18721b88f15e0d10e000701bd01a5f502000601bd01a321ad220c8706001a01bd01ea010203000604df01000c8d2abf098620d097ffc8bb13c9db99abbd08f2faf49fb306c39eb38ebf02fbd3d1b59101e3e5b0ecd777a8f58289369e9df5a720c5abc6b10aecb997bb09bdfca8c908e6fa93bf0394d48dc302f7d3b19501f2e5d4f558000601b90190d6d124e4dea914beddb90adde7e705a0d6cf13000601b901c4c372dde724b38d21b88f15ebbb0e000701b901a7c702000601b901c121ad220c8d06001a01b901df01000606c101912ac3098620dafcb093d713d097b6bf8108f5f3b085af06c5b2bceaab02fcd19081e501e4b0d6b4a377d0ada1bd36b094c9b320d08cac850af0848ed709c18dc9fd08e9eed3ab0395d9edff02f8cfc6b901f3b5f59956000601e901a9c1a524f0f2dd14c5c0ad0ae1adf305a2b4fb13000501e90186f0ff72dde724bf9121b88f15f2d70f000701e901a8d302000601e901d521ad220c9106001a01e901d9010100000609040202140543030119120203010c0c16000503b90116022d010129030202311003020101021011000b03a501972ac9098620eb92f984c113d9f1e29ca708faa889dea906c8d0cbb48d02fe8dadf4e301e5a1cedfd5788bc1d0cb36cb86c7c520e09dc4c30af5b4c1c109c5e7bc8b08ee9db38d0397a2bed902fa89e6af01f4aea5cf56000501ba014bcee1a3258391ab14cfd4db0ae6d78505a582bd14000501ba0187b3d972dde724d19721b88f15fdc10f000701ba01aaa502000501ba013cf321ad220c9707001a01ba01cf01010000010700810fc302000c9f2ad1098613e6ea9cc3af09809981aaa106ccf8deebe5038088ab8e8b01e6b899eeed78dab28fb336eef3efdd20f5df8feb0afccaaff909cc89fef308f486b2e50399adffd102fc8290f701f5cee6975e000601e50180b6cb259bba9314dd9ac30aede39d05a8bf9513000601e5018cd172dde724e99f21b88f168bf90e000701e501acbd02000601e5019b21ad210c9f06001a01e501c2010200003406021818130516021804020704020202021200000004020301042e02140460050d050607241801122e000a08be010ca32ad5098613eda6b9d6f3098391bd909d06cf8ce8c7d1038185e9dadf01e783bfb6b97981eaaee73780eac3e92180bff5bf0b8095a79509cf9ba0a708f6faf2d1039ab3e08d02fcfea69b01f69f86bb51000601b30199a19f25a7cec714e3fdb70af1a9a905aa9dc113000501b30188b98d72dde724f5a321b88f1693950f000701b301adc902000601b301af21ad210ca306001a01b301bb01000601b301ab2add098613fa9ef3fdfb098982b4dc9506d3b4fbffa9038380e6f48701e89a8ac5d179d0daedcf37a4d7ec81219681c0e70b87ab95cd09d5bde38f08fce3f2a9039cbfa18502fef6d0e301f7bfc78350000601b301caf6c725bff7af14f1c39f0af8b5c105adda9913000601b301928572dde7258dab21b88f16a1cd0e000701b301afe102000601b301d721ad210cab06001a01b301af01000505d1010caf2ae109861480db9191bf098bfaf0c29106d5c985db950383fea5c0db01e8e5b08d9d79f8938d8337b6cec08d21a0e2a6bb0b8af68ce909d8cf84c308ffd8b295039dc581c102fff2e68701f88fe7a751000501b6014ce3e19b25cc8be314f8a6930afbfbcd05afb8c514000501b60189bec172dde72599af21b88f16a8e90f000701b601b0ed02000501b6013deb21ad210caf07001a01b601a9010100000f9502000cbd2aef09861497adf795ed0996a0c1e78306dd8fa7dccf0387b5c0cd8101eaecf3c7e77b8297faf937f5ade6b721c6b58aa10b97bcae8b09e3cbb9b90989f091cf03a19993930383a5b0c501faa8d8a55a000601b601bad6c125f6d39907000901b601b5c2df03000501b6018ada9372dde725c3bd21b88f16c28b0f000701b601b4d702000601b601b121ad210cbd06001a01b60194010200000f8f02000cc12af30986149dea94a9b1099998fdccff06dfa3b1b8bb0388b2ff99d501ebb8998fb37ba9d09aad3887a4bac321d195eff50b9b87a5a709e6dcdaed098ce4d1bb03a29ef3cf0384a1c5e901faf8f8c90193f2f5e34dd3c1952682e7cd67000901b201b7a18b03000601b20186cf72dde725cfc121b88f16c9a70e000701b201b5e302000601b201c521ad210cc106001a01b2018e01020000000cc72af9098614a7c4c086d7099dcdd7a5f906e2c1c0829d0389ef9d8cd301eca991bae57be4e4c9bb38a296b8d521e1a788b30ba0b7d89109ebb6ccfb099193b19d03a3e7c4a90385dbe5df01fbf1a8ff72bf92d14582b6fb2695869b12e9b1f309ee87ed05b9eecd02d899b5018bc9a972dde725e1c721b88f16d4910da6ed06d88303b7b501e9bb7aa53ee321ad210cc70b8f0aa90983038101e701a5694d372321150f0b07050301130f85010101b500350101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_02Block63 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1423,1,true⟩],1435,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_02Block62 (.nil))
      28 2315 0x17080419160215030f04052e020e0103010301021415000709830111bf02000b9f29d109861ea7cfc7b3f91297e2f7d2af08a28a87eba10687f6a7f0e502e0d8d7f98b01d3cee7fbed6eecaaa2b332b19eecdd1e9dc5daeb0a89ecc8f908e7e1d1f30896f6b7e502f7f5f0d102dcfce7f701e1c6dd970195c7e3b34b97c9dd2296ad9314c0cea50adee5fb06ac94c102f6f8f37cfdd17482f765b8dd21e89f21b88f14a4f9099cb7069ad50389bd01d8dd71c3389b1efb230b9f019f001a01bf01be010203000802f601a729d909861ebd98a8cab112a4dbb1f9b708a7faffb799068c9ebba8bd02e2d3d592b301d4e5b38b856fbb9ae19b32d58c94f51eb387a6930a9182b7b108ee8494db089cdfb7bd02fa81b1c902def592bf01e2e79ddf0196b29a9b4bcd89f522aed5fb14cf99fd0ae6b8a306b0d6b902f983db7dd6c974d5bf6680f52280a721b88f14b3b10185000701b7018bd502000601b701c31efb230ba706001a01b701ab01000602f201ab29dd09861ec7fcd995cd12ab97cf8cfb08aaf3bb9d95068eb2c584a902e3d193df8701d5b0d8d2d16fe2d380cf32e782e9811ebde88be70a94cdaecd08f195b68f089fd3f7a902fb87928502dff1a7e301e3b7be8367b0bf8d46b0a1c722baeaaf1398e69f0a86f2c104f68f9902defca97e838572dde7228cab21b88f14bacd0181000701bb018ce102000601bb01d71efb220bab06001a01bb01a101000a068901ad29df09861ecdaef1bb9b12aeb5ddd6dd08acafd99093068fbcc9f29f02e48ff385b101d5d6abb6b76ff6af90a932effe93871ec398bed10a96b2ea9b08f2de86e908a18e979f02fbca82a302e0afb2b501e3dfce9567c2dddb46bcd6f122c0f4c9139c97d90a88d5c704f6feaf02dfba9f7e99a372dde72292ad21b88f14be9b0181000701b7018da702000601b701e11efb220bad06001a01b7019d01000601b701b329e509861eddc5baac8512b89089b48308b0e4b2e98d0692dad8bc8102e5cc90f8af01d6c7a3e1e970b1c3bfb7338af091991ed3a9d78f0a9be39d8508f7b7f8f708a5bcf78102fd92d2fd02e1e9d2ab01e4d7fecb67f9b9c546e1f6ef22d3939713a6ac870a8dfed904f9cbf102e0f4817edbfd72dde722a4b321b88f14c9850181000701b7018ef902000501b70138ff1efb220bb307001901b701118f02000607ed01bf29f109861efdf2cc8dd912cbc4e0eecf08b9cde69b81069996f5cfc502e8c4ccdeab01d8a994b8cd71a7ec9dd333c0d48dbd1ef3cc888b0aa6c482d90980ebdd9308ae9ab6c50380a3f4b102e4de929701e6c8dfb768e6f19947acb6eb22f7d0b313bad4e30a98d0fd04fee6f502e3e7c57fe1b172dde722c8bf21b88f14ded90181000701e001929d02000601e001bb1efb220bbf06001a01e001f5010100006e08191519030543090408040c00000005023101231115160212040101010e24000b039801c929fb09861f98edc5c9df12dbdba9dfb908c0fafbd9f7069ec98df59302eafea99dfd01d9e5b2abcb728ab8ec9533edbcdfdb1f8ebe869d0aafbfacdf0988d6f0d508b5bdd6930382f2a5c702e794c7b101e891b09169c28a9f47eac1bd239683b513cbcc850aa1c09b058392e302e69d930180d0c772dde722e6c921b88f14f0df0182000701bc0194fb02000601bc01ed1efb220bc906001a01bc01df01000a039901cb29fd09861f9e9fddefad12def9b8a99b08c2b799ccf5069fd392e38902ebbd88c4a701da8b858fb1729e94fbef33f6b889e11f93eeb9870ab1a4e8ad098a9fc1af08b6f7f6890383b595e502e7d2d28301e8b9c0a369d4a8ed47f6f6e7239c8dcf13cefdbf0aa3a3a1058481f902e6db890180e6e572dde722eccb21b88f14f4ad0182000701dd0195c102000501dd0139f71efb220bcb07001a01dd01db010100002d0201200d09240603160a000000111921180804241b080b02010c20000b069601cf2a8109861fa9848ebac912e5b5d5bcdf08c5afd5b2f106a1e79cbef502ecbac790fb01dad6aad6fd72c5cd9ba33488aedded1f9ecf9edb0ab4efdfc9098db0e2e308b9ecb5f50384baf6a102e8cee7a701e989e0c756000601bd018fe1bb23a8a28313d5e0b30aa6e9ad0585e0a502e7d6f5018193a172dde722f8cf21b88f14fbc927000701bd0196cd02000601bd018b1efb220bcf06001a01bd01d30101000001070081000bd12a8309861faeb6a6e09712e8d3e486c108c6ebf3a5ef06a2f1a1aceb02ecf9a6b7a501dafbfdbae372d9a9aafd3491aa87f31fa3ffd1c50ab6d59b97098ef9b3bd08bba6d5eb0384fde6bf02e98cf1f901e9b1f0d961000601b9019c96e523aeac9d13d991ed0aa8ccb30586cfbb02e894eb0181a9bf72dde722fed121b88f14ff9727000701b901979301e9bb71c33a951efb220bd10e001a01b901cf01000601b901d52a8709861fb99ad7abb312ef90819a8508c9e4af8beb06a585ab88d702edf6e583f901dbc7a382af7380e1cab134a3a0dbff1faee0b7990abaa092b309928ad4f108be9b95d7038683c6fb02ea89879d01ea8290fd56000601b901b581b923bac0d113dff4e10aac92bf0588ade713000501b90181d5fb72dde7238ad521b88f1586b30f000701b901989f02000601b901a91efb220bd506001a01b901c701000503a0010bdb2a8d09861fc9b1a09c9d12f8eaacf7ab08ce9988e4e506a8a3b9d2b902efb382f6f701dcb89bade173bbf5f9bf34be92da911fbef1cfd70abfd0c59d0996e4c6ff08c2c9f5b90387cc97d502ebc3a79301eafac1b357000501e70148daa1b723ccdf9f13ea898f0ab1bbd1058afba914000501e7018298d572dde7239cdb21b88f15919d0f000701e70199f102000501e7013ac71efb220bdb07001a01e701bb010100001505081046021602200503030202011400051401090e0a18130203181602170102070f011011000a01c0010be72a9909861fe9deb1fdf1138c9f84b1f708d782bc96d906aedfd6e5fd02f2abbedcf301de9a8c84c574b29ed7db34f3f6d6b51fdf9480d30acab1aaf109a098ab9b08cba7b4fd038addb98902eeb7e6ff01eceba29f0193f2f5e349a4e1b323f19cbb13feb1eb0abc8df5059096ad02d899b501839e8972dde723c0e721b88f15a6f10da6ed06d883039d9501e9bb7aa53b831efb220be70b8f0aa90983038101e701a5694d372321150f0b070503011310a3010101b6002f0101000100
      (by decide) ⟨717, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1321component_02Block64 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1423,2,true⟩],1609,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 143 0xf850200050601ff0100050601f70100050601f30100050601eb0100050601dd0100050601c50100050601bd0100050601b70100050601b50100050601990100052301950217030828210602010102010101291305060212050e93020300000e91020100000e872400050601f90100050601f70100050601ed0100050601e5020100000ddf02010900430101000100
      (by decide) ⟨804, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_02Block65 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1423,2,true⟩],1485,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_02Block64 (.nil))
      37 227 0x10d5022e1b07101916020d020504010c1000052e01d10100050601c90100050601bd0100052201a7020e0307341412030101011817010c0105040101011405020000101c0005018e0110810200052301ed02210101012f1713020101010101182902020412050feb1800053d01e10100050601db0100054d01d1020b0a021504172f01230b030313010101101300052f01c50216092306290202330c05050101010e050fc3020300000fbd0206110e160229060117190d0404040e050200000fb13000050601ab01000506019501000506018f020100000f8702010900470101000100
      (by decide) ⟨742, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_02Block66 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,2,true⟩,⟨1423,1,true⟩],1609,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 135 0xf850200050601ff0100050601f70100050601f30100050601eb0100050601df0100050601c50100050601bd0100050601b70100050601b50100050601990100051b01950213201c0b06041f2405040a050e93020300000e93020100000e871c00050601f90100050601f70100050601ed0100050601e5020100000ddf02010900430101000100
      (by decide) ⟨804, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_02Block67 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,2,true⟩,⟨1423,1,true⟩],1485,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_02Block66 (.nil))
      37 249 0x10d502150b0a21040811130202012e02090c04101400052c01d10100050601c90100050601bd0100052001a7021b130501171317050101111f0204030807011205020000108f0201000010812100053601ed02131d171902181e0c061005040c050feb1200051901e30238111f1106140518060a010501020e050fe11400053f01db0100055501d102600a261001020203061213050906010402010101141700053301c5021204020e0b1814130501010101301104030112050fc3020300000fbf02110407151b2d01020d0b140d060a0e050200000fb13400050601ab010005060197010005060191020100000f8702010900470101000100
      (by decide) ⟨742, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_02Block68 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1423,1,false⟩],1425,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_02Block63 (.cons fangEightIntervalAt1321component_02Block65 (.nil)))
      22 769 0x11df020e0a120617011206090c031718010c02010201050101160511dd02180601150201270206011e0f10090102100504000011d93500050601cf0100052101c1020403180b0c13040e0201020631110701100511bf0203000011ad1c00050601a501000506019f0201000011910700050601f70201000010e3021409153a111f16020b010101030302010101120502000010dd020123001a01010e0593012b010101020e0a18180f0402020113050c0b010d0705160000001a050104181601010b0d13020218180113062c00081a011a06040a0c150430140401180c09010101011213000a04be010b9329c509861e87a2b5d2a51284aea097e30899a0d4b9ad0681ba8adda102dde09c938f01d1ecf7a5896df681c49731fbbaf0b91dfda3a9ef09ff8be3a508deadedd7088e98f8a102f4e4cf9d02da88a88b01dfd5fcab0194a891974ac7a9b921f1eff714aadce10ad3aabf06a5b1cd02f3e8d77bf89d73878b64ccb921c49321b88f148fa50992cb0189000501be019901000601be01df1efb230b9306001a01be01db0101000011d702000b9529c709861e8cd4cdf7f31287ccaee1c5089adcf2acab0682c48fcb9702de9efbb9b901d292ca88ef6e89ddd3f13284b69abf1e82d3dcd90a80f19ef308dff6beb1088fd3989702f5a7bfbb02dac6b2dd01dffe8cbd0194c2def14ad4d9bf21f7fa9114aeafd70ad59f8906a6c28b02f4abb17c8ebb739bdd64debf21ca9521b88f1492f309949d069ad50386df0198000601be01e91efb230b9506001a01be01d60102000011cd02000b9929cb09861e97b8fec38f128e88cbf589089dd5ae92a70684d899a78302df9cba868d01d2ddefd0bb6eb195f3a53296aceecb1e8db4c2ad0a84bc968f08e387dfe50892c7d88302f6ad9ff702dbc2c88101e0ceace10194f7faa54aefb9cb22848ec514b5d5c30ad9889d06a8e38702f5b0e57cbaf773c5816582cb21d69921b88f149a8f0997c1069ad50387eb01d8dd71c337fd1efb230b990b8f0aa90983038101e701a5694d372321150f0b070503011311cc010201c1000d0101000100
      (by decide) ⟨712, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_02Block69 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,false⟩,⟨1423,1,false⟩],1425,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_02Block68 (.cons fangEightIntervalAt1321component_02Block67 (.nil)))
      22 164 0x11df020304020201270a01018d12091711010701100511dd020f0912171e010d0b0207010805020e0504000011d92e00050601cf0100052101c1021304010118171812181c050807020204100511bf0203000011ad1c00050601a501000506019f0201000011930700050601f70201000010e3020f04112612061302021217050c100e0502000010df021a060c12112604072f1701020c0510dd02033000290101000100
      (by decide) ⟨712, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_02Block70 (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,false⟩],1461,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,false⟩],1411,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_02Block69 (.cons (fangEightIntervalAt1321component_02Block60 hcut01) (.cons fangEightIntervalAt1321component_02Block59 (.cons fangEightIntervalAt1321component_02Block58 (.nil)))))
      23 83 0x11cf0200052301c5021c1830060b062e0109020602030101010101120511c30203000011b71e00050601a501000506019b0100050601970201000011890700050601ef0201000010d9020109002b0101000100
      (by decide) ⟨705, rfl⟩ (by decide +kernel)
end

theorem fangEightIntervalAt1321component_02_closed (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,false⟩],1461,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,false⟩],1411,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  (fangEightIntervalAt1321component_02Block70 hcut01)

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
  change (rawFangClosedBelow [(3, 1, true), (5, 1, true), (7, 1, true), (11, 1, true), (1321, 1, false)] 1461 3 (10 ^ 21)) → rawFangClosedBelow [(3, 1, true), (5, 1, true), (7, 1, true), (11, 1, true), (1321, 1, false)] 1411 3 (10 ^ 21)
  intro hcuts
  have hcut01 := box_closedBelow_iff_raw.mpr hcuts
  exact box_closedBelow_iff_raw.mp (fangEightIntervalAt1321component_02_closed hcut01)
