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
  private theorem fangEightIntervalAt1321component_01Block0 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,false⟩],1611,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      11 573 0x1f1c010101000501b5010101000603f5010d03e501f102000cd32cc30986028df0888bbb018daec198a540a0e3b9cb26c6eeefad0cecfaa58f0b9e9fc4e50999f0f0e103dfb596f70388d0a5cb029fd38de10182dffacf4ec3a18f2bcad3c515b5a0a70b9bf2b9058cd6f70387cde1019fb1f77290f92685d325f3cd16e9e50ab08b069ad503bad9730006019f019f1efb1d0cd306001a019f01f0010005019f01ef01000502d601c50986028e9adea3ad018dc4eeaaf340aaf7fc9d26ccfb97ab0ceefeb2b90ba082fab323000602d601e080fe9104000602d601a080cbd70182f4d0f909000502d601d1c5d303001102d6019fcb9103000602d60125f3cd03001802d6011a019901ee010203000701b701db2ccb0986018e87f5e2dd40c9b5c49326dfa08fa50cf58adab70ba5ad9b9d099fd9f0b903e1e4b3df038ac8d09302a18985b90183b2d3f74ef4f6b72be69bfd15c2e68f0ba2fed1058ff3df0389c5b901a096df72d991269ddb25f3cd16f89d0ab6d3069ad503bcf169000601bd01c71efb1c0cdb0ccd08002701bd010f080101000000000ce902000cd52ccb0986028f9bb28df3018e88a0abed40c9c8f18326dfabddb50cf58ec9e70ba5b0ccad099bab90d703e1e5c48f03898eb09d02a189dc890183b2fba74ecfd6b92be6a98d15b8d1e10b9dd5bf058dbe9103888bd701a0978f72a2ff268bd52685d316edb30ab1dd069ad503bb9f01d8dd71c33fa91efb1d0cd50cd30aa90983038101e701a5694d372321150f0b07050301130ce8010201a2000f0101000100
      (by decide) ⟨805, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_01Block1 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,false⟩,⟨1607,1,false⟩],1609,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      12 787 0xd2e01f901000b2801f10100142e010d830200050601ff0202000602e6010101000504850101010005059e010101001306b7010cc92cb3098603bdacfedca5028b9aff9de3018bfbeda7fd3fcfc8faf326969296c50cdcdbb2970b9085f0bd0992cdd19303dad7a5bf038699f0b1029ce7c9d90181badbd74e8596bd2b93c99d15a4a9850b93839b0588d2f503859893019de8bf71b6db25e7c925e1c716d7df0aa7f1069ad503b7fb76000501a2013eed1efb1e0cc907001901a2010d8101010000000ccd2cb7098603bebadaa499028bf082fc8f018ca8b2a8d13fe3e8a9df26a2a4ffb90ce0e1d5930b93cb83910995c290ff03dbeeabdb03879685d5029dc29a9d0181e3f4d34e9e81912ba1a6f115ab8bf90b96c9a7058aa1a9038693ff019e9adb71dae725f3cd25e1c716defb0aab95069ad503b9877d000601a501811efb1e0ccd06001a01a501fd010100000cf702000cd32cbd098603c08fa3d087028cefc8c9d1018ceb99e9cf408297b08126b4c19ce70ce6eb89cd0b98f2df8f0999f0f0e103ddd0f5850388d0a5cb029eca93830182a1da8d4ec3a18f2bb5f3af15b5a0a70b9bf2b9058cd6f70387cde1019ee6857290f92685d325e1c716e9e50ab08b069ad503bad97f0006019f019f1efb1e0cd306001a019f01f6010005019f01f502000cd52cbf0986028d9a8ab8e7018d81bca9f9408ca787b726bacad1a10ce8ee9b8b0b9ad5a8b9099bab90d703de9cb89303898eb09d029ef7bba50182b6a6cb4ecfd6b92bbce29915b8d1e10b9dd5bf058dbe9103888bd7019eff9372a2ff268bd525e1c716edb30ab1dd069ad503bb9f730006019f01a91efb1d0cd506001a019f01f4010200000cef02000cdb2cc50986028e99d086a9018dc4a3eaf740aad68dd926cce6eecf0ceef7cfc50b9ffd84b7099fd9f0b903dfff81bd038ac8d093029fffb48b0182f48c854ef4f6b72bd1aed715c2e68f0ba2fed1058ff3df0389c5b9019fcabd72d991269ddb25e1c716f89d0ab6d3069ad503bcf101d8dd71c33fc71efb1d0cdb0cc70aa90983038101e701a5694d372321150f0b07050301130cee010201a200150101000100
      (by decide) ⟨804, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_01Block2 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1601,1,false⟩],1603,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      13 1006 0xd8b020005060189020100000d850218030202020c032415030e0102041b1503140201010116050200000cff2500050601fd020200060786010101000d01010b038601c72cab098607cef3b78ed303bb91c7ccbd0289f0f7e18b018ba2e3a6d53fa78a9d9b25fdecc4dd0cd4ceec9f0b88fbcb95099193b19d03d8a999870385dbe5df029bb2a8d10180e8a9df4df8e1932af88df515a0f7cb0b91a0950587ebdb0384da9d019d848771a4d525e1c725cfc116d4910aa69f75000501a801b501000601a801e31efb1f0cc706001a01a80189010006038001c92cad098607d08ede90fd03bbd893c1f3028a9ba5a7c5018bb8fb94db3fb19589b52683f385d30cd6d181f10b8adda89b0992cdd19303d8f4b889038699f0b1029bdfbb9f0180fcecb14e8596bd2afef9bb15a4a9850b93839b0588d2f503859893019d9d8971b6db25e7c925cfc116d7df0aa7f1069ad503b7fb7b000501d8013eed1efb1f0cc907001a01d8018701010000090434010c1a01040301013013020301100000001804030301010a2501180b08010202180b190202030401011832000a058c010ccd2cb1098603bce5abacdf028af080b4b9018be5aaf0e73fc5aae1e926908087bf0cdad5ad950b8ea0e2a70995c290ff03da8af68d03879685d5029cb9e0bb0181a5f1d54e9e81912b8cd0c715ab8bf90b96c9a7058aa1a9038693ff019dcf8d71dae725f3cd25cfc116defb0aab95069ad503b98776000601a201811efb1e0ccd06001901a2010d8302000601a201d32cb7098603beb98f8d81028bef8987e7018ca7f2baf93fe3cba6b726a293caa10ce0dbee8b0b93c5f9b90999f0f0e103dbecd3930388d0a5cb029dc198a50181e3b9cb4ec3a18f2ba1939915b5a0a70b9bf2b9058cd6f70387cde1019e9a937290f92685d325cfc116e9e50ab08b069ad503bad975000601a2019f1efb1e0cd306001a01a201fd01010000000cd52cb9098603beffdb82b7028c99b6cea1018cbe8aa8ff3fedd692d126a89a8b970ce2de83dd0b95a7d6bf099bab90d703dcb7f29503898eb09d029deeaaf30181f7fc9d4ecfd6b92ba7fedf15b8d1e10b9dd5bf058dbe9103888bd7019eb39572a2ff268bd525cfc116edb30ab1dd069ad503bb9f7c0006019f01a91efb1e0cd506001a019f01fb010100000cf502000cdb2cbf0986028d98bfa1cf018d80d1f391408bf6d79f26baadcdf90ce8e4c4d30b9accedd1099fd9f0b903de99cf9b038ac8d093029ef5e2dd01a6b2f9ad4ef4f6b72bbcc1b115c2e68f0ba2fed1058ff3df0389c5b9019efe9b72d991269ddb25cfc116f89d0ab6d3069ad503bcf101d8dd71c33fc71efb1d0cdb0cc10aa90983038101e701a5694d372321150f0b07050301130cf4010201a200170101000100
      (by decide) ⟨801, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_01Block3 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,false⟩],1603,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_01Block1 (.cons fangEightIntervalAt1321component_01Block0 (.nil)))
      14 629 0xcfd0200050601f701000620011b26010101000501c5010101000502de010101000503f70101010010058a010cfb02000ccd2cb9098603bf81e9f6d7028c9ad99481018cbedfbb9f3fedfcecb126a8b1a7b70ce2e5e2bd0b95aeb8df0995c290ff03dcba92f503879685d5029defd8930181f8cafd4e9e81912ba898ff15ab8bf90b96c9a7058aa1a9038693ff019eb3f571dae725f3cd25e7c916defb0aab95069ad503b9877a0006019f01811efb1e0ccd06001a019f01fa010005019f01f502000cd32cbf0986028d9ab38a9f018d81d1cec1408cb0ddef26bad0b8a90ce8f092e30b9ad781810999f0f0e103de9d80ab0388d0a5cb029ef7e6cd0182b6baa34ec3a18f2bbce8e115b5a0a70b9bf2b9058cd6f70387cde1019effab7290f92685d325e7c916e9e50ab08b069ad503bad9730006019f019f1efb1d0cd306001a019f01f4010005019f01f302000cd52cc10986028dc4fbdca9018d97f7d4f74096c283d926c0dae8cf0ceaf3cdc50b9cb9eeb7099bab90d703dee8cfbd03898eb09d029fa5968b0182cb8a854ecfd6b92bc3d8d715b8d1e10b9dd5bf058dbe9103888bd7019f98bd72a2ff268bd525e7c916edb30ab1dd069ad503bb9f730006019901a91efb1d0cd506001a019901f2010200000ced02000cdb2cc70986018ddae9e89940b4f5f59726d2f9f9c10cf0fdfdeb0ba1e2b6d9099fd9f0b903e0cbbcf3038ac8d09302a0ada4c5018388f9ab4ef4f6b72bd8a8b915c2e68f0ba2fed1058ff3df0389c5b9019fe3f372d991269ddb25e7c916f89d0ab6d3069ad503bcf101d8dd71c33fc71efb1c0cdb0cc90aa90983038101e701a5694d372321150f0b07050301130cec0102019c00190101000100
      (by decide) ⟨801, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_01Block4 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1597,1,false⟩],1599,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      18 1234 0xd9702000506018f01000506018d010005060189010005060183020100000d81020102010202020201091b1809035e13072d140202030116050200000cfb020252050102010102021603090c02010c05081205023b001a0a83010d9502000cc12ca1098607c8eaf4838103b8b0cc81af02889d9480e9018ab3ec80b73ef4d4809925dfcc808f0ccac480850b8092f9f7098ce4d1bb03d5b0fdfd0384a1c5e90299d0cbcb018081dcc54dd3c1952ad5f4971596e39d0b8bf7830585b68d0383a0bb019c86fd70eec325cfc125c3bd16c9a70aa1a9069ad503b5e30180000601ab01c51efb1f0cc106001a01ab019401000501ab018f02000cc72ca7098607ccbbd48a8703ba83ec84c902899bf482df018af69ea6813f92eaeeaf25f1d9dbe90cd0c8c9a30b85b6b8c1099193b19d03d79292eb0385dbe5df029ad7d88d0180bf90e34df8e1932aeab0a115a0f7cb0b91a0950587ebdb0384da9d019cd1eb71a4d525e1c725c3bd16d4910aa69f79000501ab01b501000601ab01e31efb1f0cc706001a01ab018e010200000d8d02000cc92ca9098607cdd6c9b78903bacaa1b0a70289c69483b1018b8caf87ef3f9cf2bde125f7dea5870cd2ca8cad0b8797cdaf0992cdd19303d7dd99e5038699f0b1029b84dca30180d3cced4e8596bd2af199cf15a4a9850b93839b0588d2f503859893019ceae571b6db25e7c925c3bd16d7df0aa7f1069ad503b7fb0185000501a2013eed1efb1f0cc907001a01a2018c01020000000ccd2cad098603bbd78c87e3028a9ad484d5018bb8d0cbcb3fb181dcc52683e7b7c30cd6cd92c10b8ad9f78b0995c290ff03d8f3a7d903879685d5029bdee4cf0180fcc5814e9e81912afeecab15ab8bf90b96c9a7058aa1a9038693ff019d9cd971dae725f3cd25c3bd16defb0aab95069ad503b9877c000601a201811efb1e0ccd06001a01a2018701000504c8010cd32cb3098603bdaaac8afd028b99b486cb018bfb82f1953fcf98cadb2695f5939d0cdcd1dbdf0b8ffdb5d50999f0f0e103dad4bcc70388d0a5cb029ce5f1910181b9f99f4ec3a18f2b93a8b515b5a0a70b9bf2b9058cd6f70387cde1019de7c77290f92685d325c3bd16e9e50ab08b069ad503bad976000601d4019f1efb1e0cd306001901d4010d81010100000a024b0b010504010101170a0208050b0806120000002b04011602180b0309010e020303022b0519122f000b01d801d52cb5098603bdf0e1b6db028bc3d4879d018c9193d3833fd9a09a8d269bf9dcbb0cded39ee90b91decac3099bab90d703db9fc3c103898eb09d029d92f5a70181ceb5a94ecfd6b92b9a91e315b8d1e10b9dd5bf058dbe9103888bd7019e80c172a2ff268bd525c3bd16edb30ab1dd069ad503bb9f75000601d201a91efb1e0cd506001a01d201ff0101000001011819091a030104010101010d2103180112000000180801010101180c0c2305010201020d0c14051305011632000a01a3010cdb2cbb0986028cc2b48993018cd3c5f8cd3ff7b788a326ae87b8950ce4d7e8870b9782898d099fd9f0b903dd80d8af038ac8d093029e9a81e901a5fdddf94ef4f6b72baecded15c2e68f0ba2fed1058ff3df0389c5b9019ecbaf72d991269ddb25c3bd16f89d0ab6d3069ad503bcf101d8dd71c33fc71efb1d0cdb0cbd0aa90983038101e701a5694d372321150f0b07050301130cf901010199001b0101000100
      (by decide) ⟨799, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_01Block5 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1583,1,false⟩],1585,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      19 1418 0xdab0203000501f7010506019f01000506019d010005060199010005060193020103000508a9010101000509c8010100000cff020600240c81010cbd2c8f098607bdf8d3edef03b3b6ebf7e10285a0f3fb870188ecd58fd93e9a8fb5d725a9a2ed810cb8b6a4ab0af0a8be990989f091cf03d08dbfb30383a5b0c50296bba6857ec9bfeb4dbad6c12a98bff9159080a90b88b0f70683bfff0382a4cf019aa6b370cab725c3bd2599af16c28b0a9e85069ad503b4d77b000601aa01b11efb1f0cbd06001a01aa01a901000505a501a502000cc12c93098607c0abe2f2db03b4c2b8cbb50285f4d593d3018998c4fe8d3eae888ae325b59eb9d50cbcb4e8c70af3e6eecd098ce4d1bb03d1a2a4ef0384a1c5e9029794c9a97ef28a874dd3c1952aa683ad1596e39d0b8bf7830685b7ab0383a0bb019ad7ef70eec325cfc12599af16c9a70aa1a9069ad503b5e37e000601ab01c51efb1f0cc106001a01ab01a401000505a6019f02000cc72c99098607c3f8b9b9fd03b693ebc8f30286f2a6f8c50189daace3db3ecbfd8ab525c797ecd30cc2b2cef10af984b79b099193b19d03d381bd890385dbe5df02989abe9f49000501a8014df8e1932abaa8bb15a0f7cb0b91a0950688aaad0384da9d019ba28971a4d525e1c72599af16d4910aa69f2b000501a801b501000601a801e31efb1f0cc706001a01a8019e01020000000cc92c9b098607c59280fcb303b6d9d1f2dd02879c97c4eb0189f0a4daf53ed5f9b4fb25cd95d2fd0cc4b1f0ff0afae3cfb50992cdd19303d3cbefe7038699f0b10298c78ff14c000601a8018596bd2ac18a9515a4a9850b93839b0689a68303859893019bbae771b6db25e7c92599af16d7df0aa7f1069ad503b7fb30000501a8013eed1efb1f0cc907001a01a8019b01000506bd010ccd2c9f098607c7c590819f03b7e59ec6b10287eff8ddb7018a9c94c9a93ee9f28a8725d9919fd10cc8b0b59b0afea1ffe90995c290ff03d4e0d5a303879685d50299a0b39546000601ab019e81912acecdc915ab8bf90b96c9a7068b9daf038693ff019beca371dae725f3cd2599af16defb0aab95069ad503b98730000601ab01811efb1f0ccd06001a01ab0197010100000d9102000cd32ca5098607cb91e6c8c103b9b6d1c3ef0288edcac2a9018addfcaef73f87e789d925eb8ad2cf0cceae9bc50b83bfc8b70999f0f0e103d6bfedbd0388d0a5cb029aa6a88b4f000601a501c3a18f2ae2f2d715b5a0a70b9bf2b9068e90b10387cde1019cb6bd7290f92685d32599af16e9e50ab08b069ad503bad930000601a5019f1efb1f0cd306001a01a5019001000501a5018f02000cd52ca7098603b9fcb7edd9028997bb8ecf018af3f4a6913f91e3b49f25f188b8f90cd0adbdd30b859ee0d1099bab90d703d78aa09b03898eb09d029ad2f9dd43000601a501cfd6b92ae9d4b115b8d1e10b9dd5bf068f8c8703888bd7019ccf9b72a2ff268bd52599af16edb30ab1dd069ad503bb9f30000601a501a91efb1e0cd506001a01a5018e010200000d8902000cdb2cad098603bbcdeaeb97028a958cf3c1018bb5dc8bdf3fafd8b3f1268381ebf70cd6aba3fd0b8abca99f099fd9f0b903d8e9b8b5038ac8d093029bd8eed349000501a0014ef4f6b72afdf9bf15c2e68f0ba2fed10691ff890389c5b9019d99b572d991269ddb2599af16f89d0ab6d3069ad503bcf131000601a001c71efb1e0cdb06001901a0010d880102000001070081000ce52cb70986028be6bff0ff018ca3b3dfe13fe1c688cf26a0f6ebc90ce0a7cec30b9398a2a109a6fd908703dbddb68b038cff85ad029db886ed01a4c3be834fb381892b9fe28115d3ddb10babedef0696e9b7038bfb87019e958b73b3af26bbe52599af178aa30abeed069ad503bfcf01d8dd71c33ff91efb1d0ce50caf0aa90983038101e701a5694d372321150f0b07050301130cfd010101a400230101000100
      (by decide) ⟨792, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_01Block6 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,false⟩],1585,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_01Block3 (.cons fangEightIntervalAt1321component_01Block2 (.cons fangEightIntervalAt1321component_01Block4 (.nil))))
      17 127 0xd9702000506018f01000506018d01000b5801830100054c01810210090d0b0d1e020219140d0a02040e1100055001fb020706044e1f12110402010e0502040e050213001c4c010d8b020005060189020100000d85020f0e13162230210c010101010c050200000cff1b00050601fd020100000cf7020109001f0101000100
      (by decide) ⟨792, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_01Block7 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1579,1,true⟩],1581,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      20 1573 0xdbf02000caf2bfd09860a8bc7f8fdf507b392d0988903aec2d2ffa70282a7feccb10187a79ddeef3dc0b0b6e124f3b6d4870ca6bcf1ad0ae0cfe4af08ffd8b29503caeff6e502fff2e6870293a9c7a37d92f1ed4ce3e19b29dbd0cf14f8a6930afbfbcd05fae6f902fef3950198c7e56fcc8d2599af258dab16a8e90a92c7069ad503b0ed0185000501d7013deb1efb200caf07001a01d701be010200000d0a01010c074301041d0b0a0c04010104040101140000000c1503113728030f0201060401010e2c000a0bfb010cbd2c8b098607bbc2e993eb03b2aa81a0a50284ccb3f9e30188c0b3cbfd3e868096f3259d99dac50cb4b39e970aece694bd0989f091cf03cef7b1bf0383a5b0c50295e19dd97ea0c7d74dbad6c12a8aed9d159080a90b88b0f70681c6bb0382a4cf0199f4bf70cab725c3bd258dab16c28b0a9e85069ad503b4d77b000601a801b11efb1f0cbd06001a01a801ad01000606dd01c12c8f098607bdf594ee8703b3b5a0e0c902859ffa86df0188ec95a2813e99f2b2af25a991b7e90cb8b0bda30af0a3b4c1098ce4d1bb03d08be6eb0384a1c5e90296baa48d45000601af01d3c1952a98aca11596e39d0b8bf7830683bd970383a0bb019aa5eb70eec325cfc1258dab16c9a70aa1a9069ad503b5e330000601af01c51efb1f0cc106001a01af01a9010103000701af01a302000cc72c95098607c1c0d6b5b103b5869080ff02869da39a990189ade7e3873eb7dddbc925bb8583df0cbeacabf50af5bfa4c7099193b19d03d1eab6ed0385dbe5df0297bfeddb49000501af014df8e1932aaccae715a0f7cb0b91a0950686afa10384da9d019aefed71a4d525e1c7258dab16d4910aa69f2b000501af01b501000601af01e31efb1f0cc706001a01af01a201000901af01a102000cc92c97098607c2d9eca2bf03b5cbdfe1910286c786a0d70189c3d8ce893ec1d6e9a725c180f2b10cc0aafbbb0af79df4c90992cdd19303d2b4d1c3038699f0b10297ecb0f549000601af018596bd2ab3aaa915a4a9850b93839b0687aacf03859893019b88c371b6db25e7c9258dab16d7df0aa7f1069ad503b7fb30000501af013eed1efb1f0cc907001a01af01a001000905a4019d02000ccd2c9b098607c58c97fcdb03b6d6ffa1b502879accadd30189efbaa48d3ed5c984e325ccf8cfd50cc4a89ac70afadb94cd0995c290ff03d3c986ef03879685d50298c5b7a949000601a8019e81912ac0e9ad15ab8bf90b96c9a70689a1ab038693ff019bb9ef71dae725f3cd258dab16defb0aab95069ad503b98730000601a801811efb1f0ccd06001a01a8019c0100050598010cd32ca1098607c8d7d9c48503b8a7eec1eb028897f5c18d018ab18ce5933ef3b4adfd25deec9bcb0ccaa489990afff784d30999f0f0e103d5a7d6f10388d0a5cb0299cb80f746000601a801c3a18f2ad587f315b5a0a70b9bf2b9068c93b50387cde1019c83f17290f92685d3258dab16e9e50ab08b069ad503bad930000601a8019f1efb1f0cd306001a01a8019501010000000cd52ca3098607c9f0efb19303b8edbea1fd0288c1d8c7cb018ac6fdd0953efdadbbdb25e4e88a9d0ccca2d8df0b81d5d4d5099bab90d703d5f1f1c703898eb09d0299f7c4914c000601a501cfd6b92adbe7b515b8d1e10b9dd5bf068d8ee303888bd7019c9cc772a2ff268bd5258dab16edb30ab1dd069ad503bb9f30000601a501a91efb1f0cd506001a01a50193010100000d8d02000cdb2ca9098603babeadc2b30289bf81db85018b88d0919b3f9b98e4f525f6dbd6930cd29ec7b10b86f1c4db099fd9f0b903d7d0c1c9038ac8d093029afd8ddf49000501a3014ef4f6b72af085fb15c2e68f0c000501a3018ff3df03000501a3019ce6c972d991269ddb258dab16f89d0ab6d3069ad503bcf118000601a301c71efb1e0cdb06001a01a3018c01020000010700810d8302000ce52cb30986028b8ff0fbbb018bf684a8a53fccf6a9cb2694c6ffad0cdc97d58f0b8fcad4e509a6fd908703dac3c6f7038cff85ad029cdbdde101a48ea2cf4fb381892b91e3c515d3ddb10af8b5c10593f7e102fdf7a9019de1f773b3af26bbe5258dab178aa30abeed069ad503bfcf01d8dd71c33ff91efb1d0ce50cab0aa90983038101e701a5694d372321150f0b07050301130d82010201a600250101000100
      (by decide) ⟨790, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1321component_01Block8 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1579,1,false⟩],1581,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_01Block7 (.nil))
      21 86 0xdbf0200052001af0208050b010118481e0f01010d01050102020212050200000dab1b00050601a30100050601a101000506019d01000506019701000506019501000506018f020100000d8302010900270101000100
      (by decide) ⟨790, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_01Block9 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,false⟩,⟨1579,1,false⟩],1581,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_01Block8 (.nil))
      21 155 0xdc10200052801af02110406011e35020102010201010101012f0109040303020201011a050200000dab2300053a01a5021902020201100818170b051b0625040810050da31600051901a3023d082b01041b18080302030106020e050da1020300000d9d1a000506019701000506019501000506018f020100000d8502170101060a081818130203270603180110050d8302031e00270101000100
      (by decide) ⟨790, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_01Block10 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1571,2,false⟩],1573,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      22 89 0xdcf02160e0c180a04140b2c0718010c050dcd020300000dc91900050601b90100050601b50100050601ad0100050601ab0100050601a701000506019f01000506019d010005060197020100000d8d02010900290101000100
      (by decide) ⟨786, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_01Block11 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1571,1,false⟩],1573,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_01Block10 (.nil))
      23 1703 0x505b901cd02000cab2bf109860a81e2ddbbb107abfbcd89b503aba0f4bebb0280adaca5bd0186a3f8dce33d84d9e4ad24cfcfbc9b0c9ac594890ad69884a308fce3f2a903c7b2d6e102fef6d0e302919eb4877c99bac94ccaf6c729b393c314f1c39f0af8b5c105f582e502fdf7a90197b3e16fa881258dab24f5a316a1cd0a8fa3069ad503afe10184000601ad01d71efb200cab06001a01ad01cc01000605b401af2bf509860a8582ad87fd07aeacb28eb103acabb9d7ff028180bc9b990186cfbe82873d98bf8cc924dbbfbadf0c9ebfe8f50ad9d383c708ffd8b29503c8c6abed02fff2e6870291f780db7cc1ddb54ce3e19b29c0c9e714f8a6930afbfbcd05f6f8a102fef3950197e4ed6fcc8d2599af24f5a316a8e90a92c7069ad503b0ed0180000501ae013deb1efb200caf07001a01ae01c701000605af01bd2c8309860a90b183d48707b6d793dfe303b090abf1ad0283a3b3f79b0187e7f0c4c53ddde1d9ab258587b5cd0cacad91ef0ae5e1c1850989f091cf03cccb95d70383a5b0c50294ad8d814b000602d901bad6c129efc7e5159080a90b88b0f705fdd3b313000601aa0190d770cab725c3bd24f5a316c28b0a9e85069ad503b4d717000601aa01b11efb200cbd06001a01aa01b701000505a901b302000cc12c87098607b987f8e4df03b19af18af10283f6c3ecf7018893b5e9e93df1c781c72590f7b4910cb0a7e6db0ae99cc0a9098ce4d1bb03cddeeae30384a1c5e9029585d9d57df6fa9b4dd3c19529fcfe891596e39d59000501af0185b68d03000501af0199c1e370eec325cfc124f5a316c9a70aa1a9069ad503b5e318000601af01c51efb1f0cc106001a01af01b201000905aa01ad02000cc72c8d098607bcd190ac9903b2ead8f1970284f39bddc10188d4dde1df3e8f9efdf125a2dfb1f70cb69fe5fd0aeeb4ff9f099193b19d03cfbcaab50385dbe5df02968accd349000501a8014df8e1932a918fbf15a0f7cb0c000501a80187ebdb03000601a8018bb571a4d525e1c724f5a316d4910aa69f11000501a801b501000601a801e31efb1f0cc706001a01a801ac01000606cf01c92c8f098607bde9c2eed703b3affbbdf902859ce3d8af0188eac0b4b13e9991d1ff25a8d7b1990cb89d90b30af092bef10992cdd19303d08694fb038699f0b10296b6f2fd45000601a8018596bd2a97ead115a4a9850b000501a80188d2f503000601a801a3fb71b6db25e7c924f5a316d7df0aa7f1069ad503b7fb17000501a8013eed1efb1f0cc907001a01a801a901000506c9010ccd2c93098607c09aa7f3d303b4bac0d7bd0285eff3ce8b01899685d9d53eacf6fa9b25b4c7afdd0cbc97e59f0af3cdbe950995c290ff03d199ea8703879685d502978fbfd146000601ab019e81912aa5a0f515ab8bf90b000501ab018aa1a903000501ab019ad58771dae725f3cd24f5a316defb0aab95069ad503b98718000601ab01811efb1f0ccd06001a01ab01a5010100000d9f02000cd32c99098607c3e3bfbb8d03b68aa8bde30286eccbbed50189d7add1cb3ecacef6c525c6afadc30cc28fe4c10af8e5fd8b0999f0f0e103d2f7a9d90388d0a5cb029894b2cf4f000601af01c3a18f2ab9b2ab15b5a0a70b000501af018cd6f703000601af019ed97290f92685d324f5a316e9e50ab08b069ad503bad917000601af019f1efb1f0cd306001a01af019e01020000010700810d9d02000cd52c9b098607c4fbf1fdcb03b6cfcb8ac502879693b9c30189ed90a49d3ed4c1cad325cca7ace50cc48d8ef70afac3bcdd099bab90d703d3c1949f03898eb09d0298c0d8f953000601a501cfd6b92ac08dbd15b8d1e10b000501a5018dbe9103000501a5019bb79f72a2ff268bd524f5a316edb30ab1dd069ad503bb9f18000601a501a91efb1f0cd506001a01a5019c010200000d9702000cdb2ca1098603b89fb2f0eb028892ebaa8d018aaeb89c933ef299c6fd25de8faacb0cca858e990affdbfbd3099fd9f0b903d59ed3f1038ac8d0930299c5cbf749000501a2014ef4f6b72ad49ef315c2e68f0c000501a2018ff3df03000601a20180f172d991269ddb24f5a316f89d0ab6d3069ad503bcf117000601a201c71efb1e0cdb06001a01a2019601020000000ce52cab098603baf9dff0d50289e2d390b3018b9ba5b9ad3fa3d6ebc325fbe7a6f50cd3f7e2a70b88afb9ed09a6fd908703d88fe8cf038cff85ad029ba38bc901a3a3ebe74fb381892af5e6cd15d3ddb10af1a9a90593f7e102fbffd1019cfbcf73b3af26bbe524f5a3178aa30abeed069ad503bfcf01d8dd71c33ff91efb1e0ce50ca30aa90983038101e701a5694d372321150f0b07050301130d8b010101a5002b0101000100
      (by decide) ⟨786, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_01Block12 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,false⟩,⟨1571,1,false⟩],1573,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_01Block11 (.nil))
      23 120 0xdcf020e07371812010213190104010e010a0110050dcd1700054b01c90100050601b90100050601b50100050601ad0100050601ab0100050601a70100050601a101000527019f021701011719180409040302012e03100102020101010116050d9d020300000d97020100000d8d02012a002b0101000100
      (by decide) ⟨786, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_01Block13 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1567,1,true⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      24 1965 0xca32be5098609f883eed5cd07a4e99dfac103a881a4f1ef01feb3fcc4a90185a1a8ecf73cc9a9ebd924abffc0cf0c8ed595c50acbe786b708f6faf2d103c3f7d7bd02fcfea69b028f94ce8b7ba0d2854c99a19f298af0d714e3fdb70af1a9a905efa2b102fbffd10196a0bd6edfe924f5a324e99f1693950a88db069ad503adc90182000601ad01af1efb200ca306001a01ad01db0100050fcb010cab2bed098609fec0fefac507a9c9a1af9903aa95d4fe9701ffd9e698c10185f89786df3cf0e7c8f124c3d7def70c96c7f4fd0ad2dae49f08fce3f2a903c69ea1b502fef6d0e30290c5add37bf0fdbd4ccaf6c729a5d4bf14f1c39f0af8b5c105f38c8964000601c60182b56fa881258dab24e99f16a1cd0a8fa3069ad503afe117000601c601d71efb200cab06001a01c601d1010100001908401101010101032c010e0d010e14000708b7010dcd02000caf2bf109860a81dfc78d8107abf9a389c503ab9fed84ab0280acdb82cd0186a3ce93d33d84c6b7bd24cfc3ee8b0c9ac1a4d90ad694d39308ffd8b29503c7b1c6b102fff2e68702919dddb77c9993994ce3e19b29b386b314f8a6930afbfbcd05f58067000605ae0197b3b16fcc8d2599af24e99f16a8e90a92c7069ad503b0ed18000501b1013deb1efb200caf07001a01b101cc010005048301bd02000cbd2bff09860a8d8ac3cdd307b4a1a985df03af83c199f10282cef3f5f70187bbcf80e93dc9d2bac724f8fea3910ca8aa8bdb0ae29f97a90989f091cf03cbb587e30383a5b0c50293d384d54f000602d201bad6c129e1f589159080a90b88b0f705fbd9ef13000501a70198dee370cab725c3bd24e99f16c28b0a9e85069ad503b4d718000601a701b11efb200cbd06001a01a701bc0100060a8501c12c83098607b6d1aae08b03b08dd9a0850283a1e8e0830187e7868ddd3dddb1a9932584eab2a50caca3bbb70ae5d9869d098ce4d1bb03ccc8acdf0384a1c5e90294abb4b97dcdf4f74dd3c19529efa6fd1596e39d55000501ab0185b68d03000601ab018fdf70eec325cfc124e99f16c9a70aa1a9069ad503b5e317000601ab01c51efb1f0cc106001a01ab01b701000507b301b102000cc72c89098607ba99ada7cd03b1dcfda9a302849e97ff950188a898e18b3dfaffcf852596ccc9830cb299c3810aeaefeccb099193b19d03cea5a4990385dbe5df0295affc8f49000501ab014df8e1932a83b1eb15a0f7cb0c000501ab0187ebdb03000601ab01d99971a4d525e1c724e99f16d4910aa69f11000501ab01b501000601ab01e31efb1f0cc706001a01ab01b001000501ab01af02000cc92c8b098607bbb1ae94e303b2a289acad0284c7d2b49b0188bdf4a7c53e84ef86ab259cc2d0cd0cb4969aef0aeccce4850992cdd19303ceeef6d7038699f0b10295dc948149000601ab018596bd2a8a8ae515a4a9850b000501ab0188d2f503000501ab0199f1d771b6db25e7c924e99f16d7df0aa7f1069ad503b7fb18000501ab013eed1efb1f0cc907001a01ab01ae010200000dab02000ccd2c8f098607bde1afef8f03b3aca1b2c102859ac79ea70188e9abb4b93e98cdf4f725a8aedfe10cb88fcacb0af086d2f90995c290ff03d0829bd303879685d50296b4c3e54f000601d8019e81912a97bcd915ab8bf90b000501d8018aa1a903000601d801a2d371dae725f3cd24e99f16defb0aab95069ad503b98717000601d801811efb1f0ccd06001a01d801aa0102000003050419301601240102070213070e0000000b0803020c0c0a360201020201290514010202022b000c01da01d32c95098607c1a9b2b6d103b4fbc5bbdf028696f6bdb90189aabe87e73eb69c9ae925ba90f6bf0cbe85d2950af59db9a70999f0f0e103d1df938d0388d0a5cb0297b98bbb45000601da01c3a18f2aabc7c715b5a0a70b000501da018cd6f703000501da019aec8d7290f92685d324e99f16e9e50ab08b069ad503bad918000601da019f1efb1f0cd306001a01da01a30101000002030f060318240902310c0504020101100000000c06010202010f090a0c02170175010218280306142e000a03fc010cd52c97098607c2c1b3a3e703b5c0d1bee90286c0b0f2bf0189c099cea13ec08bd28f25c086fe890cc082aa830af6fab0e1099bab90d703d2a8e5cb03898eb09d0297e5a3ad46000601ab01cfd6b92ab2a0c115b8d1e10b000501ab018dbe9103000601ab0184cb72a2ff268bd524e99f16edb30ab1dd069ad503bb9f17000601ab01a91efb1f0cd506001a01ab01a1010100000d9b02000cdb2c9d098607c689b5eba903b78ff5c8870287bce091d1018a81aca1cf3eddd9f88125d1e994e70cc5f8b1cd0afc91978f099fd9f0b903d485dd85038ac8d0930298e9eb834f000501a2014ef4f6b72ac6abaf15c2e68f0c000501a2018ff3df03000501a2019bce8572d991269ddb24e99f16f89d0ab6d3069ad503bcf118000601a201c71efb1f0cdb06001a01a2019a01020000000ce52ca7098603b9e9b1d7b902898c849aef018aedf681f13f8f878cbf25efb7bad90ccfe7e8f30b84e1ecb109a6fd908703d6f5f9bb038cff85ad029ac6e2bd01a2eed0b34fb381892ae7e89115d3ddb10aede39d0593f7e102fb83e5019cc8bb73b3af26bbe524e99f178aa30abeed069ad503bfcf01d8dd71c33ff91efb1e0ce50c9f0aa90983038101e701a5694d372321150f0b07050301130d8f010101a5002d0101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_01Block14 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1567,1,false⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_01Block13 (.nil))
      25 135 0xddd0200050601d30100051b01cf0202222f081332040102040a050dcd020300000dbd1600050601b90100050601b10100050601af0100050601ab0100053c01a50202182310041105010112061501011901101300051e01a302030202010101010118171204035c153004020111040416050200000d9b020100000d91020127002f0101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_01Block15 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,false⟩,⟨1567,1,false⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_01Block14 (.nil))
      25 133 0xddd0200050601d30100052101cf020f040202150618291f1701110401020110050dcd020300000dbd1c00050601b90100050601b30100050601b10100050601ab0100053401a502311814041101060d230801100c0f00051a01a3021c0103181f1112010203170f03070512010112050200000d9d020100000d91020123002f0101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1321component_01Block16 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1559,2,false⟩],1561,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      28 111 0xded0200050601e70100050601dd0100050601d90100050601c70100050601c30100050601bb0100050601b90100050601b50100052101af021606181818110601090c1801020b0d0110050dad020300000dab1c00050601a501000506019b020100000d8502010900350101000100
      (by decide) ⟨780, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_01Block17 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1559,1,false⟩],1561,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_01Block16 (.nil))
      29 2174 0xdeb02000c9f2bd9098615d98bcac2b709eea8969e99079dd998ebbd03a4e2dcdfb301fcbb9e868501849f83c69b3c8e8d9ff52488bb93930c82e986b10ac1b9b9db08f486b2e503c0bde8c902fc8290f7028d8bbedf7aa890f14c80b6cb28e2dafb14dd9ac30aede39d05e9c3ed6e000601ad018dc96ebbdd24e99f24d197168bf90a85b7069ad503acbd17000601ad019b1efb210c9f06001a01ad01ea01000605bb01a32bdd098609f1c4cfbcb507a087d3f0c903a5ec9abee701fd8ddcd8f10184ca9ea2af3ca1df9ba124949fc3c70c86dfebed0ac4f187ef08f6faf2d103c1d0ada502fcfea69b028de3b4e37ad08cad4c99a19f28f0848f14e3fdb70af1a9a905ebb7b963000501ad0195bea56edfe924f5a324d1971693950a88db069ad503adc918000601ad01af1efb200ca306001a01ad01e501010000000cab2be5098609f7fdc1f8ed07a4e4c9fae103a7ff95fdcf01feb2d9fec90185a0d3dad73cc98391f924abe8a4af0c8ecdb6e50acbe0a49708fce3f2a903c3f5b6dd02fef6d0e3028f93a0eb7ba083a54ccaf6c7298ad6b714f1c39f0af8b5c105ef9ed16a000601b0019fdd6fa881258dab24d19716a1cd0a8fa3069ad503afe117000601b001d71efb200cab06001a01b001db010100000dd702000caf2be9098609fb99fb978907a79384ffed03a988d3dd8301ff8598d1b50185cbeeb6eb3cdcd58da524b7ccd4e30c92c49ca10acf97f2ab08ffd8b29503c587fbb902fff2e687028feb96ef7bc7fee14ce3e19b2997ffcb14f8a6930afbfbcd05f1929d6d000501b10196d0b96fcc8d2599af24d19716a8e90a92c7069ad503b0ed18000501b1013deb1efb200caf07001a01b101d6010005089401c702000cbd2bf709860a86bdc3c0eb07afb5d3d1d703ace9ebeaf90281a5f3f3af0186e38bf9b13da1b3fcff24e0ebfe990ca0a3ffb30adb9ac3f10989f091cf03c988ebfb0383a5b0c502929ef3fd4f000601ae01bad6c129c6cfd1159080a90b88b0f705f7e6e713000501ae0197fafb70cab725c3bd24d19716c28b0a9e85069ad503b4d718000601ae01b11efb200cbd06001a01ae01c6010006048c01c12bfb09860a89d9fcdf8707b1e48ed6e303adf3a9caad0281f8b2c69b01878ea6d5c53db585f8ab24ecd0aecd0ca49ae4ef0aded29285098ce4d1bb03ca9bb0d70384a1c5e90292f6ea814b000601af01d3c19529d3f8e51596e39d0b8bf78305f9dab313000601af01abd770eec325cfc124d19716c9a70aa1a9069ad503b5e317000601af01c51efb200cc106001a01af01c1010009048601bb02000cc72c81098607b5a9e79eb503afc1c699bb0282f490c2bd0187cf8edfe33dd2c0f1ad24fea6f79b0caa8cfd890ae3e5c7a3099193b19d03cbf797e10385dbe5df0293fadb8749000501af014df8e19329e7f6c315a0f7cb0c000501af0187ebdb03000501af0198f4e171a4d525e1c724d19716d4910aa69f12000501af01b501000601af01e31efb1f0cc706001a01af01ba010203000702d701b902000cc92c83098607b6c184e0fb03b086a5899502839dafebf30187e4dc8ded3ddca9ef832584998fb50cac88afe70ae5c1aead0992cdd19303ccc0ba8f038699f0b10294a6d68949000601a8018596bd29eecb8d15a4a9850b000501a80188d2f503000601a8018d8f71b6db25e7c924d19716d7df0aa7f1069ad503b7fb17000501a8013eed1efb1f0cc907001a01a801b801000605ad01cd2c87098607b8efbfe68703b18fe2e8c90283efeebedf01888ff6ea813deffbeaaf258ffdbfe90cafff95a30ae8f8fcc10995c290ff03cdd2feeb03879685d50294fecc8d45000601af019e819129fbf4a115ab8bf90b000501af018aa1a903000501af0199bdeb71dae725f3cd24d19716defb0aab95069ad503b98718000601af01811efb1f0ccd06001a01af01b301000905a701ad02000cd32c8d098607bcb598add903b2ddffb7d70284ebccbb810188d0def49f3e8db6e3b125a1d488b70cb5f1adbd0aee8cb1df0999f0f0e103cfaee5f50388d0a5cb029682bd9349000601ab01c3a18f2a8ff1ff15b5a0a70b000501ab018cd6f703000601ab0186f57290f92685d324d19716e9e50ab08b069ad503bad917000601ab019f1efb1f0cd306001a01ab01ac01000501ab01ab02000cd52c8f098607bdccb5f09f03b3a2dea7b1028594ebe4b70188e6aca2a93e979fe18725a7c6a0d10cb7ece09b0aefe898e9099bab90d703cff888a303898eb09d0296aeb89549000601ab01cfd6b92a96c6c915b8d1e10b000501ab018dbe9103000601ab019fa372a2ff268bd524d19716edb30ab1dd069ad503bb9f17000601ab01a91efb1f0cd506001a01ab01aa010200000da502000cdb2c95098607c1928eb7f103b4f0faf6bf028690c9e0d90189a794acc73eb4dada8925b99ce99f0cbddef8b50af4fbce87099fd9f0b903d1d3efad038ac8d0930297b2a99b4f000501a2014ef4f6b72aaac4a715c2e68f0c000501a2018ff3df03000501a2019ae8ad72d991269ddb24d19716f89d0ab6d3069ad503bcf118000601a201c71efb1f0cdb06001a01a201a401000502bf010ce52c9f098603b7c8d5a5810287dee6afe7018a939792f93ee5e7ceb725d6d7e2a10cc7c7f68b0afdc6d1b909a6fd908703d4c29b93038cff85ad02998e90a5400005019d014fb381892acbeb9915d3ddb10c0005019d0193f7e1030005019d019be29373b3af26bbe524d197178aa30abe110005019d01bfcf020005019d013ff91efb1e0ce507001a019d019901010000010700810d8502000cf92cb30986018beb9cdfdd3fc881b7932691cdd4a50cdb99f1b70b8edcd89d09b5c3cfa303da9ef2df0391ebefe1029cc5deb901a28499cb50af96ad2b8eb8fd15f5cbf50ae6d785059bffe502f98c8d019dd5df74e7eb26f7f924d19717aeaf0da6ed069ad503c58b01d8dd71c340dd1efb1c0cf90c970aa90983038101e701a5694d372321150f0b07050301130d84010201a000370101000100
      (by decide) ⟨780, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_01Block18 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,false⟩,⟨1559,1,false⟩],1561,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_01Block17 (.nil))
      29 167 0xded0200050601e70100050601dd0100050601d90100050601c70100050601c30100052301bd0215031818180d0202030201010a04081a180112050dbb1800052501b90100050601b50100051f01af020d041e31300d010703070f0101010e050dad020300000dad1a00050601a501000506019b020100000d8702040201020c00050e01250b302034020101010101020201302d03181008011e050d8502031b00370101000100
      (by decide) ⟨780, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_01Block19 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1553,1,true⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      31 2147 0xca32bd7098609ecd59889c3079cbebca98f03a49cb2d8c101fc9184e8a7018488f6aab93c84879ef72482b7c5e10c80e7eccb0abfd8c8f908f6faf2d103bff2edd302fcfea69b028cdec1e57a93d88b4c99a19f28dbf2d914e3fdb70af1a9a905e8c79f65000501ad0194f4d36edfe924f5a324bf911693950a88db069ad503adc918000601ad01af1efb200ca306001a01ad01ed010006079f01ab2bdf098609f38af497cb07a19988b3b703a6aea6dd9901fdb5b0eb8f0184df8199d13cab97e8df2499f4d8b90c88d1c8930ac6c4b49108fce3f2a903c296e6db02fef6d0e3028e8dd79d7ae3a7d34ccaf6c728f6b7f114f1c39f0af8b5c105ecacc763000501b50195d5db6fa881258dab24bf9116a1cd0a8fa3069ad503afe118000601b501d71efb200cab06001a01b501e30100090cdc01df02000caf2be3098609f6a5e29ecf07a3c6aeb8cb03a7b7a0dfc501fe87c6ecc301858a86d19d3cbee08dd324a5d3a1e50c8cc6b5f70ac9faa9dd08ffd8b29503c3a8e39f02fff2e687028ee5a1f94f000501de014ce3e19b2983dabd14f8a6930afbfbcd05ee9f9b14000501de0196869f6fcc8d2599af24bf9116a8e90a92c7069ad503b0ed18000501de013deb1efb200caf07001a01de01de01020000040501020201010b041f1d5e1a2d0e0c0101120000001c02010411041c2c020e0c1814020201102c000a0e8c010cbd2bf109860a81c3e3b79d07abe4f3cad103ab96cbe7df0280a793f1b90186a0d9d3e73d839d8ee924cedea2bf0c9a9fb6950ad5f785a70989f091cf03c7a7d78d0383a5b0c5029197e7bb4c000601b101bad6c129b293c7159080a90b88b0f705f4f0c113000601b101b08d70cab725c3bd24bf9116c28b0a9e85069ad503b4d717000601b101b11efb200cbd06001a01b101cd010100000dc902000cc12bf509860a84ded1bea107ae9299cfe503ac9fc5ea8b0280f9a9f2ed0186cbdf8bb33d96e5b3dd24dabcebeb0c9e94a3f90ad9acfaf3098ce4d1bb03c8b9d3d10384a1c5e90291efb29755000601ae01d3c19529bfb6931596e39d0b8bf78305f6e39513000501ae0197e0d170eec325cfc124bf9116c9a70aa1a9069ad503b5e318000601ae01c51efb200cc106001a01ae01c801000605c801c72bfb09860a89c6f6c8e707b1d692d7c303adecfcedcd0281f4caf4fb01878ca79ee53db491eb8b24ec8ad9ed0ca483c8cf0adebdeba5099193b19d03ca94ceb70385dbe5df0292f2e2a14b000501a8014df8e19329d3aa8515a0f7cb0b91a09505f9cf9314000601a801a9b771a4d525e1c724bf9116d4910aa69f11000501a801b501000601a801e31efb200cc706001a01a801c101000605c201c92bfd098607b2ece5da8d03aeb1b9eee302829dd5f5d50187a1e9facb3dbdf5fdc524f1f9fec30ca5fdffc10ae098e68b0992cdd19303caddccd9038699f0b102939ec7cf45000601c7018596bd29d9fbab15a4a9850b000501c70188d2f503000601c701c1d971b6db25e7c924bf9116d7df0aa7f1069ad503b7fb17000501c7013eed1efb1f0cc907001a01c701bf010100001d04010101180f090c0c0c060401011818130204141a0008089b01bb02000ccd2c81098607b59a8bdfa103afbab3f18f0282efebf7890187ccefb2973dd1bea2b924fdd8c7ef0ca9f2eda50ae3cedbd70995c290ff03cbefc99d03879685d50293f692ab49000601ab019e819129e79df715ab8bf90b000501ab018aa1a903000501ab0198f29d71dae725f3cd24bf9116defb0aab95069ad503b98718000601ab01811efb1f0ccd06001a01ab01ba010200000db502000cd32c87098607b8de84e6ff03b187eaf4d10283eb8cf99701888db7c5c93deeead9e7258fa6b5f10cafe291fb0ae8dfcc890999f0f0e103cdcac4830388d0a5cb0294f9c2b54f000601a801c3a18f29fb91e915b5a0a70b000501a8018cd6f703000601a801bb837290f92685d324bf9116e9e50ab08b069ad503bad917000601a8019f1efb1f0cd306001a01a801b401000603f901d52c89098607b9f4d7e9c903b1cca7f5e702849497f9f10188a2faa1af3df8ceeca1259595dac70cb1dcc8ed0aeabac6ef099bab90d703ce93c2a503898eb09d0295a5a7e345000601a801cfd6b92a81e38f15b8d1e10b000501a8018dbe9103000501a80199d3a572a2ff268bd524bf9116edb30ab1dd069ad503bb9f18000601a801a91efb1f0cd506001a01a801b101010000000cdb2c8f098607bdb8d0f1a703b399def9a902858fb8fbff0188e3c2b4e13e95fba3cf25a6e3c8c90cb7cbedc30aefcbb7a1099fd9f0b903cfeebd8b038ac8d0930296a8d7ed4c000501a9014ef4f6b72a95d78115c2e68f0c000501a9018ff3df03000501a9019a9c8b72d991269ddb24bf9116f89d0ab6d3069ad503bcf118000601a901c71efb1f0cdb06001a01a901ab01010000010700810da102000ce52c99098603b5f08fff970286dcefffc10189cf8fffdf3ec6effff125c48ffff70cc1affffd0af8929d9f09a6fd908703d2dbb4b5038cff85ad029883d2d34d00050196014fb381892ab6edbf15d3ddb10ae1adf30593f7e102f7d2ab019b95b573b3af26bbe524bf91178aa30abe2a0005019601bfcf0200050196013ff91efb1e0ce507001a019601a001020000000cf92cad0986018ba6ab95db3fa8d9b8b525fee8eed30cd4f8a4f10b899fe99b09b5c3cfa303d8b5a3890391ebefe1029bb9c89f01a1b4b0bd50af96ad2af99abb15f5cbf50bbdccab0691a8ad0390e6a3019d88897d9bb926f7f924bf9117aeaf0da6ed069ad503c58b01d8dd71c340dd1efb1c0cf90c910aa90983038101e701a5694d372321150f0b07050301130d8b010100000703012b06180906040101160524050201010301ae000518011f02020130180507040303010117010b0b1901011415000920010d850201020101012d3b15130f0a0501020e050d8302031700350101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_01Block20 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1553,2,false⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      32 177 0xdff0202021b300a0706010a0e0f0206010c0201020701141800053001f30100050601ef0100050601e50100050601df0100051e01cf02240c0c182b020201041e07090a0b010110050200000dcb1900050601c30100050601c10100051f01bd02170202200c0428020402420303020e050dbb020300000db51a00050601b30100050601ad0100050601a101000506018d020100000d87020f020501010f4a041b10040418010e050219003d0101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_01Block21 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,2,false⟩,⟨1553,1,false⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      32 217 0xdff02011601022e02110403300213031000074501f50100050601ef0100050601e50100053901e1020810014812040101180d0a0110010501010112050ddf1800054901cf0215080b102e17020b0e170a050a010e050200000dcb1700050601c30100050601c10100052701bd02010204020203181818600e020503160211070809070116050dbb1c00052d01b50100050601b30100050601ad0100052101a302020d0408440101012a070d040303010110050da1020300000d8d020100000d87022015030a0e08251b170a0f010c050232003d0101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_01Block22 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1549,1,true⟩],1573,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 2126 0xde902000cab2bdb098609efe995d6df079ee6dcd99b03a5a3879cf501fce1eade930184b39fc3cd3c97a5cda3248dfcfb950c84d4a9870ac387948d08fce3f2a903c182b1af02fef6d0e3028db4d0e97abaeac74ccaf6c728e8f8ed14f1c39f0af8b5c105eab5eb68000601ae01a4af6fa881258dab24b38d16a1cd0a8fa3069ad503afe117000601ae01d71efb200cab06001a01ae01e801000607a901af2bdf098609f382fca3d307a1939fb3df03a6abd48bf101fdb3e5d3f70184de96e2e93caae7b8c72499d7d5910c88c7f1db0ac6bbf9a908ffd8b29503c293fde302fff2e687028e8bfed54b000501b5014ce3e19b28f6978914f8a6930afbfbcd05eca7ef14000501b50195d4e36fcc8d2599af24b38d16a8e90a92c7069ad503b0ed18000501b5013deb1efb200caf07001a01b501e3010103000704c601d302000cbd2bed098609fe9da3b0e907a9af88f0cd03aa89e190a301ffd2d3f0950185f4b8908b3cef8df08524c2d590830c969cb0810ad2b4dbcb0989f091cf03c691c9990383a5b0c50290bddf8f4f000601e001bad6c129a4c0eb159080a90b88b0f705f2f6fd13000501e00196fe9970cab725c3bd24b38d16c28b0a9e85069ad503b4d718000601e001b11efb200cbd06001a01e001d2010200000e0c181809020d09020404021a180107051600051601770111071803150c0502010202240c020a0d1213000b05e601c12bf109860a81b789fddd07abdbcbcb9103ab92adff9f0280a4cee5f901869fafafa73d82cfdba924ceafe9ff0c9a8ff8d50ad5e9c0e7098ce4d1bb03c7a395cd0384a1c5e90291958cfb4b000601b101d3c19529b1df871596e39d0b8bf78305f4e98113000601b101aecd70eec325cfc124b38d16c9a70aa1a9069ad503b5e317000601b101c51efb200cc106001a01b101cd01000505e001c702000cc72bf709860a869de3f18b07af9eafd2f703acdfa1a5d902819fc796cf0186dfe29e913d9ff2bc9f24dff7f0f90c9ffda5d30adaf8d8d1099193b19d03c8fdc89b0385dbe5df02929891dd4f000501b5014df8e19329c5ccb115a0f7cb0b91a09505f7d48714000501b50197f79b71a4d525e1c724b38d16d4910aa69f12000501b501b501000601b501e31efb200cc706001a01b501c601020000010700810dc502000cc92bf909860a87ead797c507b0b4d1809903ada3c7dd970281c8c4d1c10186f59deddf3da9d3b1f124e5e59df70ca1f789fd0adcd38b9f0992cdd19303c9c6aeb5038699f0b10292c3e8d359000601a8018596bd29cc9bbf15a4a9850b93839b05f8cd8913000601a8018fb571b6db25e7c924b38d16d7df0aa7f1069ad503b7fb17000501a8013eed1efb200cc907001a01a801c401000605d001cd2bfd098607b2e193dadd03aeac94cc9302829abfc7a50187a0958cfb3dbd959d9524f1bff7f30ca5ead2d10ae087f0bb0995c290ff03cad7fae903879685d502939b96bf45000601d2019e819129d9b9db15ab8bf90b000501d2018aa1a903000501d20198bfe971dae725f3cd24b38d16defb0aab95069ad503b98718000601d201811efb1f0ccd06001a01d201bf010100000c2a18180e01040419040d0105011814000507ff01243602010101012105051c020c0d000a0889010cd32c83098607b6a3f7e2c303aff987f2cd028395b7f7fb0187e0c7fbe53ddab7fe8b258387feed0cabd7ffcf0ae59788a50999f0f0e103ccb2adb70388d0a5cb02949e9ba146000601ab01c3a18f29eda78515b5a0a70b000501ab018cd6f703000601ab0188b77290f92685d324b38d16e9e50ab08b069ad503bad917000601ab019f1efb1f0cd306001a01ab01b901000503fe01b702000cd52c85098607b7ba998fe503b0bdaeaa8b0283beb5b2ed0187f683cbb33de498f3dd2588f5abeb0cadd1e3f90ae6f1baf3099bab90d703ccfb93d103898eb09d0294c9f29749000601ab01cfd6b929f3f69315b8d1e10b000501ab018dbe9103000601ab01a0d172a2ff268bd524b38d16edb30ab1dd069ad503bb9f17000601ab01a91efb1f0cd506001a01ab01b6010200000db102000cdb2c8b098607bafcfd97cb03b28aa1d0c50284b9ade3c30188b6b6ba9d3e81bbd4d3259abdb2e50cb3bf90f70aec80d2dd099fd9f0b903ced5c69f038ac8d0930295ccf6f94f000501a8014ef4f6b72a87e3bd15c2e68f0c000501a8018ff3df03000501a80199e99f72d991269ddb24b38d16f89d0ab6d3069ad503bcf118000601a801c71efb1f0cdb06001a01a801b001000602c701e52c95098607c0eca3f9f503b4dfe1e5fb028686a189fd0189a1e0c8a33eb2a0a0ed25b7e093db0cbda086c90af4c4cfe309a6fd908703d1c1c5a1038cff85ad0297a7a9c7450005019f014fb381892aa8ef8315d3ddb10adde7e70593f7e102f6d6bf019ae2a173b3af26bbe524b38d178aa30abe2a0005019f01bfcf020005019f013ff91efb1f0ce507001a019f01a5010100000d9102000cf92ca909860289a087d6f1018af8b4e4af3f93e9b9a125f2a5d5c70cd0e1f1ed0b85ccc9ef09b5c3cfa303d799c3a50391ebefe1029adc8ee3430006019001af96ad2aeb868f15f5cbf50bbdccab068fa5b90390e6a3019cd4a57cf29526f7f924b38d17aeaf270007019001c58b020006019001dd1efb1d0cf906001a0190019001020000000cff2caf09863fb18c9a972683eddcc10cd6cf9eeb0b8adbe1d909b9f2af8503d8f3f5f30393a68fd7029bdf93c501a0ff958950d4b6ab2afef3b915ffe0a30bc2f5bd069290bf0392a085019d9cf37cf2952789ff24b38d17b9990da6ed069ad503c6dd01d8dd71c340fb1efb1b0cff0c8d0aa90983038101e701a5694d372321150f0b07050301130d890101000002124a01010c0f17010c01050401010110000000210201180b0d1812010202191502010a0201060302011601c0003c0101000100
      (by decide) ⟨786, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_01Block23 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1549,2,false⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 186 0xe0100050194010e830200051e01f90218240a0e160209060202020318250b01101300052c01f50100050601e90100050601e50100050601d30100051a01cf0217110130180619180d0703020c0f00052c01c90100050601c50100050601c10100052001bb020e05040101010a0e241f020318090d011613000638010db70200050601b10100050601a701000506019101000506018b020100000d870203302c0a010217040f02070d0202010102041205021d00450101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1321component_01Block24 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,2,false⟩,⟨1549,1,false⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 230 0xe8d020100000e850800052001f9020f04020203072504181106270703090c031300074501f50100050601eb0100050601e50100053901d50201061702180828230604130601020e050dd31400053701cf020d040403301818062306010907030202011300073d01c90100051d01c702015302040202070c051407190c050dc5020300000dc11800052001bb020807040202180219101b010101011918180112050200000db91b00050601b10100050601a701000506019101000506018b020100000d87020d0202170818180b0204030201010c0c1107090807011605022100450101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_01Block25 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,false⟩],1551,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_01Block18 (.cons fangEightIntervalAt1321component_01Block15 (.cons fangEightIntervalAt1321component_01Block12 (.cons fangEightIntervalAt1321component_01Block9 (.cons fangEightIntervalAt1321component_01Block6 (.cons fangEightIntervalAt1321component_01Block5 (.cons fangEightIntervalAt1321component_01Block21 (.cons fangEightIntervalAt1321component_01Block20 (.cons fangEightIntervalAt1321component_01Block19 (.nil))))))))))
      31 449 0x40203180a0e1749301813190101010f000514010203021a180b080431460101181619021011000a02f0010c972bcb098615c0a3deccf909e384cdf4b70795b6ca99d303a181c4d1bd01fa9ac2e48b018387e683d53bc9aeb09b23df9be9dd0bf589a39f0ab5b6e89508ee9db38d03bcbcf88702fa89e6af028ad7e1d1799ca0df4bcee1a328b48af514cfd4db0ae6d78505e2efa36a000501b60193e3876df3c524d19724bf9115fdc109feef069ad503aaa518000501b6013cf31efb210c9707001a01b601fd010100000df302000c9f2bd3098615ceb3c2ebf109e9baaa82bf079a9196a3fb03a393b8d69501fbbeeee6f30183ddf0f2ed3bf0befa8323f6d8fcb50bfcf2fee70abca2d3ad08f486b2e503bee0f18f02fc8290f7028c86f78979ebf0a74c80b6cb28ced08d14dd9ac30aede39d05e6d4cb02f7d2ab0194c48f6ebbdd24e99f24bf91168bf90a85b7069ad503acbd01d8dd71c33d9b1efb210c9f0c910aa90983038101e701a5694d372321150f0b07050301130df2010201b9000e42010dab0200050601a701000506019f01000506019d010005060199010005060193010005060191020100000d8b020100000cff02010f003b0101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_01Block26 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1543,1,true⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 2690 0x10700810e9302000c912bbb098615a484968f8909d69995d8a7078c81b28583039cdddcc88d01f7d1eadebb0181dbd0a5a53afb8d9ccb23b0a1c4ad0be5b5ec8f0aa7df91e508e9eed3ab03b7f585f702f8cfc6b90287f9b6e177fd81cf4ba9c1a527ff80c514c5c0ad0ae1adf305dba4d372000601b601a0f76dbdb324bf9124a18715f2d709f9f9069ad503a8d317000601b601d51efb210c9106001a01b60192010200000e8b02000c972bc1098615aec7a3e6df09dafdbee8f1078fc2b6ccf5039ea9eaa2fb01f8cca694fd01829be39da33b98a1bbed23c1e0f0db0beba0a5c90aacebe4e308ee9db38d03b9cecca102fa89e6af0288fbfac778b8ac894bcee1a32892e48314cfd4db0ae6d78505de8ea573000501b30192e9a16df3c524d19724a18715fdc109feef069ad503aaa518000501b3013cf31efb210c9707001901b3010e8a02000604a2019f2bc9098615bccbb686a709e1adf5d4a907949992828d03a0b9fcc6e301f9efcaddd50182f1a792cb3bbf91e5c523d98ad6c30bf383c7c10ab3d1fe8b08f486b2e503bbf0d4d902fc8290f7028aa9ffcf7987ba814c80b6cb28ad93ab14dd9ac30aede39d05e1f0bd69000601ba01c9d96ebbdd24e99f24a187168bf90a85b7069ad503acbd17000601ba019b1efb210c9f06001a01ba01ff0100090f8e01fb02000ca32bcd098615c3cdbf968b09e4c6918a850796c4bfdcd903a1c285d8d701fac19d828101839c898d9f3bd2c9fab123e4dfc9b70bf6f598bd0ab7858adf08f6faf2d103bd81d8f502fcfea69b028b81829379af80fd4c99a19f28baaaff14e3fdb70af1a9a905e3e1c96d000501b50193f9f56edfe924f5a324a1871693950a88db069ad503adc918000601b501af1efb210ca306001a01b501fa01000906f301f102000cab2bd5098609eaf6c7f5bd079b9b9b91f103a3d297fcbf01fbe4c1cad90183f1cd82c73bf9baa48923fc89af9f0bfed8bab50abdeba48708fce3f2a903bfa3e1ad02fef6d0e3028caf879b4f000601ae01caf6c728d4daa714f1c39f0af8b5c105e7c31200060dce0194daad6fa881258dab24a18716a1cd0a8fa3069ad503afe118000601ae01d71efb200cab06001a01ae01f001000602df01af2bd9098609ee8ee3ab99079dc6c8ecbd03a4daa18eb301fcb693ef8501849caefd9b3c8cf2b8f52487dea2930c82ca8bb10ac19eb0db08ffd8b29503c0b4e5c902fff2e687028d8689df4b000501b1014ce3e19b28e1f1fb14f8a6930afbfbcd05e9b4ed14000501b101958ac96fcc8d2599af24a18716a8e90a92c7069ad503b0ed18000501b1013deb1efb200caf07001a01b101eb01000502df01db02000cbd2be7098609f9a3c3a79b07a5dea8e9c703a8b6c18d8901fed3f3ee9f0185b285eac13cd0f781ef24b0c7b4a90c9097e6e30acd919d810989f091cf03c4b0b4ab0383a5b0c5028fb6d2cd4f000601ae01bad6c1299084e1159080a90b88b0f705f080d713000601ae01b3ab70cab725c3bd24a18716c28b0a9e85069ad503b4d717000601ae01b11efb200cbd06001a01ae01da010006049401c12beb098609fcbbdedcf707a889d6c49303a9beca9efd01ffa5c692cb0185dce7e5953ce4af96db24bc9ca79d0c9489b7df0ad0c4a9d5098ce4d1bb03c5c1b8c70384a1c5e902908dd5914b000601b101d3c195299d9cb51596e39d0b8bf78305f1f1e313000501b10196e3c770eec325cfc124a18716c9a70aa1a9069ad503b5e318000601b101c51efb200cc106001a01b101d5010005049401cf02000cc72bf109860a81a087edc107abcadb8c8503ab8ad7f9eb0280a081c98d01869cfadd933d81c3b5fd24cddbd3cb0c99f3f1990ad5d0fcd3099193b19d03c79afef10385dbe5df02919098f74f000501b5014df8e19329b0fff315a0f7cb0b91a09505f4dbb514000601b501abf171a4d525e1c724a18716d4910aa69f11000501b501b501000601b501e31efb200cc706001a01b501ce010203000706e101cd02000cc92bf309860a82ec95c8af07ace0b1f9ab03abcedcc2e50280c8eadba30186b2abdabd3d8b9fc0b324d3c68d850c9becd9d70ad7aac2fd0992cdd19303c7e3c0ff038699f0b10291bbda994f000601ae018596bd29b7cbdd15a4a9850b93839b05f5d3fb13000601ae01c3ff71b6db25e7c924a18716d7df0aa7f1069ad503b7fb17000501ae013eed1efb200cc907001a01ae01cc010006048401cd2bf709860a8684b0fe8b07af8bdfd3f703acd6e5d4d902819abcffcf0186dd8dd5913d9ed7d59f24df9afff90c9fdeaad30adaddcfd10995c290ff03c8f4c59b03879685d5029292dcdd4b000601ab019e819129c4e3b115ab8bf90b000501ab018aa1a903000501ab0197f49b71dae725f3cd24a18716defb0aab95069ad503b98718000601ab01811efb200ccd06001a01ab01c701000507df01c102000cd32bfd098607b2cce49be903aea2f3afc7028294f8b69101879da0cd8f3dbbebf4c124f0daaca70ca5c8e48d0adfeaa2cf0999f0f0e103cace8bc50388d0a5cb029395a0c349000601ab01c3a18f29d8c6ef15b5a0a70b000501ab018cd6f703000601ab01bcc57290f92685d324a18716e9e50ab08b069ad503bad917000601ab019f1efb1f0cd306001a01ab01c0010200000dbf02000cd52bff098607b3e2bb898f03aee6f7f8c10282bde1c8a70187b2d1cab93dc5c7fef724f6c4e5e10ca7c1cccb0ae1c3e8f9099bab90d703cb96cdd303898eb09d0293c0e1e54f000601a801cfd6b929df92d915b8d1e10b000501a8018dbe9103000501a80198d4d372a2ff268bd524a18716edb30ab1dd069ad503bb9f18000601a801a91efb1f0cd506001a01a801be01000602d701db2c85098607b7a3bfd18103b0b385d3af0283b89cfee90187f2e4c2b73de2dc9e99258884928f0cadac86850ae6d0bbf7099fd9f0b903ccf093fd038ac8d0930294c3a5cb45000501af014ef4f6b729f2f69715c2e68f0c000501af018ff3df03000501af01999cfd72d991269ddb24a18716f89d0ab6d3069ad503bcf118000601af01c71efb1f0cdb06001a01af01b701010000010700810dad02000ce52c8f098607bd8ff1f3bf03b3879cc091028584aad9d70188ddd9b5893e93a8d2a725a598b1b10cb78890bb0aef909bc909a6fd908703cfdadec3038cff85ad02969cebf5530005019c014fb381892a93f1a915d3ddb10ad8bed50593f7e102f59cdd019a95c373b3af26bbe524a187178aa30abe2a0005019c01bfcf020005019c013ff91efb1f0ce507001a019c01ac01020000000cf92ca3098602889cc68fb3018ab3c39aad3ef4c1bac325dfc0eff50ccac0a5a70b808fdaed09b5c3cfa303d5aff3cf0391ebefe10299cff8c9400006019601af96ad2ad5e7cd15f5cbf50bbdccab068ca18b0390e6a3019c86cf7cb49f26f7f924a18717aeaf270007019601c58b020006019601dd1efb1d0cf906001a0196019701010000000cff2ca90986018af3d692ab3f91d5d9e525f1809ca30cd0aadee10b859cadeb09b9f2af8503d789b9f90393a68fd7029ad2bcaf01a0afabfb50d4b6ab2ae9cb8b15ffe0a30bc2f5bd068f8add0392a085019ccef97cb49f2789ff24a18717b9990da6ed069ad503c6dd01d8dd71c340fb1efb1c0cff0c870aa90983038101e701a5694d372321150f0b07050301130d91010100000d8d020301020b08045a0f010101091e01080110050201b100450101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_01Block27 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1543,2,true⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 133 0xe9302000506018b020100000e810700051f01fd022002011207420102020112021c190e050dfb020300000df11a00050601ed0100050601db0100050601d70100050601cf0100050601cd0100050601c90100050601c10100050601bf0100050601b90100050601ad010005060199010005060193020100000d8f02010900450101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_01Block28 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,2,true⟩,⟨1543,1,true⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 188 0xe95021502020d0e411e180e04020203010e050e93020300000e8d020100000e812100053801fd02060b06151c08101205010d1c0706120110050dfb1600051701f302230838070118110708050b010c050df11200054d01ed0100050601dd0100050601d70100050601d10100050601cd0100050601c90100050601c30100050601bf0100050601b90100051d01af0206250404032801070e0307010c050dad020300000d99180005060193020100000d8f02010900450101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_01Block29 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1531,1,true⟩],1579,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      27 2306 0xe8102000cab2bc9098615bc8cc889d709e191acb2f907948498839d03a0b0b9bbd301f9e9efa3e50182eea880bb3bbde3d1d523d8a297b30bf2e0dd910ab3b3c3fb08fce3f2a903bbe6c1a902fef6d0e3028aa3f3ff56000601ec01caf6c728ac9d9b14f1c39f0af8b5c105e1dfcd13000601ec01c6a96fa881258dab23fcfb16a1cd0a8fa3069ad503afe117000601ec01d71efb210cab06001901ec010e800102000026010402031305181811030102010b0d16011004031b00071c010f0502000511010f09300c0802010120100c0801010101011812000b09fb01af2bcd098609e4a6b1baa50796ad9bddf903a1b7bb93b701fabaf0a5a1018398dfb1ff3bd188b9d123e3ebbc970bf6cebedd0ab6e39fbf08ffd8b29503bcf6b59502fff2e687028afa9ff34b000501ae014ce3e19b28b9a7df14f8a6930afbfbcd05e3cee914000501ae0193f6956fcc8d2599af23fcfb16a8e90a92c7069ad503b0ed18000501ae013deb1efb200caf07001a01ae01fb01000601ae01bd2bdb098609efb08393ff079ebce8dbbb03a5908186d501fcd6b3eab30184ada19fad3c94c9a5c3248cabfcf50c848ed4a70ac2ca9fed0989f091cf03c0ee8acf0383a5b0c5028da8b9c94b000601ae01bad6c128e78ccd159080a90b88b0f705ea948b13000601ae019dcf70cab725c3bd23fcfb16c28b0a9e85069ad503b4d717000601ae01b11efb200cbd06001a01ae01e901000602e001c12bdf098609f2c5889bab07a0e5ecb69703a69782deb901fda7b4ebef0184d7d8d0f13ca7ee8dbf2497f5a1d90c87fcb5f30ac5f9fbb1098ce4d1bb03c1fdfebb0384a1c5e9028dfee5bd4b000601b201d3c19528f497911596e39d0b8bf78305ec83a713000501b20195cdbb70eec325cfc123fcfb16c9a70aa1a9069ad503b5e318000601b201c51efb200cc106001a01b201e50101000001070081000cc72be5098609f7a4cfe6ad07a4a3b1fea103a7e1c5a28f01fea0f6ae89018597abdb973cc4e5a9b924a9a398ef0c8de188a50acb81c4d7099193b19d03c3d5ec9d0385dbe5df028f80a7ab56000501ae014df8e1932987e6f715a0f7cb0b91a09505eeea9114000601ae01959d71a4d525e1c723fcfb16d4910aa69f11000501ae01b501000601ae01e31efb200cc706001a01ae01dd01000608f001c92be7098609f8ef92aa8307a5b7f3ebcf03a8a5868e8101fec9b6eee70185acc7b3f93cceb7ddb724af87eba10c8fd7f98b0accd9b2b90992cdd19303c49de693038699f0b1028fabbda54b000601b1018596bd298eac9915a4a9850b93839b05efe1df13000601b101ad9371b6db25e7c923fcfb16d7df0aa7f1069ad503b7fb17000501b1013eed1efb200cc907001a01b101db01000504bf01d702000ccd2beb098609fc8497b1af07a7e0f7c6ab03a9ac87e5e501ff9ab7f0a30185d6fee5bd3ce1dcc5b324bad190850c93c5dad70ad0898dfd0995c290ff03c5add9ff03879685d5029081e9994f000601ae019e8191299bb6dd15ab8bf90b96c9a705f1d0fb13000501ae0196dcff71dae725f3cd23fcfb16defb0aab95069ad503b98718000601ae01811efb200ccd06001a01ae01d601020000000cd32bf109860a80e3defcb107ab9ebd8eb503aaf6caa9bb028093f9b2bd018696d1efe33cfed3e1ad24cbff879b0c99aaad890ad590d7a30999f0f0e103c785c7e10388d0a5cb029183ab8752000601e001c3a18f29af86c315b5a0a70b000501e0018cd6f703000601e001a4e17290f92685d323fcfb16e9e50ab08b069ad503bad917000601e0019f1efb200cd306001a01e001cf0101000011041409111d0e03030103011917060e020412000000090b1d0005038601490a01210b051203020101120c000b038901d52bf309860a82aea1c08707acb2fefbe303abba8b95ad0280bcb9f39b0186abedc8c53d88a695ab24d1e3d9cd0c9ba19def0ad6e8c585099bab90d703c7cdc1d703898eb09d0291aec1814b000601ab01cfd6b929b5cbe515b8d1e10b000501ab018dbe9103000501ab0197bcd772a2ff268bd523fcfb16edb30ab1dd069ad503bb9f18000601ab01a91efb200cd506001a01ab01cd010100000dc702000cdb2bf9098607aff0c4c3ed03ad84cdd9830281b5fbb5b50186ebc0d2eb3da59db1a524e391d0e30ca185f0a10adbf08eab099fd9f0b903c9a5afb9038ac8d0930292b082ef4f000501d8014ef4f6b729c99bcb15c2e68f0c000501d8018ff3df03000601d80184b972d991269ddb23fcfb16f89d0ab6d3069ad503bcf117000601d801c71efb1f0cdb06001a01d801c6010200000405171930130216020c0d0101010e0000002b020101010b0d18180808030301013013030201142c000a0589010ce52c83098607b5d78de6d303afd691f4bd028380bdf98b0187d5cb8ed53dd5b9b59b258088ecdd0caad8a49f0ae4a7b39509a6fd908703cc8d9187038cff85ad029487f0d146000501a2014fb3818929e9f5f515d3ddb10acdecb10593f7e102f2a9990198fc8773b3af26bbe523fcfb178aa30abe2a000501a201bfcf02000501a2013ff91efb1f0ce507001a01a201bb01000601a201f92c97098603b4f99aabb1028695c380b70189a9e086a93eb5f1bd8725b9f7a4d10cbdfd8c9b0af595fce909b5c3cfa303d1dcd4a30391ebefe10297b7cc953f0006019c01af96ad2aabaac915f5cbf50bbdccab068698af0390e6a3019aeba37bb8b326f7f923fcfb17aeaf270007019c01c58b020006019c01dd1efb1e0cf906001a019c01a5010005019c010cff2c9d098602878f84c2d10189e9b390cf3ed2e8d98125cba59be70cc3e1decd0afa9dc68f09b9f2af8503d3b4c2850393a68fd70298b98e833a0006019c01d4b6ab2abefaaf15ffe0a30bc2f5bd0688ff990392a085019bb3857bb8b32789ff23fcfb17b999270007019c01c6dd020005019c0140fb1efb1d0cff07001a019c019f010005019c010d832ca109860287e085c48d018a93eac2933ee68dc0fd25d6eec0cb0cc7cfc0990afdcda1d309bce6eef103d4c4b5f10394a2a4fb02998fb9f7019f8fd9df50eda0ff2acc84f31686c3970bc6bbc9068aeeb503939bf1019be2f17bb8b327968323fcfb17c0b50da6ed069ad503c7e901d8dd71c3418f1efb1d0d830bfb0aa90983038101e701a5694d372321150f0b07050301130d9b0101019900330101000100
      (by decide) ⟨789, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_01Block30 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1531,2,true⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 170 0xea502000506019d01000506019101000506018d020100000e810700051a01fd0206182302021a0b0b0302080f0c0f00054001eb0100050601e70100050601df0100050601dd0100050601d90100050601d10100052201cf0201020202034e0a03010102013f0203010101011500072201c70100052201bd021b021f0e0a0b09040e010202023002010f02070114050200000da71d00050601a1020100000d9d02010900450101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_01Block31 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,2,true⟩,⟨1531,1,true⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 164 0xea502000506019d01000506019301000506018d020100000e830700052001fd02110b18080808181502010d1c0d0307020601121500053801eb0100050601e70100050601df0100050601dd0100050601d90100050601d10100051a01cf02361228082d03180606150f010c0f00051c01c90100051c01bd021b3108020c020b0604032d0c0f010e050200000da71700050601a1020100000d9d02010900450101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1321component_01Block32 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,false⟩,⟨1531,1,false⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_01Block29 (.cons fangEightIntervalAt1321component_01Block30 (.cons fangEightIntervalAt1321component_01Block31 (.nil))))
      16 1015 0x1414010eb3020100000eab0209000c08c5010c872ba5098614fdb8e3f8a309c4d3fef0ed06ff92f6d2e10396f1aaa5cf01f490e696c97ff0b5c2d73a9098a9f922f08eccaf0bd084eee50a95868c9708e2cbb3dd03b1d7aedd02f699919f02849ae8eb01a0afabfb56dea2f927b6beb717d3f2a10cb284ff06e6edd903b0c797019097dd7cb49f6ce39524a18723fcfb15e0d109f1df069ad503a5f5018a000601b601a31efb220c8706001a01b601b1010005049c01a902000c8d2bab09861587f1b4d0c109c9b3c6bbef0782d0bc9aeb0398bbece9a501f58aa7d8e30180b088ccfd3aad8fc5f32381bcc3c50bd5e9c1970a9a8dd5bd08e6fa93bf03b3af9cbf02f7d3b19502859caad976deaad74b90d6d127ca8e9d14beddb90adde7e705d3ddbb6d000501b30190dfbf6d99a724b38d23fcfb15ebbb09f6d5069ad503a7c718000601b301c11efb210c8d06001a01b301a8010006049d01912baf0986158eecbfe0d509ccc8cbc39b0784f9bff5c70399c2eec18901f5dba8da9f0180dabffec13ac0b4adef238d85e8a90bd9d7a2e30a9dbdb18108e9eed3ab03b4bf90ab02f8cfc6b90285f2d6cd7785caa34ba9c1a527d798e114c5c0ad0ae1adf305d5ccd769000601b3018fab6dbdb324bf9123fcfb15f2d709f9f9069ad503a8d317000601b301d51efb210c9106001a01b301a3010005049e010c972bb509861599a590b8f309d1a8938e9d0788b785bdd1039b8db184df01f6d4ea9cb901819a9388e73addabc9e9239eb3dfbf0bdfbbf5950aa2c4faa708ee9db38d03b696fe8d02fa89e6af0286f498bb77c0b9d54bcee1a327eae8c714cfd4db0ae6d78505d8b3c16a000501b70191d78d6df3c524d19723fcfb15fdc109feef069ad503aaa518000501b7013cf31efb210c9707001a01b7019b010100000e9102000c9f2bbd098615a79ba6d99b09d7d29d9cf5078d898cf389039d9bb4b4a701f7f6ec9fb10181ef81ebef3b83f599e123b5c6a9870be797b8ad0aa9a4b1af08f486b2e503b8b6e5e502fc8290f70288a0f0a35b000601b40180b6cb2884fdcf14dd9ac30aede39d05dc91f913000601b401b6e56ebbdd24e99f23fcfb168bf90a85b7069ad503acbd17000601b4019b1efb210c9f06001a01b4019001020000000ca32bc1098615ae96b1e9af09dae7a2a4a1078fb290cde5039ea2b68c8b01f8c7eda0ed018299b99db33b979a81dd23c18fcdeb0beb8599f90aacd48cf308f6faf2d103b9c6d9d102fcfea69b0288f79c97019f8fd9df4c99a19f2892889314e3fdb70af1a9a905de819502f2a9990192e6d16edfe924f5a323fcfb1693950a88db069ad503adc901d8dd71c33daf1efb210ca30bfb0aa90983038101e701a5694d372321150f0b07050301130e8b010101b7001f0101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_01Block33 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1523,1,true⟩],1573,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      32 2406 0xcab2bc1098615addec1ecaf09dacdefb1a1078f9fc0cee5039e99fabb8b01f8c2e389ed018296e4d4b33b95ff9add23c0b2dceb0beae69ef90aacb983f308fce3f2a903b9bdd6d102fef6d0e30288f1e79753000601b701caf6c728919f9314f1c39f0af8b5c105ddf29513000501b70192e3d16fa881258dab23e4f316a1cd0a8fa3069ad503afe118000601b701d71efb210cab06001a01b7018b010100000e8702000caf2bc5098615b4d4f8fce309dde0e5c4ad0791c6fdd4a1039fa0a1ec8f01f993adf4890182c0ffd5973ba9978fb923cbf4a2ef0beed1b6a50aafe6bed708ffd8b29503baccea9d02fff2e6870289c7d9ab5b000501b1014ce3e19b289ea0f714f8a6930afbfbcd05dfe09114000501b10193939d6fcc8d2599af23e4f316a8e90a92c7069ad503b0ed18000501b1013deb1efb210caf07001901b1010e86020005049401f502000cbd2bd3098609e8e38387970799d193a7b303a2f6abd7dd01fbadb3e7eb0183d4de97f53becaae7fb23f499d7fd0bfc88c7ff0abbc5ccb50989f091cf03bec1eee70383a5b0c5028bf4a8f14f000601b201bad6c128cbe795159080a90b88b0f705e6a18313000601b201b9e770cab725c3bd23e4f316c28b0a9e85069ad503b4d717000601b201b11efb200cbd06001a01b201f401000a06f301c12bd7098609ebf5f99aa3079bf8d0acef03a3fcd388e101fbfdfed2870183fef998d93bffc2dcd723ffdb9e810bfff3dfab0abef38799098ce4d1bb03bfd182b30384a1c5e9028cca9b854b000601b101d3c19528d8e8f91596e39d0b8bf78305e88eff13000501b10194e9b370eec325cfc123e4f316c9a70aa1a9069ad503b5e318000601b101c51efb200cc106001a01b101ef010005049001e902000cc72bdd098609f0d2aab6f5079fb3ebf58903a5c68e92a701fcf6eef1b10184bea1d9ef3c9ca6cbe12490fdc7870c85d4c2ad0ac3f79faf099193b19d03c1a7dfe50385dbe5df028dcb86a34f000501b1014df8e19328ecabcf15a0f7cb0b91a09505eaf3f914000601b101b0e571a4d525e1c723e4f316d4910aa69f11000501b101b501000601b101e31efb200cc706001a01b101e8010200000de702000cc92bdf098609f29be5c0bb07a0c7cab7e703a689a1eae901fd9f94a6bf0184d3af9aa13ca5f2c68f2496deaa890c87ca8e830ac5cdfce10992cdd19303c1efa9cb038699f0b1028df5ffad55000601ae018596bd28f2ecc115a4a9850b93839b05ebeaf713000601ae01c8cb71b6db25e7c923e4f316d7df0aa7f1069ad503b7fb17000501ae013eed1efb200cc907001a01ae01e601020000000ccd2be3098609f5aedbd3c707a2ef87bda303a78fc99bed01fdefdf90db0184fdca9b853cb98abaeb24a29ff08d0c8bb5a5af0ac8fbb7c50995c290ff03c2febd9703879685d5028ecbf1c152000601b1019e819128ffeea515ab8bf90b96c9a705edd8f313000501b10195f89771dae725f3cd23e4f316defb0aab95069ad503b98718000601b101811efb200ccd06001a01b101e101000502e301db02000cd32be9098609fa8b8cf09907a6aaa385bd03a8d984a5b301fee8cfb0850185bcf2dc9b3cd5eea9f524b3c299930c919688b10acdffcfdb0999f0f0e103c4d59ac90388d0a5cb028fccdcdf4f000601b201c3a18f2993b0fb15b5a0a70b9bf2b905f0bded13000601b201bfc97290f92685d323e4f316e9e50ab08b069ad503bad917000601b2019f1efb200cd306001a01b201da0102000001070081000cd52beb098609fbd4c7f9df07a7be81c89b03a99c97fdf501ff90f4e5930185d2809ccd3cdfbaa4a324b9a2fc950c938bd4870acfd6ad8d099bab90d703c59ce4af03898eb09d028ff7d5e956000601ab01cfd6b92999f1ed15b8d1e10b9dd5bf05f1b4eb13000501ab0196d7af72a2ff268bd523e4f316edb30ab1dd069ad503bb9f18000601ab01a91efb200cd506001a01ab01d7010100000dd102000cdb2bf1098607aaf99d90b503aae5d387bb028089e584bd018691a8dde33cfc9e93ad24cac5a59b0c98ecb7890ad4dac5a3099fd9f0b903c6f3c1e1038ac8d0930290f8c1874f000501dc014ef4f6b729adb4c315c2e68f0c000501dc018ff3df03000501dc01979ee172d991269ddb23e4f316f89d0ab6d3069ad503bcf118000601dc01c71efb1f0cdb06001a01dc01d0010200000e01040528030518170136030604130005010101140000001b010304011818200404030401120f1f15000d05b6010ce52bfb098607b0dbf5de8b03adb5b5c2850281d3a08e830186faec9fdd3dac99f79324e7a994a50ca2b8b1b70add8c989d09a6fd908703c9d9b2df038cff85ad0292cf9eb946000501a2014fb3818929cdf8fd1492dac70ac6e0990593f7e102f0b1c1019895df73b3af26bbe523e4f3178aa30abe2a000501a201bfcf02000501a2013ff91efb1f0ce507001a01a201c501000601a201f92c8f098603b2d4fab7990284e696a18f0188cdf3a3d13e8c91bedf25a0f0f2b90cb5d0a6930aedefbe9109b5c3cfa303cfa594db0391ebefe10295fcd99d3f000601a201af96ad2a8f81f115f5cbf50bbdccab068292c70390e6a3019a83db7ae5eb26f7f923e4f317aeaf0da6ed069ad503c58b01d8dd71c340dd1efb1e0cf93c001a01a301af01000501a3010cff2c95098603b49eb5c0df0285df86c0b901898d9be4e73ea8f5ade925b2939bbf0cbbb189950af2f3d6a709b9f2af8503d0fbf28d0393a68fd70296fdc4bb400006019d01d4b6ab2aa2c4c715ffe0a30bc2f5bd0684f7c10392a085019acb8d7ae5eb2789ff23e4f317b999270007019d01c6dd020006019d0140fb1efb1e0cff07001a019d01a901000502e6010d832c9909860286afd1aad50189b7b6e5cb3ebc8da2c525bdd4e1c30cbf9ca0c10af6a1918b09bce6eef103d28b85d90394a2a4fb0297d3b6cf3a000601c901eda0ff2aafc6ab1686c3970bc6bbc90686e5bd03939bf1019afad97ae5eb27968323e4f317c0b527000701c901c7e902000701c9018f1efb1d0d8306001a01c901a5010100003518541e01041504200e01020c00000002100106012a1402030201010118181003061228000a01a4010d852c9b09860286d7f6dfe30189ccc4a5fd3ec5d99cf325c3b5c4c50cc191ec970af7f7eebd09bea18ee703d2d2cfbf0394e0afcd0297feafd9019ea5a2f750f9d6a92ab6879d1689f4d10bc89ecf0687dcbb0393d9e7019b92bf7ae5eb279c8523e4f317c4830da6ed07949703c8af01f9ef0182f141991efb1d0d850bf30aa90983038101e701a5694d372321150f0b07050301130da30101019a00370101000100
      (by decide) ⟨786, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_01Block34 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1523,2,true⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 158 0xea702000506019d01000506019701000506018d020100000e870700050601f70100050601f10100050601e90100050601e70100050601e30100050601db0100050601d90100050601d30100052001c70218082404181101010203180f0905030d020212050200000db11b00050601ab0100050601a7020100000da50206020a000501010119181701720302011817011106021605021200430101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_01Block35 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,2,true⟩,⟨1523,1,true⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 171 0xea902150707111f11110601170f09100a0e050ea7020300000e9d1b000506019901000506018d020100000e890700050601f70100050601f10100050601eb0100050601e70100050601e30100050601dd0100050601d90100050601d30100052001c7021302022b031d11042813010703020101010112050200000db11b00050601ab0100050601a7020100000da5021d0219182903031002071506110301011005021b00430101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_01Block36 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,false⟩,⟨1523,1,false⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_01Block33 (.cons fangEightIntervalAt1321component_01Block34 (.cons fangEightIntervalAt1321component_01Block35 (.nil))))
      18 1275 0xed102090107170106092118300d0303020101011400103f01b70100133f01085501d1021f02023001180f0204030b0c01210602070112050ecf020300000ebf021f0006039d010100000eb102010700120aa101221665080b02010224140b0401010e0f00070a80010ecf02000bfb2b91098614dad1aca7bf09b4eae5cc9106f3c5e48d950391cea1eedb01f0fbe18f9d7e9ca0cb8339afe0a28d22b6a094bb0bbce086e90a8497c2c308d9edf49903ac87ebc102f3a4d1b30280eb8da7019f8fd9df55ceaf8d26f589e317acd2d50c9dbdcb06e08ae503aaf9c3018ea8c17bb8b36bf6f123fcfb23e4f315cafd09e7f3069ad503a2d1018e000501b2013be71efb220bfb07001a01b201ce01000605d701872b9d098614efb4d1d8db09bea3c885b506fabc9b9dc90394e19881e701f2edc1cdf17f9af1cdaf39e9a880a122d8e4e6c70bc8a1cced0a8e9ff2ef08e2cbb3dd03afb5a6a502f699919f0282ece3e375d4adad4aebb6d3279c8f8f14b4c98b0ad8bed505cd94b968000601b501b7a56ce39524a18723e4f315e0d109f1df069ad503a5f517000601b501a31efb210c8706001a01b501bd01000505d901b502000c8d2ba3098614f9e6a4b1a909c2fff9a28706fdf7b6e5e30396aad38bad01f3e6b1ed9b7fda9a8ec53a868befab22ea878fcd0bce82afef0a93a48b8508e6fa93bf03b18c83d702f7d3b1950283edcf81768ef5af4b90d6d127afd1e514beddb90adde7e705cff9b36c000501b6018ffed76d99a724b38d23e4f315ebbb09f6d5069ad503a7c718000601b601c11efb210c8d06001a01b601b4010200000eaf02000c912ba709861580dcdbc1dd09c692efb59307809ef3eb9f0397b0fabcb101f4b6fcd7b7018084b58fa93a99a3e48722f5c8d5d10bd1edc79b0a96d1c5e908e9eed3ab03b29b97a302f8cfc6b90284c3c19576b5fadb4ba9c1a527bcd3c914c5c0ad0ae1adf305d1e7af73000601ba01aea36dbdb324bf9123e4f315f2d709f9f9069ad503a8d317000601ba01d51efb210c9106001a01ba01ae01020000010700810ea702000c972bad0986158b8eae9aab09caefa0d1e50783da8fb3b90398fab5c5f701f5afecf6e10180c3ddd0bf3ab687d3912386eafed70bd7ceaa9d0a9bd5ddff08ee9db38d03b3f1f4d502fa89e6af0285c4acb376f0c2dd4bcee1a327d0969f14cfd4db0ae6d78505d4cca977000501b40190f5d56df3c524d19723e4f315fdc109feef069ad503aaa518000501b4013cf31efb210c9707001a01b401a601000502eb010c9f2bb509861598fb9cbb9309d1958cf7fd0788a989beb1039b8784a7ff01f6d182cb9901819893d2873adcb7bcc9239dee8adf0bdfa4d8f50aa2b0d3c708f486b2e503b6909bed02fc8290f70286f090db52000601b70180b6cb27ea99e714dd9ac30aede39d05d8a8a113000501b70191d4ed6ebbdd24e99f23e4f3168bf90a85b7069ad503acbd18000601b7019b1efb210c9f06001a01b7019b010100000e9702000ca32bb90986159ff1d3cbc709d4a8838b89078ad0c6c3ed039c8dabd98301f7a1cdb5b50181c2aed2eb3aefcfb1a523a9afd0e30be38ff0a10aa5de8eab08f6faf2d103b79fafb902fcfea69b0287c682ef019ea5a2f74c99a19f27f79bcb14e3fdb70af1a9a905da969d02f0b1c1019284b96edfe924f5a323e4f31693950a88db069ad503adc901d8dd71c33daf1efb210ca30bf30aa90983038101e701a5694d372321150f0b07050301130e96010201ba00210101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_01Block37 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1511,1,true⟩],1573,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 2402 0xe9d02000cab2bb50986159899b8c0b309d0e8d3eedd078888bdc091039af89bfa9f01f6c890e2f9018193bfd2a73adaa8c8a9239ccbc4ff0bdeeec1d50aa281a3e708fce3f2a903b680b6cd02fef6d0e30286e6d3fb56000601b401caf6c727e8e28714f1c39f0af8b5c105d88e8113000601b401cfcd6fa881258dab23c0e716a1cd0a8fa3069ad503afe117000601b401d71efb210cab06001a01b4019c0100060cf701af2bb90986159f88f1d19709d3f8b3d3b9078aadd0c5dd039bfdbbf19301f7988aaaa50181bdb089fb3aedad909523a881bcf30be2d5e9d10aa5abadbb08ffd8b29503b78eb9e902fff2e6870287bbefbf51000501ae014ce3e19b27f5d6db14f8a6930afbfbcd05d9fa8d14000501ae0191fee96fcc8d2599af23c0e716a8e90a92c7069ad503b0ed18000501ae013deb1efb210caf07001a01ae01970100060ceb01bd2bc7098609deefc2f3fb0792afd399a7039fcfebd1a901f9aff3e3ff0182cff9cce13baffd8bcf23cffea0c90befffb5c30ab0fecfa10989f091cf03baffc58b0383a5b0c50289e68fed4b000601b101bad6c128a2ef81159080a90b88b0f705e0b4b713000601b101a48b70cab725c3bd23c0e716c28b0a9e85069ad503b4d717000601b101b11efb200cbd06001a01b10185010100000e8102000cc12bcb098609e1ffa2d8d70794d4e69ef303a0d58bc89d01f9ffedabab0182f9ea84b53bc381d3bb23dbb498bd0bf3e6ddbf0ab4a8d8f5098ce4d1bb03bc8dc8a70384a1c5e9028abbabb155000601b101d3c19528afe3d51596e39d0b8bf78305e2a0c313000501b10193d3a770eec325cfc123c0e716c9a70aa1a9069ad503b5e318000601b101c51efb200cc106001901b1010e80020005068201f902000cc72bd1098609e6d6f2afe107988cc2e7a503a29cfbbacb01faf7e3d6ad0183b8d2d7f33bdfc8bf9d23ecc58cab0bf9c1d9b90ab9a7e7b3099193b19d03bde2cd910385dbe5df028bbb94d74f000501b5014df8e19328c392d315a0f7cb0b91a09505e582d514000601b5019a9171a4d525e1c723c0e716d4910aa69f11000501b501b501000601b501e31efb200cc706001a01b501f801020300070a8401f702000cc92bd3098609e89ee2a28f07999f8caa8b03a2dfcbb68501fb9fe0ba830183cdcaf3dd3be98ae39323f2a088a50bfbb5adb70abafcec9d0992cdd19303bea9cedf038699f0b1028be5e2b94f000601eb018596bd28c9ccfd15a4a9850b93839b05e5f8db13000601eb01b1df71b6db25e7c923c0e716d7df0aa7f1069ad503b7fb17000501eb013eed1efb200cc907001a01eb01f60102000022011702301101030101012902020303090201020202010101011a0000000401010102010208120e018e0703190124030405011439000a0c8f010ccd2bd7098609ebaec286eb079bc49fafd703a3e4ebacf901fbefda81af0183f7bbabb13bfc8faaff23fdd680990bff9cd5b30abea6f5f10995c290ff03bfb7d1fb03879685d5028cbafdfd4c000601b1019e819128d6c1d115ab8bf90b96c9a705e7e412000609b30194e0fb71dae725f3cd23c0e716defb0aab95069ad503b98718000601b101811efb200ccd06001a01b101f1010100000deb02000cd32bdd098609f08691ddf5079efbfbf88903a5acdb9fa701fce7d0acb10184b6a3feef3c98d696e1248ee6f4870c84f7d1ad0ac3a684af0999f0f0e103c18cd6e50388d0a5cb028dbae7a355000601b101c3a18f28e9f0cf15b5a0a70b9bf2b905eac6f913000601b101a7e57290f92685d323c0e716e9e50ab08b069ad503bad917000601b1019f1efb200cd306001a01b101ea01000501b101e902000cd52bdf098609f1ce81d0a307a08ec5baef03a5efab9ae101fd8fcd90870184cb9c9ad93ca298bad72494c1f0810c86eba5ab0ac4fb8999099bab90d703c1d3d8b303898eb09d028de5b5854f000601b101cfd6b928f0aaf915b8d1e10b9dd5bf05ebbcff13000501b10195bfb372a2ff268bd523c0e716edb30ab1dd069ad503bb9f18000601b101a91efb200cd506001a01b101e801000505ac01e102000cdb2be5098609f6a5d1a7ad07a3c6a283a103a7b79b8d8f01fe87c3bb8901858a84ee973cbedfa6b924a5d2e3ef0c8cc6a1a50ac9fa97d7099fd9f0b903c3a8dd9d038ac8d093028ee59eab4f000501a8014ef4f6b72983d9f715c2e68f0ba2fed105ee9f9114000601a801869d72d991269ddb23c0e716f89d0ab6d3069ad503bcf117000601a801c71efb200cdb06001a01a801e001000506c7010ce52bef098607a9a391d19f03aa84aaf6b101ffcfb3adb70185f2ddf9a93ceeaada8724c299cfd10c9688c59b0ad2a3afe909a6fd908703c68be5a3038cff85ad0290baa39546000501a8014fb3818929a3fdc908000902d20193f7e103000501a80196fca373b3af26bbe523c0e7178aa30abeed069ad503bfcf01d8dd71c33ff91efb1f0ce524001a01a901d501010000000cf92c83098607b4dcf0ed9b03af9ecac8f50282df9392930187c4908fcd3dcdc1c1a324fba7a7950ca98d8d870ae2f5e08d09b5c3cfa303cbd1f5af0391ebefe10293e4ace94c000601aa01af96ad29e4c4ed15f5cbf50bbdccab05fc89eb13000501aa0198e8af79e9ff26f7f923c0e717aeaf0f000701aa01c58b02000701aa01dd1efb1f0cf906001a01aa01bf01010000010700810db902000cff2c89098603b0e6babba30283d789bd95018882f8e38b3dea88ad85258cb89b830caee889810ae7f4eecb09b9f2af8503cda6fa990393a68fd70294e4968f4d000601a601d4b6ab27c595b907000901a6019eb5b303000601a601af9979e9ff2789ff23c0e717b9990e000701a601c6dd02000601a60140fb1efb1e0cff07001a01a601b801000501a601b502000d832c8d098603b1ebdab2970284a78384c10188ace99adf3dfd8cf4f12597ee92f70cb2cfb0fd0aeb9ef89f09bce6eef103ceb4fdb50394a2a4fb0295b9b1d343000601a601eda0ff27d1abd507000a01a60183e702000601a601deb579e9ff27968323c0e717c0b50e000701a601c7e902000701a6018f1efb1e0d8306001a01a601b4010200000db302000d852c8f098603b2aeaaadd10284ceffe8970188c1e1b6c93e86cf98e7259dc98ef10cb4c384fb0aecf3fd8909bea18ee703cefbff830394e0afcd0295e3ffb5019d85d0db50f9d6a927d7b6e313feb1eb0abc8df505a0eb8102edbdfd0199f68379e9ff279c8523c0e717c4830da6ed078cfb03c8af01f7f30181ed41991efb1e0d850be70aa90983038101e701a5694d372321150f0b07050301130db2010201a900370101000100
      (by decide) ⟨786, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_01Block38 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1511,2,true⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 144 0xeb90200050601af0100051c01a902024b0903070203240705050a02080e050200000e9f170005060199010005060187020100000e810700050601fb0100050601f70100051a01f3020e0201151b197f19151201010c050200000deb1500050601e90100050601e30100050601d70100050601c10100050601b90100050601b5020100000db302010900430101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_01Block39 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1511,1,true⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_01Block37 (.nil))
      21 1478 0x110b0101510d101f03020a09030d000501e6011f0d1b0a030f0907000503b10118180a02070401011409000b01dc01f32afd098614b88198d5bb09a58c96ecd506e880b2f1e9038caedcf9c701ede8eafc917cc999c78f38cfe8dac121fcd8b6a70ba9c8928d09f3b49ccf08d484f4c103a6bc89c502f1aca6eb01fdbdd2c3019ea5a2f754bf9bc126b480ef1785cda90c8983f706dbc8ed03a5afcf018cbac57ae5eb6baed923e4f323c0e715bcc509e1ab069ad503a0b90189000601dc01bf1efb220bf306001a01dc01ed010100000b02011e14181104030b0d240c010e000000110a24091e18131819050a22000a01e4010bfb2b85098614c5e08af78309ababd6b68d06eccad8fd81038eb99ce7af01ef88de8ae97d9cfab6b738f5f1ea992293c4a68f0bb196e28509fa88aff708d9edf49903a8d88ffd02f3a4d1b301fee889cb019f8fd9df54f8839926cdea9717958cc10c9192df06e08ae503a7caf7018d98fd7bb8b36bf6f123fcfb23c0e715cafd09e7f3069ad503a2d1018a000501e0013be71efb220bfb07001a01e001e1010100000f0a04190a08100e12030101012b110d100000007402100a090f2b020201170118130105102a000b07af01872b91098614daaeb6a9af09b4daf5e4a106f3ba928de50391c8fccc8b01f0f8cae0ed7e9acbddb339aeffc1dd22b5e68deb0bbcccd9f90a8486ccf308e2cbb3dd03ac8299d102f699919f0280e7dc9774ddd8b94aebb6d326f4c89314b4c98b0ad8bed505c7c19568000601b501a6d16ce39524a18723c0e715e0d109f1df069ad503a5f517000601b501a31efb210c8706001a01b501cf010100000ec702000c8d2b97098614e4d5cc82c509b9b2c5bbab06f6f1eed697039390ecbeb901f1f0c18bef7ed9b4b0f139cbc6adbf22c6f781d90bc2a7d5f30a8985dbb108e6fa93bf03add79ebb02f7d3b1950281e7c5bd7597e5b34b90d6d12787f79114beddb90adde7e705caa3a772000501b6018eedbb6d99a724b38d23c0e715ebbb09f6d5069ad503a7c718000601b601c11efb210c8d06001a01b601c601000501b601c102000c912b9b098614ebc58593a909bcc2a5a08706f99781dbe30394968cb5ad01f2c0bad39b7f83a4e8c539decaf5ab22d2acf9cd0bc68efdef0a8cafe58508e9eed3ab03aee5a1d702f8cfc6b90282bce18154000601b601a9c1a52794ebe514c5c0ad0ae1adf305cc8fb313000601b6019cd76dbdb324bf9123c0e715f2d709f9f9069ad503a8d317000601b601d51efb210c9106001a01b601c0010200000eb902000c972ba1098614f5ec9aecbf09c199f4f79106fccedea4950395ddfca7db01f3b8b0fe9d7fc28dbc8339fb91e18d22e3bdedbb0bcbe9f9e90a91aef3c308ee9db38d03b0baa6c102fa89e6af0283bccaa75a000501b4014bcee1a327a89ae314cfd4db0ae6d78505cef1c514000501b4018fe3c16df3c524d19723c0e715fdc109feef069ad503aaa518000501b4013cf31efb210c9707001a01b401b801020000000c9f2ba909861583cb8d8e8709c7b9b4c0c907819984afad0397e8bc95c301f4d8a48cf5018095eeabab3aa19af0e522faa9dda30bd3b8c9e10a988386eb08f486b2e503b2d6acf902fc8290f70284e781af58000601dc0180b6cb27c2848b14dd9ac30aede39d05d2c9dd13000601dc01c1f96ebbdd24e99f23c0e7168bf90a85b7069ad503acbd17000601dc019b1efb210c9f06001a01dc01ad01010000090e3d60090a021f120416010c00000009030117072b140101022d1801030e24000a01bb010ca32bad0986158abac69eeb09cac994a5a50783be97b4f90398eddc8cb701f5a89dd4a10180bfdee2ff3ab49fb8d12385dfd5970bd79ff1dd0a9bad90bf08f6faf2d103b3e4b09502fcfea69b0285bc9cf3019d85d0db4c99a19f27cef8df14e3fdb70af1a9a905d4b5e902edbdfd0190f1956edfe924f5a323c0e71693950a88db069ad503adc901d8dd71c33daf1efb210ca30be70aa90983038101e701a5694d372321150f0b07050301130ea7010101b100210101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1321component_01Block40 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,2,true⟩,⟨1511,1,true⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 194 0xebb0200050601af0100051c01a902710530200d020a0c051503090d031000054f010e9f020005060199010005060187020100000e830700050601fb0100053701f9020403252312010201010118151503030110050df71600055501f30212043306091604020301012c0d100e050200000ded1700050601e90100050601e30100050601d70100050601c10100052701bb0211040101010c0c18071e04050101181701100501010216050db9020300000db7020100000db502012a00430101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_01Block41 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,false⟩],1513,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_01Block36 (.cons fangEightIntervalAt1321component_01Block32 (.cons fangEightIntervalAt1321component_01Block25 (.cons fangEightIntervalAt1321component_01Block24 (.cons fangEightIntervalAt1321component_01Block23 (.cons fangEightIntervalAt1321component_01Block22 (.cons fangEightIntervalAt1321component_01Block26 (.cons fangEightIntervalAt1321component_01Block27 (.cons fangEightIntervalAt1321component_01Block28 (.nil))))))))))
      21 913 0xe99020104000701c90199020103000804e1018d2bb70986159d828cffa509d380faa2cb0789d684aab7039bd5d3b69901f78098ba8f0181b0eeaad13ae7d587df23a4ccd1b90be1c49b930aa4ac859108e6fa93bf03b6e481db02f7d3b1950287a2b49d01a0ff958957e0e6df27f1e8f117f7bef70cc4d7e906ea9f9303b5d2910191f0db7cf2956d99a724b38d24a18715ebbb09f6d5069ad503a7c7018a000601c201c11efb220c8d0c8708001801c20197010103000a03a3010e8b02000c912bc1098615aed081a6a309db81bae2ed078fc5ab8ce1039eab93cbcf01f8cd8be0c901829c98b8d73b98b9d3f923c1efb2af0beba590e50aacf0829708e9eed3ab03b9d080dd02f8cfc6b90288fce6eb01a1b4b0bd58a9ccf92892f4b7188baca10ccf8aff06ecc08f03b8bd970192e9dd7d9bb96dbdb324bf9124b38d15f2d709f9f9069ad503a8d3018f000601b601d51efb220c9106001a01b6018a010200000e8302000c972bc7098615b998adbdd509dfe894d69b0793888f94c7039ff886f28901f9c884919f0182dccba7c13bb5dcb4ef23d3b7b9a90bf192bde30ab1ff9a8108ee9db38d03bbaab3ab02fa89e6af0289ffebcd78f4a5a34bcee1a328a6e1e114cfd4db0ae6d78505e0fbd773000501e50193b2ab6df3c524d19724b38d15fdc109feef069ad503aaa518000501e5013cf31efb210c9707001901e5010e82010200001501010d20040c0c0f040301010a0e0e05050d0c140000001c02331d0b0301012d020102070d0102102f000a02f0010c9f2bcf098615c7a3bddced09e69be1f0830797e194c9cf03a289a0d08101faebf9fce70183b2b9e5f93bdce08bb723eaeceda10bf8f9cf8b0ab8e8e4b908f486b2e503bdcdcc9302fc8290f7028baec7a579c3dacb4c80b6cb28c19e9914dd9ac30aede39d05e4dfdf6a000601b60193936ebbdd24e99f24b38d168bf90a85b7069ad503acbd17000601b6019b1efb210c9f06001a01b601f7010100000df302000ca32bd3098615cea985ecb909e9b5c8bcf7079a8dd7a49303a391edbefd01fbbdf4f2cb0183ddb185953bf0a1f6db23f6c7c79d0bfced97df0abc9dc9d508f6faf2d103bedf98c702fcfea69b028c85f59179ebb59f4c99a19f28cebcb514e3fdb70af1a9a905e6d1e302f6d6bf0194c3c76edfe924f5a324b38d1693950a88db069ad503adc901d8dd71c33daf1efb210ca30c8d0aa90983038101e701a5694d372321150f0b07050301130df2010201b900250101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_01Block42 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1499,1,true⟩],1585,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 2276 0xe9702000cbd2bbb098615a1aab9a1d109d4fc82e0df078b8e938b9b039ca9abcaf501f7b2b3e0930181cb9581cd3af3cfafa323abe2e9950be3f6a3870aa6b7d28d0989f091cf03b7bd9baf0383a5b0c50287d7f6e956000601b401bad6c127f9f6ed159080a90b88b0f705dac7eb13000601b4018eaf70cab725c3bd239cdb16c28b0a9e85069ad503b4d717000601b401b11efb210cbd06001a01b4019601000602e401c12bbf098615a892f4b2e509d888cc978b078db0fc90f7039dadc487d901f881dc84cf0181f4daf0913b86c0ca9f23b78d92f90be7d9dbd30aa9deaad1098ce4d1bb03b8ca8e9b0384a1c5e90288acbbdd51000601b001d3c1952886deb11596e39d0b8bf78305dcb28713000501b00192bd9b70eec325cfc1239cdb16c9a70aa1a9069ad503b5e318000601b001c51efb210cc106001a01b0019101000502de018b02000b2bc5098609dcdbbaa8cd0790e599d9c1039ef3e8e2ef01f8f8d8bba90182b383d5f73ba2eab2d923c88cd1cf0bedaef0c50aaed8afb7099193b19d03ba9dbabd0385dbe5df0289aba38b4e000501ae014df8e1932899f9d715a0f7cb0b91a09505df91b114000601ae0183bd71a4d525e1c7239cdb16d4910aa69f11000501ae01b501000601ae01e31efb200cc706001a01ae018a01020000000cc92bc7098609dea1df83e30791f6ce9caf039fb5f581a101f9a0accdc70182c7e6cd993baca3809723cde1e6c10befa0cceb0ab0abdbd90992cdd19303bae3f3f3038699f0b10289d5c5c552000601b1018596bd28a0adb915a4a9850b93839b05e086bf13000601b1019af371b6db25e7c9239cdb16d7df0aa7f1069ad503b7fb17000501b1013eed1efb200cc907001a01b10187010100000e8302000ccd2bcb098609e1aea8ba8f079499b7a28b03a0ba8dbe8501f9efd4f2830182f1acbbdd3bbf949b9323d98c90a50bf38485b70ab3d2b49d0995c290ff03bbf0e6df03879685d5028aaa8ab955000601e2019e819128ad94fd15ab8bf90b96c9a705e1f0db130005069d0193c9df71dae725f3cd239cdb16defb0aab95069ad503b98718000601e201811efb200ccd06001901e2010e82010200001e0103010124240f040518130d040302020203011400000018080101010a2715110203051810030401191231000b038c01d32bd1098609e68196cbd10797cdd4ead503a280b2999b01fae6d1a8dd0183afd5a1c33bdbbe83cd23ea8bcefb0bf8d99aa90ab8ccb9830999f0f0e103bdc493810388d0a5cb028ba8f1e74b000601b101c3a18f28c0b0a315b5a0a70b9bf2b905e4d0850387cde10194908178ee932685d3239cdb16e9e527000701b101bad901d8dd71c33f9f1efb200cd30e001a01b201fb01000505e501f902000cd52bd3098609e7c7bba6e70798df89adc303a2c2beb7cd01fb8ea5bafb0183c4b898e53be4f6d18b23efe0e3ed0bfacaf6cf0aba9fe5a5099bab90d703be8accb703898eb09d028bd394a14f000601db01cfd6b928c6e48515b8d1e10b9dd5bf05e5c59303888bd70194a7b778ee93268bd5239cdb16edb327000701db01bb9f02000701db01a91efb200cd506001a01db01f801020000050a041c011809190d010a0e13110b02100000001103082d2e0215170201011003060e28000a09b9010cdb2bd9098609ec9aa9b8a9079c93a6f68d03a488e392e301fc85a1f1d5018482e0fecb3c81a0b9c52480e0a2c30c80a08bc10abf99ea8b099fd9f0b903bfddf8d9038ac8d093028cd1fbcf4c000501af014ef4f6b728d9ffab15c2e68f0ba2fed105e8a4bd0389c5b90194edd978ee93269ddb239cdb16f89d28000701af01bcf102000701af01c71efb200cdb06001a01af01f101000601af01e52be3098609f3f9e1809707a1eaadc4b303a6d3a0aadd01fdcbc6cceb0184eacfd2f53cb0bbbcfb249d8a8afd0c89d8d8ff0ac7bac7b509a6fd908703c2be97e7038cff85ad028ea5a7f14b000501a9014fb3818928fa829515d3ddb10babedef05ecee8314000501a90195e2e778ee9326bbe5239cdb178aa30f000701a901bfcf02000601a9013ff91efb200ce507001a01a901e501010000000cf92bf7098607ad98bae0ff03abe89adad10280d89083970186baacfbc93d8ef1c3e724d5dddbf10c9cc9f3fb0ad7fc828909b5c3cfa303c7fed6830391ebefe10291cc80b54c000601ac01af96ad29ba87e915f5cbf50bbdccab05f6818f13000501ac0197cd8378ee9326f7f9239cdb17aeaf0f000701ac01c58b02000701ac01dd1efb1f0cf906001a01ac01cf010100000dc902000cff2bfd098607b0ccd8a9c903adaebfb5e70281cf8cb9f10186f8d5e1af3dab9baca124e6dd9ac70ca29f88ed0adcf686ef09b9f2af8503c9d282a50393a68fd70292cae7e3019be5febf50d4b6ab29cda38f15ffe0a30bc2f5bd05f8e0b968000601af0193a578ee932789ff239cdb17b9990e000701af01c6dd02000601af0140fb1efb1f0cff07001a01af01c801020000010700810dc502000d832c81098607b2efc1afa503aeb2d7f2cb02829eb4dead0187a29bcff33dbe8cc79d24f287c4ab0ca682c1b90ae09cdfb309bce6eef103cadef5910394a2a4fb02939facd77d8e9ff957000501a501a986b103000a01a50183e702000601a501c29178ee93279683239cdb17c0b50e000701a501c7e902000701a5018f1efb1f0d8306001a01a501c401000501a501c302000d852c83098603aef4e490fd0282c688f0cb0187b6fec7953dc7c594db24f7dcd99d0ca7f49ddf0ae1f08bd509bea18ee703cba5aec70394e0afcd0293c9cf917da1bb9f470005019901af8ba7030009019901a0eb8103000501990198d9c778ee93279c85239cdb17c4830f0007019901c8af02000601990141991efb1e0d8507001a019901c2010005019901a902000d9d2c9b09860189b0a1dead3eb8ecb6c325bbdad3f50cbec8f1a70af5d89eed09cfdc8def03d1f2dfcf039ac9afa50297c4ecc97f8882e748daa1b727f7c6af13ea898f0ab1bbd105aac1b902eacab9019af2cf78ee9327e49d239cdb17efab0da6ed0785df03cef701f5f70180e9429123911c0d9d0bdb0aa90983038101e701a5694d372321150f0b07050301130da8010200000da50210040b080157011019080a050201a800370101000100
      (by decide) ⟨792, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_01Block43 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1499,2,true⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 145 0xebb0200050601b10100050601ab01000506019901000506019301000506018b010005060189020100000e830700051c01fd02020402010a1a220211071c0d07191000061c01fb0100051c01f3021b081114300101010118120b01130e050200000de71700050601d10100050601c90100050601c50100050601c30100050601ab020100000da702010900430101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_01Block44 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1499,1,true⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_01Block42 (.nil))
      24 1862 0xf9502000be72ae5098621c3a7c391a5148ee4c1f0e30992add890ad06daa1c0d0a103868f9db08f01ea8991d0897acdf6f99737ddcdabb921b894e6ef0b92dca2a509dfb7e2d708cba7b4fd039fe7f69d02eeb7e6ff01f9beadab019d85d0db5394e4b925e6c4f716d78fe10bf0d7bf06d4e5f9039eddd7018a9f9d79e9ff6ac2b523c0e7239cdb15a6f109d7bf069ad5039d950194000601b901831efb230be706001a01b90194010200000f8102000bf32af1098614a39df3a49f099bd3b4b3b106e189fbe1b503899be6e6bb01ebf78abdbd7bcac8c4e33896a0fcad21da93e49b0b9e86cc8909e9abeca308d484f4c103a38ecee102f1aca6eb01fbbbfc87019ea5a2f753e9a9ad268cfbc316ee96f50bfce1ab06dbc8ed03a283a3018babe17ae5eb6baed923e4f3239cdb15bcc509e1ab069ad503a0b90193000601b501bf1efb220bf306001901b5010f80010200000ef502000bfb2af9098614b0eee9c6c709a1ecc7a08906e5cfcdeced038ba497e08301ed95db86b57c9dd4a1eb38bc83b2a521f0e8b7e30ba5cdbda109eff99dab08d9edf49903a5a8b4b902f3a4d1b301fce585ef72f3dfe14aa0f6d726a6cacb14a0a0af0acdecb105bcaf9d73000501de018c89b96bf6f123fcfb239cdb15cafd09e7f3069ad503a2d118000501de013be71efb210bfb07001a01de01f401020000100c300a0d030f04051602180d0c0e000000030d0303012e010218031431140202011028000a0bad010c872b85098614c5a89afa8309ab92a3c38d06ecb888fe81038eb0e196af01ef83d3f3e97d9aa5edb738f4d783992292e7b58f0bb0f7e78509f9eda6f708e2cbb3dd03a8cf8cfd02f699919f01fee2d4cb73e783c54aebb6d326cd819714b4c98b0ad8bed505c1edf169000601b60195fd6ce39524a187239cdb15e0d109f1df069ad503a5f517000601b601a31efb210c8706001a01b601e1010005078901d902000c8d2b8b098614cfc4f3d3e109afe591d4cf06efeca6c6cb038ff785f1c501effad0aac37dd8ced39d399180ebd322a3e6f3e50bb6ccfbf709fee7abdd08e6fa93bf03aaa2b99f02f7d3b19501ffe1bbf954000601b30190d6d126e09cbd14beddb90adde7e705c4cd9b13000501b3018ddc9f6d99a724b38d239cdb15ebbb09f6d5069ad503a7c718000601b301c11efb210c8d06001a01b301d801000602ed01912b8f098614d6adaee4f509b2f1db8afb06f28f8fcca70390fb9eaea901f0c9f8ceff7e8294c1e139a3f286cf22af919dc90bbab0b4c30a828e84a108e9eed3ab03abafac8b02f8cfc6b90280b680ed50000601ba01a9c1a526ed848114c5c0ad0ae1adf305c6b7b713000601ba018b8b6dbdb324bf91239cdb15f2d709f9f9069ad503a8d317000601ba01d51efb210c9106001a01ba01d301010000010700810ecb02000c972b95098614e0ca87bed309b7c4c99cbd06f5c3ad94f10392c1c389bf01f1c0f585d97ec0bda7c739c09bef8922c090dc9f0bc085c9b50a8788898708ee9db38d03ad82d8ad02fa89e6af0281b4e89b5e000501b3014bcee1a327809fa714cfd4db0ae6d78505c996e114000501b3018ed1ad6df3c524d197239cdb15fdc109feef069ad503aaa518000501b3013cf31efb210c9707001a01b301ca010006049d019f2b9d098614ee9afde0fb09bddddc899506fa88ffa0a90394c9f4838701f2dfc5ced17f93c984cf39e5fea58122d6e5afe70bc7ccbacd0a8dd5ba8f08f486b2e503af9cbe8502fc8290f70282ddf28350000601b30180b6cb2799eeaf14dd9ac30aede39d05cceb9913000601b301af856ebbdd24e99f239cdb168bf90a85b7069ad503acbd17000601b3019b1efb210c9f06001a01b301bf010005049e010ca32ba1098614f583b8f28f09c0eaa5bfc106fcabe8a6850395ce8cbfeb01f3aeedf38d7fbd8ef39339f8efbffd22e28fd9cb0bcbaff3990a90fc92d308f6faf2d103b0a9b0f102fcfea69b0283b2b6f751000601b70199a19f27a6d5f314e3fdb70af1a9a905ced5b513000501b7018fddf16edfe924f5a3239cdb1693950a88db069ad503adc918000601b701af1efb210ca306001a01b701b9010100000eaf02000cab2ba909861582d4af94b709c783b8ac990780f1bab1bd0397d6bdb9b301f4cdbebc850180909ad09b3a9ed1f5f522f8e4ad930bd2f6e4b10a97c9c3db08fce3f2a903b2c396c902fef6d0e30284dbc0df5b000601b401caf6c727c0a4fb14f1c39f0af8b5c105d2a9ed13000601b401bbc96fa881258dab239cdb16a1cd0a8fa3069ad503afe117000601b401d71efb210cab06001a01b401ae01020000000caf2bad09861589bceaa5cb09ca9081e2c5078394a3b7990398dad5f69701f59ce6e0c10180b9e0bedf3ab1c390f123848ed6f70bd6da9cfd0a9af09c9f08ffd8b29503b3d089b502fff2e6870285b085d3019be5febf4ce3e19b27cd8cbf14f8a6930afbfbcd05d4948902eacab90190eab56fcc8d2599af239cdb16a8e90a92c7069ad503b0ed01d8dd71c33deb1efb210caf0bdb0aa90983038101e701a5694d372321150f0b07050301130ea9010101b7002d0101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_01Block45 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,2,true⟩,⟨1499,1,true⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 148 0xebb0200050601b10100050601ab01000506019901000506019301000506018b010005060189020100000e850700051e01fd020919170129030201191107050c030302101300051c01fb0100051c01f302380508030c17252e1901090507040e050200000de71700050601d10100050601cb0100050601c50100050601c30100050601ab020100000da702010900430101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_01Block46 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,false⟩,⟨1499,1,false⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_01Block44 (.cons fangEightIntervalAt1321component_01Block43 (.cons fangEightIntervalAt1321component_01Block45 (.nil))))
      20 132 0xf9702000b7501f701000775010d040e0110182c0103181e03040301010304121300117101cd020707080930151b180d0209010c050ecb020314002860010f95020100000f830800050601f50100051c01e302080d02020b261815023e080201010e050200000edb1700050601d50100050601cb020100000ec102010900250101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_01Block47 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1493,1,true⟩],1581,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      31 2550 0xeb302000caf2ba7098614fed6e6cfe509c59be8ea8b06ffc7cceff7039789a2f8d901f49f94fbcf7ff7f8d9913a93ce919f22f295a3f90bd0dcb6d30a95d2d3d108ffd8b29503b1f0f19b02fff2e6870284aa90dd55000501e4014ce3e19b27b8e7b114f8a6930afbfbcd05d1a18714000501e40190a09b6fcc8d2599af238ad516a8e90a92c7069ad503b0ed18000501e4013deb1efb210caf07001a01e401b201020000043026050401181104010101020a0508100000001c0301021a30080c0201010a0a1901010119122c000a14cc010cbd2bb509861596b8998cbf09d082a2d7910787bdb38495039ad68bc7db01f6b3d3de9d018188e2dc833ad5b8c18d2399d58dbb0bddf1d9e90aa19493c30989f091cf03b5dc86c10383a5b0c50286d0eaa752000601b701bad6c127e5bae3159080a90b88b0f705d7d1c513000601b701c3c170cab725c3bd238ad516c28b0a9e85069ad503b4d717000601b701b11efb210cbd06001a01b7019f010100000e9b02000cc12bb90986159d9d959deb09d38da0f6a50789df8789f9039bd9e0a7b701f782d3b1a10181b293a5ff3ae8a085d123a4f9d0970be1d39add0aa4b993bf098ce4d1bb03b6e8b1950384a1c5e90287a583f35b000601c901d3c19527f29bdf1596e39d0b8bf78305d9bae913000501c90191f29570eec325cfc1238ad516c9a70aa1a9069ad503b5e318000601c901c51efb210cc106001a01c9019a01020000020158060101180e16050301010101011016000711c7010e9302000cc72bbf098609d7dddea583078d91c592cf039d9f9fb78101f7f992ede70181f09c94f93b84bbacb723b5f0b4a10be7a5bc8b0aa9b0d3b9099193b19d03b8baf1930385dbe5df0288a3aaa550000501b1014df8e1932885ad9915a0f7cb0b91a09505dc98df140005048e0192b89371a4d525e1c7238ad516d4910aa69f069ad503b7b518000601b101e31efb200cc706001a01b10192010200000e9102000cc92bc1098609d9a39db4cd078ea2af95c1039de189e6ef01f8a0d2d7a9018284f4b9f73b8def8ed923bbc2d5cf0be9969cc50aab8393b70992cdd19303b98186bd038699f0b10288cdb78b55000601ae018596bd288bddd715a4a9850b93839b05dd8db1038598930192cfbd78b09d25e7c9238ad516d7df27000701ae01b7fb01d8dd71c33eed1efb200cc90e001a01af019001000606f501cd2bc5098609dcae9bd3e10790c4839ba5039ee4dec6cb01f8efd2aaad0182aea583f33ba0d6d39d23c6e798ab0becf7ddb90aaea893b30995c290ff03ba8db19103879685d50289a1d0d74b000601af019e81912898bed315ab8bf90b96c9a705def6d5038693ff0192fe9178b09d25f3cd238ad516defb27000701af01b98702000701af01811efb200ccd06001a01af018b01000601af01d32bcb098609e0fed982bf0793f6c1a3fb03a0aa9dd69501f9e691e6f30182ecadf2ed3bbcf1fa8323d7ddfcb50bf2c9fee70ab39fd3ad0999f0f0e103bbdff18f0388d0a5cb028a9ff7894b000601af01c3a18f28abd08d15b5a0a70b9bf2b905e1d4cb13000601af01c48f78b09d2685d3238ad516e9e50e000701af01bad902000701af019f1efb200cd306001a01af018301010000000cd52bcd098609e2c4989289079587aba6ed03a0ec88868301fa8dd1d0b50183818697eb3bc6a5dca523ddb09de30bf4badfa10ab4f293ab099bab90d703bca686b903898eb09d028aca83ef52000601b601cfd6b928b280cb15b8d1e10b9dd5bf05e2c99d13000501b60193dbb978b09d268bd5238ad516edb30f000701b601bb9f02000701b601a91efb200cd506001901b6010e81010104000705bd01fb02000cdb2bd3098609e794d5c0e70798b9e9afc303a2b1c795cd01fb84918cfb0183bf8f86e53be2c1838b23eea781ed0bfa8d80cf0ab9e9d3a5099fd9f0b903bdf8c6b7038ac8d093028bc8aaa14f000501b2014ef4f6b728c5928515c2e68f0ba2fed105e5a79314000501b20194a1b778b09d269ddb238ad516f89d0f000701b201bcf102000701b201c71efb200cdb06001a01b201fa01000505b601ef02000ce52bdd098609eef0918ed9079e8dfbbdfd03a4fadb84f301fcc9d09cc50184a6c8bfdb3c91c3eeb5248ac2a8d30c83c0e2f10ac286939b09a6fd908703c0d7b189038cff85ad028d9aea9f4f000501a9014fb3818928e584bb15d3ddb10babedef05e9eead14000501a90195968978b09d26bbe5238ad5178aa30f000701a901bfcf02000601a9013ff91efb200ce507001a01a901ee01000507eb010cf92bf1098607a9b69fdaf103aa8d82e3bf01ffd4cebbd90185f5bbb1c73cefc9c58924c2f8f69f0c96a8a7b50ad2bf938709b5c3cfa303c69586ad0391ebefe10290bfea9b46000601ac01af96ad29a4e9a715f5cbf50bbdccab05f2fce113000501ac0196ffad78b09d26f7f9238ad517aeaf0f000701ac01c58b02000701ac01dd1efb1f0cf906001a01ac01d7010100000dd102000cff2bf7098607ace8dde3c703abd2c1f3890280cb8df89f0186b3c4a0c13d8be4ebef24d3efdaa90c9bfac8e30ad7b6d38109b9f2af8503c7e7c6ab0393a68fd70291be90cd019b9695b150d4b6ab29b7fae115ffe0a30bc2f5bd05f5dad768000601af01c5ab78b09d2789ff238ad517b9990e000701af01c6dd02000601af0140fb1efb1f0cff07001a01af01d001000903f901cd02000d832bfb098607af8ab1e9ab03acd696d2e502819a8dcba30186dcf4eabd3d9eccb0b324df949d850c9fdc89d70adadbd2fd09bce6eef103c8f3f0ff0394a2a4fb029292aa997cce93974d000501ab0194f3df03000a01ab0183e702000501ab0197f3ff78b09d279683238ad517c0b50f000701ab01c7e902000701ab018f1efb1f0d8306001a01ab01cc01000501ab01cb02000d852bfd098607b09b9bec9d03ad988182d30281c1cdb4e50186f1cd8fbb3da88092d524e4e6beb30ca1ccea910adcae92fb09bea18ee703c9ba86a90394e0afcd0292bcb6ff7ce1a4d14d0005019f019af5c9030009019f01a0eb81030005019f01988ba978b09d279c85238ad517c4830f0007019f01c8af020006019f0141991efb1f0d8507001a019f01ca010200000db102000d9d2c95098602859bcba6fd0188e9f0cba33e98edaded25a8c1cedb0cb895efc90af08c92e309cfdc8def03d08486a1039ac9afa50296b5d0c77ec6f689470005019d01e38bc1030009019d01aac1b9030006019d01a3a178b09d27e49d238ad517efab0e0007019d01cef7020007019d019122ff1d0d9d06001a019d01b001020000010700810dad02000da12c990986018993a1959f3eabd4f2b125b3e691b70cbbf7b0bd0af3b192df09d2d0cddb03d190b0f5039bc5c4c9029789ea937eed98fd48b581b927ef8f9513dff4e10aac92bf05ac8fed02e990d7019ad1f578b09d27f0a1238ad517f6c70da6ed07829103d08301f4f90180a742a522ff1c0da10bd50aa90983038101e701a5694d372321150f0b07050301130dac010201a0003b0101000100
      (by decide) ⟨790, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1321component_01Block48 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1493,2,true⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 192 0xec50200051c01b902160a1130130232090401040403010e1100052001b30100052001a1021603181602270202021b071603040702030112050200000e9b1b00051f0195020c03151e181402011d27020102010e050e93020300000e911a000506018d010005060185020100000e830700050601fb0100050601ef0100050601d90100050601d10100050601cd0100050601cb0100050601b3020100000daf021702030c3c1101010201011d11170101010212050dad02032000430101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_01Block49 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1493,1,true⟩],1495,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_01Block47 (.nil))
      27 1903 0xfb302000bdb2ad3098621909887d0cf13f08eb7e3c90984b58ddbe706d084e7f6c30381bcaf9ecd01e7a49cabfb7992fcc7e53788cff28b218596aaed0b81dce3cf09d0c9d4a508c2c9f5b9039aedf1b702ebc3a79301f6c1f7a1019be5febf5295fd8b25acf38516b4c5830bdec8dd06ce83850399e5a50188ccb778ee9369d691239cdb238ad515919d09cdd3069ad50399f10194000501c3013ac71efb230bdb07001a01c301b201000808e1010f9f02000be72adf098621b290f4a7ab1484bdac97cd098dd688b9a306d6e9e487ef0384c7adbde101e9919ba5877a8f8ea5d937c186bfd721a783f3810b8d81a6ab09dab8d49908cba7b4fd039e92f1b302eeb7e6ff01f8bec485019d85d0db52ea96d725d395f916cbc0af0beaccb106d4e5f9039d89990189d8b379e9ff6ac2b523c0e7238ad515a6f109d7bf069ad5039d950194000601cd01831efb230be706001a01cd019e01020000161a041d0604020101011602140417021500080bd9010f8b02000bf32aeb09861498eca0cbd10996f78396df06ddcee0999b0387d2abdcf501eafe9a9e937b8ba083cd37f9bd8da321c8f1bb950b98a5e98709e4a7d48d08d484f4c103a1b7f1af02f1aca6eb01fabb90e971ecaac749efa1af25f9b8ed1492dac70ac6e09905b5f5eb6d000501b2018ae4af6baed923e4f3238ad515bcc509e1ab069ad503a0b918000601b201bf1efb210bf306001901b2010f8a01020000000bfb2af3098614a6b698eea9099d8cffd58706e29288a4e30389d9d59cad01ec9c99c49b7bde8197c5389f8c96ab21dfbac0cd0b9fe8eaef09eaf1d48508d9edf49903a3d0c6d702f3a4d1b301fbe3c48172b8f0af4aa0f6d72692fae514a0a0af0acdecb105b9c8b370000501b3018bc1d76bf6f123fcfb238ad515cafd09e7f3069ad503a2d118000501b3013be71efb210bfb07001a01b301fd0100050aa7010c872aff098614bae58da2ad09a6adfab2c306e8f784b68f038ce4d3bbc101ee8998bda77cda92f5b938d7c2e3f72281a888e10bab8dadcb09f4e0d3f908e2cbb3dd03a6f5c6d302f699919f01fde090e551000501b6014aebb6d326b99dd914b4c98b0ad8bed505bf849f14000501b6018ccdd36ce39524a187238ad515e0d109f1df069ad503a5f518000601b601a31efb210c8706001a01b601eb01000504a301e302000c8d2b85098614c4fcc7bcaf09aafeb7e1a106eca9c2bee5038eaa92cb8b01eeffd7f9ed7d989be4b338f3de8add22929eeceb0bb0dfcef909f9d893f308e6fa93bf03a8c886d102f7d3b19501fedeb79754000601b60190d6d126ccaf9314beddb90adde7e705c1e29513000601b60193d16d99a724b38d238ad515ebbb09f6d5069ad503a7c717000601b601c11efb210c8d06001a01b601e201000504a301dd02000c912b89098614cbe1c3cddb09ae89b680b506eecb96c4c9038fade7aae701efced7ccf17dc1ccaeaf3986c5cfa1229dc3afc70bb4c18fed09fcfd93ef08e9eed3ab03a9d4b1a502f8cfc6b901ffb2d0e354000601b701a9c1a526d9908f14c5c0ad0ae1adf305c3cbb913000501b7018dc2a56dbdb324bf91238ad515f2d709f9f9069ad503a8d318000601b701d51efb210c9106001a01b701dc0102000001070081000c972b8f098614d5f8fde7dd09b2d9f3af9306f1fdd4cd9f0390f3a6bab101f0c59789b77dffd59da939a2e0f68722aeba93d10bba93b19b0a81f4d3e908ee9db38d03aba6f1a302fa89e6af0280b0f7955b000501b6014bcee1a326eca1c914cfd4db0ae6d78505c6a9af14000601b60188a36df3c524d197238ad515fdc109feef069ad503aaa517000501b6013cf31efb210c9707001a01b601d3010100000ec902000c9f2b97098614e3c2f68ab509b8efefedbb06f6c0fcd8e70392facff9e901f1e396afbf7ed2b6b1a139c8afff8f22c58399890bc1d6b3830a88bed3e108f486b2e503adbfc6cb02fc8290f70281d9aaad5a000601b60180b6cb2785e3c114dd9ac30aede39d05c9fbf713000501b6018ee5cb6ebbdd24e99f238ad5168bf90a85b7069ad503acbd18000601b6019b1efb210c9f06001a01b601c8010200000ec302000ca32b9b098614eaa7f29be109bbfaee8ccf06f8e2d0decb0393fea4d9c501f2b29682c37efbe6fb9d39db97c3d322d0a7dbe50bc5b7f3f70a8be3d3dd08f6faf2d103aecbf19f02fcfea69b0282adc3f95a000601e50199a19f2792c4bd14e3fdb70af1a9a905cbe59b13000601e501949f6edfe924f5a3238ad51693950a88db069ad503adc917000601e501af1efb210ca306001a01e501c201020000180902191424090419021b06060202010101020114000000100301021a180f130b01021206280306102e000a01ba010cab2ba3098614f7f1eabeb909c290eacaf706fda5f8ea93039685ce98fd01f3d095a8cb7fcec88f953a80e6ccdb22e6f0e19d0bccfaf5df0a92add3d508fce3f2a903b0e4c6c702fef6d0e30283d5f791019b9695b14ccaf6c727ac86b514f1c39f0af8b5c105cfb7e302e990d7018ff1c76fa881258dab238ad516a1cd0a8fa3069ad503afe101d8dd71c33dd71efb210cab0bd50aa90983038101e701a5694d372321150f0b07050301130eb7010101b0002d0101000100
      (by decide) ⟨747, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_01Block50 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,2,true⟩,⟨1493,1,true⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 197 0xec50200051e01b90219061918160d06050101181807020808101300052001b50100052001a1020d0504010108520501012608010a0803030212050200000e9d1b0005210195020f0402010309030d482e0f040401020110050e93020300000e931c000506018d010005060185020100000e830700050601fb0100050601ef0100050601d90100050601d30100050601cd0100050601cb0100050601b3020100000daf020403230d0421040f000601010118130114080114050dad02030d00430101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_01Block51 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1493,1,false⟩],1495,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_01Block49 (.cons fangEightIntervalAt1321component_01Block48 (.nil)))
      21 79 0xfb502000506019f020100000f8d020f030931092302011717031502020e050f8b020300000eff2000050601ed0100050601e50100050601df0100050601d5020100000ec902010900270101000100
      (by decide) ⟨747, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_01Block52 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,false⟩],1495,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_01Block46 (.cons fangEightIntervalAt1321component_01Block41 (.cons fangEightIntervalAt1321component_01Block39 (.cons fangEightIntervalAt1321component_01Block38 (.cons fangEightIntervalAt1321component_01Block40 (.nil))))))
      18 165 0xeef02120401171a10130204060125040403090c04121600076301031811018d0207010e030718050b090e100007680117312801050101220701030305140e00063601c901001e6a010eef0204090b0d6111071818020a0506020e1200051c01e3021503050103031818171923040204020111040301141700051801d102022d0702012d023c010302030101010210050200000ec7020100000ec302012100210101000100
      (by decide) ⟨747, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_01Block53 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1489,1,true⟩],1581,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      32 2637 0xeb902000caf2ba3098614f7bdb9c1a109c1f982ef8f06fd94bdeb8b0395fdd6a58501f3cbb3e3837fcc88eadd39ffd5bc9322e699d7a50bccddf2b70a9294a39d08ffd8b29503b0dc8bdf02fff2e6870283d0edb955000501b4014ce3e19b27aba3fd14f8a6930afbfbcd05cfa9db14000501b4018feedf6fcc8d2599af22fed116a8e90a92c7069ad503b0ed18000501b4013deb1efb210caf07001a01b401b801000605d301bd2bb10986158f96d8feb309ccdbe2d0dd078587c8aa910399c9a0f09f01f5df93dcf90180dcc198a73ac1a9a2a9238dcbfaff0bd9eed3d50a9dd1e9e70989f091cf03b4c5f8cd0383a5b0c50285f6e1fb51000601b701bad6c127d7e887159080a90b88b0f705d5d812000610d9019191cd70cab725c3bd22fed116c28b0a9e85069ad503b4d718000601b701b11efb210cbd06001a01b701a5010100000ea102000cc12bb509861595f9ab8fef09cfe5d9b5e10787a8b985a5039accc8bccb01f6adf8a4ad018185e3c9f33ad48aad9d2398ecceab0bddceefb90aa0f5d9b3098ce4d1bb03b5d1f3910384a1c5e90286caded75b000601b701d3c19527e4c4d31596e39d0b8bf78305d7c0d50383a0bb0191c0917886f925cfc122fed116c9a727000701b701b5e301d8dd71c33ec51efb210cc10e001a01b701a001000501b7019902000cc72bbb098615a08da6aa8909d4b4cbcda7078ad9e28e83039c91c3ef8d01f7a48f8fbb0181c3d794a53af09bfdcb23a9ddcbad0be39f998f0aa5ebc0e5099193b19d03b7a3eaf70385dbe5df0287c8d9e155000501b1014df8e19327f7cfc515a0f7cb0b91a09505da9dd30384da9d019285f77886f925e1c722fed116d49128000801b101b501000601b101e31efb210cc706001a01b10198010200000e9702000cc92bbd098609d5f9c6ffe9078bea9abbcd039cd397d5a301f7cbc1b3950181d8a8ad8b3af9ccc38523afadf5830be58fa7810aa7bdb8cb0992cdd19303b7e9e899038699f0b10287f2d88f55000601ae018596bd27fdfdeb15a4a9850b93839b05db91fd0385989301929d997886f925e7c922fed116d7df27000701ae01b7fb02000501ae013eed1efb200cc907001a01ae019601000509ec010ccd2bc1098609d983bde4ed078e8b8b96e1039dd6bfa1cf01f89aa5fac9018281caded73b8cadcdf923bacec8af0be8efc2e50aaae1a8970995c290ff03b8f5e2dd03879685d50288c6d4eb4c000601de019e8191288adab715ab8bf90b96c9a705dcfad113000501de0192cbdd7886f925f3cd22fed116defb0f000701de01b98702000601de01811efb200ccd06001a01de0191010100002301150201083d031818020a090101021000000070030401180c0c1008080c04141c0c0b0101122c000a0eae010cd32bc7098609ddd2affcb30791bcb49fbf039f9bbad49101f990bce5d70182bfbea9893ba8bf9ea723cbbfc5b10beebfecbb0aafd78fc90999f0f0e103bac7dac30388d0a5cb0289c4cff54c000601ae01c3a18f289de5a915b5a0a70b9bf2b905dfd7cf13000601ae0191c37886f92685d322fed116e9e50e000701ae01bad902000601ae019f1efb200cd306001a01ae018901000601ae01d52bc9098609df97abaef50792cceccd89039fdd8ebaa701f9b7ef89b10182d48fc1ef3bb1efe3e123d18fef870bf0affaad0ab1a987af099bab90d703bb8dd7e503898eb09d0289eecea34b000601ae01cfd6b928a493cf15b8d1e10b9dd5bf05e0cbf913000601ae01a8e57886f9268bd522fed116edb30e000701ae01bb9f02000601ae01a91efb200cd506001901ae010e8702000601ae01db2bcf098609e3e69dc6bb0795fe95d5e703a1a289ece901faae85f4bf018392838ca13bce81b48f23e280ec890bf680a4830ab69eeee1099fd9f0b903bcdfcfcb038ac8d093028aecc9ad4b000501ae014ef4f6b728b79ec115c2e68f0ba2fed105e3a8f714000501ae0193eecb7886f9269ddb22fed116f89d0f000701ae01bcf102000601ae01c71efb200cdb06001a01ae01ff01000505ab010ce52bd9098609ebbf86c385079bd0afb9d903a3eaacebd701fbf381a7810183f999889f3bfcf48fb123fe92bcb70bffb0e9bd0abeb8c5df09a6fd908703bfbdc1f5038cff85ad028cbec1934c000501ab014fb3818928d785ff15d3ddb10babedef05e7eec914000501ab0194e2f57886f926bbe522fed1178aa30f000701ab01bfcf02000501ab013ff91efb200ce507001a01ab01f301000505a401dd02000cf92bed098607a6f4e381bd03a8faf2e9b301fefcf88c850185c7c5809b3cdad9c5f524b6b5dd930c9291f4b10aceebf3db09b5c3cfa303c4f9a6c90391ebefe1028fe2b0df49000601ab01af96ad2996d4fb15f5cbf50bbdccab05f0f912000606af0196cbc97886f926f7f922fed117aeaf0f000701ab01c58b02000601ab01dd1efb1f0cf906001a01ab01dc010005059701d702000cff2bf3098607aaa68c8a9b03aabfee9bf501fff38ef793018685b8cacd3cf6eb96a324c7a6da950c97e29e870ad3e1db8d09b9f2af8503c6cb9eaf0393a68fd70290e0abe9019ae0f9fd50d4b6ab29a9dfed15ffe0a30bc2f5bd05f3d6eb62000601a70191af7886f92789ff22fed117b9990e000701a701c6dd02000501a70140fb1efb1f0cff07001a01a701d6010006058401832bf7098607acc6fce5af03abc395e8a10280c1f3bec70186aedafc993d89cca19724d2c7adc10c9bc2b9eb0ad785cad909bce6eef103c7d798f30394a2a4fb0291b4a8c57ca3b5ab49000501a70187bcd303000a01a70183e702000601a701bff37886f927968322fed117c0b50e000701a701c7e902000601a7018f1efb1f0d8306001a01a701d101000504f2010d852bf9098607add7b592f903ac84e9ceb70280e9a5e2a10186c3ac94ff3d92fce6d124d897d7970c9db2c7dd0ad8d7c2bf09bea18ee703c89d96950394e0afcd0291dea6f37cb6c09d4a0005019e018dbcb5030009019e01a0eb81030005019e0197d7957886f9279c8522fed117c4830f0007019e01c8af020005019e01419922f31f0d8507001a019e01cf010100000db702000d9d2c9109860284c2818ed90188bafabec73e83c3a889259bdbcb9f0cb3f3eeb50aecaee08709cfdc8def03cee4f5ad039ac9afa50295d6939b7e9bc2f5470005019801d5b9cd030009019801aac1b903000501980199eead7886f927e49d22fed117efab0f0007019801cef70200060198019122f31d0d9d06001a019801b6010200000db302000da12c9509860188e49cf0933e96a4b2fd25a6fc9ecb0cb7d48a990aefd2cfd309d2d0cddb03cff0eff1039bc5c4c90296aa8ff77ec1d8d9410005019501e1b99103000a0195018fed0200060195019cf17886f927f0a122fed117f6c70e000801950183010006019501a522f31c0da106001a019501b201020000000da32c9709860188f8ee88f93e9fd4f8b725acccc8a10cb9c4988b0af1a4c7b909d48aedd103d0b6ed93039c83cf9b0296d48ea57ed4e3cb489c96e527e7b8f313d991ed0aa8ccb305acf78702e894eb019ab4937886f927f6a322fed117fa950da6ed06ffdd03d0c901f4a57ffb42af22f31c0da30bd10aa90983038101e701a5694d372321150f0b07050301130daf01010198003d0101000100
      (by decide) ⟨790, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_01Block54 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1489,2,true⟩],1571,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 142 0xecb0200050601bf0100050601b90100050601a70100050601a101000506019b01000506019701000506019301000522018b021902180a27110201010101010c0c15080c04030114050200000e89020100000e812300050601f50100050601df0100050601d70100050601d30100050601d10100050601b70100050601b3020100000db102010900430101000100
      (by decide) ⟨785, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_01Block55 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1489,1,true⟩],1491,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_01Block53 (.nil))
      26 2005 0xfc502000bd52ac9098620f3f3ad88ad13df9281b89b08fcd9d28df506cab0d5e88902fef39bafa701e5dedd9cb178abc38eef36d9cd86e120e8fb84870af8a981ad09c8ad94af08be9b95d703988f86e502ea89879d01f4efb7a3019b9695b151cfe7e1258d80cf16a1b3c90bd4c5d706cad1cb039787af0187d7e578b09d699fff238ad522fed11586b309c8dd069ad503989f0194000601c001a91efb230bd506001a01c001c401000905e3010bdb2acf09862184e9fab48313e9a5fcd2b50981a8c4a5bb06cde1fef0e70380b896e1e901e6d4f487bf78e9b6d9a136f5ded78f20f9ec81890afdf9ab8309cda2fbe108c2c9f5b90399e0fecb02ebc3a79301f5edb2ad019be5febf51f9e68f25a08bc116aceda70bdac5b906ce83850398d8e101889dcb78ee9369d691239cdb22fed115919d09cdd3069ad50399f10190000501bc013ac71efb230bdb07001a01bc01b901000601bc01e72adb098621a6d7958baf13fdcdf386e9098ac6a8d4c706d4c4d182a30383c28dc6ed01e8c1a1dddb79e59dee8537ae81f7eb219bcdfb8d0b8999feaf09d78ecac508cba7b4fd039d84ee9702eeb7e6ff01f7e9a8c1019d85d0db52cde2eb25c6a1a516c3e0e30be6c4fd06d4e5f9039bfbc50189a99779e9ff6ac2b523c0e722fed115a6f109d7bf069ad5039d95018f000601b201831efb230be706001a01b201a50100050ce3010bf32ae709861491f5e9bb9d0993e48d83d306dba7a393df0386cc84abf101eaadcfb3f77ae18582e937e6a598c721bdaff5910b94bad1db09e0fa99a908d484f4c103a0a8dde302f1aca6eb01f9e59ed571c5a59b49efa1af25ecb7891492dac70ac6e09905b487ef69000501b5018ab4e36baed923e4f322fed115bcc509e1ab069ad503a0b918000601b501bf1efb210bf306001a01b50191010100000f8502000bfb2aef0986149fbb8dde950999f7facddb06dfe984ca870388d2d3c4c901ebcb98c2df7bb3c9e681388be7aeaf21d3f19be90b9bfb89a309e7c1f8c108d9edf49903a2c0d2eb02f3a4d1b301fb8d988d7291d0e34aa0f6d72685f0a114a0a0af0acdecb105b7d99772000501b7018b91eb6bf6f123fcfb22fed115cafd09e7f3069ad503a2d118000501b7013be71efb210bfb07001901b7010f8402000805d901000c872afb098614b3e38492c909a395defce706e6cbd6dbc3038bdccaa9cd01edb7c698fb7cafb0fae538c48acf8b21f5d395ed0ba79bdccf09f1adc7a508e2cbb3dd03a5e4c2b702f699919f01fd898ea152000501b6014aebb6d326ac868514b4c98b0ad8bed505bd939314000601b6019db76ce39524a18722fed115e0d109f1df069ad503a5f517000601b601a31efb210c8706001a01b601f1010100000ee902000c8d2b81098614bdf6fface309a7e4d194ad06e9fcffe4a1038da1c5dc8f01eeaddd84897ceda4c59738e09c9fb92286c492ef0bacec86a509f6a3aed708e6fa93bf03a7b6ba9d02f7d3b19501fe8789ab5a000601b60190d6d126bf90f714beddb90adde7e705bff09113000501b6018ce39d6d99a724b38d22fed115ebbb09f6d5069ad503a7c718000601b601c11efb210c8d06001a01b601e801000501b601e302000c912b85098614c4d9d1be9f09aaeec7f9b106ec9df0bfb5038ea4eda8bb01eefcc1cbbd7d96c6f6e338f2fdaaad2291e4e69b0bb0cca28909f9c79ea308e9eed3ab03a8c2b4e102f8cfc6b901fedb868754000601b601a9c1a526cbedc314c5c0ad0ae1adf305c1d8e513000601b60191e16dbdb324bf9122fed115f2d709f9f9069ad503a8d317000601b601d51efb210c9106001a01b601e201000502f001db02000c972b8b098614ceedccd8b909afbdba90f706efcf99c893038fe9e8dafd01eff2d8b6cb7dd4bac195398f8efadb22a2d5e39d0bb69ccbdf09febd85d508ee9db38d03aa94acc702fa89e6af01ffd9819154000501ba014bcee1a326def8b514cfd4db0ae6d78505c4b5e314000501ba018dd7c76df3c524d19722fed115fdc109feef069ad503aaa518000501ba013cf31efb210c9707001a01ba01da01020000010700810ecf02000c9f2b93098614dcb2f0fbb109b5d1a7daff06f490fafebb0391f0b7f3d501f190a1c5b37ea6ffa4ad39b4d190c322b99789f50bbddd83a70a8584e4ed08f486b2e503acaca1cf02fc8290f7028180fac95e000601b60180b6cb26f8b1cd14dd9ac30aede39d05c8878b13000601b601b4cf6ebbdd24e99f22fed1168bf90a85b7069ad503acbd17000601b6019b1efb210c9f06001a01b601ce010200000ec902000ca32b97098614e395c38ced09b8db9ec08306f6b1ebd9cf0392f3dfc08101f1df868ce77ed0a1d5f939c7b29bb722c4b7dda10bc1bd9f8b0a88a8d4b908f6faf2d103adb89c9302fcfea69b0281d4f7a55a000601b30199a19f27858e9914e3fdb70af1a9a905c9efdf13000501b3018ee3936edfe924f5a322fed11693950a88db069ad503adc918000601b301af1efb210ca306001a01b301c801020000000cab2b9f098614f0dae7afe509beef8c8a8b06faf3cd8ff70394faaed8d901f2fccf9bcf7fa2e6b99139ecf4b19f22daf983f90bc8fdd6d30a8ef0b3d108fce3f2a903afd0919b02fef6d0e30282fcf0dd019ae0f9fd4ccaf6c7279ec7b114f1c39f0af8b5c105cdc18702e894eb018fc09b6fa881258dab22fed116a1cd0a8fa3069ad503afe101d8dd71c33dd71efb210cab0bd10aa90983038101e701a5694d372321150f0b07050301130ebd010101b600310101000100
      (by decide) ⟨745, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1321component_01Block56 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,2,true⟩,⟨1489,1,true⟩],1571,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 138 0xecb0200050601bf0100050601bb0100050601a70100050601a301000506019b0100050601970100050601930100051e018b02122f08180d081b21010601030201010110050200000e89020100000e811f00050601f50100050601df0100050601d70100050601d30100050601d10100050601b70100050601b3020100000db102010900430101000100
      (by decide) ⟨785, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_01Block57 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1489,1,false⟩],1491,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_01Block55 (.cons fangEightIntervalAt1321component_01Block54 (.nil)))
      23 87 0xfc50200050601bb0100050601a7010005060193020100000f870700050601f30100050601eb0100050601e50100050601db020100000ed102020b07090c330204020118181502010110050ecf02031e002d0101000100
      (by decide) ⟨745, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_01Block58 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,false⟩,⟨1489,1,false⟩],1491,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_01Block57 (.cons fangEightIntervalAt1321component_01Block56 (.nil)))
      23 87 0xfc70200050601bb0100050601a7010005060193020100000f870700050601f30100050601eb0100050601e50100050601dd020100000ed1020e0b0402080f40071b180d040303010110050ecf02031e002d0101000100
      (by decide) ⟨745, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_01Block59 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1487,1,true⟩],1581,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      32 2662 0xcaf2ba1098614f3f0e2f9ff09c0a7cff1d106fbfaf6a8d50395b7effb9b01f3a1c396dd7fb690f3c339f5d991cd22e09bf0fb0bcaded0a90a90b58b8308ffd8b29503b091d98102fff2e6870283a49be752000501b7014ce3e19b27a4c2a314f8a6930afbfbcd05ceae8514000505d3018fd6816fcc8d2599af22f8cf16a8e90a92c7069ad503b0ed18000501b7013deb1efb210caf07001a01b701bb01000505d301a902000cbd2baf0986158bc5f8f7ad09cb88c2cdc30783ecd2fd8f039982ebc4c101f5b4f3dca70180c6b0b6b93ab7a1d2f72387c7b1e10bd7ed90cb0a9bf0d4f90989f091cf03b3faf1d30383a5b0c50285c9dde555000601b401bad6c127d0fed9159080a90b88b0f705d4db9f0382a4cf0190f8d377f2a725c3bd22f8cf16c28b27000701b401b4d701d8dd71c33eb11efb210cbd0e001a01b401a801000514c4010cc12bb309861592a7b688f109ce91f5d5bf07868d9282fb039a85fcc79501f683caddf30180efcbdbed3ac9ffc1832392e68db50bdbccd9e70a9f93fcad098ce4d1bb03b586d48f0384a1c5e902869dcc8952000601b401d3c19527ddd98d1596e39d0b8bf78305d6c3cb0383a0bb0191a78f77f2a725cfc122f8cf16c9a727000701b401b5e302000601b401c51efb210cc106001a01b401a301000601b401c72bb90986159cb9d1e39709d2e082a1b90789bdf0cbdd039bcad68b9301f6f9cda0a50181adb4d3fb3ae68ca69523a3d496f30be19c87d10aa488f7bb099193b19d03b6d8a7e90385dbe5df02879bb1bf51000501b4014df8e19327f0e0db15a0f7cb0b91a09505d9a08d0384da9d0191ece977f2a725e1c722f8cf16d49128000801b401b501000601b401e31efb210cc706001a01b4019b01010000000cc92bbb0986159feab0abf909d4a4dbe5b7078ace908ed3039c8c9eccbd01f7a0f8e18b0181c282a6d53aefbb9d9b23a9a3c4dd0be38bec9f0aa5dacb950992cdd19303b79e9987038699f0b10287c5a8d158000601b1018596bd27f78df515a4a9850b93839b05da94a313000601b101848777f2a725e7c922f8cf16d7df0e000701b101b7fb02000501b1013eed1efb210cc907001a01b10199010100000e9502000ccd2bbf098609d7ae8eedb3078ceecf94bf039d8fafcf9101f7efcfe2d70181eb9dcc893b82998ba723b4c2a0b10be6ebb5bb0aa8fdf2c90995c290ff03b8a9fbc303879685d502889996f555000601b1019e81912883e8a915ab8bf90b96c9a705dbfccf13000601b101b2c377f2a725f3cd22f8cf16defb0e000701b101b98702000601b101811efb200ccd06001a01b1019401000501b1018d02000cd32bc5098609dbfc9bb9ad07909faddda1039ed489938f01f8e5d2a5890182a986c4973b9ea5f0b923c5b0a9ef0becbae3a50aadf2edd70999f0f0e103b9fbcf9d0388d0a5cb028996fcab4f000601b101c3a18f2896eff715b5a0a70b9bf2b905ded99113000501b10192f89d77f2a72685d322f8cf16e9e50f000701b101bad902000601b1019f1efb200cd306001a01b1018c01000501b1018b02000cd52bc7098609ddc0f4fdab0791afcda097039f95d1d4b901f98cfde5ef0182bdd496f13ba7d4e7bf23caffd7d90beeaac7f30aafc4c1b1099bab90d703bac1c0bb03898eb09d0289c0f3bd4f000601b101cfd6b9289d9d9115b8d1e10b9dd5bf05dfcda713000601b1018fbb77f2a7268bd522f8cf16edb30e000701b101bb9f02000601b101a91efb200cd506001a01b1018a010200000e8302000cdb2bcd098609e28f81c9a50794e0abe8f903a0daab98b701fa8380a8a10182fbbd8eff3bc3e1ccd123dbede1970bf3f9f5dd0ab4b9bcbf099fd9f0b903bc939495038ac8d093028abed8f355000501b5014ef4f6b728b0a4df15c2e68f0ba2fed105e2a9e914000501b50193d59577f2a7269ddb22f8cf16f89d0f000701b501bcf102000601b501c71efb200cdb06001901b5010e8202000905e401f702000ce52bd7098609e9e6c19d9b079ab1c9b7c703a3a295df8901fbc7d9ec9f0183e2c1acc13bf2cc9fef23f7fac6a90bfda8ece30abcd1df8109a6fd908703bef0caab038cff85ad028c90accd4f000501d6014fb3818928d086e115d3ddb10babedef05e6eed714000501d60194c9ab77f2a726bbe522f8cf178aa30f000701d601bfcf02000501d6013ff91efb200ce507001a01d601f6010200000b06020205181810081233030c0b0101100000001c0303240c022b010101021823010b02102a000a0988010cf92beb098607a5d484d4e303a8b1eaecad01fed18cf49b0185b0c9e7c53cd0a1c6ab24b09490cd0c9086daef0acd82a48509b5c3cfa303c4abb6d70391ebefe1028fb3d48146000601af01af96ad298fcae515f5cbf50bbdccab05eff8b313000601af01b1d777f2a726f7f922f8cf17aeaf0e000701af01c58b02000601af01dd1efb1f0cf906001a01af01df010103000702d901d902000cff2bf1098607a984e39dc503a9f6c4b0ab01ffc78fb6cd0185eeb2dfd33cecaeabbd24c1829a8b0c95d688d90ad1f79f9309b9f2af8503c5fd8ab10393a68fd70290b1b9b7019ac6aca350d4b6ab29a2d2b315ffe0a30bc2f5bd05f2d4f562000501aa0196f7b177f2a72789ff22f8cf17b9990f000701aa01c6dd02000501aa0140fb1efb1f0cff07001a01aa01d801000503fa01d502000d832bf5098607aba5a2a3b103aaf9d5b2ff028095e6b899018697ce85873cff8c99c924cca0f5df0c99b5d1f50ad59ac6c709bce6eef103c788eced0394a2a4fb029185a7db7c8e86b54d000501ae0180e18d03000a01ae0183e702000601ae01a5ed77f2a727968322f8cf17c0b50e000701ae01c7e902000601ae018f22ed1f0d8306001a01ae01d401000901ae01d302000d852bf7098607acb5c1e6a703abbb9df4a90280bd91f8ff0186ac9bd7e13d88bb90cf24d1f0a3c90c9ba5b6c30ad6ec9aa109bea18ee703c7cede8b0394e0afcd0291af9eed7ca18e834d000501a20186dfeb03000901a201a0eb8103000501a20197bd8b77f2a7279c8522f8cf17c4830f000701a201c8af02000501a201419922ed1f0d8507001a01a201d201020000010700810db902000d9d2c8f09860284959c82c70188a3bfb8993df8eea5972595a8c9c10cb1e2edeb0aeac086d909cfdc8def03ce95acf3039ac9afa50295a6b4c57e85e9ab4b0005019801ced0d3030009019801aac1b903000501980199d3f377f2a727e49d22f8cf17efab0f0007019801cef70200060198019122ed1d0d9d06001a019801b8010005019801b502000da12c9309860188ccdaddcd3e8bcc93a325a0c7a5950cb5c2b7870aede3ae8d09d2d0cddb03cfa18faf039bc5c4c90295faa2e97eabf8c73b0005019801dace8f03000a0198018fed02000601980182af77f2a727f0a122f8cf17f6c70e000801980183010006019801a522ed1c0da106001a019801b4010200000db302000da32c9509860188e1a8b0a73e94fb8aa925a696d2ff0cb7b29bd50aefb581e709d48aedd103cfe780cd039c83cf9b0296a499fb7ebf8095488fe1bb27e0cced13d5e0b30aa6e9ad05acf78702e7d6f5019a99cd77f2a727f6a322f8cf17fa950da6ed06fec303d0c901f3fb7fe542af22ed1c0da30bcf0aa90983038101e701a5694d372321150f0b07050301130db20102019b003d0101000100
      (by decide) ⟨790, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_01Block60 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1487,2,true⟩],1571,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 207 0xecd0200050601c30100050601bd0100050601ab0100050601a501000506019d01000506019b01000506019501000506018d01000506018b020100000e850700055601f902181305180f02060116020f0206050d02050112050df71800053301e1021b011c1429060116021705010c010102030112050200000ddb021d06154c1206150f0302050101010e050dd92e00052b01d50100050601d30100052501bb02091b18210802020318090802010301110402010114050db9020300000db5020100000db302012800430101000100
      (by decide) ⟨785, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_01Block61 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1487,1,true⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_01Block59 (.nil))
      27 2244 0xb110c150330180e05100a0201010e0f00070ee9010fcf02000bd12ac3098620e2fcdfdcd713d4fe869e8108f88adff6af06c6ffacdfab02fdae9ffce501e4e8c6b1a377edcfc4bd36bdbbb6b320d88a87850af2d8d7d709c3b7acfd08bba6d5eb0396bd8eff02e98cf1f901f3f1bc99019ae0f9fd51a5e9b324f9f5dd1695f9eb0bcec5f506c8b0cf0395b5fd018791ff7886f968fbf322fed122f8cf14ff9709c5b9069ad50397930194000601c001951efb230bd106001a01c001ce010203000608db01000bd52ac7098620ee9f9af9f313dbdfc3afc508fb9492feab06c99febe59702feb1b0ffb901e5b79db2ef7896eae9f136d099a4bf20e3a8e2d90af6b8a0f309c6dad4b108be9b95d70397c8f1bb02ea89879d01f4c5aabd019b9695b151c1e3bf2586d091169dc9d70bd2c58906cad1cb0396c1b10187c0bb78b09d699fff238ad522f8cf1586b309c8dd069ad503989f0191000601bc01a91efb230bd506001a01bc01c701000505e8010bdb2acd098620ff92f3e5dd13e5f1df89eb08ffe29fcaa506ccd0caadf902fff68ac3b701e6ad9ff5a178d4d3e1ff36eca689d120f496ec970afc87cedd09cbcfcfbf08c2c9f5b903999ac59502ebc3a79301f5c38ff3019be5febf51ebdad12599d7df16a981b90bd8c3e706ce8385039892bf0188869578ee9369d691239cdb22f8cf15919d09cdd3069ad50399f10190000501bf013ac71efb230bdb07001a01bf01bd010100000fa902000be72ad9098621a0faa5bdb113fa9696beb70988feb8e29906d3b287bfbd0382ffbdcbb301e899a4fa8579d0a5d29b37a4bfd3f52195f2ff930b87a6aab109d5b9c5db08cba7b4fd039cbdecc902eeb7e6ff01f7bedadf019d85d0db52bfc8f525bfe6fb16bff0fd0be4c1a306d4e5f9039bb4db018991c979e9ff6ac2b523c0e722f8cf15a6f109d7bf069ad5039d950199000601bb01831efb230be706001a01bb01a8010200000f9502000bf32ae5098621c2e1d79585148ebacdf38309929ad1fa8d06da93c4d181038688f0d3af01ea85a9fee97acbf7c2b737dcd99e9921b7cf928f0b92c5868509dfa3bbf708d484f4c1039fe193fd02f1aca6eb01f9baa5cb71b1e2c549efa1af25e5f6971492dac70ac6e09905b390f178000601b2019cfd6baed923e4f322f8cf15bcc509e1ab069ad503a0b917000601b201bf1efb220bf306001a01b2019401000505d5010bfb2aed0986149bfdc8968b0998adb88a8506ded4c2dcd903888f92d8d701eba2d882817b9eae8d9f388294fab121ce8cc9b70b9a8498bd09e5ea8adf08d9edf49903a1f8d8f502f3a4d1b301fae2829371fe80fd4aa0f6d725ffaaff14a0a0af0acdecb105b6e1c969000501b3018af9f56bf6f123fcfb22f8cf15cafd09e7f3069ad503a2d118000501b3013be71efb210bfb07001901b3010f8701010000000c872af9098614b0a1ffcad709a1c9d1a1f906e5b5ffee9d038b98c5e0d301ed8edd86e57c99fffdbb38baaec4d521efe8dcb30ba5a2f49109efd480fb08e2cbb3dd03a59c80a902f699919f01fcddccff58000501ba014aebb6d326a5ba9b14b4c98b0ad8bed505bc9acd14000601ba0185a96ce39524a18722f8cf15e0d109f1df069ad503a5f517000601ba01a31efb210c8706001a01ba01f501010000010700810eed02000c8d2aff098614bab49ba4fd09a697ddedf306e8e6deb6ff038cdd9fa4d101ee84dfc9977cd7e8f5c938d6bba9e72280d6e5f10baaf2a1fb09f4c8fc8908e6fa93bf03a6edd48302f7d3b19501fddbb2b55e000601b60190d6d126b8c1e914beddb90adde7e705bef78f13000601b601cb836d99a724b38d22f8cf15ebbb09f6d5069ad503a7c717000601b601c11efb210c8d06001a01b601ec010005068001e702000c912b83098614c195d8b6c109a9a190f5ef06eb879dbceb038de0b0a7a501eed3b6cae37d81849afd38e99997f3228bf5c1c50baed1eb9709f7eca3bd08e9eed3ab03a7f9b6bf02f8cfc6b901feafa0d954000601b301a9c1a526c59c9d14c5c0ad0ae1adf305c0dfbb13000501b3018cf9bf6dbdb324bf9122f8cf15f2d709f9f9069ad503a8d318000601b301d51efb210c9106001a01b301e60100050680010c972b89098614cba7f490e709adef9dc1e906eeb7fc85cd038fa589eba301efc9b98d957dbeed938b3985a5fd85229ce3cb830bb4a1998109fce19ecb08ee9db38d03a9cb8a9902fa89e6af01ffad868f51000501e1014bcee1a326d8a3eb14cfd4db0ae6d78505c3bbfd14000501e1018dbf996df3c524d19722f8cf15fdc109feef069ad503aaa518000501e1013cf31efb210c9707001a01e101dd010100000408182d02010934090101010c0000001c030202011d13280102020201120618080b0501142a000a04a6010c9f2b91098614d8eaeeb3ef09b48283d1e106f2f8fa91a50391ababf0cb01f0e6e790ad7e91a3ddf339aae1d99d22b3a182ab0bbbe0abb90a83a7edb308f486b2e503abe2cf9102fc8290f70280d4e2d751000601b60180b6cb26f1d8d314dd9ac30aede39d05c78cd513000601b6019c916ebbdd24e99f22f8cf168bf90a85b7069ad503acbd17000601b6019b1efb210c9f06001a01b601d1010100000ecd02000ca32b95098614dfccabc5b309b78bb6d9dd06f599b997910392aebcf39f01f1b5be91f97ebabf83a739bdbfc7a922bebfddff0bbfbff4d50a86cb94e708f6faf2d103aceeb1cd02fcfea69b0281a8d0fb5a000601b60199a19f26feb38714e3fdb70af1a9a905c8f58113000501b6018ecacd6edfe924f5a322f8cf1693950a88db069ad503adc918000601b601af1efb210ca306001a01b601cc010200000ec102000cab2b9d098614ed8fa5e8bb09bd9e9ce9d506f9dab7a2e90394b4def8c701f2d2ec95917f8cf5ce8f39e2fba3c122d4fd95a70bc6ff878d0a8d91e3cf08fce3f2a903af85f6c502fef6d0e30282d0adc3019ac6aca34ccaf6c72797e7ef14f1c39f0af8b5c105ccc5d902e7d6f5018fa7c56fa881258dab22f8cf16a1cd0a8fa3069ad503afe101d8dd71c33dd71efb210cab0bcf0aa90983038101e701a5694d372321150f0b07050301130ec0010201b900330101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_01Block62 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,2,true⟩,⟨1487,1,true⟩],1571,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 228 0xecf0200050601c30100050601bd0100050601ab0100050601a501000506019d01000506019b01000506019501000506018f01000506018b020100000e850700055a01f902040d070424080c1a0602011918100105010212050df71800053701e102301f0f2116010108010107030101010210050200000ddb02010404020811102011030201011818100104030114050dd93200051f01d70100053c01d50218100815030653070c04060101010e050dd31400051d01bb02060c0106011843020315020c06040201100912050db9020300000db7020100000db502012600430101000100
      (by decide) ⟨785, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_01Block63 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1487,1,false⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_01Block61 (.cons fangEightIntervalAt1321component_01Block60 (.nil)))
      24 111 0xfd1020b02020201061c3b021918110202030110050fcf020300000fc91d00050601bf0100050601ab010005060197020100000f890700050601f70100050601ed0100050601e70100050601df020100000ed302182904030f18020202031814110602041005021b002f0101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1321component_01Block64 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,false⟩,⟨1487,1,false⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_01Block63 (.cons fangEightIntervalAt1321component_01Block62 (.nil)))
      24 126 0xfd1020b010201130717011878171b13040e050fcf020300000fc91b00050601bf0100050601ab010005060197020100000f890700050601f70100051d01ef02140e100a33041d19010f02080c050eed020300000ee91800050601df020100000ed3020c0205050119281e0108080911060a101005021b002f0101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_01Block65 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1483,1,true⟩],1581,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      32 2660 0xcaf2b9d098614ecd7b5ebbb09bd84e9f6d506f9c7e7a3e90394aca3a7c701f2cde1fe917f8aa1858f39e1e0bcc122d4a0a4a70bc6e08c8d0a8cf6dacf08ffd8b29503aefcf3c502fff2e6870282caf8c352000501b7014ce3e19b2796feef14f8a6930afbfbcd05ccb6d914000502eb018fa4c56fcc8d2599af22eccb16a8e90a92c7069ad503b0ed01d8dd71c33deb1efb210caf24001a01b701c1010100000eaf02000cbd2bab09861584a4b8e9a109c7e282c78f0781b6e8a38b0397f680ed8501f4e0b3db8301809a8ef2dd3aa392b49322fbbe9fa50bd3ea8ab70a98aeab9d0989f091cf03b2e4e3df0383a5b0c50284efd5b95b000601b401bad6c127c3abfd159080a90b88b0f705d2e1db0382a4cf0190c6df77c98325c3bd22eccb16c28b27000701b401b4d702000601b401b11efb210cbd06001a01b401ae01000607a901c12baf0986158b83cbfaf509caeaae94fb0783d6c3fea70398f8e4dca901f5aeefd0ff0180c39bffe13ab5e9e8cf2386d98bc90bd7c8aec30a9bd0c2a1098ce4d1bb03b3f0968b0384a1c5e90285c3a6ed51000601b401d3c19527d082811596e39d0b8bf78305d4c9b713000501b40190f58b77c98325cfc122eccb16c9a70f000701b401b5e302000601b401c51efb210cc106001a01b401a9010006039201c72bb50986159592a8d5b309cfb6efc9dd0787868dc791039abcfac39f01f6a4c9c1f9018180efd3a73ad1ecf7a92397c1adff0bdd95e4d50aa0c3e4e7099193b19d03b5c1a1cd0385dbe5df0286c0e0fb51000501de014df8e19327e3838715a0f7cb0b91a09505d7a58114000601de01bacd77c98325e1c722eccb16d4910e000801de01b501000601de01e31efb210cc706001a01de01a101010000020c010c0218290201011b1e0c01020410000000170a01020a0e431903170e0d0c26000a11ba010cc92bb709861598c1f29e9d09d0fb85b0d3078895fbb4df039afeacbaf101f6cbe7bcf7018195b699e93adb98d1c7239d8ee4910bdf84f6db0aa294f0a90992cdd19303b686fae3038699f0b10286eac9d552000601ae018596bd27e9ae8915a4a9850b93839b05d898ef13000501ae0191d1e377c98325e7c922eccb16d7df0f000701ae01b7fb02000501ae013eed1efb210cc907001a01ae019f0100050fff010ccd2bbb098609d483b0febf078ab5d78ffb039c8190aa9501f79aa3b2f30181bec3a6ed3aedf0868323a8a9d0b50be2e39ae70aa5b787ad0995c290ff03b792ad8f03879685d50287be9b894c000601b5019e819127f6848d15ab8bf90b96c9a705da80cb13000601b501808f77c98325f3cd22eccb16defb0e000701b501b98702000601b501811efb200ccd06001a01b5019901000902e3019302000cd32bc1098609d8cff2b3a1078de5a0d8e5039dc5a6918b01f88ffda3ed0181fc96fab33b89f394dd23b991f2eb0be8b0d0f90aaaaaa9f30999f0f0e103b8e3b8d10388d0a5cb0288bbd5974f000601ae01c3a18f2889859315b5a0a70b9bf2b905dcdc9513000601ae01c5d177c9832685d322eccb16e9e50e000701ae01bad902000601ae019f1efb200cd306001a01ae0192010006049801d52bc3098609da94889a97078ef58ec6b3039e86d888dd01f8b79b9eeb018290ddc0f53b939eeefb23bedfa8fd0bea9fe2ff0aabfbb5b5099bab90d703b9a991e703898eb09d0288e5bdf14b000601b501cfd6b9288fb09515b8d1e10b9dd5bf05ddd08313000501b50192dce777c983268bd522eccb16edb30f000701b501bb9f02000601b501a91efb200cd506001a01b5018f0100080492010e8902000cdb2bc9098609dee0c9cef90792a4d88f9d039fcaedefd301f9acf58fe50182ceb194bb3bafa1fdd523cfc7cbb30befed99910ab0eed7fb099fd9f0b903bafa9da9038ac8d0930289e2f7ff50000501b5014ef4f6b728a2b19b15c2e68f0ba2fed105e0abcd14000501b50193a2a977c983269ddb22eccb16f89d0f000701b501bcf102000601b501c71efb200cdb06001901b5010e8802000907fc01fd02000ce52bd3098609e6b5b6d1c70797f3fdb3a303a291e7c5ed01faf18af6db0183b591f5853bddfcc0eb23ebcada8d0bf998f3af0ab98491c509a6fd908703bdd6db97038cff85ad028bb483c14f000501a8014fb3818928c288a515d3ddb10babedef05e4eef314000501a80194969777c98326bbe522eccb178aa30f000701a801bfcf02000501a8013ff91efb200ce507001a01a801fc0100050482010cf92be7098607a392c7fbaf03a79fdaf2a101fdf9b6c4c7018582d3b6993cbbb1c79724a3d0f7c10c8bf0a7eb0ac9af84d909b5c3cfa303c38fd6f30391ebefe1028ed69ac546000601af01af96ad2981b6b915f5cbf50bbdccab05edf5bf13000501af0195fdf377c98326f7f922eccb17aeaf0f000701af01c58b02000601af01dd22e11f0cf906001a01af01e50101030007059f01df02000cff2bed098607a6c291c49903a8e3f0d99701feef90b5c10185c0a789df3cd7b4d5f124b4b999f70c91bdddfd0acea2a79f09b9f2af8503c4e0e2b50393a68fd7028fd3d4d349000601ab01d4b6ab2994b7bf15ffe0a30bc2f5bd05f0d18913000601ab01c3b577c9832789ff22eccb17b9990e000701ab01c6dd02000501ab0140fb22e11f0cff07001a01ab01de010200000ddb02000d832bf1098607a8e1ed9fb503a9e6d4c8bb01ffbdccabbd0185e9b496e33cea8c8aad24bfd4869b0c959c82890ad1c4bea309bce6eef103c5ec94e10394a2a4fb0290a7a687019a9190ef50eda0ff29a18dc31686c3970bc6bbc905f2b8e568000501a70196f1e177c98327968322eccb17c0b50f000701a701c7e902000601a7018f22e11f0d8306001a01a701da01000603e701852bf3098607a9f1db8d8303aaa886c08d01ffe4eaa6bb0185fdfadda53cf3b7e4cb24c5a1bcad0c978b948f0ad395c9e509bea18ee703c6b1edf70394e0afcd0290d18ee17bf6a9cf47f6f6e726f9a6d7510009019e01a0eb81030005019e019788f777c983279c8522eccb17c4830f0007019e01c8af020005019e01419922e11f0d8507001a019e01d7010100000dbf02000d9d2c8b09860283bbd1eaa30187f4c9abbd3de3c49fb32588c2c6850cadc0ecd70ae6e2d3fd09cfdc8def03ccf69bff039ac9afa50294c6f7997ddab69747000501a201c0fedf03000901a201aac1b903000601a2019eff77c98327e49d22eccb17efab0e000701a201cef702000601a2019122e11d0d9d06001a01a201be01020000010700810dbb02000da12c8f098602848a8de09f01889dd6b8c13df69bd3ef2593ddb2a90cb19f90e30aea84eb8109d2d0cddb03ce81ceab039bc5c4c902959ac8cd7e80b8a34b0005019b01ccf88b03000a019b018fed020006019b01cdab77d0e327f0a122eccb17f6c70e0008019b0183010006019b01a522e11d0da106001a019b01ba01020000000da32c9109860284b1abdb9d0188b29cff833dffc7ae8d2599aae8bb0cb38ea2e90aebd5f6c309d48aedd103cec7a7c1039c83cf9b0295c4b1a77e93b9a947f6f6e727d2f4e113cefdbf0aa3a3a105acf78702e6db890199e4c177e2e927f6a322eccb17fa950da6ed06fc8f03d0c901f3a77fb942af22e11d0da30bcb0aa90983038101e701a5694d372321150f0b07050301130db70101019e003d0101000100
      (by decide) ⟨790, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_01Block66 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1483,2,true⟩],1571,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 159 0xed30200050601c90100050601c30100050601b10100050601ab0100050601a30100052201a1026f0206011810060218060f0307290c090101010114050200000e9b1d0005060193010005060191020100000e8b02032e020c0903151b110718010c050e89020300000dfd1e00050601e70100050601df0100050601db0100050601d90100050601bf0100050601bb020100000db902010900430101000100
      (by decide) ⟨785, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_01Block67 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1483,1,true⟩],1485,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_01Block65 (.nil))
      29 2418 0x607d301cf2abd098620d28986f0ed13caebeac3db08f3bcd3aab506c3cece96c902fbe9c6b8e701e3f2c3eef177afe6ccaf36a1aed1a120c79bfdc70aed89a9ed09bec2b1ef08b9ecb5f50394ebbba502e8cee7a701f2f3d6e3019ac6aca350fbf2a124e6ee8f168ac2890bc8c79706c7a0910393e4ef0186cca577f2a768e9ed22f8cf22eccb14fbc909c3e7069ad50396cd018f000601bf018b1efb230bcf06001a01bf01d901000507cf01d702000bd12abf098620d7d8ac94f313ce9bb48cc508f580e991ab06c4debc849702fcaaf8b0b901e499e1e9ef77c4ad92f136aadaabbf20cce9b3d90aeef8bbf309c093bdb108bba6d5eb0395b194bb02e98cf1f901f39dbfbd019ae0f9fd5189eabf24ed9991168ea8d70bcac68906c8b0cf0394aab10186e3bb7886f968fbf322fed122eccb14ff9709c5b9069ad50397930193000601d901951efb230bd106001a01d901d6010200000502020126221103010101011619010c0c011218000708f4010fcf02000bd52ac3098620e2f6f6dcff13d4fac79e9908f88994df9706c6fe97dfb302fdaddc9fdd01e4e89ddfeb77edba9ff536bdb1dffb20d8849ffd0af2d6dfff09c3b5d4b508be9b95d70396bcc6e702ea89879d01f3f190f1019b9695b151a5dafb24f9ef951695f5f30bcec3ed06cad1cb0395b5b5018791e778b09d699fff238ad522eccb1586b309c8dd069ad503989f0194000601bf01a91efb230bd506001a01bf01ce010200000fc502000bdb2ac9098620f3e4e6c99113df89a3f8d708fcd5d693f906caade1a89d02fef1f286d301e5ddf7d0e578ab8df3bb36d9b4eed520e8ecc2b30af8a4969109c8a8f6fb08c2c9f5b903988dd2a902ebc3a79301f4eecaff019be5febf51cfc3d5258cf09b16a1a9dd0bd4c0c306ce8385039785fb0187d7a978ee9369d691239cdb22eccb15919d09cdd3069ad50399f10199000501bc013ac71efb230bdb07001a01bc01c401000504ad010be72ad509862195c0c6a1b513f3a6ddadd30985eed8fdbd06d18cf4b9f10381fa9dd4bf01e7c9abb2d979a6b59ac73791bb8c89218abd879f0b83bf82b509d28fbc8708cba7b4fd039bafe9ad02eeb7e6ff01f6e9bf9b019d85d0db52a3958925b2f2a716b891b10be0b9ef06d4e5f9039aa7870188e2ad79e9ff6ac2b523c0e722eccb15a6f109d7bf069ad5039d950190000601bc01831efb230be706001a01bc01af0101000001070081000bf32ae1098621b79ca5f9d91487c496e2cf098f87dbe78106d7ec87cbc5038582c9a2ab01e9b4df94cd7aa1dcc1d337c9c1a9bd21ac8dcc8b0b8ed9eed909dbf6819308d484f4c1039ed280b102f1aca6eb01f8e4b3b7718add9949efa1af25d8f4b31492dac70ac6e09905b1a2f579000501b50189edb16baed923e4f322eccb15bcc509e1ab069ad503a0b918000601b501bf1efb220bf306001a01b5019b010100000f8f02000bfb2ae90986149582bd85f7099598b382d906dcabbf81fd0387889180f301ead1d780c57af3f6dbdb37eef092b521c2c3a4d30b9696b6f109e2baaf9b08d9edf49903a0e8e58902f3a4d1b301fa8bd69f71d6e1b14aa0f6d725f2a0bb14a0a0af0acdecb105b4f2ad72000501b3018aca896bf6f123fcfb22eccb15cafd09e7f3069ad503a2d118000501b3013be71efb210bfb07001901b3010f8e02000604cd01872af5098614a99ff6baf3099eb1b5ec9d06e38ad293d1038a90bccedf01ecbd8ae2b97bef9e82e738a6f6afe921e493e9bf0ba1b1a39509eca0f4a708e2cbb3dd03a48afc8d02f699919f01fc86cabb50000501cc014aebb6d32698a2c714b4c98b0ad8bed505baa9c114000501cc018bd58d6ce39524a18722eccb15e0d109f1df069ad503a5f518000601cc01a31efb210c8706001a01cc01fb010100001e18390604270e040807010301010e14000801ce01f302000c8d2afb098614b3aed395b109a2fdf7a0ff06e6ba9bdcbb038bd4d2b5d501edb2e4d3b37cacf1d6ad38c2f9bec321f4fc8bf50ba6fed9a709f19496ed08e6fa93bf03a5dc87cf02f7d3b19501fd8484c954000601ce0190d6d126aba3cd14beddb90adde7e705bd858b13000601ce019acf6d99a724b38d22eccb15ebbb09f6d5069ad503a7c717000601ce01c11efb210c8d06001a01ce01f2010200001304030420181704020202021108181910160007078d010eed02000c912aff098614ba8de6a78509a686a2eeeb06e8d9f7b7d7038cd7b6a4f901ee81a0c9af7cd5fee3b138d5d0f2ff228096f8990baadcfdb309f4b6adf108e9eed3ab03a6e7b9fb02f8cfc6b901fdd7d5fd55000601b301a9c1a526b7f9d114c5c0ad0ae1adf305beece713000501b3018cc8fb6dbdb324bf9122eccb15f2d709f9f9069ad503a8d318000601b301d51efb210c9106001a01b301ec010006049f01972b85098614c49cc381c309aad2e4a3cd06ec89c180c1038e9bcc8bef01eef6fabaa97d93d2b6f738f1d481d92290ff9acf0bb0aab3c509f9a9d0b708ee9db38d03a8b8c5bd02fa89e6af01fed5908b50000501b6014bcee1a326cafad714cfd4db0ae6d78505c1c8b114000601b6018ebd6df3c524d19722eccb15fdc109feef069ad503aaa517000501b6013cf31efb210c9707001a01b601e3010100000ed902000c9f2b8d098614d1dae9a4eb09b0e3bbbfa506f0c8f8b6f90390a193eab701f093f2a6a17de5ecd0ff399782ead122a7b4f3970bb7e6fbdd09ffedfebf08f486b2e503aacfaa9502fc8290f701fffcb2f35a000601b60180b6cb26e4a6df14dd9ac30aede39d05c597e913000501b6018deb956ebbdd24e99f22eccb168bf90a85b7069ad503acbd18000601b6019b1efb210c9f06001a01b601d8010200000ed302000ca32b91098614d8b9fcb6bf09b3ebe78d9106f2e8d492950391a3f7d9db01f0e2ae9c9d7e8ef9de8339a9da9f8d22b2cfdfbb0bbbc59fe90a839095c308f6faf2d103abdadcc102fcfea69b0280d084a75a000601b30199a19f26f0fce314e3fdb70af1a9a905c6ffc513000601b30199c16edfe924f5a322eccb1693950a88db069ad503adc917000601b301af1efb210ca306001a01b301d201020000000cab2b99098614e5f8a2d9e709b9fcbea8e906f7a88bc8cd0393a9bfb8a301f1ffa688957ee193f88b39cf89888522c985b8830bc381e8810a89d4c3cb08fce3f2a903adf1c19902fef6d0e30281f7a78f019a9190ef4ccaf6c7278aa8eb14f1c39f0af8b5c105cacefd02e6db89018ef6996fa881258dab22eccb16a1cd0a8fa3069ad503afe101d8dd71c33dd71efb210cab0bcb0aa90983038101e701a5694d372321150f0b07050301130ec7010101b600370101000100
      (by decide) ⟨742, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_01Block68 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,2,true⟩,⟨1483,1,true⟩],1571,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 208 0xed50200050601c90100050601c30100050601b10100050601ab0100050601a30100052001a102180e0832130203181107050303020406010112050200000e9b1b00051d0195020b0a0e16260b3110010105020c050e93020300000e91020100000e8b02110501073a191f17010b060202040e050e893100051701ff020c010f080c2e1245040205010c050dfd1200051b01e70100051b01e10208020a017b0a080610090a050ddf020300000ddb1600050601d90100050601bf0100050601bb020100000db902010900430101000100
      (by decide) ⟨785, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_01Block69 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1483,1,false⟩],1485,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_01Block67 (.cons fangEightIntervalAt1321component_01Block66 (.nil)))
      26 135 0xfdb0200050601d70100052501d1020a080402011646010101010b0d1104030c0a010214050fcf020300000fc52000050601b101000506019d020100000f910700050601fd0100053201f5021d1f210d14410d0108050ef30e00051901ef020a02022d310201290103031107010e050eed020300000ee5020100000ed902012200330101000100
      (by decide) ⟨742, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_01Block70 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,false⟩,⟨1483,1,false⟩],1485,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_01Block69 (.cons fangEightIntervalAt1321component_01Block68 (.nil)))
      26 135 0xfdb0200050601d90100051d01d10206260f14601008270b1501010c050fcf020300000fc71800050601b101000506019d020100000f910700050601fd0100053a01f5020e040f5106121806050e030102010e050ef31400051b01ef021501031f1717090d020119060f03180110050eed020300000ee5020100000edb02012400330101000100
      (by decide) ⟨742, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_01Block71 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1481,1,true⟩],1583,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      31 2677 0x19051a2a0f0405161e080c010c0d00080a8801c502000caf2b9b098614e98adfa49909bbb3b6f99706f8ae9fe1b30393e6bcfddd01f2a3f1b1eb7ef4a98df539d7e491fb22cea2bdfd0bc4e0e9ff0a8b97c2b508ffd8b29503aeb2c0e702fff2e68702829ea6f154000501b4014ce3e19b27909d9514f8a6930afbfbcd05cbbb8314000501b4018f8be76fcc8d2599af22e6c916a8e90a92c7069ad503b0ed01d8dd71c33deb1efb210caf24001a01b401c4010006078a01bd2ba909861580d3d8e29b09c68ee2c3f507809bf2f6890397afcbc1a701f4b693dab1018083fe90ef3a998ae4e122f5b9d6870bd1e8c7ad0a96cd96af0989f091cf03b299dce50383a5b0c50284c2d1a351000601b701bad6c127bcc2cf159080a90b88b0f705d1e4f913000601b701ade577b4b125c3bd22e6c916c28b0e000701b701b4d702000601b701b11efb210cbd06001a01b701b1010100000ead02000cc12bad09861587b1d6f3f709c996cab4d90782bb9cfbfd0398b298e6f301f584c28ac50180ad8491db3aabdefcb52380d2cad30bd5c698f10a99eee59b098ce4d1bb03b3a4f7890384a1c5e9028596949f5b000601b701d3c19527c996bb1596e39d0b8bf78305d3ccad13000501b70190dc8977b4b125cfc122e6c916c9a70f000701b701b5e302000601b701c51efb210cc106001a01b701ac01000501b701a502000cc72bb309861591bed48ec109cde2a69def0785ea9c84eb0399f68cdfa501f5fa87d2e30180eacd92fd3ac7dd9ff32391b7f9c50bdb92d3970a9ee19bbd099193b19d03b4f5debf0385dbe5df028693b8d955000501b7014df8e19327dc949d15a0f7cb0b91a09505d6a7bb14000601b701a1bf77b4b125e1c722e6c916d4910e000801b701b501000601b701e31efb210cc706001a01b701a401000501b701a302000cc92bb509861594edd397af09cfa69a96a10786f9f187e5039ab7b3b28b01f6a19eeaed0180ff9093b33ad187abdd239784b3eb0bdd81bbf90aa0b282f30992cdd19303b5bbabd1038699f0b10286bd9a9755000601b1018596bd27e2be9315a4a9850b93839b05d79b9513000601b101b8d177b4b125e7c922e6c916d7df0e000701b101b7fb02000501b1013eed1efb210cc907001a01b101a2010200000e9d02000ccd2bb9098609d2ae8287850789999b8dd9039bba80d7d701f6efcd9b810181a896949f3ae3dbc3b123a29da8b70be0df8dbd0aa3d3d1df0995c290ff03b6c6c5f503879685d5028790dd9355000601ae019e819127ef91ff15ab8bf90b96c9a705d982c913000501ae0191e6f577b4b125f3cd22e6c916defb0f000701ae01b98702000601ae01811efb200ccd06001a01ae019c01000602f901d32bbf098609d6f9ddf09b078cc89a96c7039cfdf4d08901f7e592e39f0181e5df95c13affd9e6ef23b382d7a90be6abc7e30aa8c688810999f0f0e103b897adab0388d0a5cb02888e81cd4b000601cb01c3a18f28828fe115b5a0a70b9bf2b905dbddd713000601cb01acab77b4b12685d322e6c916e9e50e000701cb01bad902000601cb019f1efb200cd306001a01cb0195010100001e0303181e10020608010202020813171901121800070d9e010e9302000cd52bc1098609d8bdd1e8cd078dd7ef99c1039dbf9ba2ef01f88ca9fba90181faa295f73b8983f2d923b8cf91cf0be89ab0c50aaa96efb7099bab90d703b8dcfabd03898eb09d0288b7e38b50000601ae01cfd6b92888b9d715b8d1e10b9dd5bf05dcd1b113000501ae0192c3bd77b4b1268bd522e6c916edb30f000701ae01bb9f02000601ae01a91efb200cd506001a01ae0192010006048701db2bc7098609dd89add1e3079186eea2af039f838f9ba101f981efc3c70182b7eb97993ba582969723c9b4c0c10bede6eaeb0aaf89a5d9099fd9f0b903baade1f3038ac8d0930289b587c54b000501ae014ef4f6b7289bb7b915c2e68f0ba2fed105dfacbf14000601ae0188f377b4b1269ddb22e6c916f89d0e000701ae01bcf102000601ae01c71efb200cdb06001901ae010e8b01010000000ce52bd1098609e4dcf1abdd0796d597b19103a1c9d0b99f01fac5e3bbf901839eba99a73bd3d4d1a923e5b2e3ff0bf790f6d50ab79daae709a6fd908703bd89e3cd038cff85ad028b85eefb53000501ab014fb3818928bb898715d3ddb10babedef05e3ef13000605a80193fccd77b4b126bbe522e6c9178aa30f000701ab01bfcf02000501ab013ff91efb200ce507001a01ab01ff01000502d301e902000cf92be5098607a1f1e9ced503a6d6d2f59b01fdcdcbacdd0184ebd89dc33cb0f9c7cd249dafaafb0c89e58ea90ac7c5b58309b5c3cfa303c2c1e7810391ebefe1028ea7bde749000601a801af96ad28faaca315f5cbf50bbdccab05ecf48513000501a80195e48177b4b126f7f922e6c917aeaf0f000701a801c58b02000601a801dd22db1f0cf906001a01a801e801000507e1010cff2beb098607a5a0e8d7c303a89ac6edcd01fec390f4fb0185a9a19ee53cccf7eb8b24ae94d9ed0c8fb1c8cf0accb7eba509b9f2af8503c492ceb70393a68fd7028fa4e2a146000601ab01d4b6ab298daa8515ffe0a30bc2f5bd05efcf9313000601ab01a9b777b4b12789ff22e6c917b9990e000701ab01c6dd02000501ab0140fb22db1f0cff07001a01ab01e1010100000ddd02000d832bef098607a7c092ddb703a99d94939901ff91bfa58f0185d2a79fd13cdfcc82df24b9adceb90c938f9a930acfd9ba9109bce6eef103c59de8db0394a2a4fb028ff8a59d0199f6c39550eda0ff2999fdf11686c3970bc6bbc905f1b6c768000601aa01d7db77b4b127968322e6c917c0b50e000701aa01c7e902000601aa018f22db1f0d8306001a01aa01dc01000501aa01db02000d852bf1098607a8cfe7e0b103a9debae5ff01ffb8d6bd990185e6eaa0873ce8f68ec924befa88df0c94fe82f50ad1aaa1c709bea18ee703c5e3b5ed0394e0afcd0290a286db7be0f7b547eac1bd26f2ca8d55000901a401a0eb8103000501a40196eeed77b4b1279c8522e6c917c4830f000701a401c8af02000501a401419922db1f0d8507001a01a401da01000501a401c102000d9d2c89098603afee8ac7c702838eecde910187dd8ea58f3dd8ef9cc125828fc4a70cabafec8d0ae4f3facf09cfdc8def03cca6d3c5039ac9afa502949798c37dc4dccd470005019e01ba95e5030009019e01aac1b9030006019e0184c577b4b127e49d22e6c917efab0e0007019e01cef7020006019e019122db1e0d9d06001a019e01c0010200000dbd02000da12c8d09860283dd9b8ea501888694a5fb3debc3b495258da8b8f30caf8dbdd10ae895c9bb09d2d0cddb03cdb1ede9039bc5c4c90294eadbbf7dead89147000501a201c68d8903000a01a2018fed02000601a201b2e977d0e327f0a122e6c917f6c70e000801a2018301000601a201a522db1d0da106001a01a201bc01020000010700810dbb02000da32c8f0986028484b2a6af01889ad7a6b13df4edbfff2592f4f3990cb0fca6b30ae9e6b0f109d48aedd103cdf7bafb039c83cf9b029594bcfd7dfdd5f347eac1bd27cc88db13cbcc850aa1c09b05acf78702e69d930199c9fb77e2e927f6a322e6c917fa950da6ed06faf503d0c901f2fd7fa342af22db1d0da30bc90aa90983038101e701a5694d372321150f0b07050301130dba010201a5003b0101000100
      (by decide) ⟨791, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1321component_01Block72 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1481,1,true⟩],1485,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_01Block71 (.nil))
      30 2431 0xbcf2abb098620ccb7e9a29f13c7bb8bfaf908f1f7f9e6b706c2beaed3d302fba7fdf7bd01e3cb98ae8b779b98f9d53697ffda9b20c1cccfdd0aeb99c59f09bcf0de9508b9ecb5f50394a5ca8702e8cee7a701f2c9dfd1019ac6aca350edf59b24e0c0f51686da930bc6c7cd06c7a09103939f950186b58777f2a768e9ed22f8cf22e6c914fbc909c3e7069ad50396cd0191000601c0018b1efb230bcf06001a01c001dd0101030008039301d12abd098620d28692b18113caea8b83e708f3bbeddee906c3ce83d6cd02fbe9a4caa301e3f2afc69577afdbfa8b36a1a9e68520c7998a830aed88ae8109bec1c5cb08bba6d5eb0394eb979902e98cf1f901f2f3c18f019ae0f9fd50fbeb8524e6eaeb168ac08d0bc8c69306c8b0cf0393e4cb0186cc997886f968fbf322fed122e6c914ff9709c5b9069ad5039793018f000601d301951efb230bd106001a01d301d9010100001407030e09310a0b023b0e010c12000804d901d302000bd52ac1098620dda2e4cec513d1c88995c308f6c3d5cfcd06c5edaddcc102fcebf1efef01e4c0ddf6a977d8e1faf736b3fdfdd920d2b1fecf0af0e5ffc509c1e394b708be9b95d70395f6b1bd02ea89879d01f3c7848b019b9695b15197d6d924f3bed716928c810bccc39f06cad1cb0394efb70186fabd78b09d699fff238ad522e6c91586b309c8dd069ad503989f0193000601c001a91efb230bd506001a01c001d201020300070db0010bdb2ac7098620ee8ddffaeb13dbd586b08d08fb8fb1b8e306c99cace5af02feafe5e8a101e5b6a3bec77896aafc9936cffca19720e397adc10af6b2b9eb09c6d5cad908c2c9f5b90397c798f302ebc3a79301f4c4a8c5019be5febf51c1b8972586bcb9169dbdef0bd2bef106ce83850396bfd90187bff378ee9369d691239cdb22e6c915919d09cdd3069ad50399f10190000501bc013ac71efb230bdb07001a01bc01c701000505fe010be72ad30986218fe3d6d3b713efef80e5a10984a6e98b8f06cffaaaf78b0381b7cdd98501e7a1aecf837991bcfedd3787f8e8932184e28ba50b81cbaeb709d0bab79d08cba7b4fd039ae8e7df02eeb7e6ff01f6bef1b9019d85d0db5294fb9325acb7fd16b4a1cb0bdeb69506d4e5f90399e09d0188cadf79e9ff6ac2b523c0e722e6c915a6f109d7bf069ad5039d950190000601d901831efb230be706001a01d901b30101000069090102010101090b1c2904031817010f0402020101161c00070a96010f9f02000bf32adf098621b1b9cdac83148488fb9ab5098dbea0ddbb06d6d8a988e70384bfb5c9e901e98cb9dfbf7a8ccf81a137bff5af8f21a6ace9890b8ce4a38309da9fa3e108d484f4c1039e8ab6cb02f1aca6eb01f8b9baad70f79ac349efa1af25d2b3c11492dac70ac6e09905b0abf773000501b60189d5cb6baed923e4f322e6c915bcc509e1ab069ad503a0b918000601b601bf1efb220bf306001a01b6019e010200000f9302000bfb2ae709861491c4f7bded0993cdf0bf8306db96fd94cf0386c4d0958101eaa996bfe77adedb82f937e59ddeb721bcded2a10b949fc68b09e0e2c1b908d9edf49903a0a0eb9302f3a4d1b301f9e0c0a55a000601b301a0f6d725ebdb9914a0a0af0acdecb105b3fadf13000501b3018ab2936bf6f123fcfb22e6c915cafd09e7f3069ad503a2d118000501b3013be71efb210bfb07001901b3010f920200050a98010c872af3098614a5def1f381099ce5a891af06e1f4fba6ab0389ccb885e501ec94a1d0a37bd9ed85bd389d9aa5b321dea9b0850b9fb8bad709eac7adfd08e2cbb3dd03a3c2b9ff02f699919f01fbdb899951000501b3014aebb6d32691d6dd14b4c98b0ad8bed505b9b0fb14000501b3018bbcff6ce39524a18722e6c915e0d109f1df069ad503a5f518000601b301a31efb210c8706001a01b301ff01000601b3018d2af9098614afebef8dcb09a1b183fac506e5a3faaf99038b90abfe9701ed89e798c17c97b686df38b998c8f121ef8edef70ba584f4fd09efb9e49f08e6fa93bf03a593a1b502f7d3b19501fcd8add350000601b30190d6d126a4d4bf14beddb90adde7e705bc8c8913000601b30182b56d99a724b38d22e6c915ebbb09f6d5069ad503a7c717000601b301c11efb210c8d06001a01b301f501000601b301912afd098614b6c9ed9fa709a4b8ebeba906e7c3a4b58d038c92f9a3e301edd895c8d57cc0bc87cb38cbece0c521faa7d3c30ba8e2c6c109f2dbb38b08e9eed3ab03a69ebbd902f8cfc6b901fdabf0cf50000601b301a9c1a526b1a8ab14c5c0ad0ae1adf305bdf3bd13000601b301b0d96dbdb324bf9122e6c915f2d709f9f9069ad503a8d317000601b301d51efb210c9106001a01b301ef01000601b301972b83098614c0d6eab9f109a984c7d4bf06eaf2a3bdfb038dd6ed9c9501eecddb90f37cfe8588ed38e7eb8483228b8d82b50baeaf80e709f7cde9ad08ee9db38d03a7efa38f02fa89e6af01fea9958950000501b3014bcee1a326c4a68d14cfd4db0ae6d78505c0cecb14000501b3018cf68f6df3c524d19722e6c915fdc109feef069ad503aaa518000501b3013cf31efb210c9707001a01b301e701010000000c9f2b8b098614ce92e6dda909af9497b68706efb0f7c9e3038fdc87e7ad01efeab7f19b7dd0918ac5398d93b3ab22a1beebcd0bb5eaa3ef09fe91878508f486b2e503aa85d7d702fc8290f701ffd09b8157000601df0180b6cb26ddcde514dd9ac30aede39d05c49db313000501df018dd2d76ebbdd24e99f22e6c9168bf90a85b7069ad503acbd18000601df019b1efb210c9f06001a01df01db010100002d0307241e011803090d0a000000031d0c241601211008010306030201011024000501010601b9010000000ca32b8f098614d4f0e4ef8509b29bffa6eb06f1d0a1cfd70390ded58cf901f0b8e6a1af7df9978bb1399fe7caff22acd7e0990bb9c7f5b30a81b2d5f108f6faf2d103ab90f1fb02fcfea69b0280a3ddfd54000601ba0199a19f26eaa1d114e3fdb70af1a9a905c684e713000601ba0180fb6edfe924f5a322e6c91693950a88db069ad503adc917000601ba01af1efb210ca306001a01ba01d501010000010700810ecb02000cab2b97098614e2ace192bd09b8abcf88b306f68ef5dbbf0392e3efd89101f1d5c381d77ecba38d8939c58ffaa722c389c9b10bc18398bb0a87f5f3c908fce3f2a903ada7a6c302fef6d0e30281cae3f50199f6c3954ccaf6c72783c9a914f1c39f0af8b5c105c9d3cf02e69d93018eddc36fa881258dab22e6c916a1cd0a8fa3069ad503afe101d8dd71c33dd71efb210cab0bc90aa90983038101e701a5694d372321150f0b07050301130eca010201bd00390101000100
      (by decide) ⟨742, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_01Block73 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1481,2,true⟩],1571,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 201 0xed702020b1f2115021527020c0a050200000ecb1400051f01c7020a1f15030c0c303c0903071c1d090e050ec51400054501b30100050601af0100050601a70100050601a301000506019f0100050601970100052701950204070f1d2702080005010101191601010c080101010216050e93020300000e8d020100000e811b00050601e90100050601e30100050601df0100050601dd0100050601c30100050601bf020100000dbd0215020101011843020220050502020f07020412050dbb02032000430101000100
      (by decide) ⟨785, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_01Block74 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,2,true⟩,⟨1481,1,true⟩],1571,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 214 0xed70204041b120517611204072c09060a0e050200000ecd020b1701180810120519180b090201010110050ecb2d00051b01c70201030403180d340501190e070102170210050ec51600053d01b30100050601af0100050601a70100050601a501000506019f0100050601970100051f0195021912062305081632020c050203010e050e93020300000e8d020100000e812000050601e90100050601e30100050601df0100050601dd0100050601c30100050601bf020100000dbd02090401010c0d4103041729090c050dbb02031a00430101000100
      (by decide) ⟨785, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_01Block75 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1481,1,false⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_01Block72 (.cons fangEightIntervalAt1321component_01Block73 (.nil)))
      27 323 0xfe70200050601df0100050601db0100051d01d5020d010b1b160e0c18181020010c050fd31200052901c90100050601b50100052301a10202020211420902020101011816020c06060112050f9f020300000f93020100000f812400050601f70100050601f10100050601e9020100000edd020109002e01010601c3010fe502000bcb2ab7098620c19b9784db13c0dd8de99d08eef091f5d306c09f84cddf02faa5b0d1f101e2fce9fdf776f292f8e93685abc2c720b6b3db910ae7bbf3db09b9cf8fa908b6f7f68903939aafe302e7d2d28301f1f69cd5019a9190ef50d289c724d3ed8915ff8e9f0bc2cac106c4ff95039294a9018686e377c98368c5e122eccb22e6c914f4ad09c0c3069ad50395c101d8dd71c339f71efb230bcb0bc90aa90983038101e701a5694d372321150f0b07050301130fe4010201bd00050101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_01Block76 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,false⟩,⟨1481,1,false⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_01Block75 (.cons fangEightIntervalAt1321component_01Block74 (.nil)))
      27 166 0xfe70200050601df0100055501dd022a26181810081305060b07010c050fdb1200051901d50204062609022c02011916020b0d010e050fd31400051f01cb02460111080f09180d0801010118180a030406010114050fc91a00052101b50100052101a102110730091107110f091d0b040201010110050f9f020300000f95020100000f812200050601f90100050601f30100050601e9020100000edd02010900350101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_01Block77 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1471,1,true⟩],1583,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 2823 0x72a20100e01040401160c0b1b010e0f000718c3010ed502000caf2b91098614d78baebfef09b39cb885e106f2aeba95a5039189bdaccb01f0d2beb4ad7e86d1b9f339a5f6bd9d22b0adbeab0bbae4bfb90a82bbc9b308ffd8b29503abbec39102fff2e6870280bf8ed755000501b3014ce3e19b26eeb4d314f8a6930afbfbcd05c6d0d514000501b3018e909176cd972599af22c8bf16a8e90f000701b301b0ed02000501b3013deb1efb210caf07001a01b301d4010006049f01bd2b9f098614eebff8befd09bdeec2b3f306fa95a894ff0394cfc0e6d101f2e2f3d7977f95aaa7c939e6e4d7e722d7a2e7f10bc7e0f7fb0a8de7ae890989f091cf03afa2ba830383a5b0c50282e1bcb550000601b601bad6c1279ab3e9159080a90b88b0f705ccf58f13000601b601b18376cd9725c3bd22c8bf16c28b0e000701b601b4d702000601b601b11efb210cbd06001a01b601c101000504a001bd02000cc12ba3098614f5988dd18109c0f3d7d3af06fcb2d9f0ab0395d19d9be501f3b0deaaa37fbe8cebbd39f9a8dfb322e2b286850bcbbbacd70a918693fd098ce4d1bb03b0acdbff0384a1c5e90283b4b79954000601b601d3c19527a6fcdd1596e39d0b8bf78305cedafb13000501b6018fdeff76cd9725cfc122c8bf16c9a70f000701b601b5e302000601b601c51efb210cc106001a01b601bc01000504a101b502000cc72ba9098614ff9cadac8709c5bbb7c2c906ffdee4b9ad039793e7ebc301f4a5bea6f57ffba0d1ab3a958eeae522f388f3a30bd182fbe10a95f4aceb099193b19d03b1fc8ef90385dbe5df0284b0efaf54000501b4014df8e19327b9ea8b15a0f7cb0b91a09505d1b3dd14000601b401a3f976cd9725e1c722c8bf16d4910e000801b401b501000601b401e31efb210cc706001a01b401b401000609ea01c92bab09861582c8b7f58909c6fe8292a70780edbda7830397d4d6868d01f4ccb3d0bb01808fd1f3a53a9eb0eecb22f8d0c2ad0bd2f0968f0a97c3dfe50992cdd19303b2c19ff7038699f0b10284daace151000601b7018596bd27c08ec515a4a9850b93839b05d2a6d313000601b701baf776cd9725e7c922c8bf16d7df0e000701b701b7fb02000501b7013eed1efb210cc907001a01b701b1010100000ead02000ccd2baf09861589a0cd878d09ca8397b1e307838aef82af0398d6b2bba101f59a9ea3c70180b8b4b7993ab0f4f6972383dfe0c10bd6cacaeb0a9ae2c5d90995c290ff03b3cbc1f303879685d50285ada7c55b000601b7019e819127ccd7b915ab8bf90b96c9a705d48cbf13000501b70190e8f376cd9725f3cd22c8bf16defb0f000701b701b98702000601b701811efb210ccd06001a01b701ac01000501b701a502000cd32bb509861593a4ece29309cecaf7a0fd0786b6f9cbb1039a98fd8aff01f68efea0990180f5c89d873accdb81c92394b6cddf0bdc9299f50a9fd0dec70999f0f0e103b59af4ed0388d0a5cb0286a9dfdb55000601b101c3a18f27dfc4e715b5a0a70b9bf2b905d6e5a113000601b101aded76cd972685d322c8bf16e9e50e000701b101bad902000601b1019f1efb210cd306001a01b101a401000501b101a302000cd52bb7098609d08dc1f0db0787c5d2b987039ad9eba5c901f6b5f3c9df018189f9bf813ad5fd85af2399fe9ce90bddffb4a30aa1a091c1099bab90d703b5e085eb03898eb09d0286d39d8d4f000601b101cfd6b927e5e9a115b8d1e10b9dd5bf05d7d89713000501b10191c4eb76cd97268bd522c8bf16edb30f000701b101bb9f02000601b101a91efb200cd506001a01b101a201000501b1019b02000cdb2bbd098609d4d5a1dff5078af1dd8289039c9cb5f5a701f7aad3c6b10181c78da4ef3af1e390e123aad58a870be3c783ad0aa68eaaaf099fd9f0b903b7afb8e5038ac8d0930287cfd5a34f000501b1014ef4f6b727f8d6cf15c2e68f0ba2fed105dab0f914000601b10189e576cd97269ddb22c8bf16f89d0e000701b101bcf102000601b101c71efb200cdb06001a01b1019a010200000e8f02000ce52bc7098609dca296eecb0790bb99a6b7039ee0dcfa9901f8ed9e968f0182ad83ced13ba08da3df23c6bb95b90bece987930aae9ba99109a6fd908703ba898ddb038cff85ad02899f889d55000501b5014fb3818928988cf115d3ddb10babedef05deefc714000501b50192fcdb76cd9726bbe522c8bf178aa30f000701b501bfcf02000501b5013ff922bd200ce507001901b5010e8e01020000010700810df702000cf92bdb098609ebbc818bf7079bce91ef9303a3e9ab83fd01fbf2b3b5cb0183f8f0a2953bfce1c9db23fe87ac9d0bffad8edf0abeb5a6d509b5c3cfa303bfbcb7c70391ebefe1028cbdee915a000601a801af96ad28d6f9b515f5cbf50bbdccab05e7ece313000501a80194e2c776cd9726f7f922c8bf17aeaf0f000701a801c58b02000601a801dd22bd200cf906001a01a801f601000508ff010cff2be10986079efa9cb89503a5abf5d3db01fce793b29d0184b68488833c98c7d58d248ede99bb0c84f4dde90ac3a3bfc309b9f2af8503c18beac10393a68fd7028dbaa6a746000601a801d4b6ab28e9e6e315ffe0a30bc2f5bd05eac5c513000601a801a7c176cd972789ff22c8bf17b9990e000701a801c6dd02000501a80140fb22bd1f0cff07001a01a801ef01010000000d832be5098607a197ce93c103a6add288ef01fdb4fe85a90184dee6cbf73cab8bdcd92499edb7cf0c88cf92c50ac6c2a5b709bce6eef103c2968cbd0394a2a4fb028e8da18b4c000601ab01eda0ff28f6afd71686c3970bc6bbc905ecabb113000601ab01d5bd76cd9727968322c8bf17c0b50e000701ab01c7e902000601ab018f22bd1f0d8306001a01ab01eb010100000de902000d852be7098607a2a6a7819703a6eec0a3b901fddbf3aeef0184f397edf13cb4ade0bf249fb586d90c8abcacf30ac891d8b109bea18ee703c2db9dbb0394e0afcd028eb6debd0198f1bed350f9d6a928fcd4911689f4d10bc89ecf05ed9ea768000501a40195ecbb76cd97279c8522c8bf17c4830f000701a401c8af02000501a401419922bd1f0d8507001a01a401e801000501a401cf02000d9d2bff098603acf8eae2b10281aef3a1b70186e7e785a93da3c68e8724e290bbd10ca0dae99b0adbcabbe909cfdc8def03c998e9a3039ac9afa50292a8bf957cd89cdb47000501a40198898303000901a401aac1b903000601a40180a377acd727e49d22c8bf17efab0e000701a401cef702000601a4019122bd1e0d9d06001a01a401ce01000501a401cb02000da12c83098603adfac797c50281fcddf4c3018790c9c99d3db68a95d324ed9fd9e50ca4b59df70adee9a1dd09d2d0cddb03caa38b9f039bc5c4c90292fbb9f97cfdf7b747000501a401a3f5ff03000a01a4018fed02000601a401ae9f77d0e327f0a122c8bf17f6c70e000801a4018301000601a401a522bd1e0da106001a01a401ca01000501a401c902000da32c85098603aebbb5b28f0282a3d39e890187a4faeb973dbfac99b924f2e7a8ef0ca6a2b8a50ae0b8d4d709d48aedd103cae89c9d039c83cf9b0293a4f7ab7d90e4e5470005019801a9ecbd030009019801acf78703000501980198c59d77e2e927f6a322c8bf17fa950f0007019801d0c9020006019801af22bd1e0da306001a019801c8010200000dbf02000dad2c8f098601888af194f93dedd6acb7258ecdb4a10cafc4bc8b0ae8c5d3b909dbae8d9f03cdc1f193039eba84b50294f4aaa57def87cb47acb6eb27c7bcf313bad4e30a98d0fd05b0fb8902e3e7c50199b89378bd872894ad22c8bf188c9b0da6ed06f4f303d3a701f1ab7eb542e122bd1c0dad0bbf0aa90983038101e701a5694d372321150f0b07050301130dbe0102019b003f0101000100
      (by decide) ⟨791, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_01Block78 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1471,1,true⟩],1481,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_01Block77 (.nil))
      31 2762 0xbc92aab0986209fc5a0ac8f13acc393b48908e5d8daa3a706b9c186bc8302f79dc8e18d01e191deedbb75f780f6a535cdaefbcb2094e8fdad0adca2ff8f09afeaa2e508b5bdd693038ff8e0f702e794c7b101effbd3e10199f6c3954ffec6cb24adf1c515e8aac30bb6d39d06c3eed7038ef3e50184fbf777b4b168b3db22e6c922c8bf14f0df09bef1069ad50394fb0191000601e801ed1efb230bc906001a01e801fb01010000020118201f040102012c0201010d010c100000000e0104052d030b2d2303020c0c010e28000a1680010bcb2aad098620a58edcd0bd13afef9dfd8b08e79ba4f38506bacfdfa9d902f7deb6fbd701e1b8d49781768bb2989f35d6d0ffb1209ab0ccb70ade9099bd09b1b9d5df08b6f7f6890390bdf1f502e7d2d28301f0a59193019a9190ef508cb0b124b495ff15ec8d990bb8d08706c4ff95038fb8df018592f577c98368c5e122eccb22c8bf14f4ad09c0c3069ad50395c10190000501bf0139f71efb230bcb07001a01bf01f70100050ac401f102000bcf2ab1098620b0a1d5999913b6c7b38f8f08eaa0ba92c106bced91858502f8e093b0eb01e286beea8d76b494dc9335e99586fd20a5bfeacb0ae1eace9909b4d8bbd308b9ecb5f50391c893f102e8cee7a701f0f88bf7019ac6aca350a883fd24c0def315f3d2c50bbcc9db06c7a0910390c2d30185c0f177f2a768e9ed22f8cf22c8bf14fbc909c3e7069ad50396cd0193000601d7018b1efb230bcf06001a01d701f0010200000904110843041b160d040202020201011016000712eb010fed02000bd12ab3098620b5eb91bdc713b9f3bdd89108ebe384e29f06bdfbe9f2db02f9a181cbb501e2adb493d376c8c5fe8d35f2b78ae320ab87b9d50ae3d7e8c709b6a7eecd08bba6d5eb03928da4ef02e98cf1f901f1a1c9a9019ae0f9fd50b5ede324c783ad15f7b59b0bbec6c506c8b0cf039187cd0185d7ef7886f968fbf322fed122c8bf14ff9709c5b9069ad50397930194000601bc01951efb230bd106001a01bc01ec01000605f501d52ab7098620c0fe8a86a313c0cbd2ea9508eee89a81db06c0999bce8702faa2de80c901e2fb9ee6df76f1a8c2813684fb92af20b696d7e90ae7b29da309b9c6d4c108be9b95d7039397c6eb02ea89879d01f1f4c48d019b9695b150d1c1af24d3cca115fefac70bc2c09906cad1cb039291c1018685eb78b09d699fff238ad522c8bf1586b309c8dd069ad503989f018f000601c301a91efb230bd506001a01c301e50100080bcb010fdb02000bdb2abd098620d1dabef3ad13cacff2c59b08f3aff9f0f506c3c5a6978902fbe5a8d0a701e3effee3b177aebca7ef36a0e19de120c6edc5870aecf9ecad09beb4edaf08c2c9f5b90394e6f9e502ebc3a79301f2f0fca3019be5febf50fafee124e6b9cf168aa2c90bc8b6d706ce83850393e0af0186cae578ee9369d691239cdb22c8bf15919d09cdd3069ad50399f10194000501bb013ac71efb230bdb07001a01bb01da01000501bb01c502000be72ac9098620f393a8cdc113ded8b1fba708fcbfb9cfa906ca9dbba98d02feeabdefe301e5d9bedcd578a8e3f3cb36d8adb4c520e89b9fc30af8898ac109c8919f8b08cba7b4fd039885dfd902eeb7e6ff01f4e9eccf6fa4bd8149a4e1b3258c94ab13feb1eb0abc8df505a6a7bd72000501bb0187d4d96ac2b523c0e722c8bf15a6f109d7bf069ad5039d9518000601bb01831efb220be706001a01bb01c401000504aa01b102000bf32ad509862194cc92a7d513f2e0f1b1b30985cef9addd06d0f5d0bb910381efd38f9f01e7c2fed5f979a38bbfa7378ff9cba92189c8f9ff0b8398a8d509d1edd0e708d484f4c1039ba4c5cd02f1aca6eb01f6e2dcfb7095cd9549efa1af25b1ef871492dac70ac6e09905abd98172000501b90188decd6baed923e4f322c8bf15bcc509e1ab069ad503a0b918000601b901bf1efb220bf306001a01b901b00100050bb2010bfb2add098621aaf283b98d1480919bd5bb098bd9a3ecd506d5b0b3f1e90383f38bf9c701e8ded3fc9179f4d0c78f37b581dac1219fe7b6a70b8acd928d09d8ab9ccf08d9edf499039db989c502f3a4d1b301f888d2c357000601b601a0f6d725cb80ef14a0a0af0acdecb105afa4d913000501b60189bac56bf6f123fcfb22c8bf15cafd09e7f3069ad503a2d118000501b6013be71efb220bfb07001a01b601a3010100000f9102000c872ae90986149499db8bc70994e8e3cb8906dc88c983ed0386f8a1998301eac893f5b57aeef892eb37eccdf1a521c19590e30b95dcb0a109e287ceab08e2cbb3dd03a0d7efb902f699919f01fa81c2ef5a000501b6014aebb6d325f0dbcb14b4c98b0ad8bed505b4d69d14000501b6018ac4b96ce39524a18722c8bf15e0d109f1df069ad503a5f518000601b601a31efb210c8706001a01b6019001000501b6018702000c8d2aef0986149e9dfae6cd0999b0c3baa306dfb4d3ccef0388baebe8e101ebbcf3f2877bac8bf8d93888b3fcd721d1ebfe810b9ba3ffab09e6f5e79908e6fa93bf03a2a7a2b302f7d3b19501fafdfb8554000601b60190d6d12683c8f914beddb90adde7e705b7aeff13000601b60189b36d99a724b38d22c8bf15ebbb09f6d5069ad503a7c717000601b601c11efb210c8d06001a01b60186010200000f8102000c912af3098614a4f68ff8d1099cb5d8d9df06e1d285a89b0389bcc89df501ec8adec5937bd4eebccd389af884a321dcfb9c950b9efeb48709ea94cd8d08e9eed3ab03a3b1c4af02f8cfc6b901fbd0f5e95a000601b701a9c1a5269091ed14c5c0ad0ae1adf305b994eb13000601b701b7af6dbdb324bf9122c8bf15f2d709f9f9069ad503a8d317000601b701d51efb210c9106001901b7010f80010204000801b701972af9098614aefaafd3d709a0fdb8c8f906e4fe8ff19d038aff92edd301ecffbec1e57c9282a2bb38b6de8fd521edd289b30ba4c6839109ef82e5fb08ee9db38d03a580f7a902fa89e6af01fccdadff50000501b7014bcee1a326a2ff9b14cfd4db0ae6d78505bbedcd14000501b7018bfca96df3c524d19722c8bf15fdc109feef069ad503aaa518000501b7013cf31efb210c9707001a01b701f70101000001070081000c9f2b81098614bcaad9f7df09a787e387f106e9b8f3a7f5038d82cbd7fb01ee9b93e7fd7ce3c7aaa338dbe69eed2283f0c5db0babfaecc909f5c0b1e308f486b2e503a795bba102fc8290f701fdf3a3c75b000601b30180b6cb26bc918314dd9ac30aede39d05bfb9a513000502e9018cd8a16ebbdd24e99f22c8bf168bf90a85b7069ad503acbd18000601b3019b1efb210c9f06001a01b301eb01010000000ca32b85098614c382ef89e309aa8cf8a7ad06ebd6a583a1038e84a88d8f01eee8febb897d8ca9ee9738eeaaa6b9228effe3ef0bafd5a1a509f8df97d708f6faf2d103a89fdd9d02fcfea69b01fec69eab57000601b60199a19f26c8d9f714e3fdb70af1a9a905c19f9102fbffd1018d869d76cd9724f5a322c8bf16939527000701b601adc901d8dd71c33daf1efb210ca30e001a01b601e5010100000edb02000cab2b8d098614d0b399adeb09b097a2e6a506f09188b9f9039087e0f7b701f084d3e1a17dddeef5ff3993b2b5d122a59ea0970bb78a8add09ff9ce3bf08fce3f2a903aab4a19502fef6d0e301ffec93f30198f1bed34ccaf6c726e1ebdf14f1c39f0af8b5c105c4eae902e3e7c5018de29576cd97258dab22c8bf16a1cd0da6ed06f4f303afe101f1ab7eb53dd71efb210cab0bbf0aa90983038101e701a5694d372321150f0b07050301130eda010201b9003d0101000100
      (by decide) ⟨740, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_01Block79 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1471,2,true⟩],1579,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 137 0xedd0200051d01d7021516212907151801011009010c050ed5020300000ec31800050601bd0100050601b50100050601b30100050601ad0100050601a70100050601a301000506019d020100000e8f0700050601f70100050601f10100050601ed0100050601eb0100050601d10100050601cb0100050601c9020100000dbf02010900430101000100
      (by decide) ⟨789, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1321component_01Block80 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,2,true⟩,⟨1471,1,true⟩],1579,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 162 0xedd0200052301d7021504072d0d0c0f040202031811070c07020412050ed5020300000ec31e00050601bf0100050601b70100050601b30100050601af0100050601a70100050601a301000506019d020100000e910700051f01f90213042314280318120713010103010e050df7020300000df11a00050601ed0100050601eb0100050601d10100050601cd0100050601cb020100000dbf02010900430101000100
      (by decide) ⟨789, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_01Block81 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1471,1,false⟩],1473,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_01Block78 (.cons fangEightIntervalAt1321component_01Block79 (.nil)))
      31 150 0xffd0200051e01f9020a181104010215573a021e070406010110050200000ff31900051d01ef02120501011b07110c242226010c050fed1200051f01e70100051f01dd0222020605252d1b1601010c0903010e050fdb020300000fc71a00050601b30100050601a5010005060191010005060189020100000f830700050601f90100050601ed020100000ee7020109003f0101000100
      (by decide) ⟨736, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_01Block82 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,false⟩,⟨1471,1,false⟩],1473,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_01Block81 (.cons fangEightIntervalAt1321component_01Block80 (.nil)))
      31 154 0xffd0200051e01fb02010504050a080817771a062a0909050210050200000ff31900052101ef021504050218100503160218180d0b0d0c10050fed1600051f01e70100051f01dd0211043102111804032602081204030e050fdb020300000fc71a00050601b30100050601a5010005060193010005060189020100000f830700050601f90100050601ed020100000ee7020109003d0101000100
      (by decide) ⟨736, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_01Block83 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,false⟩],1461,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_01Block82 (.cons fangEightIntervalAt1321component_01Block76 (.cons fangEightIntervalAt1321component_01Block70 (.cons fangEightIntervalAt1321component_01Block64 (.cons fangEightIntervalAt1321component_01Block58 (.cons fangEightIntervalAt1321component_01Block52 (.cons fangEightIntervalAt1321component_01Block51 (.cons fangEightIntervalAt1321component_01Block50 (.nil)))))))))
      31 100 0xfb5020100000fa102130718161a0e07010131100106020e050f9f020300000f8d020d041f070f022c0201190f01080a0b0410050f8b020300000eff3c00050601ed0100050601e50100050601df0100050601d5020100000ecb020109003b0101000100
      (by decide) ⟨730, rfl⟩ (by decide +kernel)
end

theorem fangEightIntervalAt1321component_01_closed : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,false⟩],1461,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  fangEightIntervalAt1321component_01Block83

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
  change rawFangClosedBelow [(3, 1, true), (5, 1, true), (7, 1, true), (11, 1, true), (1321, 1, false)] 1461 3 (10 ^ 21)
  exact box_closedBelow_iff_raw.mp fangEightIntervalAt1321component_01_closed
