import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
  private theorem rankEightThirdlatecomponent_95Block0 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨17,4,true⟩,⟨37,1,false⟩,⟨61,1,false⟩],75,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      17 184 0x62901051b010d2501690201000400050c01082101020300800203020308000e4901610201000000000303070a000701810107005bddab659ba766e5d101b18fa169faa501b2d9cb6bc4cf01b4a3f5083ea80781030200890103008100002c00125f01138889d3b59f11a1c3ffb1dd14bfd8aaadb10ad5c8ffe1a505e0c1aabb9f0df3ddaadcf908fed5d5b6f31191f1d5d8cd08118303b8030200893900050c010100810303060003030600010700810f00110101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block1 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨17,4,true⟩,⟨37,1,false⟩,⟨59,1,false⟩,⟨61,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 151 0x6390105ab022005019b3769203d083860150c0c050200000303000003a5020801d83d2c52121010012d420117090e0503a302033100063201000000030008550101cd0200064901028a3601934c010c0b7e220403020c0f000c20010203008003030807000a1001060081000000000700091701c302010000018902010000030305000f00070e01010300810303080700060101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block2 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨17,4,true⟩,⟨37,1,false⟩,⟨59,1,false⟩],63,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      19 373 0x20302000801c10101d0f4d3f57ac5988f01a5ef9fec4fe4b7da7b8ebfb701d59abae12896efc101aab9daac01d5e3e2897fb4a6a355c1c0ea01d7bfd8812abc8ce101c9b7efd21cb4a4b201acdef7cc01d888ffa9019eb2bbc90181d9c3c34882ffe373ad87c0155881078a0302008968000802900142839cca2cc8f8be3ee98ea938b4f1e74ad587d23f8dddb905938dd74af9d6e210ff878047dfc8c134c2f2fb1f88ceef31a8e4da2af4c8983d94de8327dab9f7104cf706f20302008902030600024e000501bb01072d010203008004000c260100006702095d38142901d118390453540d0c050200000303180006430105060103030307000383dbfce702ddf7b8a307dae9b6cd07ce9d9fe102c4df8acb0515bd048e0302008966a8ef0140b707900303008900000303053800154f0165a1b3beeb059d8ba58feb04e9ddd2b5a1048382ad808d03cfd4daa5c30511cd03bf030200892600050c010100810303060003030600010300810f001b0101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block3 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨17,4,true⟩,⟨37,1,false⟩,⟨59,1,false⟩,⟨61,1,false⟩],63,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_95Block1 (.nil))
      20 276 0x20302000a370102b102000c4d0101a70201000055020100000b00067a010526010722010501000504010201000516010001000a19017d01000a190101a302010000020300800000000071020100000303070003030303070001fb96ecdd0496f4a6b903a0858fd701b2a6e2933bb7cbb1051be804d703020089020301b5018600824600062e011197c2d6a8a97caaadb8cfb505dd969ce2e301b1f3e2e9e2fb3ba6cbcdf6a90509f302e50302008903030500000003033fa8adb252dce5be158db9e6249d8f8d5cb781c447f1f2fc1ee7d5ec0aa2c7a40801faaa0e865600062c0155de969b3689ffc25cd4f8cf3d80e1f632ba85833fa8adb234e1d0bf158db9e6080dd8a62597030200892a00210101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block4 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨17,4,true⟩,⟨37,1,false⟩],55,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_95Block0 (.cons rankEightThirdlatecomponent_95Block2 (.cons rankEightThirdlatecomponent_95Block3 (.nil))))
      15 293 0x20304000801bd010194edfff444ef808b72a99be72d9fd3cd5ad9efa960a1ef98018ddc8af448d2c2da768cdeb6268ddecd2f9ed8fc01b7cdac900cd9f4ef26e2e0b2549cfc8e019ffdffd201cdb89bae049dfca57db99bc5018ccccfb901ba86eb9515559006fb0302008903030667000501b20126efebd210efd7ed09c4fbf61b8a828b13dfa69416a7c4900efce89920c1eeae199792b70396fed237e6919121e5fdac1abba1b52c80a7ca24d5cbd30ed5b7ee104ab406e30302008902030600024e000d61010203020008490101a1cd9e9b01c7bb8ba129f6cad44fe4b7da018acdca8a62dbae9d0641dd06af02ec03030089032700051f0105001adc848e38b4f1e70236d705fa02e603030089020305000203050003030620001a0101000100
      (by decide) ⟨27, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block5 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨17,4,true⟩,⟨37,1,false⟩,⟨47,1,false⟩],81,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 252 0x5aac1f7ceeb0388cefccfc701e3c0d2c4f904d686fff08d03b0f8d5e5bf05168d03f52300092b0189d599f5c305e7e3d3f89f059bf9bbc6a10484a58ae2a503b8baf2b0a70511d103d3220007300107770102cd9bfaf1cb0886a990d9f76f89a8fb9902d7b8b09dfd03cbcff3efaf050cf2039c030200890303060005f7dc949b05c3eabbe701fd9edc8905a9f1cfcd01e3a5efef0513c204850302008945fd99a163cdc6eb2199ecf9033ac706ff5d00063e010203030305050009380103030303060001f6d8800293f9d401b5c3d1019af79e02a2cabe3cc19b01c494bb0287fe8b0834b206e60302008900000000010400813600190101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block6 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨17,4,true⟩,⟨37,1,false⟩,⟨47,1,false⟩,⟨61,1,false⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 195 0xa1401028502000a1401020300800000000001d702010c00080196010303070005b2f3e102a88d8501e6a6cb62d9d720f39d0522f5059f030200891f00080801020303030505000550010d9fc1ba21bcb2e424ebf0ab29ab97df2bcaebb92cdad5a62efaa980308a92ed0802ba9e0fdf0302008900002bbbd18824ebf0ab021197d829d4030300893e000f010105190100006902010000010300810b00051301070f010000610201000000080005040103030700010500810203070b000e0101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block7 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨17,4,true⟩,⟨37,1,false⟩,⟨47,1,false⟩,⟨61,1,false⟩],73,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_95Block6 (.nil))
      15 115 0x510010504010203070300086d010763010c9d040100000303020300800000000008e9020000020308e80402000003030303052200063a01a70201000077020108001101010b1501030308000000010700810000000d0008190102030303050003030509000508015702010300070101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_95Block8 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨17,4,true⟩,⟨37,1,false⟩,⟨47,1,false⟩],63,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_95Block5 (.nil))
      19 341 0x20302000801be0129a597a962cb99b701bde78b90368fcce40191abbebd01afc9da9932b7f8f501838e8dc605fcaca23fa2aeb058f799a601929d9bb4158bba900192fee3c515ed82a165e1cee101c0fdc0ba4f9384af21f5efcb0188b986bd0ba7a599156ebd07f80302008903660005550106000d94b1910487faf60183e8ed34fdbdf231f9abe90eae96d50baa84cc3fa3d9d13c9fc7c8339391ad36cac5a22dbe8f872ab9fcfe1298ecb60f94daad0688a4921060c907dc030200890203060002030600030300560006170105010108190101b302010000020300800000000079020100000303070003030303070002f3e0ff930ca7dcbf03d2f9fcb102db91c69506a1e3e687051afa04ce030200897db99d0150f007fe030300890000024d00072a0103be8ec00486f398048fffe304d8e4bb04e1f18604fd96e70601f2d20deb0303008903030303052700220101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block9 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨17,4,true⟩,⟨37,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 140 0x301000518010c060103030703000b6201085a01020345e0e4c039d8afc217a0a1c009e1bed533d4958348cdc09a119c87812695b2980802c4f210810302008900003a90d3e017a0a1c00211e2a12aae030300894000103f01030302030303050000005702010d00050c01070801000100050401030307000101008102030700010400811000110101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block10 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨17,4,true⟩,⟨37,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩],61,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_95Block9 (.nil))
      15 151 0x200050101030080000001d7070007019001061401cb01000614010c01800101870201000002030800072b0107430103030200051501070101050401030100050a0103030503000504010203070300070c0154d10200060c010000020316fb04070005100108230102e102000611010303010600810000000075020100000303060003030516000508015b02010300110101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block11 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,4,true⟩,⟨37,1,false⟩,⟨47,1,false⟩],53,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      17 103 0x22efb9c3010db59d1c91030300890e000649010601000b4a0106010007420106330101070081040006110101030081030308000303080b000d4a014d0201030006130106000303050500141c010104008104000e140103030303070003030709000c0101000100
      (by decide) ⟨26, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block12 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨17,4,true⟩,⟨37,1,false⟩],49,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_95Block4 (.nil))
      19 224 0xdf9abbb1097fba710f7c0cb05d2c0990401bd8209be160005018001a3b6e906ee9e820de9cc9404cdeedc0401a6b909aa0302008909b8bb9e0392e98a0ccb8fec049985a404018f8008f40302008901ad92f10bfec8b90fc4afd10596e59b040183a008d30302008904efccba07b2a59d089dedbe0ea491a80475fa08c4030200890880f38602d5d1820cb6dd9409f4d5bb0467df089903020089030301dca3b1b049b6bb9001f3d8fcca031aa204bb02b303020089019a001601010e1c0127c1c1af010aab8e198e0303008900000011000504010303050300060101000100
      (by decide) ⟨24, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block13 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,4,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨59,1,false⟩,⟨61,1,false⟩],63,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 94 0x300053b01111d0104010014270107060101060081040007350107008103000f46010834015502010004000504010303060000005302010000000c00060e0104008100040005040103030800010300810303080b000f0101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block14 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,4,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨59,1,false⟩],61,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_95Block13 (.nil))
      15 56 0x3030200072c01051401010400810000010700810a000810010801000d2001030307030007080106010005040103030703000c0101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block15 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨17,4,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨79,1,false⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 317 0x71e01e101000d1e01b30100071e01070c0102910201000006000914019d0201030008029c010203008000000000018902010c00060288010cab84d2f70bcda7c9b312ed83f3fd1592d395f50b9eb984d106a4abfbff12be95af9b0dc488a6c9081dbb04e92d000501930103039fa6e51cf9fdff17cb8d990358b308ad0302008916000628010ec4f6e304869ba409f889b006b8c09b0caaaea70501cea30ce11a00063401030302000601850119e88e9b42d3c5eb298489f627a694c75789a1d30dd6d8d23db9e5de55abaca40802899b0ebb26000647011bdd8e96e518f4df8291099f84dcf708a6f580db1784bfc9d905329606a50302008902f7a182cb07b8fdb6d00acda9f0c702bdd4bcf005d280f6e7050ec0bf26a30302008945000e0101060b01000059020100000008000504010303070300060101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_95Block16 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨17,4,true⟩,⟨37,1,false⟩,⟨43,1,false⟩],73,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_95Block15 (.nil))
      23 540 0x3dff7f337eb92a916b2acdd3bd796b11a9eb0e50ab0cd9c3592cd9d0e9cd1a438fed1a520ef868e44c2ddbd2cb392a60afaacda309f96ae0ee6b0e242f1cb981069c7088903020089020306000203060008a3dcca8ec30ea6d7f0b6fb0ce5ff8690990ae588cddcc109e4cdb1c2d509a4afe3b5df08a3f4c79bf307e3d6f98efd081894048c018600083d010df2ac8aaae70181c9e3eddb1094e3fa8eb507c4b1d9e4a90bef98c2cfb105b1cbfe84e709dcb2e6efef039ee6a2a5a50813a303e93500090288019dccb3a3ff43c5a8a1db04fcb4b98f8d16c1e2e0c904cfb0f3cdfb050fcb03c02000083c0103decc8eeab301cd8eaaf6df08d4d6e284f51289b7abc2bd44afb8fcf502f1c7cbaca707cbf7f08b8b09f99082babd080e8c03af34000801a30115b082fdff15bda7e8fb1aa4d9b2950dc4c38bcd0794b7f8a912abf4d4e70bfbe9c1c31793a69e810815aa049c0302008939ee9e9d5fc8c8bf6c91abf503408007a80302440006120108eed3e3010195ab0b960a00062a0106018d0104b1cff404d29dec04d6a7cb04f6f5c304faffa205879cbf0601c0810cd5030300892200056901defcfb97ef4aa9d3dda518e39bf4b7030bef03961400064801060001aa879601c8c6cd42ecef0339a2078e03030089030318000c3e0106cdabfec108eab8b1850999fab9bb09f8fecaa70aa8c0d2dd0510b1048403020089030300002600050801030100060801010400810400270101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block17 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨17,4,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨61,1,false⟩],83,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 105 0x61c0101830201040006280100010007260101030081040008300163020103000919010627010800010400810600050101060401051901082f016b020100000006000504010203070003031682df9f179c9ab307dede91030886b61cc1030300891c000f0101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block18 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨17,4,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨61,1,false⟩,⟨79,1,false⟩],103,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 94 0x303030304001301010a5c01050e01050100064a010746018b020100000500082e016f0201030008160163182f1c3017090601dd070c010c0e000b260103030303080500060a010700810300060d01010600810303080700100101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block19 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨17,4,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨61,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_95Block17 (.cons rankEightThirdlatecomponent_95Block18 (.nil)))
      16 307 0x4000701010301000c02bc0105b1020e01ba76026a0f0d1402030a05020000000067020118000a029801048b021c5d1a0c186802ce032d010a0504890203140006140100000200091401ef0100081401030302030080000000000291020100000303070002cfaef39d0af583b0d16fe4fbdf0aaac088e70f87edcfab25a1d3f50582cf9ab907b1a5fddb081eac05be0302008902031682df9f4900082501035b8609c0050006260106280105c798ec06dfb9f201ed88a407abcab502b998e705028b920ec21a00063401030300000000030349a6b6943b9ae40f000540012af5e6fe3494fc8f0892bef411b1d48546d3a6b10802d7bc10bb1a00062c013fabc8b31ad8ada919ab83ae55fbf7eb49e099bd49a6b6943d8ad7e618b7bcdc0812e4a82bc7030200892a00170101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block20 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨17,4,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨59,1,false⟩],83,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 87 0x18d0201f7243d53290c01c0180507050601010e050216001620010c4501020300800303060700050101060401060c0105040102030700030306fafd911ec698e50a97b2f70308a9ac1cff030300891c000f0101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block21 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨17,4,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨59,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 104 0x63f0100800200086d0108cf020300052e01ce04020300064501082c010524019f020c02a202aa274f020c330805020f00081f010801000b0f01010600810400080101050a010303030308050005110171020100040005040103030600000000006d020100000d00
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block22 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨17,4,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨59,1,false⟩],63,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_95Block21 (.cons rankEightThirdlatecomponent_95Block20 (.nil)))
      21 331 0x20302000743010501d7010000000300060e01c5020100000500090190018502454801ce1512624e250c010a050210000842010701000601a40105040102010005300105dd0202412e1a731b0f3701b30a02010c0505d7020316000512010901ef0103c9020100000303070900056601070003efb797cb0a97b2f70390fdadc903db88b1dd019eadbb9f051fb005ca03020089020301cc01a00082030306002f000569018bd9aea3d5c9060006018001018fb4b0d4c98b66fbc7d5d6ff52df93969df9050e8503aa18000a790103030303068bec888315dc95f89f18a9c7caf91be689e3f11dc4aaf0ad1eb3bbb6cb2091dcc3872180ed89a50802e38e10de0302008900000000018ae985bc9a02b4fdc390910d86a1b0afc90eb0b5ee83c007e888ccbd8c12aef3a6ffa50be6c685b8f10d90dac38ce8082a9005e2030200890303067600220101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block23 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨17,4,true⟩,⟨37,1,false⟩,⟨43,1,false⟩],61,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_95Block16 (.cons rankEightThirdlatecomponent_95Block19 (.nil)))
      16 206 0x2030200055f010734010b0101063d01010700810000010400810a000c0101050401030100052b01030320a7040500051001080e0101a7020100000303080006010105040102030703000b0183010203020306000203060001c489fd8701b79dd3c46aeaaa840190d8d6fb44a5adbb5ba3c1f90ef098b934dec5b001c0d8eeed01b3ecc5aa4d89f992409dcfcf01cc97f98c5598b58808e58bc819d8d38601a5d2fcc301d4a6b5820198e6d38001c7ba8bbf7b86e1ff1578e108a6030200890303060003030678000a0101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_95Block24 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨17,4,true⟩,⟨37,1,false⟩,⟨43,1,false⟩],53,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_95Block23 (.cons rankEightThirdlatecomponent_95Block22 (.nil)))
      19 107 0x3ebfbe101a3fecb0bfbc1d709e0f6fc04028c910b8f030200891a00076a01050e010624010a38010b1a01f7020103000524018001000518018001000a1c0102cb020006240103030200060601030300000400101d0101bf020100050005040103030603000f0101000100
      (by decide) ⟨26, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block25 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,4,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 107 0x303080300050a010a3f01010502000541010501000c4d01650100066401064f01080000000f231904441730195a4d181008010e13000501010d1201090c01030308000106008108000a0101061a015f020100000303030306000303060000005702011400050101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block26 : (⟨[⟨3,6,false⟩,⟨7,1,true⟩,⟨17,4,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨61,1,false⟩],127,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 58 0x501010301000f6d019f01000622010d590106008103000b4b019b0201030006160103030803000f1101030302002c010100018f020100000700
      (by decide) ⟨63, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block27 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,4,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩],63,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_95Block25 (.nil))
      18 111 0x30302000c4f010566010919016f010006550106530165020103000901010744010800010500810600084b014f020100000006000b0e01030306000303070700071b0101040081000000005b0201000003030600000000140005040103030700010400810303070b00180101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block28 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨17,4,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 83 0x303080004000808010539010601000c47016b02010000000600070801070000000005000504010303080300050a01030303030605000719010104008103030800010500810000010700811200130101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block29 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,4,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩],61,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_95Block28 (.nil))
      16 119 0x801010b5201af020b0329794320263034052e0101010e05021300061401055401062e01a90100084401052001ab0201030008100101a30200071401000303070400081601a70100061601008003030705000a1a019b020100000303030307000303060000001100080c01010700810400070101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block30 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨17,4,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 296 0x3d7ead6c503bce4f0b90496ced9970194a1d09301ee8bb8f1053be50aea030200892200075e0107480158f6afc1348184a61dd28feb618d848e5298b6bc4ade8fd33be9c28134af9b980802ae9612e00302280006160119bb9fe81dd28feb0216cbbc31cf030300891200050101082201d701000d2201b90100072201071e0100800000028d0201000002030c000601910101a10201000500050401030100050a010303060300050401020307000c84fb870ca1b8f30cafd7e90d8591ad0d93b0a30dafee8f0dbe8d8507249205ab0302008908debb851adbd0c113d081b3030ab9ad20be0303008900000ed9c7b50ffda8bf02bad0e706ecc89b09b48aaf0ad7ebb902a4988903c7f993068fbba707b39cb10a01c7970cc4030200890303067600120101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block31 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨17,4,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩],61,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_95Block30 (.nil))
      23 143 0x20010019501068f0200060181010a35010995020000030309940402000002030f00086c0102ab020100050005040103030703000650010504010203070000000600070101031e78700601d001f8281804040910472020011000000017000b1201dd02010000030307000a22010397020100000203030306000303060f0005090101cb02010400110101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_95Block32 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨17,4,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩],49,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_95Block29 (.cons rankEightThirdlatecomponent_95Block27 (.cons rankEightThirdlatecomponent_95Block26 (.cons rankEightThirdlatecomponent_95Block31 (.nil)))))
      17 108 0x60c010303060300070d0102030ad70405000552010637010080020009120107040107000303030306000303060000007f02011100051001062501070100060c010521010401000a21016501000c29010104008103030800010500810c001013015f020103000f0101000100
      (by decide) ⟨24, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block33 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨17,4,true⟩,⟨37,1,false⟩,⟨43,1,false⟩],45,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_95Block32 (.cons rankEightThirdlatecomponent_95Block24 (.cons rankEightThirdlatecomponent_95Block14 (.nil))))
      21 80 0x32ff9dc7010ed4fc1db4030300890e00060401060003030303070700071c01080100051c01072401050081030005010105040103030703000712010701000b1201010400810303060700140101000100
      (by decide) ⟨22, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block34 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,4,true⟩,⟨37,1,false⟩,⟨41,2,true⟩],53,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      18 188 0x28de3ee8101c6f8f0ad01a3c3b1c30313f0d8229f030300890303030301021118061e69092504051401b0160904020101011433000826010601000526010601000a5b016902010300053201800303060400060101080601010702000835014d02010300060c01061801060e010c1a0103030700030303030700010300810e000c3d01029a9ad2d1029fcc93c502a2a4f3ff030f9afb1ff6030300892bd3a1bb01e382a89b01acf199bd030d88df1eba0303008931000b0101000100
      (by decide) ⟨26, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block35 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨17,4,true⟩,⟨37,1,false⟩,⟨41,2,true⟩,⟨43,1,false⟩],45,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 185 0x400050101030100092e01bb020103000f010107200103030803001121010303030308000106008100000107008110000f0101087f0146e69bb945dcefe72d88a8f442c0ecf129eca5fe2bfcd8b713a891c428e0d5c1108c8ece0f82e2fc06b885ec05aeda9a35cebcae43f494ac2b9fcdb90292d7a432b2b9b82a96a1e731a98de6298cf69510b8afa21503f2e50eaf030200890195b39ac30290abb7c301bbfef3f5031ba3c62682030300897700070101000100
      (by decide) ⟨22, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block36 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨17,4,true⟩,⟨37,1,false⟩,⟨41,1,false⟩],43,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_95Block35 (.cons rankEightThirdlatecomponent_95Block34 (.nil)))
      29 852 0x884b3c6d7c6f104db96f3babcbd07bf8bb3f5a0cf0302ab765403030089268997e11bfff5ba23eda6a619e483ff21d1b4eb3999c7af0618fab324af0303008903e597ba31d8c3c228d899ed29c9f5cc20c9cbf739d7fd9930d7d3c431c9afa328c985ce0dc888cf109d9bec3e90c7f435909e9f35dc86892cdbdcb43681f9fe2d81d0a911dadfb51280d3aa3fce8bbd36cde1e81502ebc30cf803020089279ef5971f85e2c734ceea8406baaad71c83b29435879edc01dbfd921cbbe6ec3284eea929ebdbd93196efe028fddd903ec6e4cd07bd82821d8689bf10b2a5a025fbacdd14ecf6ef1de29a8d0cd3e49f229cebdc1502bbed0ca20302008942d1fb993ea697a224c692f831a2ebbd17c2e7931effe281059fddd711fcb69c4190daf93ce4f7821a86d7ca15daf3d344ef98b01cdfb88402ffb3da08d7c7ee37ebeccb47c7f8ea33c088d4439c94f329bc90c9150296910c8803020089048b8bc302a7d49401dbecaf45f1d78e45a5efa920c9ccb31ffde4ce1b9fa6a61ad3bec118f087920ad4cc9a08f194eb08a5ad861db7e6c31cebfede03c6eede02fb86f91b88c7af0197cfca19a5908018d9a89b1501eefb0bc1030200891cc09ac72281d6c33c93cdc432c68ab703e3d8b114bca3d52ece9ad62580d7c93f92ceca44d48ac627ebc19f2dacfd9b47bef49c10bdd6e42acfcde53df1b18f0f8eff89309189e114d0bb8535d2c5dd06f093d71501dba90b970302008916dd879e0c8de0f208c8d48e359496f531cf8a9130efecee2daae08a1181f9ea0dbced8602edc6da3fdbe688358cbfdc31c7b2f836fdd1e533b8c581159eccd811d9bff428e99ed5078a99c81e99f8a91ad4ebc51501c58e0b830302008947e1a6c134dbf7b346d6a08644c093900dc692dc2195838d338fabe030f99eea42f3c7bd2fee98af29abf1cd16a6c2bf28a0eb9226e7b7ee38e1e0c1268ade9c388586ef25dcb1b324ffd7e112d782a524d1aaf81501adae0acd0302008905d2000701010319bbb1eaf306d7a2fceb08bebba3d10182fbbab50c8cebf19d02ea93e19b0df484988304d1ac88810822b005ae0302008907988c97b509a1f490f509ce9ae59502ede2a2e70aa6e88dd5039a88f7870ad38ee1f503c6afcba70820be05a102ec030200896500101401010300810400230101050401030305000400
      (by decide) ⟨21, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block37 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨17,6,true⟩,⟨37,1,false⟩],43,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 864 0xbfebba308f0ecfd0bc6bdae08b8ef880b8ebfb906f287f50603b08d0db01e0005038401d9a9a60bd0d2b00aeed2c104ded3c903fcd3da05b5fed404d3fee50ae1a8c409ffa8d507d9a98801c6d4f70bbdfe810adbfe9206d1a9c205efa9d304cbff9a03e9ffab03c9aa8601c3ffde01a3aab941aaca15319604e157000503b701a0e3b405f1ca820a96a4b907e3fdec0c88d8a308e7bffb6ef1db0ad9f3e502e1a5c503b28c9308b8c1830989a7d10190d9b10be1e8aa03e99a8a0afbdbbb03838d9b04ba80d803d3f3e9058ae7a609afc1dd152adc04c15700055c01f0b9ab09a6e2a40bb8eff7048f8be106a199b404c1a89106d3b5e40bc6faa501bbdfa107f2889a0aafad8604c8ada806dabafb09fce8d10c8ef6a40bcdffbc01c2e4b806a7f6c607f98db140f6e802d384bb1525cf04b857000904b401c9cbdd9501f09182e10283b3d5c7031ad40487028d030300891900115601e3fdd32fb3f8970fe6d2dd0302d89c0ccc0303008912f8dc910190d9b110d7a9af0302ab890bf8030300891ffa959306dabafb12c59f9d030287ae0bde03030089010443001203c8010c91a6e908b98ab209c1dbf605e9bfbf06f291830a8c85cf062cfe04c60303008905aa90b60aecebd73b8c8b02faac8c04e5f59708ebbab20ad783bd78fae702e4c3f208a79f9303c7d6bf098ab1e00af5faeb2dbcea029985f50197f2950383bba007dbe19608c696c1018193e002ecdceb15278b04a80302008905e0dfc309a5abbf0abc9a9307d5e6dc08ecd5b008c6adfe09dd9cd206f6e99b088dd7ef0bd2a3eb039f89c606e3d5c207fac4960a95afb90bac9e8d059490df06aaffb302d3c1b209efcbaf06988dae07aefc821522b5049f01d4000601d80158c7c8ed011b9203f7020a000522010c01cf0105b9b88710a7eb8b15df84cd0302baf60c860303008911aaae9523b0cc992cb3db9b030291cf0bb5030300890300008130000c019901030305004384a1d115d9b88535a8fbd33ddaeaf75daaaec52fffc4f914c8f8fd61c3a69706edd2ff53e880990a1bb503e401f2030200893ed0d68602f1e8b69701e1fe9ca701d4d394c244e8fad202f880dae302c3cefa9c01fbd9eda4029a97ab876befd3b401d2a29e8f23fac6bc018aad91970d16e403c701f0030200890203030301010081000000018a000d100103030503000c0101000100
      (by decide) ⟨21, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block38 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨79,1,false⟩],85,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 258 0x303020006790107000dfbadbf05fe819b14a59dcd088bfbf501ffab8916b398a710a6c7bb24dab4d908379706cc0302008919bcc68f12d3e583069bf7810301a5c50bb63d00062c010fdcf2b311d2fcf00adfc8f50cd5d3b20da7d6f112b7f2e91389f6a8158080e5080986e31e9e260006019b01102f01119b95f70a83c3fb05deb1fd0fdba7f90bb695fb052eba0686030200890303000021000e3b0113ef98d711918ecb1adde6f527c487ad2df797c93190dfd737c3eff33addb881082a8105e80302008901042b00073301050401030306007cbfbe8b35adbf9701aff0cfd911e4bfdd018ca7d09f05069302a2030200890000010100812900170101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block39 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨79,1,false⟩],81,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_95Block38 (.nil))
      17 202 0x203008002030600064b010c01b80169023b2f300c513f24081c0741246b020e0567020300000203183040624901c47e019e3a0190400204030e2b00090181016502010000000007000610010303030300000103008100000303070028acf9b728d0849328d5f0cd28ddd6c528e1c9c128e3c2ff28e7b5fb28e9afb9083fb907890302008908e2b2e30be2c0f303f695d10301beab0ca00302008900000db0dd930d8e8cb00203bc8f12dc0303008900000000010400816b000b01010504010303060300060101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_95Block40 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨73,1,false⟩],99,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 516 0x28a9b9bc11a486ac32d2c2aa028fb1db05e1ace423bdedd9278fe8e20d85a2f6082dbb0686030200890df1b49911d9cef912fcad99030188b30abd3b000658010c03d60101b1a09efd4bfbc491799e8ed719a996db46cbe1a10506d402ad0302008949cc9cab1fc59eb718c489b901a5b3aa910ac1dfbd019eb2959303c0cabf0197b18095082ece069e460006520158d28ad2c70289b88788db08c2fce4c9dd08fdf48e86b902ffa6da82930513fc048b0302008911bdcf8107befda51b94cbfb0adbfca302bfd4b71eb1caf91695a38d12878f9708018bea0ae74c000801840131abc6bda5cb35a582ceefd729b99ebdac9911e1d69aa59d05f5f288e1df0502e901c40302008909bff4a10eafc7c50f97c08b049ff29310e7b1970587ead911cfa9dd05efe39f0844e707ca030200896bc4aae303c494c8cf23ec8ea101eee1d0b902d49cb1c50386f9e28b03ecb4c397049f91f3dd0801ceb50d91030200890000000009d7bbe9b08d049399d1dde10aaf90dd85af01b188c5f4cb07ccffd19c990513e50401a600052a010f98b7e741f7e6e3058892cd27b9d18515fda2a12ff498ef1eb7ea8b38aee0d90803e1d1148826000e31010ac9e3c5ede108dbadbecc8503c3a197a4cb16b59cada0d7119d9085f99d0508bd02d40302008927001212010107008104000a190101030081000000070005040103030603000a0101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block41 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨73,1,false⟩,⟨83,1,false⟩],85,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 255 0x20300800303000001830a000809017502010300082b0171020103000a3b01030303030000690201114502df580c48010c070a050216000801c201670203382a022302a9382a04018c42070c050213000801af010700020301b00180008202f9b89105f7879506b6d4ab0cc4a7c307b5eed70d83f4d907f5bbed0dc3c1ef0844d407ae2f0006180104e1d79713a3fd8106b6d4ab0301cdfd0cdf120006540108f3cae50f99abe5020ba1f021dd0303008900003098e1e024dfc49f44d7b186399e93c55ecbd1ff05cfcfdc2afd8e9616f2bb823c9ff9bc1fc3f0d530e6dbfb148ad39439b891ce0d04e9f9168a0302008952000d0101050401030306000400
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block42 : (⟨[⟨3,6,false⟩,⟨7,3,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      17 571 0x1092a6c558f093b905b0e2977d9f89f329dfd8d105099902d80302008903030203019fe69aa312fbae8f35a288e1299d94f979efbe854bc3efcb019c9698d76deaca9d0840b0079048000a02a90102fe8a8aaf02eedccdfb029d9daeb501b0c984ad7a9eefa95f89e4e728dfcfe30dcac5a1081bcb04d529000502a301a69dd10db4fab51fe290eb0dc8f69304bca8e71ff68cc916e9bf9d12a398c70801c1920cac25000801cc0131e5fefbb7c30d8cdfdbbaaf3787e9cac6c117ccbfc4c2e507eeeac1c0f70503f301e003020089020302030080020307000303000001b30201000003030b0238207f20075e1e3d2017271210011000000003df100481079b07b2048103ea048203e4010a64000b1b0101a302000506019b020100000187020109000e0101063b016e9c92cf9b0194e0ded8e724dedbc5897ca1ccaae101a88384ddcd0c9fc99783388181c9ef01ffc5f5c3a508029d8e0eff31000a01dc0104a5b4facad506c68addc4c901b791d3c3c707d6b5cf81c302c7bcc580c1051bab04d2030200891faaeabd219eb5d138d58bbf40e59fa722989b9b12f1d99539cef1892aa8af83080fcbe527d74d00080185017bccffd2c913dafbb48d8d2999d59bc306c8febc84af09d8f0efb8e5050bdb03850302008962f6def160c38f9520fcf4fb4ac596c35fa9a7a70afefca91fe38d8d0188f1c8ef0806d7ab19fd4c0006310102aa9fbbb77fe8f4f303b8e0d8bd0484d4edf52acdd1d106bdccd1bf02e3c5b59b76c1e789082ee3b144de030200892f00050101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block43 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩],99,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_95Block42 (.nil))
      10 573 0x30302030dc7d8ed0c83f88f0481a8850352e3088a15000a1c015ef5edfb6adfd8a94991b7a30304c3b615b00302008916000858017fb8f8f3029ae9cdd104befb8f9b031486832cff14000834012196c7fd2bc4e7ff2efef2d50301f6870df70302008917ef9a9ea51addeaffb708f4ceaabd03018caa9577862c0008038a010801c0010380a1a10103c2d412ed0a000a01c8012afbe1a5010ac7fe20d40a000a01d10103a3b6d303b893ff02a3daf103c2c2d502ae89c70501bfb00ca41a0006270102031fdad4b5e519d2c19c9926d9b59df740e79da1b34dee91a3910501b0eb0be821000601b5017dffa7bf016d92c96809000959012db7a7f921af92dd1fade4c31bab888f19a9d9f50504be9115a4030200890c94f881fd0102c7b7dd01b5ed2b00062601060601061e01020319bba8df28efe3fb30ca81c90301f8a90dff1400081d01030301b29f9d994cb1fa9d19bba8df030dcaa325840303170006018b0102030485f9911595bff510bbb1db11dff8e3078795a70d85eac902ad878d08abdcaf0869b9098f2700065c011396fdd70b9bd0b30db192bd09a4acd511dc96d10bb9eedf13f1d8db0dcfb0e90861b808e20302008902d4dea6d906e18a95dd71ca8cf301e68cdebb02a0ae879f0984b0e1d109bed28ab50394f0d8e7083c92894df85600084e015ba8e9ff2791bfdb0d85eac90305e29518910303008905c3b082ef158bff808b2dc4b2fea50ccad9959d1cf0a6bed925838d93b735a8dabcf33dbbc191d10803a4fec001ce9a030200894a000b0101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block44 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩,⟨89,2,true⟩],93,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 187 0x50401030080020b04b204bc09e40db504b33904010a130005170105060606180377080c62018f42361206011012000e7901e10218253a67280202018c01013d220a200601100501df02030000020300801f00071e01d3010006080101bd02010000030302030a000d3501b1020c0201e81d13650c0c0343290918010e05020000160005010103080003030800010700810b000d010100018b02083e121b0b57181108223d310c050189020300000303000000007b020100002300
      (by decide) ⟨46, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block45 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_95Block43 (.nil))
      16 153 0x30302030080000001bb020100000303030312000a750101b1020c180a26029f2c1104123d171801010e13000818010197022a150d2b3121380d018901910f0007170100006f020c01840c3c15019f0f060c010a050200000303644701d32a4b0c25120190241e070c000000022a00050e010107008104000617010801000501010609016b0201030005010105040103030700000000000800
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block46 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩,⟨83,2,true⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 245 0x20300800203008019760e13102c151f0a5530012f302a050101121b000518015603ea04fd0483098804f015102607f0603112000601a3012b24471906181a570b31480606010e0f000f6401029502000508010294040300050f0100800200074f01ff020000020301fe0402000003030203000001df0201000011018f526f3b6a4a2401b2110f070c000000113c550c20080198019b3524125a48470101103d00090101094501cf01000a450106363b191d01190186560606010c000f000822010303010500810600071601a3020100000203080001050081000000001100050c019b020100000303000000000189020100001100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block47 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩,⟨83,1,false⟩],85,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_95Block46 (.nil))
      15 202 0x303008002030600057c019902019f0c081a01d82f01831044018d01030c05019702070901874801d80183483e0a0c3c4105030e05040000018b11372f0958157901912e02010c000000010500810000018449285b534b4640590c322418544824230212000000067e142b320197029e02fa01010a6a001152010185021101df17600142291602190a05018302030015000b240101070081000003030303080001a51a1722470c01920345490a1900050801030308030014010100630201000500050401030307000400
      (by decide) ⟨42, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_95Block48 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_95Block47 (.cons rankEightThirdlatecomponent_95Block45 (.cons rankEightThirdlatecomponent_95Block44 (.nil))))
      18 92 0x3030303040006160101870201000001040081000b000b2e01770100063a010303080044250301e73f430d2401d71201c7010c1400050d01030308000107008108000701010b17015d020100040005040103030703000a0101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block49 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨73,1,false⟩],75,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_95Block48 (.cons rankEightThirdlatecomponent_95Block41 (.cons rankEightThirdlatecomponent_95Block40 (.nil))))
      17 173 0x30303030400086801030307000203019a7a008211d7a28912a6b28d05f2b683088eeedb12cdfa8f0ebcd0e10699fe850288d4d7083bdb06ee300006180116c6fda111d7a28905f2b6830301b3920bf103020089000008b7ede01599cbdc0209e6821fba030300890000010300810000000034000e3101108598a409a9e6fd10e58db60ec6d2a904ecf0e30532a206a60302008903030000030323000501010504010303060300120101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block50 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨71,2,true⟩,⟨79,1,false⟩],85,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 421 0x1c5022506053c01f8275d6912019741010c0501c10203170009500197020f01813e2f5e070f2c01de0501010c0501950203160007330185020d34080193021c4a01170c03018d46030e0501830203000054580c38036903d3061201c01c090c2900050101051a0181023203a301bf141c1906057f0203000003031300060282010105008104000c02a0016102010300052d01052901030303030000750201000073022b0182251601d42534481e01961e070c05021f000601e8010303070034df84f18fc101e5fdedf5c1e501b2f08eb0ddeb4cd4cfa795f719c6efe2b1fd0502e601be030200893efeedf502acdda0e914ffcfa704de8af0cf03a3ccbaa302c6ad9f8d018beee8e12ecfcdcb081cf304e3030200891c9e86aeff0c8cf0b8db4dcb85caf560dcf3d2cd0484a5bdc93bf9c3cbf745c2bacfe3179693c5a10856da08a20302018a000656010786cbb90fa9c0e7128abda10302848e0ea903020089000006d495e408acffc20204def715f10303008903030000000052a9fcc00ab0a8f939febbea4ccdb0e621d2fb9455f4eba406068cac18e80303008952000d0101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block51 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨71,2,true⟩,⟨79,1,false⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_95Block50 (.nil))
      16 183 0x1eb021c01fc305f019015190d07070a0501e9021a01fc018a020303181a14018707010190241e050101120501e502241853019c0101f11654142654030c05060000030303034600093e01ab020844250655246b150f180c0246016b18060401021405021900071e01950201000012606d02ea08733301f509180b020c1400091701018f020104000806010303020007010107210169025c2e674a24014f413f0206010c05020012000504010303070300060101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block52 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨71,2,true⟩,⟨73,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 121 0x2030080030303030800071b01b10201473c48236a0702350c21019003250e05021400073b01990201a106274a5c080324533d24250c05019702203f3b5e018e0114040c014701014631150102120504000000002e000c1a01019302010400080601030302000b0101006b0201000500050401030307000400
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block53 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨71,2,true⟩,⟨73,1,false⟩,⟨79,1,false⟩],125,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 185 0x203008004000d1201ff04010000020300800900082d01049704010400061501050180019d0100053501039c020005350103020303000e770102e70200067701030302030106008100000a00056d01f7020200055a01f60402000003040d0c240190253a3001cf450a021400051301361322204d010c180c5f441101cb010e0000003c1c1e6e721719111b019923020c2100091101030308000105008108000b010100020301e50401000003030000000001bd020100001500
      (by decide) ⟨62, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block54 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨71,2,true⟩,⟨73,1,false⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_95Block52 (.nil))
      14 502 0x203008002030080000001cf02010e00073901af02481d0803735f01d127282301010c0501ad0203000003030b206601d6473901910e01902418153f481a2f102d00070101055b01a7021c01af02230f3020028818313a55180d1200053d01065d010c03a2017702010300054a010546010303030300000185020318019e223b0d01b4381f083e0406010e1a000a1e0101810201de072902b3032601af018f410544070c050216000801d8010303070001cb9eb091f4d701b781f08ceea301d8f8e5b8d9fd3d80d084a4e15ef7c5b090bb05038301c50302008905c4a6a4e304ace1978f06baf3f2e102acf2939903e0fed0a504bb84eeeb05ef91abf706c997cabd081fa304fb0302008959b288908926a7def4cd61fcb0eba34ba183c5fb0ce2caa6ef20d490a3e148b79c9dc55ca8e29ab7085dea08cd018c000801b70106c8a4a702988c8d0dda8183030299bf0ef312000826010ca9b7ef0187a6fccb019be6c88501c4e5def901d9a5aab3050590e816e11e0006770103030000000059f4a0940bbafdcc11ece4e11dfc8adc4099afc6059edd9e27bc828842a9fccd09fed8f433cba883168dfeef3fdacdfe07afaaa50d06ccbd19e8030200890ba4baede70ac494e6be04c1e4abf603e1bea4cd03c1b1ccea01c0cc8ed201a0bfb6ef4099afc6082e97af44a5030200897500130101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block55 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨71,2,true⟩,⟨73,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_95Block54 (.cons rankEightThirdlatecomponent_95Block53 (.nil)))
      16 305 0x203008000000000020301dd04010000024d0196019511262402a402980321040c000000026442064a0820038b24473634012402011000000002417f0701881e0501b2019002186018190e4b000925010303018d6c01892c0801a80525014802bf2602010e1500086a010a5c01c1021001df2f161b4c2c2d4a461a240c010e0501bf02030000162d021d2902256d2a1c01513e24180c11376c180a010101180000001a2c01f83d2701b81f247c3206010c000000793f1262287e554848010a5200070101062301000100064801b50201840a0d2c01bd1e040f592e02010c0501b302031600064401018f0201a1736201103709036c0c0a030c05018b02030000356f01c5460104395a1a1f3d370c2600050901010700810005000b17017d02010000010600810303080c000a0101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_95Block56 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨71,1,false⟩],73,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_95Block55 (.cons rankEightThirdlatecomponent_95Block51 (.nil)))
      19 444 0x1ec4ebaea4f904e9d7bdf89717b4c8a7b5e320899ddef4a332d48ec8b1ef18f8fad8858d0ad8b4caa6e136feb9a4918f03c891c3b7cb2fee969da1f90a04bf01d501950302008916eb9e95f60580d6998619b8fcd9c207ceb4dcd201d5c7b3820adeef9ef104e681f5a123d58ff9e01ddca2d0901bded3c2a00bf1dad3a009f48bc5b003fb9e9be00d478b0783018d00085201030306001ed7ad92ac22f181d6a615d295af8d19ebe9f3870bd0ab9ce21dc0d3b3c40fa594dd9f26b8e7bef5189da8e8d013bee9a1991cb6fdacca17d8bde59309bcff8eee0d38dc06c74a0008350105ecb5ddfe0e8db881ef0685e1938b0ea6e3b6fc0af0bbb78e0281f5dbd9118fc7ffa606eccfffdc082dee06822d00084e0130b2bcaea2198af9fdad13ade4f8f438a5f79ea41cb8efc6c614bd8c91a734efd98fee2ecf84e1ea12e1fd8a8c1dc896def937da8fafbc06a0d4ae8426d3a1accb0d29bd05e3030200890303060015ca83f725869fe72191fba50efaa2f919a9b2a10b85feb715b58ddf0791d9f5083ee2079f0302008906ad99ab028f88b90dd6ffe70301bca80cc503020089018d00060d010103008103030607001e0101050401030305000400
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block57 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨61,2,true⟩,⟨79,1,false⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 307 0x3030200056b01e30221020187470139490f01b31e06010c0501df0203000002030080000001d7024101a801b81a51324966292412130c0501d30234000501b8010550018b02025c080c5f3d4d23734846030c050211000a700102ed020000020302ec04020b0007018901bf010006510113603c0398230d01bf24019b2401010c10000b01b90101b702280d3c0e5c01183c293701480c0501b502701d43736d2d019c5c402a1d020c0501b302052700080183017d020100040007040107000303030372aae7019d828302a292ed01b2add102b7bebb0575bb09d01e00084e01064a0101cab7caa101d6b2a4ad05978e839b059b8ca19f01deaee0b505228d05970302008901c882c08f22d5c99b01b9e6aad50182d7add90299e88f930508a1951cf003020089000003034800130101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block58 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨61,2,true⟩,⟨73,1,false⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 253 0x63a0102a70200061301a60402030008470102930200000203029204020b00095101a30100105101000001ed025e0d051368044304011201ad0c0c010e0501e90203000002030080000001e10202c010574b2d180189711a0d0a0501df0203370008018301018f020104000501950107019101030301fd99f101d8c3f501d2b5cb01c698f701c08acd057f8f0a811b00084c01064801058c83c0e80297b8ae8801d9abeaf85d92e4d81f86a1c80524f305b20302008901b1a5dc9902cba0c2ed3b8cc9b301e5c5d69f02bae29cd50508f8871e85030200890000030346000c0101060c0108000107008100000009000504010303070300060101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block59 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨61,2,true⟩,⟨73,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_95Block58 (.nil))
      15 154 0x3030400062b0111d90200086f0102d5020300051a01d40402000005000701010301000d4401e104010300054f01f86d4701830c3c1c1a165047020c000000425f5f019d134831121601f606010c20000b3501000002000c3d01020302b90401000003030000000001b1020000030301b0040219000a18010303080003030303080001070081000010000a0d015702010300090101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block60 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨61,1,false⟩],63,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_95Block59 (.cons rankEightThirdlatecomponent_95Block57 (.nil)))
      26 432 0x4beaf9f38901a4d2e4ae8754d7f18f9301d9e0afd6c30189e5bcb7cf01e2cda6f2cd01f4a795aae14bc4b7d0ef01c1f9c5ca9701fd948cc6eb1996e7f0a554b1aeecf971fed2aba30d0a8002ad01b603020089020302030600020306003bb7b3d103acab9efe04a7a7988d04cf9afc8605ca96f5950693bda2bf078eb99bce06c19ac80181bd93d703f2b0ff8404ea8caaef2b94b19d01a690aaac01ce848ea502c98087b405b9f3f2e11003e1ae10c801b0000d7201cadcccac0481fa98cd07bbe6fad507f384c6f60885b98b810998ddabd909ab91efe409e2afbc850860a608972c000c390104fb96f08907db9793ee06cdcbeddc09adcc91c102c987dbfa0686e69ad30ae988c7a90282a288f1084cec07d02d00073a0105019201030308f1f2d4c20ba2b59ad94ae3d5ff02fba69c9603e0e788f30a8cedeedb0af2aedbb80da2f1a1cf08389906dc2e00062101060005d7a1f30596de87058bfdb504f6bc9104ebdbbf05558508b7030200891f000804010a2b010303060002bb9fdd06eddb8d049aa2ba0986f8e506b3c092054c8b0899030200890303230006090103030603002c0101050401020305000400
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block61 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨59,1,false⟩],105,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 514 0x5a2c8c8a601e0edc2e20585bfd3b40332c906c8030216000503af01070401060003030e99bdeb068af5f704dde9f90283d1fd56c5ff0533cd06df1c00062e01030301a4d2b917b4aae50b8c9efb1ad6eefb12bc91df0eaee391069485f50286d7a708019ae70bd828000903930187de9cd583b97d8292f8a4dd01959ce99ee2d34dc2fccfd3db29d686a88c9f65ddd2f691d141f0dcceca957df8a99ccfc70803ef01ec030200897fe19d014c9608990303008919b3fda378d1d98f6ef3b9e15bb6fb8551d8dbd70501e4c30e9a60000873010daac5dcda8f0c89f9a3ccab0bef979a8a851381e9ddf2fd0bb9d38785b912e787d4b0d70b9ef0fdc39312cca5caeeb1081b8e04f20302008906fea8cb0104959c15d90303008902e3c0c894f503aaddf7bfe90296c6ebdca703ceaccf95a302ba95c3b1e1050cbfd525ca03026d0008670123a68ecceacb3accefeedfb72086e9acedf9259dd4a6969127e989e2ea9d0ad7cde4a4d30da383a0f8df2cfff4dc92b5080bcf0399030200892793a9850105adc918cc4300061a015da98ea703deee95a3019fcfb1e10325bf81418b030300891800061b0104c581fd0101f4820ed603030089030305000303051500073d01030303030489a6c51484849901ade29708bae9f71c81b38315e4d2ad09ab9181038eb0ab080184ee0bbd0302008900000000010400813600110101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block62 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨59,1,false⟩],99,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_95Block61 (.nil))
      12 785 0x1a381a001adbaf801aee29301b99beb01bac38601beb8d70638a006dd030300891be8afb309a2e5911094dfa10301a8e20bd33300062c0111e9a19218a3a9a812cbdcea1985e5801b9992b20fdff6cb11f3a3fd18adac9308099db21eea26000656010192cc879c47e6c19301b0c1d1b965dc8bb017f7c0b1019bc995fe061bd89835b3030300890026000704010600030302037d7200820bbda49930b5bf9d03e9e1b324b891df34dfa9f50539d506f8230008300103031480a6d316a4de9711aae5d915b2f39907b6f4dd10b8fadb02bcfc9f0bbf829d0801ad810c83280008780106b68efa9ff32cf19ef19c9f029284fe8ad15ccea2e490e9408ee6ecdab531ef88f0ff9b15afccf9c8e7078feefdedcd0804aa01f3350005019501839fab04e3b1b701818ab9039bd4bd04a8f9bf05559008b7030200894394f28106eae4a57ce98bab35bfa9b711eab8bd0501ffb20ece3600080181010bd7f8e2f7a50280869d87d911f7d289f2b70b8d8e9ec0df07d7eca8e7f305fd9badfbbd02c7f9b8a2d16da8bdb69b081ea60584030200890fc797ad0ed9a2810597dd8f04f38bab0e8ffeb90504d3f616a852000566018699b4ce8701a79d96c68302a28f8fefad37df87c28101b2d180ebab050dfbe426d422000a019a013881fdc3cdd907c8b8bdcadd25ed91b0bef327efe3c0babb28f18cc8b89f0ccf85e5bfd10dd0aeedbdb52af3ded8b3e7080cfe03a5350006770123e6b1ae8303babd94ef19e6b78e811cf1b784a509d0bd81b70505fe9819a71f000901ba01cc88d09503b2f294890699afa48701f7a8ebaf03e6a6f68304dde5fbad06cce4868107c4a38bab0829f3ac42fa2d000a01ac0105e7d0ab06b6f4fb06d1abeb030290db0f8c0302008916000a380107c3ab9107d794a508f5ddc50989c6d9099094b509c5829509cbcff109dfb9850804fcaa1788030200890303002d000504010303050300052a01756f008203030a9eb6f50782bbb90fd8e4c70ecfbbb304efe9910501deb80dd120000828010203706d008240ca8c8325e6998f44e1b6c13beae5c513f8f797050c958c248a0302008924000f0101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block63 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨59,1,false⟩],83,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_95Block62 (.nil))
      14 650 0x5010103000001b90207180451560c0192343625513d01010e0501b50203000001b102075a0c14018e01e9721e6b3e1d130c0501ad02030000030305390005028b017b02010004000704010701000d028f010a81faab04a5b4b708e4958903f0e88101b791bd08afc8d305f5f28f0ceea9a50854f908240007180113eba3fb18a796cd10f9b7c10301feed0e9712000601ac0102d5fbd9ddc103aabcefcec71dbdb2d8e571fec8c9eb02c180b799f002efc28a9cfd25ffc2edf97ac0d8deff081e9e04f131000a0292012f88e2f24cef8588449de4da628486f042e5c9fd17da88dc73fda4d83ff594c320d6d7d016a1edff3ebcf9e63488909514e9d3a20d05fcc91839000501ce0104c0c0e5fc049a89a3b801e6cd8f9801c095ccd407c1cde9a74cef858806cea7a1db06a7efdf970829e88540fe2d00080294010d02900107028c010602bf010700030310e4ffa304c1f29f128dbec104fa87a907e19ae512c5d3cb02cb88f70dafc1dd0849f107d12900061801169cb0d107b4909b16e5f6850301ddd30d9c12000601b10104a492d6e3ee03ffcd95a1bc01dba1898eac01b6dbc7cbfa02f880a08d89498b8384e4028aafdbc5f301e5ea9a83c1081aa604c734000801ba0100003d8febbf55b6f0830189fc84ba14aff9957b89dac7679bf8834082c9cc5da586e1368bd8aa58a9ce904eb2dcee70d0d2d449b7a49d0d0598fb16f40302008912eebacdf703c88d80ac07c5e49f960da7c1fe96019884aae409c4cfeecb12bd9dc7e40396effa990824aedf3ccd0302008973000901010941010be4c8c89b01cbada1db09ecc0c6c40cbdfe889304e7acd8ce07c7dde4f10cdbe59dbb02c2c9f6fb0842b5079e03020089310006040105010005040103030603000c0101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_95Block64 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨79,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 932 0x303020301ac0183008202031497c8c11684b4e525facaeb16faeaf726f180fd054fd407f625000a01c4015df8b5a55f8f96b974d382f71fdab293359e9ed105229105980302008911c9a4a319e8ccaf10c38fc919bbf0911df8a0b51096b3ab14d2e3cf06f0f6c50801eefc0d42000503a10105790188e5bdab059199cbb70592ccf8b901da90fb910595b3d2bd01dbc4a8930596e6ffbf01dcf7d5950805fd02962c000601810102b3c6a3028cee8f0286b4e101f9c28501f388d70575cb09d0030200894ee0d2d2e906a8a3daad1aa09bc6a342908b9e8f5688838a850502e0e210d73c000a630105e4baa1ddad0e86b097c88107a9fc8fbf8f0995888d9df70a8ace8c8dab02b8d485958503ae9a8484b90bf5da89ec930829ed05df0302008902036eb5c3df0285bbf8bb088c93ebf508bec0d2e902ea95c6a30513a5b02c9259000b018101a2dac8a48129f4f58292a520ccdb81d5ab05b6c4cc9fb30dfca780dbb728b085ea90b904d48d809ebd1f87ebe9d3bf0811f703e1030200890bf285cf0108a2a61cf203030089000001a0dee79d06a0aabfb105e0a1abdf02b5bef7c704e08f84bb01f5b5e3f504a085f0e901b5acd0a30839f0904cba76000a03ac0109a3f4a7038bfc8d0a8288b30302f8d7119e0302008916000b4e01ddcddea70286b2809374c4ca8d01dae4918948f6db83051cad04dd030200892bb6c19112ce9bf54380adcb069a89a736cc9afd0506eef71aaa39000701c3010300000300070380010501870101c601860082020305c5e4cd06b6b6e10ba5e7af06eedfeb0bde90b90502b39f0fc92200085b0123cfe7e69ce132a2aca7ae8534dae2b29bcb23c5f5a3a4d339cbcec7f6d725feabae92993c8484d2e49d28b6e1b8ffdf0824ba0534000501d301439491db3b92e88716b1b0c913dbcdad35e7a1cf0510e6df29991a0008620102030aa7e8890e91b2cd03b7f88313b3bccb04db90ef08da828110d7e4a514d6d5b70801a1b70ba4280006320103f699890178c809e00303008903aafc8c9302b8c5e7bf02a5bce1b101ffaad59501eca1cf87054ab4dd56d82c000853015eece6bf08a1aa9b45b3e49571929a8d4eaa92893cf68e871a8e868308da82810808ea861dee0302008910a1f0a585118be8d4b905b5fae1d711c0e4ec9305eaf6f9b1050488f19101e5ae030200890050000544010303706a008205ecd8828402fcfdf5dc07f6c0dc9b0586e6cff3048c9df6bb05dfb498d004e4ebbf9801f591b2f0083de6af4f80030200890303050003030500000000004400
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block65 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨79,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 275 0x6130106a3020005080106a2040204000726010714010585020008140103030500040006100103950401000002030080000000000203028904011400055401d50201c2090d0183050d101a0c0d3e453c0a0201100501d30203001b0007019f0101c902680223180d2f392105020a0501c7021206302d01a41d4201061201180c0501c50205000003032900094201cf0201000000000f0709056002880a01d30351018e030c17000719010303080001fc3d0a01b34748240183250d0a12000c0101062e01c1025d0e01926314175310250602010c0501bf0203000003030000018702010020000504010303050000000000018302070b710d6a010c0c3002161824060502100502001f00050401030307000400
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block66 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨79,1,false⟩,⟨83,1,false⟩],85,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 258 0x30312b1040005080112b002000c2c010adb02000508010ada0200081701062f0104e1020005080104e00200084101070c01d30401000400071001028304010005000701b701051501f10402000501b50102030080000001f9080005080101f8040200000203008003e7115c3401903117014329232127010e1b00071b0137184201c8650201814701b402072718010e120005080103030803000601010a3001e302221d4e5425170555364b15310c0501df120006320101b97223491601b002833f01010a0000000012000625019702390110562f3c454a3f0924253b0d0e0501950203001700050401030305000000000001910201000d00050401030307000400
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block67 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨73,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 878 0x303020301bb01880082030306edfe97288aa9d302a4d4dd0dae8df112f2eabb05569a089f25000a01b20117f8a5f76fdfd9cb56f58ce5259ff3990cb5a6b30524f805b319000502b201fcf69d11b5c6b909fefcdf15b6a1b71b91f3e30dffd7dd13dbaa8906c98e83080282ce0ea4250008650101dbbea09d5e88b2b103e2a9b79f0382a190a71fadbbbb01a0e392b503a3cec0a904a58497a30806bc02a12b0006710102dcbc91017fa00a82030300893ae0bce4af0cbee1bfcb3198edc6e521e2f9e59946bd85ecb30502fde111ad2c000a640108d19dd4d4cb07fdd3eba7d70cef8597a49904b2f8d9a8f107d3eef6d19d09a4aa85a5b30cc5a0a2cddf0e95dbb1a1f5082da505fd35000602bd010abb9fcec902f7f0ad8d0adae88fc304cbbef4af01c3eaa6e50514f0ab2df51f000a01810111f98ba783970dc59397f7f321a3c6d9aa9d12d3a6fe84f51fe7c9a9d19126b1dabfb79f0acd98b8c5db1197a9ceabe90813b403f4030200891dd9e5d90108f9a41e8743000601db0106c1a0b1db069bfcdba70295e090c907b892eaa10289a9c98d03b1f69fc306838fccaf07abdca2e5083ed1814fc403023000090386018af4b9010397d211f703030b000903b0010502ee0102a98fd5df01b3b2e3a202d5fdc0ab02aedec4ec64f4eca4051ed704f50302008933a7fee70186c6b2d37a94afad61b0a8e154fea5bb0507b7951bb23c000601c8010303000004000a02de0125eaf2f3ecf21dce94d9de882bef8eaee89c19bfe5ccd6d327e0dfa1e0e70505d1028d23000602ad0103ed999b0102ccc010990a00084b011dc9b3c9d6b704caa499eea31cdf9afb9ccd2a89da9aaff514b4eb95f9f109cab3d3deef2cc9e1f7a89b21dfaab58d990827b905ca0302008920ffa099011297c22aed4300085501020301cf018700820ab1f2ef0ab8f8cb03bba6a50f909cfd0abcbbb90892cad703bee9930194f8b10801aeda0bde03020089000002c9a9d901018d990ac70303008902a1eca2e10150c3cb5a974d00083f016ba6ffe90dccc7ad49c797a32891bbeb508df18f648c8be11ad9fb852ed895d70809c6f71f88030200890e8a98e7a70104b3d98f01eecd03030089003c0005440103037e70008202b093b5e902eba9a8bd06c4d8bddd06ffeeb0b10486acb28608b1b088ad05b7ee8a8205f383fcd60842f0c55298030200890303050003030500000000004400
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block68 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨73,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 215 0x30302000624010ef302000511010ef20200064301000005b7040005080105b604020400064a01000002ed020500050c01ec04020300092b0191040100040007018e0101ff020000020301fe04020b000555010300800303050008250102030285040100000203008001bc350a01db49226001080000000303081d000601010a3501ef020f1512642c33140804605a5a0c010e0501e9020300000303029f2528019d01101e01c31601a204030c000000002f000612019d0201000400050401030305000000000001950201000d00050401030307000400
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block69 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨73,1,false⟩,⟨83,1,false⟩],85,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 202 0x301000501d601060193010cd104010400065a01000004890400050f01048804020400053801e10100061301e004020004000701870102c10200062501c00402000003032602df0198024203410c6c310a14000a3e01cd020200053901cc0402000002030080020303030800234d07019875320194019e3a0c06010c1f00110101061401020302a904010000080005010103000200061201b30201000400050401030305000000000001ab0274021a07501a1802681a0c010c0501a70203001e00050401030307000400
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block70 : (⟨[⟨3,4,true⟩,⟨7,3,false⟩,⟨17,2,true⟩,⟨31,1,true⟩,⟨59,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩],345,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 158 0x9580f01f608127d3a01d81402030c0f00060e0103050003030500093301b90100063301b804020000030302036b332725586559200e124d0b08010e18000509010107008104000a3b01038902000508010388040200000203008002030c00092301fd04010300051b01cb760e591901f83801c106010a0d0006010107180102ef0401000003030309000d0e010203080003030303080900140101000100
      (by decide) ⟨172, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block71 : (⟨[⟨3,4,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩],185,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_95Block70 (.nil))
      16 151 0x20300800400060401020303030303060010010105270103058704010000020800052c01020100092c01048f0200050f01048e04020000000002d9020000020302d80402000003030080030303031d000b3f01f30100063f0108003a1a095405443b480c482c42200f0005130104032d01b16f361854016b031a05030e100010010100030301c304010008000504010303050000000600
      (by decide) ⟨92, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_95Block72 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 164 0x1974459024901f901a76d02ce2003040c000015000652010676010672019511536309786301cd0848018c0301010e00000002e802f5155c01801c4603082000054a010b0a0107010007120108380105490100000003000b300163020000030362040200001228614a01a254330c18010a17000516010800010404000519010601010713015904010000010600810303080000000010000504010303050000000600
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block73 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨73,1,false⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_95Block69 (.cons rankEightThirdlatecomponent_95Block68 (.cons rankEightThirdlatecomponent_95Block67 (.nil))))
      19 112 0x3030303000001db02010a000b3001cf0100060c010524018902010004000704010501000b5e010c4801018f1d1001f8019601b10501d31201bc130603010e15000a0101050401030308000103060007080105008102030800010700810b000b01010504010303070300060101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block74 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨59,1,false⟩],75,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_95Block63 (.cons rankEightThirdlatecomponent_95Block66 (.cons rankEightThirdlatecomponent_95Block65 (.cons rankEightThirdlatecomponent_95Block64 (.nil)))))
      22 87 0x60c0101b30200062e0103030200093e01ab0201b41d01d510682f0a2b018f4602010c0502000003030000000077020100200007040105010015200101030081030308000000000b0005040103030703000c0101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block75 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨71,2,true⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 357 0xa370103890401000002e7020900052a01e6040203000f3401bd0100103401070a01a904010000000002030295040c00051201008003030505000501f50101a302010005000b0e0103030500030307070007028a010680e0d309b5b4bf05ff9c8109b4f2f90b8fdeb505fedabb07d9c5f702c8c1fd08748c0924000718011282a1f90680e0d30efcf2c50302dca510c90302008900001786ebcec00384dab4cafa01a6cba8e9a2018ae9b7ad870284dacfd6c537c3e2f8b601b1b4fba1f40195d389e5d90829a905da0302008903030500000031ebd3f434c797b54aa3b3bd4cfef6fe4df2e2e934c4b4b835b8a0a35591c1c15685adac3893e3e458e0f0ed3aefa7a53be393900d0894ef1cdb030200890cbec3db9507d7c8b887023992894bfc0303008901a7000c010106220101030081000000005b020197427e6f0b72162f485a580224010e05020000001f0005040103030700010400810303070b000a0101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block76 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨71,2,true⟩,⟨73,1,false⟩],75,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 249 0xa3e010a870401000500075a0107b1020005130107b0040200000600062d01089d0200050801089c04020000020300800a00071801062c010305fd0401000007000501010301000801010519019b040103000e01a401028702000501930102860402000001040081750201000003030303080001ee02163509172402d810241854018e0101011000000078018a0195240191456e363601931f030c3d00050801060e01010700810000010600810a00090101051c01690202b21b120c0118243916050a05670203000003030817000521015502662a183207561709264b472202010e0502001400050401030305000000000053020100000d00
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block77 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨71,2,false⟩],73,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_95Block76 (.cons rankEightThirdlatecomponent_95Block75 (.nil)))
      15 265 0xd8983f8ddeb01aaacc1c29533c5e8aed2a90b8cc6f2a6c93da882dfb6dd31c9aba89b8734ea89b8bcc3298bb281a0ed11ce8392e9c105efabdbcdeb0a068201ed030200894500061f0108e504010000000004ab0a0005250104aa0402000500075b01051501df0100065d0102030200051b01fb0100061b01fa04020005130100800203040009019601ad020000020303ac04020a00065601061a0101dd020300051601dc0402030009600109640101cf040300074201010700810000010600810a000624016902019f273b01df3b507c0c0c010a0567020300000303030308000303081e000b1f015f02010000030308000000000c0005040103030503000a010100030306000500
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block78 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨59,1,false⟩],61,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_95Block74 (.cons rankEightThirdlatecomponent_95Block73 (.cons rankEightThirdlatecomponent_95Block72 (.cons rankEightThirdlatecomponent_95Block71 (.cons rankEightThirdlatecomponent_95Block77 (.nil))))))
      29 399 0xd80d490e89b10f89dbbbda518e7b090e7b907a19ef4f5d90f90b1ca9fed1387faf4f4f702b5dfd1d1f306ada8fca6fd0e9cbbd1d191129484fca69b0a0c8502c10302008904d3febde50289bb9c8f019ba4e69d04c599ba9303d78384a101b0dd86a342c6d0b103ecbba4a702fea4eeb533e1ccdf1697c5bb02d9a8a5a801eb91efb607b2c1e904a6f08dba01dcacebe41005f7c013f803020089019b000801df01084f0130efb4dcbbdb22e2bb8deea506c8c7f0d3b90ef3abcf8ad92d97f7e3f3ad1f8afe95a5f704fbe3efd8f331ada9d38efd1593b6b5f4910786bce7a6db0a07e7028a0302008902030203060002030600030306000000005600077c013185020005230131840418db020100020318c204040000100005010107320107d1020300050c01d00402030008250107b10200065c0106df020005270106de0200062701020302000a4701020305ab040100000303000003a50e0005170103a4040200050005040103030500000002f9020000020302f80401bf02031400060c01030301b904010600130101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block79 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨53,2,true⟩],83,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      19 297 0x285eeb2c857a4e6981d8ca288037fc909b5030200891600092a01d6fcf3ed03b28b9ad502b0c9edca0365e608e4030200891700070a010701950105019101f29a92c602c983a3d90488f69ca1034ab807de13000801b601030314e6e1c506f7cb9723c2d8dd0325c605cd030200894aeeacbf05d2ffa7b507ab84fb870370d309da2a00063901000002000858016e8ed5a9029fed90cb02db8ccf810320da059d030200893484d68737fdf3bd5ff7fedf0307f5ee1d8e030200890000030331000663010303060002c69aff0385def3028eb5a00364e609b7150005400107040103010007380104d9a29bee03c9c4e6c5059adf87ad03309d06f5030200890303060001daa6f701eca1bd4ee0bf034acf08de03020089020332000609010303060300220101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_95Block80 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨53,2,true⟩,⟨79,1,false⟩],83,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 243 0x61b01048b0200054001048a02000840010301000c4001d7025303435b5a62093510030a0501d3020312000a550102030303000002ef020900050a01ee04020300067d0102cf040104000801ab0101b7027f5b094341190b24113006020c0501b502070801b4175501811626781014010c0501b3020500002a000a0a010604010700030305fcdfcd358ad3ef11d8f1a50333ee06b2030200891faaf68702e7bbc8fd03d4ebe4cf03019bcc0b8a2d0006380100000203040006320101ecdec7e94ef4eda31aa6f9e1032d9605fc030200895ea0e0ff4687a1e53dfee287030af8b2219e030200890000030330000f0101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block81 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨53,2,true⟩,⟨73,1,false⟩],83,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 195 0x3030000020308e7080008320106f102000932010512010293040104000a4201000003030400060a0104c90401040006680103ff0401040008018d0101e10201ad240d020f39261c031701180c010e0501df020300001a000a0a010604010700030317d89cf30134fd06d30303008907a9c4f9f10595c49fcb01dcc1b59903019ef90bc3030200892a000635010203020006290135acafdb6b9180ce23db809a0330f1069a030200890d8cc581010bebbf22ca030300890000030327000f0101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block82 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨53,2,true⟩,⟨73,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 222 0x6130112a1020000020312a004020b0006460106300118bf04104d0301882f07512d35366828200808011005010002030c9f04031e00051e010300020009560102030bc70401000003030a0008460102bb04010000055d2e436501bf4d4340633a390a010e00000002f23c0186019b01e501029a0423020a0000001201a2060c02ef019e3c02ce26010a0000003e000a17010106008104000609017f020103000609010303080300060101006f023c35022f433b1001902f020a056d022b313c0a4a01873038022e2c0202010e0504000003030000000057020100003100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block83 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨53,2,true⟩,⟨73,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_95Block82 (.cons rankEightThirdlatecomponent_95Block81 (.nil)))
      17 100 0x303030301b5472a4101a12a0c1701b50b01010c14000b55016b020100000303000800050401020307000305000724010103008104000a2d0163021a026b0e3b31018e3e0805610203000000130005040103030700010300810203070b00120101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block84 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨53,1,false⟩],55,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_95Block83 (.cons rankEightThirdlatecomponent_95Block79 (.cons rankEightThirdlatecomponent_95Block80 (.nil))))
      25 254 0x1b5b7daae02f8bddfc63188cd9107c1cfef8e04fa9adcd902dcb8eaaa1583d7f507a5caf9f204de95e7bd06a19becd507819da701ca87a2bf089bf7ccc106ebb8e5c504a483d390069399b28703cbe49fd205e789d8a8058eeaa4ea07aa8fddc004e2dacb8b15179a03a901dc0302008970dc86e46c9f91e96ae095c023cadcc00408d18716f90187000d3901050a01060601020306000203060001d1ac82c80291ef99da01c1aad4ff40b8f1d50404fdd213880302008925000604010600030303030000000900051b01081e01610201000000060005040102030700010300810303070b000b12010107008102030607001a0101050401030305000400
      (by decide) ⟨27, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block85 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩],53,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_95Block84 (.cons rankEightThirdlatecomponent_95Block78 (.cons rankEightThirdlatecomponent_95Block60 (.cons rankEightThirdlatecomponent_95Block56 (.cons rankEightThirdlatecomponent_95Block49 (.cons rankEightThirdlatecomponent_95Block39 (.nil)))))))
      24 227 0x2e7b4cfd6c901afcb91fd9701b6a1dfbde301ebd6cbc2c301f2ad99838f3ac3dba9dd4ec7c3ebc1028d87cf85bf0291c1adb0c70293de9cc68b59d7efd7955bf4deecd9029897faf1930d06a701f201a103020089020302030500020305001eaab9e4e102e0d582c025d7f883ec0a8e93a1cb169bad8d8f16f0afa5e222fdc991a63793c9c4c203afb18b9907b3e4af8527d6fecde52bdbb1f1d137e8cbdd950d29c105cd0302008901a9000508010101000508010920010201008104000801010c18010103008103030600010700810000000f000504010303050300200101000100
      (by decide) ⟨26, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block86 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      17 205 0x10211047545528061e12100202050e0f00060184010701a901010702000812010104008103030800010600810c00050101097b015b02082016301901012e011b3c0602010e0559020300000f0a0512042c3001127309020c2400075401212e29141206060601071d1a092c1c42060112000000540df903a206e303f9039f10022300063301054d010549010000030601993203240c0634384a621f0706011014000701010b15010b13010504010303080300071b01530201000400090801030306000303050700060101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block87 : (⟨[⟨3,6,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨31,2,false⟩,⟨47,1,false⟩,⟨59,1,false⟩,⟨73,1,false⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 230 0x50101087001097601101a1734090804463e0f0a000610016c2301030548631e0203010b00053601482402456d2407094e4d501d070d0005130170180947012457382401ce0839350e00054c01233b5a4b018518172c400810010c0e000701010a7101065901030305030005040103030800049803f102b702eb05866e01a1048b214805aa04fe0c010e0000005103aa05f3059103c204f602c3049c6c010a000000030e2f019003042e13390b430304020e44000b26010303050300081801050401030306000000010508000608010107008104001301010065020000030364040200000c00
      (by decide) ⟨45, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_95Block88 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩,⟨73,1,false⟩],75,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_95Block87 (.nil))
      16 199 0x3041018111e2c04052d12211013070f0009210106010007210148018108042a070f0812290d4301020102101200052e01082c01071e01042c6e5a0c060258075d50240a070210000012000a12010504010303080001060600107e01063301020408101729040c09270f110c0d00063601140c3e33018a240e2d01890f6d0103010e00000014000a3d015b022c05160701862510550624200103010e055902030017000908010303060003030500000055020000030354040200000107008119000d0101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block89 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩,⟨71,2,true⟩],73,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 266 0x3b26019e2d0929018e096c190a000e000601b6012b1c4813280c0160065d0e070c000000060315480225694106015b79036004020403120000000b0601c71a320602030d1301fb1e03040e3700072f010501b001880482049407ac03bd0b816b049e6c0f000571011407081c08018f6c274201b50c1b0c00001100097b010c018b016b02010000029f3202bf01c15f029201b75f0e04cb0a16000d4601080100093801050100063e0105040103030800363b3024070856393a010a000000120b5a12153302200c62242301010e21000927010635010601000508010610010105008103030800010700810c000d0101006102010000030300800303060003030500000059020100001900
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block90 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩,⟨71,1,false⟩],73,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_95Block89 (.nil))
      13 109 0x3030200057501051501019001347816152a5b01511b1803010e10000b400107090b3c01e8154823111c180201010e00000000140005040103030603000728010c02ae4a283d0659390e24521b6c2d0901101200071801050000000107008108000d0101050401030307000400
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block91 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨47,1,false⟩],61,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      20 181 0x30fbb0c89139e48ceb853e98bafcbf0369e907b814000c30010604010501000901ab0117a888ae813fbbd791f553c5bec3ef0344ce069503030089180006060108018501010002000651011e24190b18536c012436182e1522481a0a01120000000b6001a01322032a5d1803354323070e000000045c53023f06010c086401102a25074d0b02123c000e12010700810004000d1a010103008100050005040103030803000c010105040103030603000a0101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block92 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨47,1,false⟩],55,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_95Block91 (.cons rankEightThirdlatecomponent_95Block90 (.cons rankEightThirdlatecomponent_95Block88 (.cons rankEightThirdlatecomponent_95Block86 (.nil)))))
      23 73 0x3030503000c580106080106000303050006000a1801008003030505000934010303070300072a01091201050401030308000105008108000d010105040103030703001a0101000100
      (by decide) ⟨27, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block93 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨47,1,false⟩],133,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 167 0x666015e82d7b301d5fee7bf01c1bab8d10198b1daf50183edac87051bd105bd1d000c250156c1adb946dcbafd1ceb8f933eea81df14f8d5f50552f309be19000735010b580106000303050500094a0103030500168ab5c107ae91eb02ba85f90319b405b8030200890303031c0005230122e1f0c30bcba5c125ffcaeb034c9d09b5030200891500080c010203060300070a010303050300090d01010400810400130101000100
      (by decide) ⟨66, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block94 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨47,1,false⟩],115,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_95Block93 (.nil))
      12 549 0x30302dd85e51aeef09928f181f708faa5b316fcb791052ffa071a000501e5010503fd01e801a70082030302b196afaf39d2c5cb03bb88a9e501bdf1a4993fa5e1b305018fef0c9124000a01b8017789b0b504f78399a927d8bae70199bad28f01d2abdde301eee4a3cd02a7d5afa102c48df58b081fd005d82b00055b0199ad8f04af93ab03f78f85038786b902cf82930546e508c10302008919e487ad62ecda8131c8cd8f49f693ab18d286b90501d4b00edf36000648010898bbe907e5c7ad07dd89a307cc8d8f07c3cf850503efc716c2030200890295fdb4b3bb02d2d194968701dcd9e5bbe902f0fb8487ad01fb83d5ad8f050bced52780030244000843010199ad919f70c4bbfb028dc9d0b50197a3a6ad01fffc89a902b4a8bae755a9ade30189d5dfa1085ef209ed0302008924fea9ad0122ec8143c7030300893d000601d00108b7a9e705d6a6a704e0cfe703029cd7118812000667010501000901c301020000810400060c010501000601af010501ad010303050001caa3e69977f5e2dd01debfa2b301c385a19f4181e0b5051da905cd0302008904d8b0a1dd4892a5f101c8908b9f03c88bd5fb04c889bba9050ac203ad41000a4a012d969dcb13ae8cd75a93c69906ba849d4d9fbddf0557fb09da030200891dabd1b2af971f8d9be1add326cd9086d3dd0aaf89a0b9f111eefdc5dffb051fc705e703020089030306470007200102030194018e008208000a0a010303060003030507000c0101000100
      (by decide) ⟨57, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block95 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨47,1,false⟩,⟨109,1,false⟩],111,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      9 850 0x20301b0018c0082030305e1eca709eabba3138cc28d25d0cfe12ef2d6cb0540e307c723000531010503ab01049101bc0082030301a2fdb1f503fcdbb6e901e0ffc8a701a9c992a3038deecae10501c2aa0d8c27000b05dc01fcdfd1b7508dbe9302c0e0869d03bfe3a5f501dcc4d5916af5acdf03cd979d9b02dbc7f4e9082adc06922a000502bf01a2cc81015fcf09980303008968bbf0bf1b9b909b4be5f0953285d08962d0b08305029eef0f25000704c0010ef4919308c3f0bf09fbd0b10ceb90950ea2f08705059dae18a71a0005038a01d1fdc8d3b9238cd791bd70d4c2f193028be49ab0bf02d9ac869095050fd88c2a8d21000a01b00120fd89a787b3199bdfaff79f24edadd5e6d11ac19694eca915ab8ab4af952692e4badbdb20fcd8da9ec70afef2f3b4ed0812a704820302008905c2d49dc502aeed9ef901ebc6df970191e8dfbf64f9dfd34ec29fdd21d39ff10b9bdffb080180960ad16300064301229af5bd14c1d6d11987a6bf2292c69b26d896890506dcce1bc8030200890bbca5faab1799f1d4b72ebeeff3b95d88ecb1bd74adead0bf052f88a548f63d000671010603840108b3fdf105d597d504e0a0a1030380c312b612000e039f010203030325f1ebd1109ec0b52e8e8fcb05b4eae723a4b9fd0502ab8a109f0302008906d6d2908af3799cdca2bf04bae2f78bc104e498d7c5f501cc889d97a70507819e1c9245000a7301000002000a02c40106bebc8794059e8481df07f1e1a9fb0bb6dddfcb0d999bfab30e8abb87e70fecf9a2cf10de98b08308259b05dd0302008902030df78d8f0101f9ed0eed3d0006019b0134cab89d26ddb4b124b5f3df1fe6f2bb1dbfb1e9050dd4fe27a51a000a66010d99b1cb138298f71997b2d90ccfb2f106abb2fd12e4ccd30cc0ccdf18f9e6b50801a4e60c872600063601030313fb9babed16bcc2ccc12790b3eacf3daaf5bdb748b896a6eb4dfee6dbc5598c87c4f95ed2d7f9d3080981cb1ff43000083c01030301b6b8fcd1013cc1c252d803030089000002ff83cd8309b0cfd7ef05dca48f810cc9b5dda508f58a94b70503a7cad001dae303020089003900053d0102b49fcdb80384fcf2ae02939bde8d02e3f9838304fc86cdf004d690f1e576d3818101c7b0a5f7083f8b8e54b7030200890303050003030500000000003d00
      (by decide) ⟨55, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_95Block96 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨47,1,false⟩,⟨103,1,false⟩],105,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      9 640 0x20301c501900082030302becdad1cf3f88121a7bf8f2a8ecdab2ec294b90548b207e32300054b0105049c0104cf01c600824cd394816cf5e0a519c6b1ab7d8786b729d7d7bd051f83058b1f000502cc01efcb8e87428dc48303fac4c9ad02ebb0868102a3e5e4ab0501d9970dbc1d000a01ec0102fddaf6db06c18ca77f9ea7c903d7bc8ea102f0d8de8d2ab4e2c303e9b5f9af01a391fde50806e902b10302008943fdd0fd46f2ae913791eaff42ceb6e717d0e4db32edf3d507f0a1c9238db0c3082fdf06a8530008410103ee89e703f0e8e301a4d8cd03f298a101a6888b056aef09b9190006200138ecedb529f6aaa93bf699e75ff5f8e371f5e8a10502c0cd10af1a000801bd0107a790b4d104efbdcdb506bfafbc9b09df9399e70baf8588cd0505ec8a19801f000627012cb3c19df301eec3e2e89f0ee6c0b4d102cfcbf3cdb56feed199e70511c49e2ba80302008925000701bd018bc1eada9116a49593ccf50183eba3c8db15cca2fbf1e31ff0bee886a72bf98bedc90ad094f8828d0fe2a2ee8caf0814bb04910302008903dfb1f6f707a8f2d8b3019fe5fcfd06beaedab5058dd1e29135a1feff0784c7d4db02ac97f1c908018f9f0af86400086e011af18fb89f1ec5818efb1f92feddb520aef9faa920fcf7c8e30507c1e81cad1f000625012082fbd9d92081a8d8dd0ad6a99df36080d4889f4ad5d4cdb50534ccdb4b8203020089230007010100030301848aa6a52c83b7b701c5f7ffbd0303addf12fa030200891b000c500102030182e1ba8701f2c9ccb32bcb93ad02aabdd5c963bf9cc30520ac0599030200895694aca124f6b7c55fd790eb0ca7bd97478896bd0507eadf1cf903020089000003030045000504010303050000000600
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block97 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨47,1,false⟩],105,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_95Block95 (.cons rankEightThirdlatecomponent_95Block94 (.nil)))
      13 356 0x28f80b8a803c5ffa9de0197aab8ca034fd9089e0302008918000604010501000704010601000506010500030303030600080193010182c6c2db01aadee9a76ebd98a901beeafccd0182c9abcf0524d506840302008902d1f3f2e506eff5990291c8d6f702c49488b36c86d891050fa003f13d000a4a01439dcef138cdee9516b4c4fb33a5fde7118cd4cd056e810ab90302008915baa585e4af0998fdcbcfcb0793b781f6e50388a9eec5990182e3a4ecb3052de006de0302008944000701a901066d01ca019c008205000a310132d9afbb84952ca5c3c1a7a92b9cf1c2ad97298bcdc4b8f32882fbc5bee10514b804c02300062c01060003030500000005d1e9a9a4048eb0b58201f0cde38c03acd3faf1018ef1a8fb051ff805d00302008903032c000638010203018801830082048cccff07f4c5db08c5ef9509e8c2890ab9ebc305018db80bec030200890000010600810000010700810303063500120101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block98 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨47,1,false⟩],91,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_95Block97 (.cons rankEightThirdlatecomponent_95Block96 (.nil)))
      12 615 0x4e1f8d08a50d4ded922c8f1dd04a8a9e7ef02f7f397b40bc2fb9f06f29192a702e0eda0f60868d4098b2a00060289010501000704b7010601000701d4011790a7b706bbb7c307dae2bd11b4eca50a99b8b112d4979f0bb8e3ab13f3c2990846cf07c425000618010986da9d1d94c3eb16e5a9bf0301d3ee0d871200060189010da9d18a0b87eecf020bcb8422c50e000601b20101a5e7c1932da0e3f301afe99dd137a2c0b10f8af6d101a5e1f99b7dcaafbb3acddf9b12b695bb0583d29b50af93c042fcd0a01ae586c00d04fbca16ce0302008918e091b49c1adba0cb9a0fa8dfbccb11a3eed3c911f7c985f317959c98c317e8f6caed19e485e1eb0822e18c3b6e000801d8010504010303060058928d36cf8544d7833090d760e6ff3e98d56eeefd4ca0d30829cb05f20302008903030bcdbbe50102979e0fa3030333000602a00106ffb5a0bf1da8a2c09b11d7b8c89528bcd990891cebef9883050fa2d428b61f00087401053401c7018b00820ac6af991193cf9d1795a4b30bc4abfb05dbefdf11c681910bddc4f517c7d6a70801b8960cb42b00063c01020301ba018800822ce4fb8aaf54fea49dcb4caaeef8e503b2b7a7dd3b8484af9956eceaf2f732b0cf8ab34e99b5ce91080a899f20ea030200893a00062a0102bbc6aefb0143d0ab550a0007130108bca3f8dd0103d9b2b301e188030300891100066601030304e6e2b2a404f0b699a705bdd4d1bf05c7a8b8c203cdab9ca805e4a3edcb03eaa6d1b103f3fab8b40802a38f0fcc0302008938a3d8d6a9339fdab5cd5287c2c3c330dddba59f4fc5c3b3950546c0d956ed0302008900580005040103030503000e0101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block99 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨47,1,false⟩],83,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_95Block98 (.nil))
      14 560 0x30303030000020306cd040100000203008003030000000001ff1a0005080101fe040200050008029a010d028c01098f9eef0af498bb03d1b2e9035fa80996030313000603ef0111c7fd950ed9d9d904f39df30302bff70ff11200060183010ccb8cb10d8598bd10d5f99d119085a90ae7f3b612bea9cd0c9697da0cd0a3e6082fd3069025000a018c0119b499b101988682dd08bc88bb05c5b5daef04b5ebe0cd051efb04f8030200890693d292ef0dd591ffdb0286c686a50793afcc9d09d9e4af990afcfee0d70dc3b3c3d30ee6cdf5910807bfe51bc24e000601830111b5adafa80baef78c8411fbe5bb9b0bf5af97f71081bd94aa0c8cecc6c81098fac2fb0a92c49fd708018ef90acf2e00070192010501010d0296010702920103030500030307000303078d92ef10b994bb02af86a508cec69d0bdea6990da6969710b5f69311fde691085cdf08c72f000618010ea2e5a704e0f78d0bdff5ad0302969f0ee812000601830110a4e9e20c9dc88a0287c2ad14a4a8b80489edae088ec3b00e9890890a90eeb10829b805db0302008903030500000007d4bee9b15fef9ba505c19da2d30694e0b2e70286f5bbcd051af604ce030200890fdfaae6e70eacdecfb35a00054c0106f4adc7b504e49fc59103dc98c3ff01cc8ac1db4483c0c90806c2de19d51e0006340108f1f5acde02d78cd1881098e8f9b909fe809de30ef7e18e8a0cb5d1b7ac11afb2a7d30b94c9cbfd082dd39843f30302008932000901010504010303060300060101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block100 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨47,1,false⟩,⟨79,1,false⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 267 0x4000606010625010c028901670202871a6e4501a206240c3e0b47490c0502000000160005040103030503000504010203070006cae1a8f9933bdac4e2af02dfd9888d9d05e0ccb1a1f10884caf4ccdf01f5c490b5fb0499c2d3e0e90718cf04b403020089030302b7c2c5289f89c90ca6e18b20859e97048cf5d95be28ab129f4bcdd3fe9e1f30dfc949f23f1b9b50a01acaa0bd46600086601050101030702000960010ad9afe504a0d7e90ab3c7eb09e7f7f70ffae7f909c28ffd0fd4ffff0766c308ff0302008907bdcb8fab01cd8191e704c29dd3850aa6c5dab901c0df9bd707ab989e930aa0b4dfb1073fa3cf4ff8030200895200060a010107008104000f0101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block101 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨47,1,false⟩,⟨79,1,false⟩,⟨83,1,false⟩],85,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 109 0x50601800303030300000700070a018702010004000b3f0157220282019701807f5b01b41e0402010c11000601010738010a1f017702010004000504010203080300050901010700810400090101005f02010005000504010303050000005b0201000a00050401030307000400
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block102 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨47,1,false⟩,⟨79,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 610 0x20301b801a40082030321c1a9f51988e8e90b95e3a714ecc8a306f9c2e10549dc08f023000c01fe0104a902970082030303b6dfe3df028596f9bb02bcf5d8f503acb397e903e491f7a30501dd940fb12700065f010701c901d189b4d30190baf1ff70ade6f101d2c3a2893093d0d501b2b696fb1086c5c70192a98bed0807bf02dd0302008920bbf6c52e84dbf93ce592971ebf9abf0fac9ed32d9fd0dd1e8cd4f13c8086fb0834b9079b030200895600066e01028aa38902cdb3cd58e18302eefbef7aa9a50510a1048a0302008937c6f895bf3da691899b12c2a887954095ddc38915b1f4c1830571e70ae539000a29012bd98980bd33d3b6dbd10ec8add5bf119be7c99b38faaac3890502e09612d81f00052b01070292010688bf83ab09a5af81b708a2a7d6b9069c9980bd059991d5bf0513a19e31ba1f000c01b8010195fcb7e7f910cfede4effd1399c0d786d30d9da3cd889b18ace6bbb3ff0fe6f6bf9ef11af6b9adcad512b0c9b1b5c70816bd04dc0302008904fdfed9cf06daca89eb06ffabfcc504db82fbbd07c8efe1f904ffe4ee9707edd1d4d305a4c6e0f108019dad0cbf67000845011dc9a9b7248aa2f325958cbd27aadfd128b5c99b0508a0c320b00302008952a191aa8123a0bea4a570e0cca3ab0be094e1b759a0a2e0bd0539e3db55d4030200894100060101061f01028399a4ed028dd4cecf01b5c2a685030492c615d21500064d010c4f01000002034b90d88f67f8d5db1985c88576acd4c127b9c6eb052cd605f803020089458dc5a93aa89ecd1784c1e334f5cb9f11d1eeb5050ae985218703020089000003030044000504010303050000000600
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block103 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨47,1,false⟩,⟨79,1,false⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_95Block102 (.nil))
      11 352 0x30306b7020000020306b604020d000601930105ab0401000003030000000001fd024a673577231c0901ca020d0a0501fb0203000022000702a5010504010303070031dfc94992ad54ebdf0339b806dd0303008902030981b7b1078cf5950ac7ecbb0692d48709cdcbad050381d911b83200062701020309da87dbd713abd88e93039e82c99d06b99dafb119e28ddabb05158bef2e93030223000801a00102030fcbdbc113d1d3e50ce0cdeb0b919ff315d4cff704a099f90ee3c9fd1485a1ff0801feb20e952800062c0112b9c8c7188d84c32bf884ed20ccc3a553ce85c134b7c3cf67b985eb48a2c3f9080df4e225be03020089000004c1c1e103f0a18501c0c0cb01a5b5d703ba8b9d050197ac0af60302008901ad8bd2f3015db4ca619055000613010ca6b3a4a501058df0880280fe03030089110006230103030597d886cf0289bce9860261b1af639603030089030305000303051d000a0101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_95Block104 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨47,1,false⟩,⟨79,1,false⟩],83,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_95Block103 (.nil))
      15 156 0x30302000a780134010009780103c5020005080103c40200107801056201f9040103000a7b010827011bed04010005000750010ae702000002030ae6040200000d0005120180030303000614010cdb0401000002030800050101062501030885040100000303000002cb0d00061901ca0402000400050401030305030005190102a1020005080102a004020005000504010303070300060101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block105 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨47,1,false⟩],81,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_95Block99 (.nil))
      18 137 0xa0180010627010c6a0167026501905903015601b4244f34300123020e05020000001800070401070003030505000504010203070004d6a1bd04deb5850efd89ef0f95c4c704ff83a512d2c9dd058796ed08bc88bb0fa5ebd712dadda50a5cf108c70302008935000901010d140101040081020307000000000b0005040103030603000a0101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block106 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨47,1,false⟩,⟨73,1,false⟩],99,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 639 0x382c0adbd39caada90189ceebcb0180eae4bf01d0efa2e10198caf6f102f0f89fa501e8cfb59303c0fcddc702b8d3f3b50a1ad204ca03020089030315afc7f30be4cdcf06ff90bd40f384d13c8dc7bf35dbcba732c2cd9b30f68e952ddd90892c90d1830a01babf0c906a000a02de01061c01750201950801870179351501e85e0230010c050214000702c0010502dc010a038d01128fe5b50998d1f90e8ca49b0685a1e70af8f4890281e0cd06f5b2ef07788909dd0302008901f2cff1a70144bdab5395030332000803ba0102d5e094d79303ffc1abd1ef04d4b1f78f9d08d1d5bbffb109a6c687bcdf0ad0a79eb7bb0ba597e9f4e9070ba802fe03020089730241021f0584246a2b0f0e620c010c0571020347000601f1016f021c19322e0183018d2409393501840408010e056d020193184a3068019b087001242d6d01010e056b02052c000801d0011d8cb2851681a78912bbe1cb22d7b0d71f91eb990df693f11886e09d0ab0ceb314c19adf06eb88f50a4f9907f3030200890596c2b4ed14bacaf49106b7b6b3e308f99eb1cf10cba2d1a10caac2bbb90a9a92b0c513fcc6db8b11ec96d09705f9b29add0a2d95b243c569000501c601051e0103030700127d1310280199018a0e4001b412120190420601100000000303081f00050f0100006b02010500062c01010700816d0209580e303501ca3b1f01d7020a050200160005040103030700010600810303080b000b6b0103f9ce9feb61cbbca701c1b18ac501a8c4dff90288aaae9703c7f5cad304a7db98f1071d8aa23698030200890288f7ca948302a1f0c1b29f018183b781ad01cbee9cdc812b8192ab8f43fa89c9ab01fde08b98b90710caedc903cf850302008960000b0101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block107 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨47,1,false⟩,⟨73,1,false⟩],85,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_95Block106 (.nil))
      17 247 0x30300800303010500810a000537018b026771072201bd01b20c0c48064235070604010101120501890203000001aa071407461f6c01b4181934074847010110310005280101e15624034e70018e1c24125a018708020e0000003842018a0191680f11019106010a23000d010108018901010700810005000f390179020100001c028213364c01019c0962133339630801011000001a00050401020308000400064a010800010500810000000900094e0161020103000a310100005d020100060007040107000303000073020e391101c945019c01c1450c030a05020000001b0005040103030503000504010203070300080101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block108 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨47,1,false⟩,⟨73,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 521 0x5250182030308fdadc303eccaaf1a8d98c101a498e517c4e6f7054386099e1c000532010703ad0104a302a90082030303efecfbc901d4c0fe8d02cffa8bc346eaffaf01c2a48ce50501d0ec108026000c01b70117aeaa9379e489ff07e4e3b101f6febea901aafef9f50184ff97db38ffd3a712fff18d0833ee07c003020089030301a9a793010fbc049f0303008934f9ffe2e939afc6baad25f0c98aa33bcaa9e68f288bacb685056ca40b9d5900082701379de7e4bb21e9adeb872a8cd0b6e93ad395cead42f6b89a8f0502c4ec131e00072b010602b2010786a9ff9d07fccaedb1059ec4bfdf08b7dba4bb05d9d4f6e9051385c533b91f000c01a6010993bcf6c69f03f687e9d4fb14b9b8da83f507d886b5beed01a7ada39ca9189bb7a5ede711eade93cba30ed2b1caba810814de04f40302008901b9b795d907bd99f0dd05e8bee5f377c4bdbb02bf88d09f07a2ec80d16aadc5b505ce90f5e7080191920cff650008350123a9bcad0108a3f421d7030300897c8bb39dd747bbe5889329aebbdf9d6d9492edb14f86e9c4bb0539fbb0598e030200893100050101051a0104ee82eb0103feee16c1030300890e000a53010000020301c59cf89d33ac81f601dccbba9d5ec4f4b11fc1d1bb052dd10696030200893eb3c2df298befab14e6c0f550d4a7993caef8e3050b86ea22b1030200890000000003030048000504010303050000000600
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block109 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨47,1,false⟩,⟨73,1,false⟩],85,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_95Block108 (.nil))
      13 414 0x80601071601f3040103000a48010802d70103990401000500093a01298d0200000203298c04020b000601b60111eb04010000030308000501a801d5010005080102d40402000006000702d001050401030307000cb4e0cbbc971ad58fee88da0491caeebedd12ecdfe2c7dd1a9aaa9ccc9d0508da02d2030200892ae380bf0182d7b5cb0ea1809521e5c4ed2bc7e79901b3c2e1a701bda583d33f8cabf1083cfa07800302008957000701b6018ee8cb0103a1b212920900066e011abece911bc686f52ecf86db1c89e3a72f92e38d0516e9e3308103021c0006018001020303e201c2008212d3abf710fdd093069be3fd05eca4f505d4c5b11086f2bf0fef92fb05a586a9080293a60ede0302008900006dc5bfd94fab8add409df09f030f879026ff4600061f0101eaabed0101b1a00be90303008901f2bd919501658ba86585190006130107f08be8930105c3cf98028bab030300891100064001030305b196cbde05839dcf9c0293d5eb8c01e5dceeca05d0e6ecea5bf1f98404c6fbf7a4049982fae20869b1f6679503020089030305000303053a000e0101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block110 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨47,1,false⟩,⟨73,1,false⟩],83,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_95Block107 (.nil))
      15 183 0x3030303008000005d02d4487101ee02c3351a1e0501010c1800082101d701885201b60c0701d82001a6130a0f00060c0105008103000944019d02010000018802920d01a8302a07207b0c486c1e070e0000001a0006640142019c01bd2b01af01b82301b12424454b180b010110000018000c1c018f0201000400070601030302000e1c010187020104000a080103030803000a010100690201000500050401030305000000650201000a000504010303070000000600
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block111 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨17,2,true⟩,⟨31,1,true⟩,⟨47,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩],145,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 188 0x4a0901b402e501dd7f0521232302010c0000004c01a83c2901db4a01916f5e470a030c0000004b02cb211501b42e384810090a33000b018b01061b01010600810400077301a3020200051401a204020004000974010662010199040104000c5a013370145f2f48525730480c0902020e000000131d0b52613065062502a10a000000653c480428016a202f720a000000301840012f01c1306d0a010c0d0c3d000b1c01010700810000000003030303080003030811000c0101000100
      (by decide) ⟨72, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_95Block112 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨47,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩],107,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_95Block111 (.nil))
      13 306 0x1c302000601a901c20402000070045b0901a62a01d701a401940c019d3b600804011000000001a12f6d07706001c31560536b26600a0102100000000b072101a30101f801d95901c83d1f0202010e47000701010501ef010e2b01b5040100004d019101cc3348315b7d1801d90a130006019601061601060100061601051d01b304010300057c01094101050f01a90100060f01a80402000000000191020000030301900402000002031c3102d3317a0c01b0019301010a00000001060081000001070081000000007d0201000001db031d1701913c330601cd065f130c00000001a412381301d548125f0f01a036010c5d000601010504010303080300060101006f02411102171d018a301608130a056d020189041b4b10020e0404018e02010c05040024000504010303050000000600
      (by decide) ⟨53, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block113 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨47,1,false⟩],75,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_95Block105 (.cons rankEightThirdlatecomponent_95Block104 (.cons rankEightThirdlatecomponent_95Block101 (.cons rankEightThirdlatecomponent_95Block100 (.nil)))))
      19 125 0x33019871018c029f481878593608350b020e000000010100810000010400810000000079020126000616012901b04c02322501d21201904501030c10000a0101053301050003030805000b33016d021870033e254e3c240c30481206010e056b02030000010300810303050000200005040103030703000e0101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block114 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨47,1,false⟩,⟨71,2,true⟩],83,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 200 0x303030300052c0101a23602b00180082d5d01a8130206010c11000a01010629019301000e29016b020103000c3801053a01050191010183020100000203008003030500000063026b1841121d250601844201060c0c050200230007040107000303008000000303050b00050401020307000e999fcb089cc6db0cdca2b1037ef70a8103030089029986c0cb038f8bd18701dacc95e55dd7c09903889c8bf703d6f4ec9f1f9d95b302a2b5b0fd02c9e1e1916df5f5db0a1edef637dc0302008952000f0101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block115 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨47,1,false⟩,⟨71,2,true⟩,⟨79,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 235 0x2000619010801f6010d9d02000508010d9c040200000303008003030c000b4701bb02531a696103f313071604010a0501b502496c090202b70e0a180d0199260d0c05040000032d01a72d4901f1484801ec350a000000360008019401096701a9020101805730024553494801a335010c0501a7022c1f26024702c3180c4404057f0a01010110050400004d0b6c018b02810194110f36130a39000718010c0f042e455a3462071118780c0d0e0f00081c01070101081a01019d02010400060e0103030800010700810000000b00051101770201000400050401030305000000000071020100000d00
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block116 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨47,1,false⟩,⟨71,2,true⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_95Block115 (.cons rankEightThirdlatecomponent_95Block114 (.nil)))
      18 286 0x81c0107b90200060801b801000b1d010902950104970200050801049604020005000b0e0103030503000704010700030355bfa2d524d1fcc95caf9dc70c9ba9c343f8cac10520f60698030200890ee995a6af23c8f8a9eb2783c8eab54ddcf5f3bd2df8e9ebc95197c6b48731b3baac9354d296f4d10862e40adc4e000a019901020306ed028b00820303050b00050188010ca4de8209c996c6028983e70dc9e5ac0cd5f89805b78ef804c3a1e401e7daa808418e07950302008903030500000031deecaa3490b58312bbb2f514ecfbce4de0c28343aa849c060a9fd22095030300890a8bcdd0fb0b9af7e19406dce680e307ec9090fc03dea7f5dc0b9a8ec1c7078ca6a6a7089bd0b6c00847ddbf558e03020089018300170101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block117 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨47,1,false⟩,⟨71,1,false⟩],73,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_95Block116 (.nil))
      16 278 0x13eddcdea5e724bdacddf3990ae2aac787fd28f3a1e8c69d0f989fd1db811fe7efd1a8b30dd18ba2ecdf1ea0dba2ba9104c5d98bcef51595a98b9ca70a07c70289030200890000030300804b000501010301060081000007000b6201e70100064301e6040200000500053901db04010300054901cb025001840b4401fe1d48432a6704010c0501c7024b019071624705206c3101a80a0501c50205000001c92b0005080101c80403000552010800010700810000000900082901bb02630112180401421a157a180c0c3048160102120501b502030000030303030800002300052301018702053f01cc6b180804480d2a0b2a180d0e050200160005040103030500000000007f02010000000e00050401030306000400
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block118 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 426 0x2030303008000000181023867153c1871396d2c070a050200190008038c01050401020307002ff4d2f72ddad2b36ed7f0e96889ef9d24f2d0a322d8cfdf63d5ee950720fb058c25000601bb0101d10188008201d5eeb11095eba50bdae6df08aed1bb03f3ccf512b3c9e90df8c5a30701e6e00dbf03022a000601d30176bfa2f70101b7e80c8503030c000c01f9012391e0e2effb26b2daa6c7f71196a89da6b51af994e8aea905dce2df8ce707f2deb6f28f08fddca2e4e320b08a83ebcd21bb87efdea10b93d7faca8b0a11a803d9030200891fbee7d917baefdaed12c680beb7168df4bff3119985a3bd07afa6ead102bab7ce9b0707fdf21cb20302008971000601a00107eed9dd22bae6c10aa3fcf30f8ec39f1cb4c9d108d58ce911c3e6b515fb939b1ee9ece723a199cd0a799e09e30302008904ebc993bd0137f1a04b900303008900000000030301a07c008219e79ea993198787a1ef18d6fbde9d16b6b6c8b11686ab84df15a693fdbb14f688b9e9072cc2ad4387030200897800061e01060100051e0112e2f0c10106d0d819f00303008903030500030306000303051900080101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block119 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩],83,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 463 0x303000003030507000704010700030304000601a50160e99ff138ccda9543c292bb59ad838764a2bbad0523c408ac030200891088928d78d0b3e131cba5af289ae6cb65efb699051ca707b936000c4d0127b0d7d326e984bf2fa1b0f10cf8ac9515b0d8c705688f0eba1900060290010385938ae8a704f3a4d7a30181dbd8f88d02fbacc1b9e103f894f5dacb055d8a0cf322000b019b0107019701068c03a0008206000c390106909e800691c2d7069be88f069d8ce60491d7d006a0faeb0495c5d50496eaac0848da08d025001402850101afd5cbc71296aca101bfe8d2e7018ba8f38502b8fb99cb05349107e50302008902d8a2e8e903b2a38ccd72e0f8a303dfa39ebf019fe18a950529c406fa3e00087601061a0103f402900082029ab6c90101f7c110b203031200062f0102031de5029000820abafa88ab09c5d0cab709b289d5b9098afbebbd08f7b4f6bf050ddded2bb0030200892b0006300120b5acb0df55c9cfc1bb5eb7d5aef57093e189e97981e6f7a3050be6cb26db03020089230006410106010007410112b0da8001a989acdd04e78386f406909e8038ade49f03ca9a969703fcb7dcb6059390af9308029af20ef80302008903030500030306000303053a000c0101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_95Block120 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨17,2,true⟩,⟨31,1,true⟩,⟨47,1,false⟩,⟨59,1,false⟩,⟨79,1,false⟩],267,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 137 0x303305903bf3101f331024801cc08021000064b010c7c01f5010006210108410102d30200065101d204020300073601c9010006360103030800028b226102816e2c0724663646030c13000601010b2f010501000a2501ad0100062501000002c1020500051401c0040200000303080800080101000303029f04010008000504010303060000000600
      (by decide) ⟨133, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block121 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_95Block119 (.cons rankEightThirdlatecomponent_95Block118 (.nil)))
      18 254 0x97401081901b70100054201a5020200050c01a40402030008290102890403000701930103030080000001ff0800064701fe040203000a019201053501ed0401030011019f0195020103000a01b001060101065e0101f9020000030301f80402000001ed02285f2e236b01d206018c637942070c0501e9026c2201b33c1a663528018b4e06483c0606011005043800051601d901000616010501000507010303000300060e01d302010000030306080005480101c702070189191b01a91b440c31010a0501c50203000002030080030306000303050000000185024a3806071d392106063030310c0501830203003b0005040103030703000a0101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block122 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩,⟨73,1,false⟩],191,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 202 0x51801800100085c01051f018b0401030006018401063d0105b5020300053f01b401000701ae01083701c3010007018b0180030303030504018c019a1d01ae722c043b094408010e17000b010105210107540104850200055401f30100061901f2040203000647010303050300063301b50100060801b4040200063901030d01cf1001f5020d01944404018c02030c12000f0101051301dd0401000003030000000003990d0005080103980402000500050401030306000000000002ef020000030302ee040200001500
      (by decide) ⟨95, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block123 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_95Block121 (.cons rankEightThirdlatecomponent_95Block120 (.nil)))
      17 160 0x20005060180030303030500060a010501000a2401b1010006240101e801ab01966c1d02d90805080d0008010107140103950200074b0105470100000200050f01eb04010300052d018b0100050801028a0402000003031901be5b0c0c0702124b38018a1006010e0000000303081f00050101052101b5040100040009080103030600030305070005100101a1020000020301a004020b00050101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block124 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩],61,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_95Block123 (.cons rankEightThirdlatecomponent_95Block122 (.nil)))
      21 169 0x303020304000862010a0c010203020307000203070900070401052801e501000f1001c7010006100100800200061201049504010400066c010000000300062c01cf04010000020300800900115e01d7040100040005040103030700000003030303080003030800462065029b53240c7213523d3501010e0021000e370101df020300051e01de0402000400090801030306000303050700070d01020301bf040106000d0101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block125 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨47,1,false⟩],53,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_95Block124 (.cons rankEightThirdlatecomponent_95Block117 (.cons rankEightThirdlatecomponent_95Block113 (.cons rankEightThirdlatecomponent_95Block110 (.cons rankEightThirdlatecomponent_95Block109 (.cons rankEightThirdlatecomponent_95Block112 (.nil)))))))
      23 413 0x4c3fdde9105aca9f3dd02c6d6e6e407e5aeb4c104ffdba7c806c283818f03dcaff49608fb87c1f30695b4b4fa06fde0cac604a79cbaef058fc8d0bb02a9f5c3c205e985a2800383b2958707c8cd919f04e2fa84a603ebdeaad305cba699f204d48ac09f01eeb7b3a6151e8f03dc6e00052001057e01668bbbe24f89c2ef47b3c59e71f1f4fc040e88b41ce7030200891a000756010504010303060016d4e4dfead708cbccd5f2a90cd2c5c4cfcd0cf0e3b7ebed10f7dca6c99102eec49cd0e30f83aee8e8cf7a96def0a105818fcdcdc51791a0c6a3970a0f8f02e84400065701087f01084f010d8899a598d716dedcf7f2a92a8be49da5cd09dfba8ee7ed1d8cc1b49b9126e38586f4e3039fe8daa2cf0cf6acacfca120a3b3d2afc529f9f7a589970a09e602aa0302008902030203060002030600000051000649010501010300800004000916010ae50200073d01053901092701d90403af020100030303ac040c000511016b02000002036a0402000003030d0008120106cd0200061201050100071601030304e7040100070005040103030703001c0101000100
      (by decide) ⟨26, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block126 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨41,2,true⟩],69,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      19 221 0x4f6e294b3028eaa88df5a8e82f5033aa2d5419c03030089030306000303060000000d1701091b018f0d09150f0c4a0145010210000000010600813b000d018f01ea04c805b45f03b105df05e405ac04cc1824120005160105805104bf7505c40db001ea03b3696b01010c00000001d9011730011b11026001018f030e04330110290005430100000200060801051001053b01084d010c36015702167503b93f029c0b1101dd7202a20a055302031500091e01061a0105008103030806000b0101060c0108000107008100000009000504010303070300100101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block127 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨41,2,true⟩,⟨59,1,false⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 164 0x106040007780109520102102610041e69040104404b400301051000000024240a9a07fa01b705862905da08000000021c240c10082c270c782530019d530e3500050e010701000b3d01030306030005040103030800081827130e01d309012b370401b6160d0e00000001001a000a0e010e39010e31010a8ec7dfbfe501038d01c80303008903aab8b30101b7b70c830303008900000107008123000d0101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_95Block128 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨41,2,true⟩,⟨59,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 327 0x1f004b33405e901692506e1080000000a020412486b6d0c231e1e0201aa2b01011022000b02a4014402a33d0b9d06e202ec301908000000040718480601ad1808551b1f21141868030101120000002700060a01051b010700810300050c010500810300093801890100057b0101880402000016242d1a440103010c012f0b014747021000000006c810f2018b1a0a2301010826000a0101052e010501010901a50177024401d40703a304a41d029c01f725090a05710203160006750101060081000000006f021c27180c152929310f019d0a05020019000504010303060000006d0233010d2d01171d17064012090c056b020f120a061510181004051817302e0102100567020105101812130a3001044b10091f040510050600006a170b421d1901171830420501010e00005200080c01050401030308030008010100530201000000000800
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block129 : (⟨[⟨3,6,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨41,2,true⟩,⟨59,1,false⟩,⟨73,1,false⟩],121,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 283 0x3030800160c2e0401c918080405441f04190189050d23021200001b00072f0101050200092901a7021e019a0c05d4450703f103b003b006e10a0501a302030019000549010106008104000701d9019f01000601d9019e04020000011626521b15042c090f18010c000000020818070f0e047f0804010d1723015e0d180a03142a000c3401060196018d01cc02f401c11f28029f021302a50a000000020247010860251f484b06130c010e220005420103030800030306000632016e03e502c1058802f106b33603d04d6b240c0404d137010101120000000604ef05d404be029004d001ea04f7082d000720010303060001070081000000003036053c5a7335551e5014020c190014010100018902000003030188040200000e00
      (by decide) ⟨60, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block130 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨41,2,true⟩,⟨59,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_95Block128 (.cons rankEightThirdlatecomponent_95Block127 (.nil)))
      20 158 0x303000000001b480a1d4468170965018c181609010e160005018801080100095201710201000003030080090006660167021e0e1c1716564e03542d04090c05020000010700811700055401075001030308000c240205230a02544c3106016206046b66071217000f3a0169024a11440f20283d35092c351a0a030e0567020300000303060000005f0201000000230005040103030703000e0101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block131 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨41,2,true⟩,⟨59,1,false⟩,⟨71,1,false⟩],73,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      18 198 0x30300800000030308000860015e02f802ba01c312059504d72403aa040202d03c250e0000002f6e3436300601010555090701a2370e2900072f0108d8019e04039405a404d107941226010a00000002e90aa76905e501a101d83501a3038b240126000c4e010f5a010195020100000303008003030600000001830208281246013f0928491f2a1f0c0502000000000a01b116046f0e036d01b00d06010c3500060101090801061d0108000105008106000d0101006102010000000700050401030307000400
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block132 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨41,2,true⟩,⟨59,1,false⟩],63,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_95Block131 (.cons rankEightThirdlatecomponent_95Block130 (.cons rankEightThirdlatecomponent_95Block129 (.nil))))
      18 183 0x3030080000003030303070003030700018f0204441701320189040d01940473200a0101011005018b0203000002cb062d45596910200a354e0240490e3d000b30017d020100040005040103030603000723017904010000134a180d4c0409106a0d2a1f0c12000e01010504010303080001a91e03823f0722730f202f01e00a01020e0000000503bd21525643226528160a25000901010e23015b023009083e0404300c081c2c0201020e0559020315000d0101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block133 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨41,2,true⟩],139,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      17 231 0x3030ddce6b31fbdadd10abf8f9b0364950ae61300074501ddfde30102acc112da030300890d000801a9010a5a0102b6b3f1015c9a0ab70303008906be8e8b06c4a89504aec9e5030294d0128803020089230005019101052c0106c9a1b70b848eef03d6daa50357c10aae03030089058b9eeb010286c411f81f0006430103030200086a0105c1bdbc0887899e08bdab990985d8bd09a9ef8f09bbfab809e0918a09f29cb30851880a940302008902f788830101f39a11cc33000c1d010303060300051701058ee2850142ff09d6030300890d00060e01030306000103008108001f0101000100
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block134 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨41,2,true⟩],111,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_95Block133 (.nil))
      13 600 0x303039da8c902c4dced0298b6ff030190c80bfc14000601fd01020303eb01d006000802fc0130e6bcebecc514f587e589f924aed2c7a8c706fcada1d8d316b5f883f7a1051aee059423000a02fc01019ef2ce8b038fba8ccb34fbc4d90487ddebeb01ad9fa3f90529fc06b90302008901a4d9939903a3b0cfcd36f386b301dc8198fb02aec8a29f02d7ebe6f103aab2f09503d3d6b4e7080a958923f64e0006330179a0fb9b028be79cba0298b9efbc03ab8090db03dbecf190029ee398fd02cfcff9b203e2969ad1084793c05f872d000802a9010cfebdcf0a96eceb04aa94c507a5b4bd08e384b901b8dc9702f6ac930bdea4b1087cd90ba60302008905ebefcb0102f68c13c8030335000622010a9a8ce93b92a1bd36c2c0c32da2fecf28d39dd50506e8f31df11a000601cc0103030000000015a8f4f40f9dc9c312a4bca40c9990f30fa083d418b4dbf70608e2a621f20303008901c696c780049f95cbfc023db08c59d503033a0006018e0105c0e39b03f8fddb03d7d7bb03958afb02f3e4db0573cc0b8f190006019001029a01b800820600062d010ea6d9c9f4fd28e8a181f0c11fdfa7f39ecf0dcdb5d5faeb04c4bcc7a8f90512c304ba030200892700085d01018aabafd3028cc8b0cf02f3d3f4d102daab9cf959c2e5c503c1b6e0fb01c0cea9c7409a8ded080890b021af2c000a65010199e7e202968a8c02aae59302d49ba102e8f6a8056cf80af003020089021e000a08010306000000030303bab0a6e132899ca503d9809cab3ca3ee9302d69dee9703e39aee990294ecd78d03a1e9d78f0807d4c020d0030200893700150101000100
      (by decide) ⟨55, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block135 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨41,2,true⟩],83,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_95Block134 (.nil))
      17 882 0x9a8cbcfd50ac3cbbee006bce5cebb07d7e5bdc60cd5dcb09e079895f4a50c968ce6fd0ba8e58ae702c7f794c20db18cd68803e2f783cd6da7dc9605eb9eceee0d01d5960c9646000c53010ae2f08fd50ea1e3c68e0acfe599c00e8ed8cff904e0cbecda0298c3d6ab08cf83e39708e6e683990f9da690850c8df799d002f7ccd6b30fccead089069eddecea0d01aa8e0bad47000c3a0101b389fb9f05f1a6c39304a79bf2ed02c690cdc00485c4e5bc03c296cada0581cae2d603a0bfbda9080189c40ab52e000c510104f1979cd404c7c0abe801fa89a58801d0b2b49c0f86fcc1a20c9c90f09b05ac80b1a253ade1d80e89f7eede0582a9c0b60de0a0fdf204d8d2cfca128f9cdcd00d7cb20a8045000c02b40127c6e7c3e1f9208bf0c3f2bd53ec8ba19dd351ade3cbf8bf1b8fa199a89505058e02a023000502b401d9ddcf01f0f3cb01fcbec903019ecc0cc51100081201058d98ed010496df15dd0a000901c101e7f6d2bf01f1e694ab4da7c69501f6ddf5a1529fa78b052ac005fb030200893adea8b13a84b88513ca8dbb13ac92d739c8c2bd050aa5da2138000501ca010902da01ebfe9fcd1fd9f8890b9babe7a709a6eaecdf08accaafbb07efba90e906f599d3c506b889b4f30836d306e10302008902ab9ae3ff01809de1db03a9a3dbb501aaa0deed2adfa0c903d3a6d8c702d3e59aa3029484bb91080d9e9825d15c000601940104afcfecd803c7e69cee025cd3ac63c8100008610101b0eafef702d0c8a19f0385e7acd70368dd09b803020089030306000303060030dd8288ff9b14f180f1c8e735ce92e0b5f906fb80a5edcd27d89294dadf0504ea02980302008901b686bd0197e8c1038afdcb030195ef0c9803035b000878012ab7f6ff019a8696d579a6bf870303f9a7158f1300085b01108a96e801c394d7d701b58a8c860198f4f4e4018aeaa99305268405e50302008919d1b79d0103898212d00303008901cbdb95b4f30292b0a9d5bf03f8b3fdcef102b5daf3e5e5049bdec7df9705099b8720a103025500067f0103030000000008e6c1eca60ba1fdb7a202f7c0cee209a7d2adb60cbfdb9ce07d95c4f604959eb4a005e1a2ebf50830f306c9030200896387ec8d709bb1d101c3e5abdf03d68080f702eaf99ffb41a1e3f503bec39a890194ebde83080bebf624ca03020089000003bbd9cb980399b6f5ee0252f3bf60e4030300897b00190101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_95Block136 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨41,2,true⟩,⟨79,1,false⟩],83,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 375 0x303008001e102163702ec01ba0f01bf1a01a6061f0a0501df021a00086d01cf0201000400055d0108000107008106000720018901000e3f0100800200083d01073701b1023101a302195f6a0301a7180c481579010101100502000019000615017b020100040007040107000303030306000601ff010199020225535e27692418541e1a45020f01021005019702030000030300006f02227e04151c183001904e430a050200300006040103070002f3b0cb04ecb0d303a683cd0301e2bb0d1400052801648496bd01878ed5d10198d3f59b0336eca74ab60303008900000ddfebf5010cb19d23af03030089159ba780d9119f8ac1a709a6d1c2c311d4aea9a309dbf5aabf05dfd8eb8d05f1ba8de101f59dceaf11f7f0eecb0dfbd4af990a04ee861693030200890aeca7f6c2f7029bf497b4890ef4fbfff6ad0bd2f4fcb8cd09af8591caf15ed1b2bc8308eff9c5a2ef1fc5e694810cf8cdced6a504a899efc7b70a02fff69701c4f50302008901aa00110101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block137 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨41,2,true⟩,⟨73,1,false⟩],83,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 516 0x30300800400050e01a304010300060101050801870401000003030203080a000a01af019f02265d018948250c0d0a48380e030c05019d13000e7d01008001eb0202e107020d2601a301892418153f1e5d0f0502100501e902018c2a1f021326780d01d101ae2448483c0a03100501e502053600075101d90211112b0189091601b914583f290401d2070e0502000003031a000532018d02190705181d0926552f01900c010c05018b0203001600070401070002000701010301000a02c90101b502018901836401813c1341480c0d290501010e0501b302030000030300007d02010024000504010203070001ad91cedd028ff5e4d90186d4e7f339db9a9f02a5e0ad8102e7cde6a9139eb3b501deace9c301ffa3c697558becdd0a238105a00302008904fcf181a30b9fabdabf0eb0c9878d01d4a5d5e104e5c382af0e9d8db2d70b87fddbcb01ccc180e50e999b889904dddeadb30a01f5890df37400067b011e8eef9b37c696970194fd8c953fecbc89019da3b28778b68aaf15a4948334b6bbad72db8a810191edb1ab0a08bdaa1da10302008903b6809eccbd02bd87f7b8a104aec886930192808a99bf02d1e192b7b103a9a4b5c4c901d8e8eba39570cb8692bb0398c9f3c18702b0ac8eb0ad0a3bada94db60302770006230144daf9bf010db3c324e5030300890dd2d1f2b101039fbda201ccec030300891f000f0101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block138 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨41,2,true⟩,⟨73,1,false⟩,⟨79,1,false⟩],171,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 131 0x3030200091e01fb04010000050007010103010010330103ad0401000002e70800067101e60402000569012c017c01ab4f301c01f80c610a0d000d0101054b01cf040100000303008003030b325f1f01ab6901cd240e36060606010e1c000512015b7b0f4107330854671d48010c0d001401010002ad020000030302ac040200000e00
      (by decide) ⟨85, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block139 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨41,2,true⟩],75,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_95Block135 (.cons rankEightThirdlatecomponent_95Block136 (.nil)))
      15 606 0x6010106690109f704010005000504010303070005f99ad706efd8db02a59dc9037cba0ea91500061001069ec0d70103c7b218e703030c00063001019286f983012ba406e70303008927d9aeb947e49dcd40acf6b331bea7ff2a8780e5050abde725f22800096e0103010006019d01048194c9b10795c29bf504c1fdd6b307ab8ff5cb08dfd9859704d7cbb089068c94bfd5028486eac7083c8407db0302008925e3f3a702ecfeafd302d291b5ed02aeaae8e5029cb7c2a10293bdeeff0281cac8bb01f8d0f599080ec5832afc5e0008350103e1ddca9702a6fde8ca049cceee9302e1ef8cc602a3cf96d702f5bfc39a02b79fcdab7cbfebde087ffcdd71d80302008931001002e80130d7f9bdbd01f5f2fcb7bf5ad9c1c4bb01df94ccadef43fb91baeb02899694b4ed4ab1c48fa5028fccc789a74cc3d580e374b38c96a30291ded7fae526e6aedce101c491fac1a30d04ffc3158b4d000c5c010280bde68dfd01afdde6c79f0e9de7b9e302ace9f696cf018ba9f789933ac9f7c2b501cdc1fd9db97ce1fdd6db01e3c9ffa49b0296fe808afb0192e9ffddbd01c69e80c49d428a8096df0d03feaa13d503020089030306000303060048bed7cca134fbdadcab0df5e0fcbf4c9cea999b2596f0b9af11d3f3c9b919b4a3b38905f1a6c3935bddc9ecbb489accfcc50a039ccd1285019400085b01055701daeeedc1c93daa9dd6a702aeada5dfbb01c8a782f9bf23a3f792e7019be5bb97b142e2abd39501bba3efd7df4da1e7e8cf16a0e3f18701c5e3abed99018ee2a7f5d102bea4eff1e30d02f59711aa030200890203060002030600010100815e001b0101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block140 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨41,2,true⟩],67,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_95Block139 (.cons rankEightThirdlatecomponent_95Block137 (.cons rankEightThirdlatecomponent_95Block138 (.nil))))
      17 465 0x203020005040103060002abb0b0b509e6def2f208f7a8a69e01fbf3c0fe018cbcf4aa07c9f1d6a806dabb89d409e8d8cced08f9a2809906aafe9a9d05cc84bbaf02fde0d5b3028eaa88df0497e8b5c503a8b1e8f1059cc7cbf804ad90ffa45a8e82f501deed99a80895bcc5b207a685f8de1508a9c318d3030200890303060003030600000005018e450d02882b02883e02010a00000064743c02028e2b019e01411e0c010c019f00060101052201093a01cf040103000901010504010c080101060081030308070013029601020301ab0401000002bbcebc03dcc89204ad84fd036eca0ef319000601e6010303018cfdd8bb01baf2e1e90184a082e30303948919e7030219000801c90155b1fd850189f5dadd1cbba9d701a497c9c936dd98c30528ef078a0302008914f3ccef13f4e4db3a8b80c539e0dde913a09fa30509f38e27b63900096d010300000300056501b0b69de103fbfaf7bb0488c6b18a01a0f6d6df04a1dda4a801adc290ae04aea8ddf701ba8dc9fd083efd0883030200890299d9ad8178dd93a503a3b8c98b01a6d29cd3289f86b703d1add2b902d2fabc9d0293e0f18f080fa0bf2cd903025e000619010388b7b7d20384f687d202018abf8b76a2030300891500170101000100
      (by decide) ⟨33, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block141 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨41,2,true⟩,⟨59,1,false⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 504 0x20319eb10c800820303000000000582bea881cd0bcfbc9bc1e101d694e2d5ef0ef5fb95a1eb04fcd3dcb5f90533f709f13100076f0107710102e4e8dcfb5394edd703bcbdd98903b5f6d19101bebf81cd02b6f7a5b33fbfd5ef01b7f7f9d5080af29131dc030200893000053b01abf1d5e6029bb1ceed029f90ce9b018ed0c7a203e185d7a102a1808df22fc5c2b603e2f596f80801fbff11902c000d02ef01072f010d8f0200052f010d8e0200122f0102c30200072f01072b010080000005c3020000030305c20402000002030080150008029f01020301ff04010007000504010303070001db020100000303060d000504010203070047e3aec70cc8b0c321b3f78939c7939d4eb2d9e31397dbdf2883a2a5072ba805ec030200890e9682d6c108c8efc2f505e2a5f98f04dcd69ceb01f68cd38503b8cde5bd0c8ae39df952849bd709a499d4930dcda4b0b10a02af9d0fbb6000065f0101909af8af0182feaccb2bd4e499030abeef20c60303008903b7aad2f9df03e6acc9c5ab05b38d9b910192b8f0fdf501a9f9eca3db01c9a5e680e301d8fbe2efa701e0e6e1a6c901f0bcde958d01f8a7dcccaf0a49b88a568f0302008900000000178795a14487b7e33e9bcbeb0fbcecab09d180b336d1a2f5258ddf8d528e81cf4ca295d719b6879d0a08dba11dd503020089030306019600120101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block142 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨41,2,true⟩],53,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_95Block140 (.cons rankEightThirdlatecomponent_95Block141 (.nil)))
      19 285 0x53101820cb8cafa26c4b4f151cf9ee13dcbfbbe0412bdf52182030200891b00054d0105029701020307000203070700070e01008002000c018e0107c50401000500050401030307000400055f010303020005570105f1020005190105f0020010570104ed0200053e0104ec0402000000000800105001399302000527013992041ccb02010003031cc904040000030302030000000003a9020000020303a80402002400050401030100097701020302fb040106000501010b6501368192bd01ca80e2fe0191a8e1da09f0abe7028f9ffef001ffa3cfa701c6cbce833f93989006bb96ec019abae7ad42999a8101d698eac2019dc0e99e1688b3ab029bb886b471b082c8100ca4e41cd803020089020306000203065a000a0101000100
      (by decide) ⟨26, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block143 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨41,2,true⟩,⟨47,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 198 0x30302000d3901c3010006270105018f01b90100060801b80402000601b6010600810300096201af04010300063a01070100085001a3040100000797039d4701d9018f261f01e1018a490a000000271e220c5b1f17721e0d0a240005060107010005200103030800010600810303080b000f0101070a019b040100000500053e01a90401000000000191021824026207201102475e1a0b0c05018b0203097a3c08050479360a0d0e0c0504002b00050401030306000000018902000003030188040200001300
      (by decide) ⟨49, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_95Block144 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨41,2,true⟩,⟨47,1,false⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_95Block143 (.nil))
      14 720 0x70101095701401919601622263e0818011404010e0005130133236d5a0c063714140d4f0183070e00000012191a44161d17677249266602020e2100080e010a0101070401060100050401030308000514220180040d3f5c32030a100005140171018c0301b0244e0e117c131e070c0f000f01010a04dc0106b9b6e0f1a90104f301fb0303008902bbc0cf0101e6a20dbd1900071b019a9ff2ad0881b1d3b108b4fac3f30305b2e717ac140006270107f58f930ccef4bf0efbe795030197f00af912000503e6018fa1dd910137e2aa4b860a000603f3010186b9cbce8915cb82cbc547c5cfcbbd01eaaee5cdf901ddb5b6cba56cc6edc8e1019ec1bac8d92dd2f1c69577d5adc0dd06e6e4be9938e1b1be9101dbcac7c0cd01ced198bdf95de2cfbbb5018fdd9cbbad1eeed3b8e901fa8f8dfcc70189a0c4fa8301bb9b91f9fb4aacc8f7b73db399f4e301e09caff79f029296fcf79701a1a8b3f4d301ebaaefef9b7abca6ecd701acb6f3eccf3bc8aaea8b2ecefbe7b701d1b891e9f30283b2dee9eb0192c495e7a701cde2b3d4c35cf3ead1ff018eeeb7d1f71dffeecfb31186bfccdf01b3efd5cf9b01e5eaa2cf9374fbd9cccf01befe95c7974e8fccc4d301808a99c4cb0f9bd0c28702a2a1bfb301a58bb7c1ef01d78684c1e76697bbbfa32de096fe8101d0c9ad80bd0282c3fa80b50191d5b0fdf10184dc81fb9d13edb8f8d945e885f8d101e8d19bfb8d1efbf8f0d501c1e58ef39101f3dfdbf3890182f192f0c575f7e3edf105899aebad3783e7eba501d9ecfdede101a1b5d9acbf30c790a9fb62c1dda9f30285aaf3acaf01f8b1c4a9db0187c2fba79701b9bdc8a78f48ceffa4cb1097dae3a901b380f0e5e501e4fbbde5dd748cf4e3993bd5d0a1f701debee6a4b301a687c1e3914f01a7a6ff0181fe030203c100062e012afe8fbb010ad6f520eb0303008903030600000051d1c2cd34b6d49d62ee9ff70330c9a04685030300892a00090101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block145 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨41,2,true⟩,⟨47,1,false⟩],85,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_95Block144 (.nil))
      19 220 0x50101034f060612180c473c0606112501910a05031013000c6001c5020618170d0c082e1235060143046c1d08100501c10203a604ac028807c233038925038e242301010c05042c00060801060100051701030329310406430188660d60412a0606010e12000f0101074001b9024a4801010b0e2102110f323c0c010e11000655010080030306000000019f02053b4d241e06023a0507018505040101011005019d0203220006110101050081000000007d02010b00090101051e016f02031f32090d484c01a40c010a050200110005040103030700000000000800
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block146 : (⟨[⟨3,6,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨41,2,true⟩,⟨47,1,false⟩,⟨79,1,false⟩],199,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 211 0x65b01010300810400052901f10100062901f0040203000d01c301e301000601c30100800200091701c10100061701c00100081701073f01a90100063f01a8040200053701061e012a2c090c48091c0c1710362621040e00001100073201030303030805000d5301028702030005540186040200005a1036657201a1580b09010a0012000645013401061d122b38630b343f01c40d070e10000724014912422f0c491d6d3c27443204010e0f000801010b16010303028f040100000303080b000a01010001f3020000030301f2040200000e00
      (by decide) ⟨99, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block147 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨41,2,true⟩,⟨47,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_95Block146 (.nil))
      13 226 0x297020005400102960402000029018f054e240c060502233903066c3634020112001b000f7201d9040100040005040103030600000001c708000601bd01c6040200000c0a0a6c347f6c160c4a660401020e00001600076e01700d346a062942018c4703010c00055101186101b6061e02c4450305020a000000001100083d010f59010562019304010000163976011c3008144f250a000000180186490c3f6226280f2502012000051e010504010303080000006f3519052f029a090701a31e12070c150008140107008103000f0101000181020000030301800402000000001000
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block148 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨41,2,true⟩,⟨47,1,false⟩,⟨73,1,false⟩],149,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 213 0x65001083c0104af040104000677010303030300000600072401df0100061301de0100065a01051101bd010006018101bc0402000400082201a904010000030307000618012d02e103dd09e206060c02a1080d00076c01076a010c6601e70100061301e601000632010080000002f90600061f01f8040200000500051501d7040103000b3401c30100063401c201000634010303080006075801a92e3438016b1259020c120007270108010006010105190102990200050801029804020005000504010303060000000000030301f9040100001000
      (by decide) ⟨74, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block149 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨41,2,true⟩,⟨47,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_95Block147 (.cons rankEightThirdlatecomponent_95Block145 (.nil)))
      23 199 0x50101030682048302b201c90a9102a06c2402ae01800203b10c17000b0101071701eb010005080101ea0403000722010601800101db02130922261b4e010c100172241e0402011005020000030300801c00073101b7021e132f150c4e1d0e02010a0501b5021c29018a0202252b3c240f0f0303010e0501b3020500000000030306000000018b02314364795908203359061e070c05018902030000019f30061b1c503918270d021620010e000059000b170179020100040005040103030703000a0101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block150 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨41,2,true⟩,⟨47,1,false⟩,⟨71,1,false⟩],73,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 209 0x30300800400050d01030100050f01d90100060f01d804020300051701c30100061701c201000817010701b3018d0100050801038c04020400061401030306030007019a0102a30401000003030080082101cc0184040206032b62460545018e0201101e000a4301c10202195465706f2a15470f320c02010e0501bf020300170006040103080003b9123a01867a481417302201020c12000a0101092e0101a3022a495a096211123c060105010c050200001806040203022042054f2f36061c0201102500080101050401030307000400
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block151 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨41,2,true⟩,⟨47,1,false⟩],61,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_95Block150 (.cons rankEightThirdlatecomponent_95Block149 (.cons rankEightThirdlatecomponent_95Block148 (.nil))))
      18 236 0x61d01530201000003030700060401060100050401060f01008000000400077b0107000303070001a21101f7018c524301b019290606010c00001900055b0106003b064f0a01a8019c181f79019a2e6210030e14000c019401bd0100061b01bc0402000400053301010700810400077901af0100067901ae0402000001f00e23018f0f231e1a2622261200052e0103030303080006000640010f0c1b2173040d3b010a176208050e0000003e6126014708144c02150f010c1f00071e01172011117b074c7701010a0b00061801060081030308000700101b0101950200000303019404020b000f0101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_95Block152 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨41,2,true⟩,⟨47,1,false⟩],55,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_95Block151 (.nil))
      15 188 0x97d010b1a0109cb04010400086501060801060100082801d9040100003c295501dd0423046b01a02c480604030e000000190005220100000200081001b70100061001070100074401038704010400061301000002c10400061f01c0040200051701008003030700030307090007120102990200000303029804020b000b010105040103030800019a051c160402893702c128100e2206010e16000d01010619015502193e020219170336091c02010c055302031300050101000100
      (by decide) ⟨27, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block153 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨41,2,true⟩,⟨47,1,false⟩],49,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_95Block152 (.nil))
      14 390 0x20343d837d900820481f1c28536b1cff303b5c0bf8004adf0a8a90394db82a302d39088e901b9fae2e302b2aacc8c08019c8e15bf37000f01e5010502c4010504010201000502c40105be029c00821ef9b1f52ca6adb932fceb9b0aa8bba710fef9891eabf4cd2582b2af070298cf11aa2800086601019087bac568e3ecc904b6e38b3082be976d8bf9d91d8cd9b145e8abdd5a9694f30182f1e79f01979fd0b50a01c7d50e890302008904fcc681ab09bbeebbe701d08eb1850f8e87e0b907a2a7d5d70be1d0909303f5f085b10749a8aa60bf030200896200063b015ea0efbd43e1de830ee3bb8f468f98db1190f5e756be95a917afddc95cdcfd8b27deda970d9fc8dd0a0dddbb259e03020089030306350006010109370100800000690201070006270108e7020300052301e6040200000000064f3501d7361206034219473f7e4f3702101900070a0103030800000500072f016d02091701213736240c0439132203695a1310056b02030018000704010601000504010303070300060101000100
      (by decide) ⟨24, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block154 : (⟨[⟨3,6,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨41,2,true⟩,⟨43,1,false⟩,⟨97,1,false⟩],185,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 235 0x3030200051101c3040103000601a30102b90200064f01b8040203000e01af010539019d04010000010208180e16042f0c093b0804010408180222253e082401181e000843010501000a01a60102910200057901029004020000041206060401c30506061636021f01c5110210001a00054a010d4601054901fb040100006103ce7302b004940c0297029d30010a1500081901e603ae0687291802b401992b4c1003020c00000003030000030308001c00092d01ef0100062d01ee040200001a0b1d07256208020b190e5250030e1400060c0107008103000701010001df020000030301de040200000e00
      (by decide) ⟨92, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block155 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨41,2,true⟩,⟨43,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_95Block154 (.nil))
      11 285 0x3030303080002c72e6e15060601d0210c5f0d3b180d0e1700060a010700810300072001e30100060d01e20402000001cd0700061301cc0402030008590101b902030005019401b8040200000d4e0b071c734b7624019f040512000501b8015207175201a4724123044002030d00053e0126018d64066601861e06320321040c00000031071c6468091a01a602381d010c20000b3a011656666b0104373005030e01c601010e10000628018b0c0231060301a0013c154f6a02350101100000000105008119000b0101053d01018b0401000049176704250221101f253c010c1300052b013f01aa0c061534230124263d4309050e000000553c0a115e0f2530370b29030c0000000303082600100101007b02000003037a040200000c00
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block156 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨41,2,true⟩,⟨43,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 220 0x303000003970600064d01960402000002d50700062501d404020000242430171d2b032218185d04160a0201101600081301bd0100061301bc04020300085b0102a1020005080102a004020400063a01074601e502360e018508052d441224120c0402010e0501e30203090d26019b150c01480c1002051e0601100501df02050000030303033300050e0105008103000b3701a302010000433936236724687f32090310000713016d01cf067b42505a02781206010c0e0010010100018d02018226471d124929060c010a05018b0203001600050401030307000400
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block157 : (⟨[⟨3,6,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨41,2,true⟩,⟨43,1,false⟩,⟨79,1,false⟩],323,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 283 0x832010ac10200060f01c001000665010a8702000508010a860200062901067a0108f104010400076601800100092d01cd0100062d01cc04020300055f01040418071d474801252102233513220201110008018a01050f01b30100060f01b20100060f01069d0200050f01069c02000601850105e1020005080105e004030006018c01030100060101056201d904010000030302e602d103f502e1028502d00303b060310a190005140119080236032f05010713066906010e0f00051801020610020610170112320319022630061109121300070b0101070081000000000800071101b10100061101b00100081e0104930200050d0104920402000003ed0800061501ec040203000901010003c9020000030303c8040200000e00
      (by decide) ⟨161, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block158 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨41,2,true⟩,⟨43,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_95Block157 (.nil))
      12 238 0x3030200051b010a018d01dd0100060801dc040200060f01030802000676018501000545010384040200000c212621271e1d113371060501010e150005160123202206252b1d1f2801081502030e00055e011101ae0102c3020005080102c2040300054e015938019c06030201b173531e48050c0f0006330106008103000d7d01e7040100002f3537019b067209043d4311161e050101100000001a00092f01cf0100062f01ce040200000927171f3b6b30063834134811125404020112180007330108200101bd020300052401bc0402000001610a282127360f170d0a100010010100030301ab040100000900
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block159 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨41,2,true⟩,⟨43,1,false⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_95Block156 (.cons rankEightThirdlatecomponent_95Block155 (.nil)))
      19 815 0x4e1020005080104e00200074d018003030300050f01bf0100060f01be04020300051501ab020200051801aa04020300080101051701f904020005210103030200062901029902000508010298040200000303000001bd0201000f00050401030308000107008108000c05cf01019f0202c11001562d6c0208190c12070c05019d02030017000704010700030323d4e1b702ccebd31ebb8a910301fbd80e8b0303008901a6bfc4bffb0289f9d883ff55e5acb59701b99fbff99b02afb9cef6bf17eb8fe3d301dedfb6ebdb02c299caafdf01c6a5918cd702a9dfa4d0db75caf981f301d9858cc5f702cf9f9bc39b37d0dcb0af01fec583b8b702e1ff96fcbb01d697f7b38502b9d28af7890185bddfa8a101e8f7f2eca502df9281e9c947c3c2d6dd028eb7e9dee502f1f1fda2e901f5fdc3ffe102d9b7d7c3e501a5a3abf4fd0288ddbfb98103eefbdfb567a98fa3b902ae9db6abc116cef798d502b5c8dd99991dfa9e86ad01e4eec58eb502c8a8d8d2b943ba94f8ed01a6f4a8bcf102ede8cfc4f9569a90b28d02d5aea9e5f53ddfead3890284d491db9102e88ea59f95639fe1c5c901c6d9f589cd12c5c9bae575ffdcfee902e5a1908ca34dd2d0f9b70294c6f881bf02f8818bc5c37392c7ebf701d6ccdbaffb22b8afe1930185f2c3a59709fe8a828f6db89dc69302b4acc4ce9b1cde85bbaf0192f894b8d301f6b2a7fcd7429dfcadef01a5d88ff1f319f0f0a8bd7dab83ecc102c49faaf4c92cd0ebe1dd01a2eafadf810286a58ea3855290e2d49d01b5caf698a129e3d6ceeb018d9dea92ef02d492919af73cc3d2888b02abe58595c51496c682d90283b7f990934f05f38818b4030203df000635010e93eaa10fa59bc50fedf4970304a0ac14dc030300890aa6f7ef8b099688b0970387adbadd0301b6ef8b0187f32d0008230132c98cbf0111d9992aa30303008905d8a4e9a10104a4cda101ebb21b00086c013ac3a5973bfb91cb3cd787e503019e840b950303008913d4cdbedd0eb5f2d1c120e4a29a8b03358bcd499d2b0006390106c5d5d2a9149fa5c3ed1b8c8dbccf0326a3943e9603030089048dc7ee9be307e0cbd3c9cf09ca8dc6a0c5030cede7e50397da030300893700150101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_95Block160 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨41,2,true⟩,⟨43,1,false⟩,⟨73,1,false⟩],207,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      19 243 0x8200131cf0418ed020100030318e704030e00060c0121fb0401040008120117c70200081201087b010ca302000a7b010dd10200050f010dd00200063a010bcb0200052b010bca040200000108040606160222013d082823171d020601121900070101050f01fb0100060f01fa0100070f01e50100060f01e401000677010aa702000508010aa60200062901086a01098b04010000030300800a0008520106db020005080106da0200061b0105190180010006170107a5020005080107a404020400052e01030100061e0105850200050d01058404020000049102000003030490040211000b010100030303e1040100000900
      (by decide) ⟨103, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block161 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨41,2,true⟩,⟨43,1,false⟩,⟨73,1,false⟩],75,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_95Block160 (.nil))
      13 254 0x3030105008100000800054d01af0401000019496504481806060e3c06160634384823021200000037693f302f3160091d3208010c28000f01e2010107008104000a3d01028702000508010286040204000601bf012101ae062914306b3604200c040d00083c012c38120772136c12056c42010c0d000e7101e9020200052901e8040200000c01c4062028010d0b520110120213000864010d5e0101cf040100007659061d2e66180503020a0000000815390902bc0101c50210010a0000000e7301980a3315242a3e1631260c0000000036000b1b0101836227040349731d027b362103010e10000a010105040103030803000a0101004d020100000600
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block162 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨41,2,true⟩,⟨43,1,false⟩],63,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_95Block161 (.cons rankEightThirdlatecomponent_95Block159 (.cons rankEightThirdlatecomponent_95Block158 (.nil))))
      18 187 0x303008004000744010701bf01070d01510201000005000535018001000625011bc3040104000617010da302000508010da2040300051d01030302000a2e010599040100000303000002b50c00060d01b404020000028d0200000303028c0402000000130009210101eb0401000000001501911d415544095223724b6351010e180006010105040103030800010500810303080b000b26015102272f58040193240d1302020a054f02030013000504010303070300100101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block163 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨41,2,true⟩,⟨43,1,false⟩,⟨59,1,false⟩],61,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 286 0x3030400061801008002000a01e7010cc704010000030300800a000a6801078d0203000501cc018c04020000050006510105010006150105e6040204000a01a80104e7020000030304e6040200001b51696a270f018b0c0d253b0604030e0000000d391970076a061f29206c6004090e0000000107008103030839000765017102182a1d041c0a3510040202481c6c080110056d022b461c5128481721230101030c056b02050000320d76030303310e01930501010c000039000537011e11572c2002020d0f2c03262e35040f00053c01332c1905330190182104030a0c000a0101070401070100050401030308000c40390a5a0b0104025b0a0701c60c06011016001401010065021a5b1402024b012c15040a0561020300001400
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block164 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨41,2,true⟩,⟨43,1,false⟩],55,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_95Block163 (.cons rankEightThirdlatecomponent_95Block162 (.nil)))
      17 150 0x61c016302020005250108d3020300052601d204020300064001008002000a1001048b040104000a57010a24010b592a1e029d1015029c0c1713790e000a240103030303080006000622013f6101892c5d0c034602ea3303010c0f000910010105008103030807000c010107270163025b2418060402031b1317311724091b0110056102030018000504010303070300060101000100
      (by decide) ⟨27, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block165 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨41,2,true⟩,⟨43,1,false⟩],49,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_95Block164 (.nil))
      15 401 0x493afa5bc03bcbfcd960211b9ab019a8c0303008919000802c7016a8bfdd10183bdb6d52198d3df6dacfeeb0b889bf565fcec9d24b9d4f903d889a701a08ff0f37faea5a10a01e895128f30000872014485858d45f5afb146edc4c34cbec3af4db6d8c14ed6f4d94fa782e54fcf89eb509f97f750c79efd0a01c0fa0fb1030200890fa591bdaf21c9eb9dbb2adc988dc12a8bc5d1e5339df2c1eb1ab79999f30e83ecc5f723c9c689f9179699b5fd2cdbf2f9ff0a40e9a664f06a000a520138bbc7a90114ab8f2ff80303008904c6c7f6ab14d0e9c8d504ef94afa916c4b49ec906e2df859d16ed80d7c717be99c9c30fcdaefced17e6e682c10ff5fbb5eb0a04f6b8df028af4030200894c000f7301010100085e0105bf11061e36019c0401a4013801d61f04100201101500060a01070081030007430197020000030301960402000b000d0c0100000003000504010303080001d011104d019e72300203020a11000a01010723010183024601a20c2d16101b0446030a057f02030014000504010303070300060101000100
      (by decide) ⟨24, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block166 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨41,2,true⟩,⟨43,1,false⟩],45,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_95Block165 (.nil))
      15 189 0x61d014c37018c02083a01af019528050a0e00050a01060101051101f1040100000107008101ed0b00061101ec04020300074701d70100064701d6010007019b0105490130175a019d4f12030d02306f220e070e100005130135382e276c021d4f1001c305010c0e00105401c30100065401c2010006540103030703000504010303080002170b47191355354737110f0007130126165007019862790f302c01010c0e0013010106110101b1020000030301b004020b00050101000100
      (by decide) ⟨22, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block167 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨41,1,false⟩],43,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_95Block166 (.cons rankEightThirdlatecomponent_95Block153 (.cons rankEightThirdlatecomponent_95Block142 (.cons rankEightThirdlatecomponent_95Block126 (.cons rankEightThirdlatecomponent_95Block132 (.nil))))))
      24 493 0x4cba2e6e2eafe8307e5b9a1c7fb94ef02ccbde0c2d3dca5033d35311c00054b01b2bfab9e2ad5e4ea01edd8db9b65ef94e702a8f28b9821fab1cd0606a7f5119c20000501ed018dede9b04b8fef9602e0e4a6d61e86acbc02b3dae3fc02a4d7cdde06058fbd10bc0303008901d4dda18f0198afe0a9039ef689d1038ba7bca601e9edc79f038fecc6d501eeb2d1ce01dae484a339aa8f9c03a4fcece502ea9184e402ade3c3fe6000053b010399f5afcf01f8bbbac878db81cc02ffa1aaf401bc8df9e202c2f3ea8e7fe0b8fc0386a6e2a4154acc05ee02b60302008906fce1b5ff018ca9cef704e48e989103048a940fc104d1030300894c000e028e0105b7b2c4cba6d35ae1d2b0c8c2ff47c384ccaafad50305f201d30303008979d5e5a7010181b1b457af030300892d000a560100800000030300000800050f01f104010300051f01c7010005080101c60402000006000501010301000c019501018102603f5630062e09112401a234030c057f020300000000190007400105040103030700000001d1e5f2e0be9ef33afa979ed0b29f5bf1c4a39dbab50302fa019f2100050f01dbc8bdcb015681bc4bf4030300890e0008290101e7e4e290ecf1f336acccebb6cd9f7b8bc8b9ffd7b50301f50184030300890303030306000303062800160101050401030305000400
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_95Block168 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨41,2,true⟩,⟨97,1,false⟩],223,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      18 200 0x50701063d013ee4041fb302010003031fb204040e000652010303000014c90600060f01c80100060f0114af0200050f0114ae0200060f0113e5020005110113e404020400062501129d0200050801129c0200063d010616010edd0401040012700109ad04010000030308000a2c010a01000634010ac20200064101012e531e11311e12010c01e1030c0e00073a0103030000000006000a280107c30200050d0107c20402000004e1020900051601e00402000003030080090009010100030304bb040100000900
      (by decide) ⟨111, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block169 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨41,2,true⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_95Block168 (.nil))
      13 316 0x30300000400051701e704010300061701000002000519019f01000619019e01000663010800010600810000000002890c00054a0102880402000024461d4e0b0a25272f1c1a0210010e1500051d011a0b461b0d0d01a71b0d09450d6b1209011000000003030718000501010c01d80101df020005080101de0402000003030c85f9b3268391cf0cd6b0c50306edc11aa81a000633010dc3d7811cedf8a514b0e8b70305df9b188a03030089099ac6e8a505a8add6d90894d6e0f30301d4c2ea0192c12d00092301a1e8d10114c8c42dc9030300890cff8efeef0104fdc8bf01fde11a0008510132f4c0e738d9afdb3bcbe795033dd9cc4ef80303008914f0a59e8911d5b4f8cd1087fce5ef0333d8f348a003030089029c92cac8cd029fba95c2a106e4fdd6ba8b030ef8d9be03b7c3030300894d000b0101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block170 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨41,2,true⟩],83,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 107 0x303008000000e33245372663804361a1804241101011017000724010b0401a73069018f01b901bc120801010c00000000150005040103030803000713010104008103030800010700810000000f000b17015b020103000912010a01010504010303070300060101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block171 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨41,2,true⟩,⟨79,1,false⟩],95,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 183 0x3801b81701de0d02db2919051803010c12000f0188012e0e2d252a018911143e75234a0d00061301600824067c09477108018701010c0e000d52016b020718204e3d222501900d010a056702103a1477192e221d0a3a0c030c056502050000010b5d4718084804240a201e180d0e0000007a0a6b2d09341622360a2c51150744000d3701050401030308005a3547256c024a3e18071d130c000000019f3924070197621001ae3f09360909010e2600160101000100
      (by decide) ⟨47, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block172 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨41,2,true⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_95Block170 (.cons rankEightThirdlatecomponent_95Block169 (.cons rankEightThirdlatecomponent_95Block171 (.nil))))
      16 167 0x62d0110f90408bf020100030308bc04030e00050701ef020200051401ee0402000005000e5b0106d502000845010801000b1c0105a904010400071201ef040103000a0101051b01cb0402000507015f0201030008160104e50401040005400103008003000b4401fb01001844010b8302000508010b8202000811010399020005080103980402000003030800081701030302a1040100070005040103030703000e0101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block173 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨41,2,true⟩,⟨71,1,false⟩],73,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 143 0x303008000000600116e0103030dc7040500056b015a02b23469057d5f03073a0a0000000196053a01b40c040209018701b3174f01070e22000d310113580290020b3b01aa634810020d00071501406e760e0301a41f01f72e0190120e000627010d23017f020100000000070f105a0185213801d5011b1b010c16000c010100710201000500050401030307000400
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block174 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨41,2,true⟩],63,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_95Block173 (.cons rankEightThirdlatecomponent_95Block172 (.nil)))
      17 98 0x94b010303070300076a01008000006d02010700081901061101088b020300050c018a040203000501010d1d01790201030009010105040103030803000b25016d0211540f172d1b281135030a056b020300120005040103030703000a0101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block175 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨41,2,true⟩,⟨59,1,false⟩],161,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 245 0x1b01ae01a60c04090199020130066e018d1001021015000901e501530b019d01a203342e019501c91b06030c110005150157052201c50232023736357d4978070e1000085d01146d01dd040100003701e02918576c1e28131101010c0000006e281c028b0a4013010820000974011d281a10019a0c040203165301456e1210020112000000001800097b0114790198140558019b3c11020a0d000901010d4101bf0401000019028c1002092e32030144163412250c0710000000264212030c036f16427a03040c0000290007220101070081040005010107160101b504010000030308000b0c0105040103030803000c0101000100
      (by decide) ⟨80, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_95Block176 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨41,2,true⟩],53,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_95Block174 (.cons rankEightThirdlatecomponent_95Block175 (.nil)))
      18 165 0xb2301000002cd020500050a01cc0402030006100102af040104000d2a01f90401030009019501066201a1020200051101a004020000000007000a220190018f0201a0019d05050d4a2b061203010e1200072001080c0101b50401000500070a0108080103030803000801010937010199021d47153702070182071a2c02010c050197025d1b421b340b3c4107010a05019502050026000504010303070300080101000100
      (by decide) ⟨26, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block177 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨41,2,true⟩],45,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_95Block176 (.nil))
      13 394 0x400062f010801a7011bb3046c124748200202170e192d0101042047185002031405010003030dd904032100063501070000000e910600050d010e9004020000088f0800051301088e0402040008570107ed020005080107ec0402040005650103010006450109990200065d01068702000003030686040200006f441a153605192a2517232806030e001d00052401003818021447083019774818010c0e000d1801058104010000030300800a000c01dc01030303f30401000000000291d7b5a7d7019fd9bfcca366dac4dec90280bba8edd501c7bcadfffb55beb8a4c71cbfbdb6ed075aa213c436000671012bf3d8ed01918296912292efe30ed19dcf4198bca14ee5a3b904f0b4c50181acc28b37b7d39712bd9bdd0a73f411f0030200892796b280c11c85f8bbf52eb8e7f8cf0d87bbaaeb1fbaaae7c51884d9e4bd14a9f1a2f92ab7c9a19726dce0dfd30cf4a09ff10a21c0dd6ce003026d0008250125909ea3010dfde733d60303008907bf9ec8c50103b1bc81029fde030300891f000f0101000100
      (by decide) ⟨22, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block178 (hcut04 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨43,1,false⟩],45,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩],39,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_95Block167 (.cons hcut04 (.cons rankEightThirdlatecomponent_95Block85 (.cons rankEightThirdlatecomponent_95Block125 (.cons rankEightThirdlatecomponent_95Block92 (.nil))))))
      18 183 0x1af294aac50bc39afff903ebdeaad30301d2ef09ed030300891900076d0187ea8ca30162baee4c9b0a001a01ad010d85d3b4f31acec2c5af21b2fa8dcd0301a2bc08e603a51700087c0124e3d5f6f4cb9b01029c01830c00050f01cd8cb697013cb7b33cdb030300890e000d0a01075301124d010833011ea381c3cd28c9a3e8ad0dc38bf88f0354a606d21400061301060011948df3ff0129c4c634e00303008911000604010501000504010303060300160101000100
      (by decide) ⟨19, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block179 (hcut01 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨17,1,false⟩],39,5⟩ : Box).ClosedBelow (10 ^ 21)) (hcut02 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨17,2,true⟩,⟨37,1,false⟩],39,4⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨17,1,false⟩],33,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons hcut01 (.cons hcut02 (.cons rankEightThirdlatecomponent_95Block36 (.cons rankEightThirdlatecomponent_95Block33 (.cons rankEightThirdlatecomponent_95Block12 (.cons rankEightThirdlatecomponent_95Block11 (.cons rankEightThirdlatecomponent_95Block10 (.cons rankEightThirdlatecomponent_95Block8 (.cons rankEightThirdlatecomponent_95Block7 (.cons rankEightThirdlatecomponent_95Block37 (.nil)))))))))))
      29 185 0x4cba1dcffb91e88fecd9cad0a82ffc4b48f0301f76b4f430303008973ef95caac11ebdafcadb10e8be5df95b8030dcf029e0198030300890303053b00090194010af0e2a10f958dc9058784c307ba8da00401f5a80ad10302008903030600030306000203020307000229000b460104b10259197b0301800504240606019030240a0201100504ad020300001d0006480101850201000002030303050b0007010105040103030703001e010109040103030300000000000800
      (by decide) ⟨16, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_95Block180 (hcut01 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨17,1,false⟩],39,5⟩ : Box).ClosedBelow (10 ^ 21)) (hcut02 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨17,2,true⟩,⟨37,1,false⟩],39,4⟩ : Box).ClosedBelow (10 ^ 21)) (hcut03 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨17,4,false⟩,⟨31,1,false⟩],33,4⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨43,1,false⟩],45,3⟩ : Box).ClosedBelow (10 ^ 21)) (hcut05 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨37,1,false⟩],43,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨17,1,false⟩],31,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons (rankEightThirdlatecomponent_95Block179 hcut01 hcut02) (.cons hcut03 (.cons (rankEightThirdlatecomponent_95Block178 hcut04) (.cons hcut05 (.cons rankEightThirdlatecomponent_95Block177 (.nil))))))
      17 98 0x3034e38008202ab8eecda03a0a5d19601daf8aec602d08f9382018ae1f0b2038adac5a0060882a212c80303008903030631000e01010b240173cf0439f3020100030339e70403000000110005040103030603000801010504010303030000000600
      (by decide) ⟨15, rfl⟩ (by decide +kernel)
end

theorem rankEightThirdlatecomponent_95_closed (hcut01 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨17,1,false⟩],39,5⟩ : Box).ClosedBelow (10 ^ 21)) (hcut02 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨17,2,true⟩,⟨37,1,false⟩],39,4⟩ : Box).ClosedBelow (10 ^ 21)) (hcut03 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨17,4,false⟩,⟨31,1,false⟩],33,4⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨43,1,false⟩],45,3⟩ : Box).ClosedBelow (10 ^ 21)) (hcut05 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨37,1,false⟩],43,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨17,1,false⟩],31,5⟩ : Box).ClosedBelow (10 ^ 21) :=
  (rankEightThirdlatecomponent_95Block180 hcut01 hcut02 hcut03 hcut04 hcut05)

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  change (rawFangClosedBelow [(3, 3, false), (7, 1, false), (17, 1, false)] 39 5 (10 ^ 21) ∧
    rawFangClosedBelow [(3, 3, false), (7, 1, false), (17, 2, true), (37, 1, false)] 39 4 (10 ^ 21) ∧
    rawFangClosedBelow [(3, 3, false), (7, 1, false), (17, 4, false), (31, 1, false)] 33 4 (10 ^ 21) ∧
    rawFangClosedBelow [(3, 3, false), (7, 1, false), (17, 2, true), (31, 1, false), (43, 1, false)] 45 3 (10 ^ 21) ∧
    rawFangClosedBelow [(3, 3, false), (7, 1, false), (17, 2, true), (31, 1, false), (37, 1, false)] 43 3 (10 ^ 21)) → rawFangClosedBelow [(3, 3, false), (7, 1, false), (17, 1, false)] 31 5 (10 ^ 21)
  intro hcuts
  rcases hcuts with ⟨hraw01, hraw02, hraw03, hraw04, hraw05⟩
  have hcut01 := box_closedBelow_iff_raw.mpr hraw01
  have hcut02 := box_closedBelow_iff_raw.mpr hraw02
  have hcut03 := box_closedBelow_iff_raw.mpr hraw03
  have hcut04 := box_closedBelow_iff_raw.mpr hraw04
  have hcut05 := box_closedBelow_iff_raw.mpr hraw05
  exact box_closedBelow_iff_raw.mp (rankEightThirdlatecomponent_95_closed hcut01 hcut02 hcut03 hcut04 hcut05)
