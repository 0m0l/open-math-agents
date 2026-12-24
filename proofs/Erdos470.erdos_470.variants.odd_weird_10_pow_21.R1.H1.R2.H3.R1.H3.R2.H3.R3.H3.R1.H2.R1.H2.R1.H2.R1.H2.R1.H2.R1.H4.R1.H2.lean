import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1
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
  private theorem rankEightOnceFiveonlycomponent_40Block0 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨41,1,false⟩],141,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 207 0x1030081000f91049c0900050a0104ecd71b8705000d5b010504010601b80134bfa4c319eae697339697bb0320f706ad110008320114f2f5e31984a1f70201a4d50e9b0404100007570110dcdc339e050007490105add9c302c88d0700082101065301030401e7d3fd209f97b1469b91ed031ec1069d1300061a0103040a94b1d109a0faf101ecfefd030198c60df81400091c010fbf8f32a00500070e0104fb9bfb02c1e307000d26011fd0b0a506b69e0403008903040600030406000001878f0dc1040300891d001b0101000100
      (by decide) ⟨70, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block1 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨41,1,false⟩,⟨127,1,false⟩],129,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      25 183 0x3040304002ef706f7040300890d00060e010a6301050e01df0100050e0104008103000524019d040100000195540608df02bb35240d0800000014000626010500038d04000608018c04020300061d01070002c5020500050a01c404020300071401ab0100061401030401040081000008000508018d040100000304028001ce008203040f002601010017eab737ef060007210107d18be002e5e2070006130103040000000588ece6e219e2bc04030089000000001500
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block2 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨41,1,false⟩],115,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_40Block1 (.cons rankEightOnceFiveonlycomponent_40Block0 (.nil)))
      17 183 0x2bc006e905000a4c01d9c20fa104000b4c01168be3378105000721010789e2db02e0a107000c4c01d9bec6fc19afdc0700091b01298006d604030089030403040001cd800ef512000b510114e98335e50500085101d5d1fe02d8bb06000c5101b6efb8e118e7e70700072001060601000304030402dabcf304b180cf0201bcbe0ee813000b31011392b235b405000721010690f28502d5fd0700061301030400000004899bddb618d0f0040300891100130101000100
      (by decide) ⟨57, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block3 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨13,1,true⟩,⟨17,1,false⟩,⟨41,1,false⟩,⟨109,1,false⟩],111,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      19 329 0x30401b8f0a9d99524fceeded10207b402c7120007700108470162a409a80400061c0101c0018e00820187fdf18501cecde9c2c90255d908d9160008180107edeff7c501c996b1c10210dec82bbe1000062901020003040205000654011cf40586040300890aa4c1f1dd21eee8eac10201b9ab0ce518000601c101040003040400000001b90201000002e771017b3a02822f01e5292411020c000000190592019601d37d5101bd1e17020a003100090191019d02010000049b2703e42126407e0701130a000000029b7153212f2e03f36d36010a0000007604a1018c040190117f018d692b0a34000725010304060300064d01970203f57f302901852f444d08050200000191020115000a010108250104040484f0b9e2e503e2cabf8eb10203a2bc9e01d9ba040300890304051d0007010100018685a5d20af0b30403008900000304000000001500
      (by decide) ⟨55, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block4 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨41,1,false⟩],111,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_40Block2 (.nil))
      16 180 0x36b307ac04030089030403040002908310b613000b01a1011bd0ab3b9e0500073d0108ecde8502fba40700091301000005f09ab9fc1ba8eb0a00090e01049ced179504030089090005100147eabe5fc10500051001052201001590a133e606000644012101a90195376b01ea01c6270f3669040c000000030408170007120101950200050601910201000001070081090009260102e794ba01d5c907000b12017385c6cd0ad7c4040300890b000d0101000100
      (by decide) ⟨55, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block5 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨13,1,true⟩,⟨17,1,false⟩,⟨41,1,false⟩,⟨107,1,false⟩],109,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      17 255 0x304000599c017e70800073701d7023f018d01e801972405028b01a068050a050214000701e70158b1c8629305000610010501d50119ffc2359d05000601b40101cd0200057001ba36018101c76a02c4019027124536366c1100054d014d018e01e60d01800801a202c40190126c3633033630030201011400000002a56268060702a002a05c346030010c2e000a1c01f0666802c601a2028e62581e36362412010e00001400084901bf0100090a01a10100090a019b0201000001070081019502010d000e010107120103b9f7eb01dbbd040300890b0006010100018dc7b1a90afdac0900061301030400000012e6bdc6c12da2b404030089000000001500
      (by decide) ⟨54, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block6 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨41,1,false⟩],109,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_40Block4 (.cons rankEightOnceFiveonlycomponent_40Block3 (.nil)))
      14 163 0x304030402000304030442e29782811af2e085d902029a8110dd1a00064e010501000a0189012098a93ca705000976010aa7e5ad0382970700061301030400000006ecb6a7ae1be8b5040300891100062c016bb2e56bc5e5021bb504f50b00060f01040000000048d8088104030089030403040304071400050801030405030006200106a4e09202adc70700070f010281e2e5f60f8af4040300890c00090101000100
      (by decide) ⟨54, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block7 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨41,1,false⟩],103,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_40Block6 (.cons rankEightOnceFiveonlycomponent_40Block5 (.nil)))
      15 181 0x61a4c4db3588b5d128f793b3698ced8b109fe9a144a4a0db64af8dc70707bacc1c9f04030089260005150104ea8fd58f16ddcd0404008903040600030406000039ba07c6040300890304030400029fa310f127000d72011d96d23c04000a60010af1e6a00385e307000923010000079dc8f3de1c89c50a00061001050e0103ec9e14bc0500060e0103040041b08254b50800091f0106d1f0a602b0ae0700070f0102909cfcb20f9cef040300890c000d0101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightOnceFiveonlycomponent_40Block8 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,3,false⟩,⟨17,2,true⟩,⟨41,2,false⟩,⟨97,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 245 0x80601030407030005730101b30201000001af024e01610a049702cb11480c010a0501ad19000638010500005be50980040300890b000a0183010404000001c70202b6240701895901a316560f3502802424250e0501c502031f000a26017a019027550183029d5902be7f070e00063c01051601bf02010004000704010700030408050005270101b10200065101b00402000069028001a72b02bc01b1039e166a030a1500050c01080101052a01ab04010000537b667001e002bc6c02e22a24243c0c010e170005290103040800000001a30800060d01a20100050d018d0200000304018c04020000010700811000130101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block9 : (⟨[⟨3,1,true⟩,⟨5,4,true⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨41,2,false⟩,⟨97,1,true⟩],105,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      18 274 0x584b02aa3b018c7901b8180c0c000b2401028302000501fe01028202000501fe01a142039e026c32132701d8010a00000f000c5b01f70401000002b75f019e3a1d2c01fb412b010a00000001831c018f01d7016c2e1a0b19242423020e280009210101b012018e01a201851101c2018e01a26c021909130e000000001a00064f010a4d01e50100094d01bb0401000004343c1b029b036c30227a0c010c1300071c011502ca02e11101cd019201ab01a26c3303010c1300070e01080100073201070a01b3040100000500052b01a90401000047342c01be02c4065e4f1f0402010c000000030405000304081e00051f0101a7020000030401a604020000019b020100120005040103040703001c0101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block10 : (⟨[⟨3,1,true⟩,⟨5,4,true⟩,⟨13,1,true⟩,⟨17,3,false⟩,⟨41,2,false⟩,⟨97,1,true⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      22 357 0x50e01c90100070e01064501b5040100000304070002a802be1e650489061f060c150009660148019001e53b2547180c4c201113093f241e0401010114000019000e25018f0100052501e001b401ae6f02bd3d102601e33c01010c00000014000a410102830200054101c44302ca7104a602604701010a0d00052801080002b37203bb01903101ed385a110f7048160e240110001800067b010801bf01030401ef040100000106008101c302038d24018f6b552401830107091c00056901c1024f19053e64381b5518010a0501bf0205000001bb0201ae4a570801b0564a29080501b5020d4b018101a501ef15225208010a0504000001af026c5801bf02c5201834018d080501ad02030000010700815200054901ad027501a7352a73267711302808010c0501a7020300000304030407005e01a703c72e02c53d01ef0c1f070a0000003a1e5802c0019402a001d4019424250a3f00090d01019d02010400230101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block11 : (⟨[⟨3,1,true⟩,⟨5,4,true⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨41,2,false⟩,⟨97,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_40Block9 (.nil))
      19 367 0x708010502be010602ef010801000552010502d201890269093e0101be450299180c010a05028702030000486e0f03ce01a401814f0601da370a25000a018d01ff0201b41e019b2501e20d5e01d9482202010c0501fb0203180006720101eb0201a901b536018a01ea01b416020c010a0501e9022701c2782901fe02dc0253080504000002a0028d12018d01a201a27e242f7355232a010e0000001e04d719019a01fd01963e0568040a00000002a54401f469019001902458080c6030305e0201106500050101054c01060081000001bf0700054601b70238036a019a1b2f3c246c2448010c0501b502038b291b02a60e1029246b6e0a0504000001e0028c01a102cd2f352d4c5f010a000000010700810000000001ad0201000001a9020189574b3202b7019f3927281c016804010e0501a7020300000304008003040768001a010107300102b70200061501b601000c150102a5020005080102a404020005000504010304070300060101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block12 : (⟨[⟨3,1,true⟩,⟨5,5,false⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨41,2,false⟩,⟨97,1,true⟩],109,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 194 0x304080003040807000716010289020005080102880402000003040800050101056b0101f3040100005802bf02f7186c0201cd7554190a00000004040800000001c70201af02b9040a018010022c1a010a0502000002b203b34c018718545201f002600c010c004400070601082101bf0100052d01f372672c3f482448180a02010c0000000304080001070081000001b31c00050601af0201000001a30201000003040700019f020113000b01010a130153d78d678b040300890900090101000100
      (by decide) ⟨54, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block13 : (⟨[⟨3,1,true⟩,⟨5,5,false⟩,⟨13,1,true⟩,⟨17,3,false⟩,⟨41,2,false⟩,⟨97,1,true⟩],105,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      18 330 0x33028001b801eb018a0602a001b51301e7110007130189676b01fb6c605f6101b80701010c0f000901a5010a01a30102a50200065f01a40402000001957001af01bd02ad43484802a02201da180c1800055e0103f92101dc066002f60a3030010a00001000071d01029f25554235019e018e02cd3f01b50a000012000701aa010a01bc01029702030005650196040200007d019403a7029201b31155018b0c78604701010e000000174d01fa038001ba507624019c2900054801010700810400054801060081000000060005220101ff0401000001cf02010000770291039601019801f80d53286020010c000000030402d403d5326901f001a9477404010a31000b380101c50201000001b902010000030400800304020003040400030401a502091603c61102f2018e605058190a05022d000701010e170104f68819800403008909000d0101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block14 : (⟨[⟨3,1,true⟩,⟨5,5,false⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨41,2,false⟩,⟨97,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_40Block12 (.nil))
      14 267 0x304008004000601810100800304070006000508019d040103000563018f02029f20351e02a402fc346b01010a05028d0203000001ea03b55f6b671d41136c4824010c000028000601bb01fb0201000000168a04d70a000509016eb60abb0403008908000c01010a019b0102d10200062b01d001000c2b0121560293032101997a316c6a02010c0f00087801bd0100067801bc0402000400050401030407005001cb6702901a01cc01d6021e070a0000001921018c241f019001d702082200072c01052e0188636c033f2a02846411380a0000005702aa02e8019201d721401167090a1e00050901010700810400060801030402000a150102950200000304029404020b000b0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block15 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨41,1,false⟩,⟨97,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_40Block8 (.nil))
      22 309 0x304020006060103040304070001b7027601f0164802da4b18019f1400052e01b502019b7f028b532602a0014716030a0501b3020500000106008101b1023801cd432803bd0a01b61858090a0501ad0203000002e0039501a25d3c030603836c24180a02010e00000002c008018828685703bf02a6246c24010c00000001c701f702cf6012087b6c01f9010a6c000557010000000300065501a70201c93136029969030180018a08030a0501a30203000001910201000003a11302b3167d4801a30c02a06c541824220102100000000d0183245001d701840701fa02a01801e4250c0000000304084f00051c01018b0202a15e08018e190901c90802f8010a050189020317001c01010007f3e08802bfd50800070f0102c489e2d10ffeee0800070f012b85a68ce241f7b804030089000000001000
      (by decide) ⟨50, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightOnceFiveonlycomponent_40Block16 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨41,1,false⟩,⟨97,1,false⟩],99,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_40Block15 (.cons rankEightOnceFiveonlycomponent_40Block11 (.cons rankEightOnceFiveonlycomponent_40Block10 (.cons rankEightOnceFiveonlycomponent_40Block14 (.cons rankEightOnceFiveonlycomponent_40Block13 (.nil))))))
      16 144 0x3040304003682070800092e0106510112ae81bd118efe9d0202a5e111dd0404008912000948011f99ee3ff705000948010aa7c9f70399af0700083801075a0108cdee82c61dbe9d0800083401060601030403040705000a3a0128eb05d604030089080007280101a8c2c2d30bc4820403008900000e0005110116b0eaed842fc5e20403008903040e00090101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block17 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,2,false⟩,⟨17,2,false⟩,⟨41,1,false⟩,⟨89,2,true⟩,⟨97,1,false⟩],127,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 292 0x304030400000600060a01028f0200060a01030401ff04010600074001f3021201b001aa51610201b25b350e000640012101be7d352a02bc502004010a0d00074001048202cc01a21a029f02b26501080e000a4a01f5022101ac475a01810484671604010a0501f102020a5601b30283038401c019080501ef020500000304080042636002bd460601d502e542070a3a0010018301eb020199182f01a22501b2191818010a0501e902019761019826482701986001010a0501e50201a31d411b01a73c0c6c240d160d18182e010101120506000001f50101905b3e5e01b90702e10f38020c00000001070081000000006301e001b102a701896101bf019a01ce010a6d001401010001d502293101a73c0e4621070830181701010e0501d3020300001b00
      (by decide) ⟨63, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block18 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨13,1,true⟩,⟨17,2,false⟩,⟨41,1,true⟩,⟨89,2,true⟩,⟨97,1,false⟩],407,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 195 0x3040304047f185f44230391602e6218190c12000712010c010107019701f101000601970157029301f82e01bb4802f81424250a0f000e5a01dd0100065a01dc0402000001c657460a018501cc01b0101812000712015d553a090188028927740c010a0d000627019c1e153f6048050b140c183018010e0f000509010107008104000a0101051701c7020200051201c60402000003040107008100000000030403b904010016000504010304080056019a785a7c14764e4801910a1100120101000100
      (by decide) ⟨203, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block19 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨13,1,true⟩,⟨17,1,false⟩,⟨41,1,false⟩,⟨89,2,true⟩,⟨97,1,false⟩],143,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_40Block18 (.nil))
      12 199 0x30404fd0400061101fc04020300071901e90100061901e80402000620010400800300063f0104950200050f0104940402040005130197010005080103960402000003040800062201028b04010400052c01c07d01891178161b01366d0a0c000501010a41010106008100000007000a4901c30262672e0f2701bc018a0204010a0501c1020402c92424255708141c0c60010c0501bf0205002700100c0105040103040803000801010001af02243a5e0c490b302f01010a0501ad020300000304000000001c00
      (by decide) ⟨71, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block20 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨41,1,false⟩,⟨89,2,true⟩,⟨97,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_40Block17 (.nil))
      11 145 0x392520363e01ba166c6b37363630070e1200096d010c6b0101890200063b013636307c0198024e1b37361d1936010f000a3c0118018d450960151d2902010a0c000f60017f0201000000001d2176290303bf27043c382a01a2630a0e000000001c000e0e010601010504010304080001d23862080630039c75776c5a1101010e000000010700811c00130101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block21 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨41,1,false⟩,⟨89,1,false⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_40Block20 (.cons rankEightOnceFiveonlycomponent_40Block19 (.nil)))
      16 298 0x2dd28c991eafddd325dd97df16bae9991982d1c3118ddd8927ddc5db070ee0f925ea04030089030406290005010107590180010008028301208b0200050801208a04020400084001059102000003040590040200000000018f0201000000000abeb1c309ffb7e509f2ec9f032e8b07892800050a010ee1eb2da605000a69010501ac010dbf928e03a1d4070008400107ffabe515a6bee51ec3dd910301a4f70bb4120006180131968df14cd4e0cd5294bdf90306b8d5191100085601028893aa01a3ab0700061301030400000001afb4ebbd0be1f3040300891100065501168fe4893086b28726d8e2a70379fe09e71100070c010cb1f223af0500070e0103fbfde601e2c10700060e010043bbdac807a5f50403008900000107008112000f0101050401030406000400
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block22 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,2,false⟩,⟨17,1,false⟩,⟨41,1,false⟩,⟨83,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      23 271 0x3040005acea179f08000501d0010706010304030407001002ba56018d01bc018a01a90c02c448470147020e1b000b01ad0103040285040500062c01057d0101fb0200061101fa010005110104008101e9020000030401e80402000001bd020100000304000001b5026e01bc019d02fa100295482b1d010a0501b30203000001ab020195751834018102db0c01a101a3180c2424010e0502000001a9027d1b59028e110c7a01d6241824010c0501a70203000003040600030405000be1a4d31bd5b28b05c4a3cf035f8a0ac204030089018400180101050e015afa945fec05000710010000099eb48f02d9c90900070f0102faded98611a4e20800060f010032a6c9e9f447a3bd0403008900000f00
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block23 : (⟨[⟨3,1,true⟩,⟨5,4,true⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨41,2,false⟩,⟨83,2,false⟩],111,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      24 280 0x1b30b01a43c01f103b2361c4c3b0a000000734401ac03992367595c03021e000670010501840100000200097001038f0401040006240102a10200061301a0040203000801b901028f0200000304028e04020000010600811100053e01f7040100000199337103aa01a201a2316e037c01b8110c000000420291320390136d0e019003370a2800070e010600030405050007018801030401f1040106000b4c01d50214038701af03cf1702060501d30203000001c9021f01f6713f2d7901b36c18010a0501c7021101e30d516c3a0c019248180c25234824220102120501c502050000030400800304070001bb0201000003040800000001b502018f01ec3f018201b60c4821032448010c0501b302037000290101000100
      (by decide) ⟨55, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightOnceFiveonlycomponent_40Block24 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨13,1,true⟩,⟨17,2,false⟩,⟨41,1,false⟩,⟨83,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_40Block23 (.nil))
      16 273 0x30400079df21b8308001601d40101e5038201a602840d5f01bc100801880c4404010e15000801ee01cb020200050c010601d601061601b90401030008018f01020003040205000514010487020006019d0101040081040009018901bd0401000002b7ddccd6f93eaca8f7e501f3a7d99595031e9405bc1b00050a010196e80c9d05000a0192010d74017afc9a6fb805000876012997a48916e3d3c13edcdbbd0337e306d11100050a012495bc3cb80500055301080801051c0103040700030403040800060101051701f1040103000542018001050081000003cb020000030403ca0402120006010107120104e6ed8301f999040300890b000601010001c4f8f5fe0cbbd3040300890000030400001300
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block25 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨17,1,false⟩,⟨41,1,false⟩,⟨83,1,false⟩,⟨97,1,false⟩],103,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 262 0x708010d01e701040c05056c215c3201020a0000004715120739631557601700050f011b5d2d1a065b3701a9400a000543011a401301803731596108000000100189236c543513090817000b4f0102772c1703019d01a70a3e2301010c0000001d1d072038635f01cc121c000901a8014001a701b1640195502f15030c0005300122183007018301a9029c5118190d001401820128131301c10d364904040a00056301600512019014028669090864242301010e000000070d057a1501260901f101f827020c23000801010504010304080300052d013e0539287d01ed14050800000001d1351d13392f018c5108000000310c781501824101904602010a2800180101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block26 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,2,false⟩,⟨17,1,true⟩,⟨41,1,true⟩,⟨83,1,false⟩,⟨97,1,false⟩],137,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 149 0x1367070a0190213011080000000726641f254d114b080000001b021a072419018a3d111830250005320149104d0e601812070809000d3801030402000834013e461701982f322d2401d81e06010c000000303701c6029b320189029809090120000b35010504010304080001ab01a611176309018b018102600c370c000000164401b903b0018c7c182412130a2600160101000100
      (by decide) ⟨68, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block27 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨41,1,true⟩,⟨83,1,false⟩,⟨97,1,false⟩],249,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 165 0x1c90901fc715323780c0c0b000510013028413c01be65382501c0010a00000f00070e01080c010000000300050401030408003201905c370194018901d001b40614121400096b010107008104001260010287020000030402860402000001a62a6e010a0401e33e0800000031465b470e2e01902b05190a2700072701054e019107356b0d480c0d0a0c0005140144018e570e7601d577372a4824010c0f00140101000100
      (by decide) ⟨124, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block28 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,2,false⟩,⟨17,2,false⟩,⟨41,2,false⟩,⟨83,1,false⟩,⟨97,1,false⟩],249,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 218 0x304030403040600094a01e30100061501e204020000040401040081000002dd0f00063501dc04020300063f0107ac05045c1702f430016b020a00000f00063e0106008103000d5001cd0100065001cc0402030007019e01c3040100000304080001d8370485396c01d15f1301150007470101dd07018202b87302885c10420203020c00001300102f01b50100062f01b40402000527010304080074039758150a5e4a019012010a11000f2c0102b1020300052901b004020000416c15018f04019c0301b1533c01010c150010010100030402a3040100000900
      (by decide) ⟨124, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block29 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,2,false⟩,⟨17,2,false⟩,⟨41,1,false⟩,⟨83,1,false⟩,⟨97,1,false⟩],137,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_40Block28 (.cons rankEightOnceFiveonlycomponent_40Block27 (.nil)))
      14 225 0x190560202d96a25071202803e01a1490c0000003f1c029c04b4090e02d60748200005018a010e01000506010701c601bd0186465202b101f5019502ad018c03011100053f01061601080101051301b30401000001060081000002a70d00062b01a6040200002009019701b356700701bf02e85a12010c000000010700811d00075101a30100065101a204020000753e0e4851045f60019c303018160101011000000002856401c3254b01e2791a25000a14017f1902f501018f441e48080b0007010108130102970200000304029604020b0007010100030401f9040100000900
      (by decide) ⟨68, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block30 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨13,1,true⟩,⟨17,1,true⟩,⟨41,2,false⟩,⟨83,1,false⟩,⟨97,1,false⟩],199,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 192 0xc54010801b301028e01d508014c01d3041822030a0000002519270d027f2501b53c1b000501850101c06b660c48018a062411173e070c0000001401ba3602c101c4040c6420010a0021000e2a010201d0048e01b201927e49120800000001071200050801054c010001000e4e01ef0100064e01ee040200005e01c5157a1301c225180c010a0000004f01ae481d156e4824180d0a2100071801030403040800030408000106008103040811000c01010001e1020000030401e0040200000e00
      (by decide) ⟨99, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block31 : (⟨[⟨3,1,true⟩,⟨5,5,false⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨41,1,true⟩,⟨83,1,false⟩,⟨97,1,false⟩],655,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 169 0x30400800400064801068f0401000004eb60018735172b0b48080000001511029c0182019e018220231d0122000814011503a25f42130c02a0780c0d0a0d000701010b0e01ef04010300060101052501d304010000393277028d4c4801d246440606010c001500093201db0100060f01da04020300052301c10100062301c0040200004d0103534e324001080000000304130008130105a7020000030405a604020b00070101000100
      (by decide) ⟨327, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightOnceFiveonlycomponent_40Block32 : (⟨[⟨3,1,true⟩,⟨5,5,false⟩,⟨13,1,true⟩,⟨17,2,false⟩,⟨41,2,false⟩,⟨83,1,false⟩,⟨97,1,false⟩],833,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 175 0x30402000614010801c4010b8f040100000304030400800c00085c010aaf02000508010aae02000b1301df0100061301de0402030005320180000009a70500050d0109a60402000008f10800062b01f00402000061570103e50f2c60019202010a12000744010a450108df020300053301de040200001d41028471603f66174420203b05010e150005160101c40701e5254b2001f1018f1c4361010c110008180114010100030408a1040100000900
      (by decide) ⟨416, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block33 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨13,1,true⟩,⟨17,2,false⟩,⟨41,1,true⟩,⟨83,1,false⟩,⟨97,1,false⟩],561,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_40Block31 (.nil))
      13 226 0x30403040400092d01c70100066001071f01ad04010000724d059e6d33401849080f000f2701068b020005019001e2312d2001ab01e00c047d240c00056d01106901ed040103000926018f040100000304029401bb6b4041640d0b6b010c010c1600050a010b3701b30401000014028a1801f301b419067878010a1300051e01000002ac0f01df60365c49673a070a0f000b0101053001a10401000001d60b02890910019d03010811000d0101051c01f504010000058d0700050f01058c0200061c0104e30200060d01e20402000004d5020000030404d404021000090101000100
      (by decide) ⟨280, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block34 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨13,1,true⟩,⟨17,2,false⟩,⟨41,1,false⟩,⟨83,1,false⟩,⟨97,1,false⟩],159,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_40Block33 (.cons rankEightOnceFiveonlycomponent_40Block32 (.nil)))
      16 192 0x30403040304018b18210a0d3e5603d927050a1300076801880601e52b0418500188190a0c000d0101055701df0100065701de04020300054401807a039b562502019c02a0600d23781602010e1300051501028e3d610389566f7801f0220a04010c10000f0101051301093c01000007910400050801079004030005150108010007010106110106c10200051d0106c00402040005010100030404b1040100000304000002c7020000030402c604612c0c2869420a07080501a3020400002700
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block35 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨41,1,false⟩,⟨83,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_40Block25 (.cons rankEightOnceFiveonlycomponent_40Block29 (.cons rankEightOnceFiveonlycomponent_40Block26 (.nil))))
      16 161 0x2b0414414401f22804080a000868010525240901ec01ac1006030a000000484e48018604021e5d044b0c1b000510012c2b457e064824273f0303010c0d0009420129018e3104072f2e031540040301010e100005290101f301a60401ee1c03af6d01080000000106008114000c46010107008104000e01010b0e01950100050e01071601018904010400060c01040100080c010504010304080300060101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block36 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨41,1,false⟩,⟨83,1,false⟩],99,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_40Block22 (.cons rankEightOnceFiveonlycomponent_40Block24 (.nil)))
      15 201 0x33fc08c905000656010304000283ed139504030a000b01cc011ccdad458e040307000701a90109dfbd8b03bac604030900060199010722010a87dbc8b01ff09204030a00050182011a9487d5e533b3840403008903040e000614017102010300083101094c01078898e602ae990700064c016f024201777001d8452201da3a30040310000d1d016d025101d8062a028e723631065912010c05020014000504010304070300062201788ba5cd09ddff070009110126bbcf85d83eaaa0040400890c00090101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block37 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,2,false⟩,⟨17,2,false⟩,⟨41,1,false⟩,⟨83,1,false⟩,⟨89,2,true⟩],161,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 200 0x304030400000600094801066b01c70100061d01c60100071d018003040804000a019401a30100063301a20100063301071001a7040103000825010515019f04010000010700810900051301890100050801038804030005018a01072501fb0401000003d04501d901a701830182010201010a1500061601050101055f01e7040103000a1d01019f2d01e00d435324190b028e10030c100009210103040800290a01eb101801e201a8461a604812040101011018001801010002d1020000030402d0040200000e00
      (by decide) ⟨80, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block38 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,2,false⟩,⟨17,1,false⟩,⟨41,1,false⟩,⟨83,1,false⟩,⟨89,2,true⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_40Block37 (.nil))
      14 203 0xa13216902f51718060601cb250c48220102101500054801000000000f0201d501ff01cf0c6702364824010c00000001070081000002e101f40101d16d02f70301a002010a2d0010019301bf020103000a46012001947d01a23201a50e0d4f019c65019701f0040e15000828010a5f01b1021c3e1c01d405241a040196490a05021100090101050401030408030005210103b4018f572c082233151e070a00000042038421643315566606040a1c001a01010001a10210052d6b524c1a14100606010c050200001500
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block39 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨13,1,true⟩,⟨17,1,true⟩,⟨41,1,false⟩,⟨83,1,false⟩,⟨89,2,true⟩],189,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      17 253 0x30402000701e501cb0401000001e5517b2a01a148018a4e1212220101010e17000e1901bd0100061901bc040203000e019b0102a50203000501a001a401000601de01030408000000615201950a4801cf0923252424010c1500097a0108006a018b2b01db747e5a4d3d070a0000004a7401b95f039809506a1e010a0000005576028706018502d209012d000d2b018f3904b204019042102b122523020c000000019c03f302b34a019f391918081f000c4d010700810004000f39010304028b04010000211b5f02a23923480a1a121214000714013f1f018b3b0338018c04424e48010c0f000e01010001fb030005080101fa04020000030400000a00
      (by decide) ⟨94, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightOnceFiveonlycomponent_40Block40 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨41,1,false⟩,⟨83,1,false⟩,⟨89,2,true⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_40Block39 (.nil))
      19 151 0xa470130e5020005080130e4040204000c5f011ad502000575011ad40402040006220116f30401000004dd0a02b06d45200630183018010c1500050101090c01bb0401030008100112830200064b01081401108f02000614010612010627010e9d040104000519018000000300061f010ac702000508010ac604020000030400000000030403ef040112000501010001bd020100000700
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block41 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨41,1,false⟩,⟨83,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_40Block40 (.cons rankEightOnceFiveonlycomponent_40Block38 (.nil)))
      15 145 0x609010b22010c2f01fb0201000003040700091b0107040180030403000510010501000e6e0101a102010000010400810a000f66010000695e01d301c75939131641370a0000000c018201a201bd7e050403795c6c010c22000b2701416301d801eb117e30063d560d0236274536360112000000010700811c00060101080b017702010300070101050401030407000400
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block42 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨41,1,false⟩,⟨83,1,false⟩],85,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_40Block41 (.cons rankEightOnceFiveonlycomponent_40Block36 (.cons rankEightOnceFiveonlycomponent_40Block35 (.cons rankEightOnceFiveonlycomponent_40Block34 (.cons rankEightOnceFiveonlycomponent_40Block30 (.nil))))))
      21 154 0x60801086e01099d0404d1020100030404ce04030000150c5e351c60181a140e0c010c000000182702951d0c54302e02010a0000000183110717018b060d2314040c0d0c0000002101d34d07094004014a0007380108320106008103000e0101052301d104010300090101050401030408000400071501c70100061501c6040200050d01061101019f0200000304019e04020b000b0101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block43 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,3,false⟩,⟨17,2,true⟩,⟨41,2,false⟩,⟨79,2,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      19 225 0x60601030403040700019e2b6e019002c301cd6101980702a90a170007018a0102b90200060d01b80402000002a90700061101a80402000509010000028f0200000304028e0402000001d7024602a05301aa02c30190323604010a0501d32400057601cd02016b02a97a3a241c526c02c448250c0501c702381a7601814837018701b90805042300062601101c03e50401cc019c01b4029901973f092202010e1500073b0101bf020100000307000506010404060003040500030401a9023c1902a102c8106c583b01d5241c090c0501a702030000010400812800210101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block44 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,2,false⟩,⟨17,1,false⟩,⟨41,1,false⟩,⟨79,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_40Block43 (.nil))
      25 228 0x30409bc90bf1b8a9c93022aa905e30403008903040400030404001b00050701f1010005080102f00402000006000f0a010814010b5701040100054d010d6901cf0401000001c902134401fa01ba18116e095c48484601020e0501c7022a24028101ac02ee02a824251c080a05042e00072c01bb0201030006220103040404070001a90201df1101c02d1b1810105a6a484848010e0502000003040700010700810000030401a504012e001e010106090103040503000501010009daa3a802e29b0800070f01038df5a88c11dc8c0800060f010034eccaa9cc4987cd0403008900000f00
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block45 : (⟨[⟨3,1,true⟩,⟨5,4,true⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨41,2,false⟩,⟨79,2,false⟩],111,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      25 262 0x30400000493020700057e019201000501a301a401a91f384201be019e018d0a0701010c1100076f01060001060400073201df0100063201de04020300075401c30401000001957c02a002e31a01bd4d7a01e8030a000000010700810000000002a5022300052c01a40402000004c7019f4e1f01d001a9360e5e6c24130c1600051001040406000304050700070184010304029b04010007000a1d01f5010005080101f404020400095301094b0101d5026c01856a550f5d241c080222010c0501d30203000001cb027001a401b7345201bb241a0c010a0501c70201b801cb7073624b370c4d600c010c0501c5020500000304008003040700030403040750002e0101000100
      (by decide) ⟨55, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block46 : (⟨[⟨3,1,true⟩,⟨5,5,false⟩,⟨13,1,true⟩,⟨17,2,false⟩,⟨41,2,false⟩,⟨79,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 198 0x30436b4dfcfc73df5c9bb9b020bb8038011000601a7010401000601bf010c08018003040700030407000628010797020006280106ef020005080106ee040300060701fd020000030405fc04020a00070c01f904010300062101030404e5040100000021a505df0d00050a0101a6bc0ced0403008909000d0101054a0155868e973e9addeb0205a50285040300891bcbe0aebf019bcff2f8b3020184a60a9b220008180108add48ca703d68df7fb0219ebb7338b040300890304020003040200000000002000
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block47 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨41,1,false⟩,⟨79,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_40Block44 (.nil))
      13 205 0x7901000709010a5d0101070081000000007102010b000a7b010182b8fd08a4a2910597aeb70184d68b0418e004b50403008904908293dd6883aaf1599e909701fcf595eb0437f0e14b90040300890304040003040400000077020100430009110175020100000304060009000832016f02420c3d581a018908044848240b15050e05021400090101050601050004040304008008000a0e0100800200060a01060601030407000304070000000a00060901030405030006120128b4f5899c3ff1de040400890c00050101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightOnceFiveonlycomponent_40Block48 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,2,false⟩,⟨17,2,false⟩,⟨41,1,true⟩,⟨79,1,false⟩,⟨97,1,false⟩],293,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 184 0x304008003040304010300810000000002fb021300055901fa040200003201836c0224038a01c45d4724121101010e0000000a01ef70029402ab17640d080027000c5f0102826c2d02c46b1a03c21f22030a0e00187401e1040100004801805a6b02d101985701f828010a001500071c010e4a01c70100064a01063c010800018d0d740298242201b71d064701010c12000511014f1f766b26284401b424010a0c0016010100030402b30401000800050401030406000400
      (by decide) ⟨146, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block49 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,2,false⟩,⟨17,1,true⟩,⟨41,1,false⟩,⟨79,1,false⟩,⟨97,1,false⟩],151,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 146 0x304008004000854010106008104000b010106019f01000002000c2f0103040803000c6c01a902540a019501870438400e50030a0501a702030015000d0c010000000300050401030408004372018402fe32510c06091f4871364854071000000019484f6e6a081f01d1084206010c2800180101000199022a2c01c4030b12100e460d0a0502001300050401030406000400
      (by decide) ⟨75, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block50 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨13,1,true⟩,⟨17,1,true⟩,⟨41,1,false⟩,⟨79,2,true⟩,⟨97,1,false⟩],175,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 267 0x22500401bb6202ce02018c32190a000000029e370293670b1275473c0d0a1e000c2b01a30100062b01a2040203000601af0129036f6061172b44332412010c000e7001028f0200057201028e0402000058271b01fd4801b4120c17120148220101011000000001ec1601841d7f146c62284e360c062b0005140101c40189395f25305c0417310c0b01010e11000c1f01a3029c3f01d20601230c510905020c000011000d4c0101f9020300054701f80402000001b4570d3b2226018a0621046a020c14000719011d0a420291701001a9123f019f02020c00000000140005040103040803000c010100030401e9040100000304000001b502570324018c1c1f2703080501b3020300002100
      (by decide) ⟨87, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block51 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨13,1,true⟩,⟨17,2,false⟩,⟨41,1,true⟩,⟨79,1,false⟩,⟨97,1,false⟩],849,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 182 0x3040080030406000801ad010dcf02000508010dce04020400080198010beb0200062501ea040200004e56038d1e01a94c01b6019a0c0d0a1400095d010b8d0200050f010b8c04020400051301f90100061301f804020300083a010a9b02000508010a9a04020000030401d97d01c61c7801a72a019744350a17000514017303c7486c0c1d5b420f018718010c0f000901010a140109b502000614010080020007010100030407d30401000800050401030406000400
      (by decide) ⟨424, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block52 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨13,1,true⟩,⟨17,1,false⟩,⟨41,1,false⟩,⟨79,1,false⟩,⟨97,1,false⟩],175,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_40Block50 (.cons rankEightOnceFiveonlycomponent_40Block51 (.nil)))
      16 216 0x3040304020500075c012aa102000508012aa0040204000649010616010633011ae1040104000550010504010304020300051b0116e3020005080116e2040300052101067901040100073101139504010000060006170111dd0200052d0111dc04020000040403040304008000000304051300094b0103040d8504010000000006d1020d00055901d00403af0400051b0103a804040400063d010397020000030403960401d3020100030401cb0404150005220180030403001501010001eb0300060a01000001b502010007000904010304060000000600
      (by decide) ⟨87, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block53 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨41,1,false⟩,⟨79,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_40Block49 (.cons rankEightOnceFiveonlycomponent_40Block48 (.nil)))
      17 215 0x30403040400000003c30a00061301c20100061301051d01bd0100060801bc0100066001052a010700810300080a01050000000400070a019f0401030006480103930401000003040800019c039301e90a06662e019e029b360a00001c00116d0102f7020300051401f604020300064c010304060300080c01e10100050c0105340102a504010000000001970a00053f010196040200001306018104034d10052b010a0000001857272703210c5408050a000000030406000000010600812d00060101060f017102000003047004020900050101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block54 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨41,1,false⟩,⟨79,1,false⟩],99,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_40Block47 (.cons rankEightOnceFiveonlycomponent_40Block46 (.cons rankEightOnceFiveonlycomponent_40Block45 (.nil))))
      19 269 0x30403040205000501940120e99aa2d706c89eedab0201ea9913d310000701da010a01a3011aa3b046eb04030089090005160109a5b6b803c5cf040300890b00065a01055b010ac8f5a1f520d69508000601b401003dc806fc0500061a017e7000820aacc09caf0288f39fa302029e8e0f831400067801040003040400000700080801072001070003040304060006080106010007140105cd04010400055f01800100084201030404ff04010000000900095e0127bec0df1cb1ad93023198069d0403008950b69f8c8f04b7d494da83020585fdf101ffb72400062a01050100082a0101cef5a9aa0ce3c6040300890000030400000001ded0eef20da0c2040300890304062200080101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block55 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,2,false⟩,⟨17,1,false⟩,⟨41,1,false⟩,⟨79,1,false⟩,⟨89,2,true⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 310 0x6901880f02ca70131e02a46e2424490c100006500104030403000c02830105db020005080105da040300063801056e01065701052801af0401000003044001d95804c003e2172744061f0a15000b01c20104af0200051b0104ae040200000600051101ef0401030006450103c50200061701c4040203000c01bf0103a7020005080103a6040200000304008041135901a92f01bd750c0601a301a136334722040102122100086201df02010300054a01cd025801b33e01c2320c0601830d4836290d010e0502160006370112019f018703019d2f0c0601b451150401021200061501021301e64b120c062c1211655715010e100006100107008103000b01010001b70201b901b604201b22167c6e010a0501b502043501a03a1565074124010a050400240005040103040600000001b3020100000c00
      (by decide) ⟨45, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightOnceFiveonlycomponent_40Block56 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨41,1,false⟩,⟨79,1,false⟩,⟨89,2,true⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_40Block55 (.nil))
      13 121 0x71a01062d01a2691d0186393201674c020a0c000f750102743024542201964205020b000652010186019e01be3018060607656c0e16180a0102100000001d6c386a263a01de06117401b9070c26000801010d1f017f020100001901c073211d2a6c01d8511c0a12000c010105040103040600000000000800
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block57 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨41,1,false⟩,⟨79,1,false⟩,⟨89,2,true⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_40Block56 (.nil))
      18 161 0x4000501830107580138c90200060e01064a0105c104010400053001da5b1a01c002f72c02ca164c0b0a000000001200082601a10100050f0103a004020400052301f90100062301f80100062301080100050101051101cf040100040005230102b5020005080102b4040200000304000001dd0201000f00050401030406000000000001d70201b12d0c21191d0a0e18010a0501d30203000000002000
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block58 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨17,1,true⟩,⟨41,1,false⟩,⟨79,1,false⟩,⟨83,1,false⟩],97,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 90 0xb01010c0801115d010000215163120c0610141904210a12100102100000002953730c0d1d2409082511020c23000801010d190178635b5b01950b2b0d05020a0000000010000504010304080300080101050401030406000400
      (by decide) ⟨48, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block59 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,2,false⟩,⟨17,1,true⟩,⟨41,1,false⟩,⟨79,1,false⟩,⟨83,1,false⟩],203,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 184 0x3040080030406000d01010601da012202b658022901b961230b3d3602c436010e000000028518594606035869081f000506010c51010107008104000c2b010287040104000a2f01085d740a601602b16c6c010a0c000501010c100101ed04010400050101100c010504010304080300083d01e502313d6e6701782f32080501e30230430182381f092b2709010a0501df02050000252328453b203542066c5a130c2f000c01010001d10201000600050401030406000400
      (by decide) ⟨101, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block60 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,2,false⟩,⟨17,1,false⟩,⟨41,1,false⟩,⟨79,1,false⟩,⟨83,1,false⟩],97,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_40Block59 (.nil))
      18 320 0x3040ed3020500050a01d2040203000612010e9f0401040005018b010901c2010ba5040100000aa108000508010aa0040204000874012a325737117a02a1043001c0306030010e110005150104ac50470c0c04112501ba01be02010c100005140102a901b2224e6002943c0501810b0a0f000901010a5a0108990200062b019801000b0188010841018301000753018003040304000008bd0900060d01bc0402000008870700050d01088604020000079d0209000510019c040203000501010747010781040104000558010700810300070e01e904010000030400000900051301cf04010000000600051901058d0200050801058c04020005000504010304060000000000030404cf0402b3020100030402a704030000000001cb020000030401ca0417491a3904202d14080565021028342a010a165e01020a050500004100
      (by decide) ⟨48, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block61 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨13,1,true⟩,⟨17,1,true⟩,⟨41,1,false⟩,⟨79,2,true⟩,⟨83,1,false⟩],251,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 247 0x30400800400072501f7040100000304010400810000000004d5021200050e01d4040203000b2101c30401000067039001ba01a2019901da0211000f6b01049f04010400072a01f90100062a01f8040200007a5b1766411a01a124016b160f0c1300083f01083501cf010006018c01ce0402000063155d019c30018c04182907181200052c0101830b28038e16562401080b000d3f0108000294353a01b3093f1719180e22010c00000061019a285d7d1e1a107e0c062424242401102600130101070a01b10401000005000513019d04010300070101000387030005080103860403000509010000028502000003040284040200000f00
      (by decide) ⟨125, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block62 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨41,1,false⟩,⟨79,1,false⟩,⟨83,1,false⟩],85,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_40Block60 (.cons rankEightOnceFiveonlycomponent_40Block58 (.cons rankEightOnceFiveonlycomponent_40Block61 (.nil))))
      17 202 0x606010663010ac50405a50500054a0105a204030400051a018003040300050a01b302010300073d01870100060a010000028502010600052d01082901064501fb0100064501fa047f02010003047d04040b00080101096301083e010525010304060300050401040100062e01062a0199020200054201980402000001060081000a000527010601010504010304080300051d01018f02300f01e934073d04010805020010000504010304060300050b010304018b040106000701010061020000030460040200000c00
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block63 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨41,1,false⟩,⟨79,1,false⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_40Block62 (.cons rankEightOnceFiveonlycomponent_40Block54 (.cons rankEightOnceFiveonlycomponent_40Block53 (.cons rankEightOnceFiveonlycomponent_40Block52 (.cons rankEightOnceFiveonlycomponent_40Block57 (.nil))))))
      18 148 0x72c01063901d702010300061c010080020006100101b302030005018501055401052101030406000104008108000d6f01010700810400050101090401030407000000030700051b0100005af504000521015af4042dbd05000521012dba04040005000504010304060000002081020000030420800410850201000304108004041b00060c01030401af040106000f0101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightOnceFiveonlycomponent_40Block64 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨17,3,false⟩,⟨41,2,false⟩,⟨73,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 158 0x18b020196029c0184762d02905e01ae02010a05021500050a010b6701029c0313013001850f01db01d10301010c00000001c23901c102fc0c066b2d0a3a6836240c030201011200000002cd4c019d7d01f10502a6240c010a3c000d53017f020100007d06000e3e010187020104000a1c010185020b51254003c3413b02080501830203001300050401030407007d020100007b02010c000d0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block65 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,3,false⟩,⟨17,2,true⟩,⟨41,2,false⟩,⟨73,1,true⟩],129,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 234 0x363c5b2a01bf019c480123019602be4910000b01a10106019701f90100065401f8040200004701f93c01cc5d3c4b01d901d6020a0000002e01cd018c029601d80184207c24010a000000032b00063d010600810300076301e5040200051f01064b01054301e10100062101e00100052101cd0201030005570105280104040800000001c7020900052901c604020000018724246c7803c506028e57241d500c000000001900052b01083f01030401bd0401000001b7025f2e038b1f01ec150196070805020000030407000107008101b1023d0e6568350c5101bb58090a0501ad020337001d0101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block66 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,3,false⟩,⟨17,2,true⟩,⟨41,2,false⟩,⟨73,1,true⟩],103,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_40Block65 (.nil))
      14 214 0x493020005080104920402000500070401070003043e01b43602b31002d00a0c02010a1200061901b501ad06641c01ea0201080b000e6f01ad0100060d01ac0100050d019d0202000518019c04020300054101070801050100074501038f0401000003013101d90291019001d8242313000511011b02c0280185240401fb0304020a0e000d4401030402000601010b4001e104010000121401ab4702f82a08726402a824010c0000007001c201e0471d02a601490824000506010610010800010700810600080e010304028704010600110101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block67 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,3,false⟩,⟨17,2,true⟩,⟨41,2,false⟩,⟨73,2,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      25 243 0x806010304070003040600054b01d10100060801d0040200060701af010005080103ae02000c440102fb0200062f01fa0402000002c201b70102b5631403b02448010a001500062f0100000200050d01950401000002850700050801028404030006290104008100000500050c01ef0100060c01051301e90401000003040500030401cf020e00053a01ce040200000104008101c5022101d7167301f60d02a0256a020a0501c10201922d6c03b16b019d510d4935132202010e0501bf02050000030401b70201b651028f1b01bf01fa610d080501b502170b01d703bd01a301fd012349010a0501b3020561002f0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block68 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,3,false⟩,⟨17,3,false⟩,⟨41,2,false⟩,⟨73,1,true⟩],115,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      18 399 0x1d02942662a37039c01ca039b490a000000020502d45502d61801c0019e224810090c2300052c01054f01f404c001831224303e02e1064002010c10000531010501f801060100082b01052e019504010000028701900185196a02ac01d7697c4824230117000501bf01010202000802a901028502000569010284040200001301ac02b20749018f01c101b51647253c09020101101c00052b010800018d04c202ca5e029e385a4329250a00000004cd01cc24018001897201ec5910090a2400070c01080101051101ef0401030006580101eb0200061701ea04020300077a010501a30101cf020000030401ce04020000039a0c265305e30301bd01018f010a0000004603c37901c3027601bf019d6c186c0408010e320005710103040000000001060081000001c5020501b92e02a230018001b17f30010a0501c102296402a401f85701bd111a7f1108010c0501bf0205000003040304070001b70204e7693c02ab4979475751190a0501b5024d02b202a1280502a93a1004050a0501b302050000010700816c001f0101000100
      (by decide) ⟨57, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block69 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,2,false⟩,⟨17,1,false⟩,⟨41,1,false⟩,⟨73,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_40Block67 (.cons rankEightOnceFiveonlycomponent_40Block66 (.cons rankEightOnceFiveonlycomponent_40Block68 (.nil))))
      19 193 0x30402000a0601070100051501054801d30100060801d2010008170103040400000003b10800060801b0040200000304030402ed01de02b7270402da0e2f21260218000c5101082f01fb0401000400113b01355302b702980677156c061f03916a02010e1200072401029a720d01d85f2e7f01c303f0180c010c1100090101081701030404cf04010007000504010304070300070101000ac0b0df02f0be0800070f0103aecfceba12b7bb0800060f01003998c9b5e44c80aa0403008900000f00
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block70 : (⟨[⟨3,1,true⟩,⟨5,4,true⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨41,2,false⟩,⟨73,1,true⟩],141,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      24 236 0x2c302000c01a8012305cc3e01ee255e01a90903010a000f00062b010800342e01a401dd1245019301884e0310000a01b80102b7020300050a01b60402000005000547019f0401000002910201eb6313660602a01113197747020c05028f0202e11a01a801a62b02b80c482424071d1c020104010112050434000a2901010700810000030402830a00054101f70100065a01f60402000001ed0700071201070e01000001e902010007000504010304070300060a01d9040100000500052601d70401000001ec2111029c01a76202a101f02f020a150009140101d3020000030401d204020b00270101000100
      (by decide) ⟨70, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block71 : (⟨[⟨3,1,true⟩,⟨5,4,true⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨41,2,false⟩,⟨73,1,true⟩],115,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_40Block70 (.nil))
      15 220 0x30408000c071b19550801da32060602018e0190010e16000717016403e7062d397e01c001f6240a02010f00135701f901000657010501be011e3d4301ec5002be064803390c4206010e1100051101730604c51e4806620a48250b0006550101d34301c401ee583802940601c105322f0c1200123e01c3020200053901c204020000038c019d5f22170402bd3710000639010603018c03dd018a063001d31b030a0f000c0101081901870401000002c2230f166c7b01c301df081100050a01030403040705000b160102f9020000030402f804020b000f0101000100
      (by decide) ⟨57, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightOnceFiveonlycomponent_40Block72 : (⟨[⟨3,1,true⟩,⟨5,4,true⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨41,2,false⟩,⟨73,2,false⟩],139,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      25 251 0x3040200052e01950100050801039402000c3a013801cc04c1023002a03f7b0c130a0e00090101051101c901000501c70106008102b10500061501b001000c220102910200060d0190040200000283070005080102820402000500080801050199010304070006029b04d5023c1804a828381000054f01010700810000000001e30a00066b01e20402000035019d424c01f3030197018a4e3636010c0000007802a24b5a02c46e0e263171363635020e00000001e202c70472251904039f02a0010a00000003fb01ba0d02f63e6101af11084c000d0101050d01df0401000001db070005080101da04020000030400800404070d002a0101000100
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block73 : (⟨[⟨3,1,true⟩,⟨5,4,true⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨41,2,false⟩,⟨73,2,false⟩],103,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_40Block72 (.nil))
      18 172 0x3040080000016f3080005080116f2020006110105000fa504000508010fa404020400065a010080048f481b0b01bb260192019876722c040190018010011019000b280109b1020005080109b0040300055001008001f53705b51d7401d61a31080e000e2e010404ab04010500052b0104664901f701995401bc01d106366c6c3006010e14000f2b0103eb0200061101ea040200000106008103a7020000030403a604021400190101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block74 : (⟨[⟨3,1,true⟩,⟨5,4,true⟩,⟨13,1,true⟩,⟨17,3,false⟩,⟨41,2,false⟩,⟨73,1,true⟩],141,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      23 238 0x2d90203000501fe0107002003c01103896e60301d2a25240f000501b60102cb01b9631901a00b02b5018018085e225a263c0201021218000a01a1010b2301052801c904010000018f030201de340c01a76712010a130007760106670102b10200062101b00100092101055901050d01910401000002830700050801028204020005000706010304030407003b07187101a4440201c6483b070501010e00000002e13c0183022b029b01e15f01a0018020010c2d000b3a0101070081000001e30800060d01e20402000001e1020800050a01e0040200000000030401db0401000003040404071400280101000100
      (by decide) ⟨70, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block75 : (⟨[⟨3,1,true⟩,⟨5,4,true⟩,⟨13,1,true⟩,⟨17,3,false⟩,⟨41,2,false⟩,⟨73,1,true⟩],109,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_40Block74 (.nil))
      15 232 0x30403040080030404000304040d000733010fbd040104000501a9010478019923028a2d01a7019001933131100006120102b8641b2203ba4c332934190a0d00076d01105a0109bb020005080109ba040300055f0101d701dd552966702e6f0401e01c050c00000022039b1d5c019a0301ae3e0101f10a2200052701052101d2062d5802c07c20041e4001e0030c0f000a0101094d0104ad0200063b01000003ed020500052a01ec0402000001a92803c2019001bb293672241a064c24010e1800050901010600810400091201a7040100000304080800070d010304039504010600150101000100
      (by decide) ⟨54, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block76 : (⟨[⟨3,1,true⟩,⟨5,6,false⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨41,2,false⟩,⟨73,1,true⟩],153,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      22 357 0x185d1a03f65d01da01540a000a01d70103981e01f85251018501c001a07f020a1000070101076501bb02018c733901b938580190780d00056401b9025d4301ad01f41c01c0364810090a0502b70205000002a9190008710102dc01a102950102926c0a1a24250a00000001870901f8029201d60201e8180820000501810106018b01065801029b0201bd01a0484b0d306b1518010a0502990203000001060081028b020f1801ff019401c01008210f18180711160102100502000001ff38000823013401ab5903a2316c029f01242442050f000b018201fb02010000030407006101ff0a01e904fa0187095d0f010a00000003040800000001e902012500072801e70201894927038901962c5e4f080501e50229018b01e1186f3f517818010a050400000107008101e1020502c92801e36a420801080501df0203000002dc03ac756c01c00573544801450101010e4e0007100101df020100000404070900220101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block77 : (⟨[⟨3,1,true⟩,⟨5,5,false⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨41,2,false⟩,⟨73,1,true⟩],115,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_40Block76 (.nil))
      16 257 0x30400800304080050107701c103e302fc0460401a06010c18000a0101062201d50100060d01d404020000049b07000615019a0100071501051e01048b0200050801048a040300057c01080100055a0101070081000006000b4001bd01000540018e02dd025d01c00193018d12120d00086101c602fe01a55802982406480184020a010c1100094a01086801030403a9040100000304000002e70203bd01a6503f5a120a01a6266e01b4231f0005390100000304070004af3a3d01ed0c018402ba7402010a1500052701010600810000000002d702018661774d019331018f183018301701010e0502d102032200140101006f98c876ea04030089000000000e00
      (by decide) ⟨57, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block78 : (⟨[⟨3,1,true⟩,⟨5,5,false⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨41,2,false⟩,⟨73,1,true⟩],105,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_40Block77 (.nil))
      15 149 0x5720180010006210125b3020005350125b2040204000a140123d302000814010a67011cf302000a670115f3020005080115f20402000500070801020100054c010304050300050401030402030007220111df02000810010712019b010006200103040200080e010b9304010400060101051701ff040100000304008009000611010aa102000003040aa004020b000b0101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block79 : (⟨[⟨3,1,true⟩,⟨5,6,false⟩,⟨13,1,true⟩,⟨17,3,false⟩,⟨41,2,false⟩,⟨73,1,true⟩],139,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      22 278 0x30400800304020003040400030402a602be01b453647f0102fc0402810a000000647903a16501c11401bc0404012e00056f019e04a801835701f9103101a714050a0f00070101050c01ef0201000003040700055001cf0201e54002d13b03a5081201c808010a0502cb140006510102ab0268184e0203fd0202881008143418301814020102120502000008d0055101f4162001b80820210a002b000a3f0102990201f501d77b01ff01af01d1302d02020a050295020300000304030401f30201c301a002970197018901883801080501f13300051e010300810000000001f1021401d4059d2d7501dd0101080501ef0203000001eb021702c9039119157202c03f19090a0501e90203000004043700290101000100
      (by decide) ⟨69, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightOnceFiveonlycomponent_40Block80 : (⟨[⟨3,1,true⟩,⟨5,5,false⟩,⟨13,1,true⟩,⟨17,2,false⟩,⟨41,2,false⟩,⟨73,1,false⟩],105,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_40Block78 (.cons rankEightOnceFiveonlycomponent_40Block79 (.nil)))
      19 301 0x3040304639506000501970163940431d105000502830131ca040404000610010201000518011fb5040104000501b0010401000801fb010701f701d901000501e7018001f9029c563c01cc12021b31482e02010e000000018a01ed019403fd029c283260018c050a2600091e01164506802002b001a854019d080d000b01010601a30105a10401040006390104c50200053b0104c4040200001104af02b1028013441c01c1080000000186313004ed650701ea0a044c01a8010c270007180101030081000003e7080005310103e6040204000d160106c59a1ce905001456015bcf02000003045bce042deb02010003042de704041500050c010003041ecf04010000030400800000000003040dc5040100000026ff069c1e00050a0101c2fb0df4040300890900110101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block81 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨13,1,true⟩,⟨17,1,false⟩,⟨41,1,false⟩,⟨73,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_40Block73 (.cons rankEightOnceFiveonlycomponent_40Block71 (.cons rankEightOnceFiveonlycomponent_40Block75 (.cons rankEightOnceFiveonlycomponent_40Block80 (.nil)))))
      20 252 0x34970400054c013496041a8f0500054c011a8b0404040006150104000040b907c507000601e4010000020006018e0108650106610117ab040104000a018d016a9b02000521016a9a0435930500053201358d0404000500070401070003040fa106000511010fa00200086f010eed0200052f010eec0407b9020100030407b604040e00057701800000000003040cdf0401000004040304050000000b9d17000508010b9c040300052701030408002001bb38180801a04d63704020010c13000d180107d7020000030407d604020b001601010001dff699b80da5b70403008900000f000511011dded9b0b936e799040300890304000000001200
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block82 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨41,1,false⟩,⟨73,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_40Block69 (.cons rankEightOnceFiveonlycomponent_40Block64 (.cons rankEightOnceFiveonlycomponent_40Block81 (.nil))))
      15 243 0x30423cffbc1078fff8d1fa4fbf90326ce099213000a400103040a9683e508e6e0990bf4ef990301d08a14b804030089180009760117a7db49d90500092701089fafba03d7f2040300890b00065c010511010ae681f2f921fed204030a000801b8010187020104000a210101850203931d302b2701d909040f020110001138017d020100007b0207000c5e01062401850242241901b50c6c48133c1d24010c05018302031500051e01071a0100800181022801019b01d9291f6d240805020013000504010304070300050901790100060901030477040105000901010814012bde8afbfa42bb96040400890c00070101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block83 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,2,false⟩,⟨17,1,true⟩,⟨41,1,true⟩,⟨73,1,false⟩,⟨97,1,false⟩],177,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 144 0x190c5b018b35220a7f2a0316030c000000414501b32f080d263318490a000000574d33200d601d0610010a2b00052c010a1f0106394301a414040c0606018e0a28183012030202121500133d010429671b3b02ab060000007701a8032a26018a028c090902c4482301010e1e000d01011424010c100101bf04010400050101100c010504010304080300080101000100
      (by decide) ⟨88, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block84 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,3,false⟩,⟨17,2,true⟩,⟨41,1,true⟩,⟨73,1,false⟩,⟨97,1,false⟩],509,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 178 0x3046c167d0e04c9390629029374242424010e130005160101c3018a7a02d001b701b101a21002010a11000f0101053501d504010000056701ab533e0188043001a801911300067201066e0103040803000c3f01b30100063f01b20100053f019b660601c64e01850901c260010a0e000514016148483901ca6f2c1802e83018010c0f00080101072701049b0200000304049a0402000001dc55673736182801d7150d0a0000000304082000060101000100
      (by decide) ⟨254, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block85 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,2,false⟩,⟨17,2,false⟩,⟨41,2,false⟩,⟨73,1,false⟩,⟨97,1,false⟩],419,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 260 0x6020108790106c70200061301c601000b1301c30100061301c20100080194010000068f0400055501068e04020000019401885f4301ed01b102b0205e030a16000821010001a2019b204803a9171401ff2501c110000a01b901073201e3040103000c730105d30200061101d204020300065c0105bd020300050a01bc04020300064901059704010400077f01ed0100065301ec04020300053001807101a410019502942a37314c02d80c100005140103a14a3101e91501d2030102cf3130010c1100090a01060101051101e9040100000106008104cd0b00062c01cc0402000004018a1f0301af213901cb1e030a13001001010004ab020000030404aa040200000e00
      (by decide) ⟨209, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block86 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,2,false⟩,⟨17,2,false⟩,⟨41,1,false⟩,⟨73,1,false⟩,⟨97,1,false⟩],177,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_40Block85 (.cons rankEightOnceFiveonlycomponent_40Block84 (.nil)))
      15 261 0x30403040400074401f5010006440102fb405020590f3c24135e02d71602010e0012000501fb01003401e102ab49029a2b01fb601e430f0006019701010300810400080101052b01d701000937010631010754010c01bf0104b5020005230104b4040204000901ae01fd010006019601092701f30100064601f2040200005a02110404bc1b0902c9431212010c14000e5d01df0401000002834d53234b41081050010a11000c5601c90100061901c804020300072f01dd04010300052501c7020200052001c6040200002b01b803018d0184028b6c01081200050801080100081801b7040100000304008009000b010100030403a30401d3020100030401d1040300001300
      (by decide) ⟨88, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block87 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨17,1,false⟩,⟨41,1,false⟩,⟨73,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 287 0x8019778040e3a6014040a000601ed01433301811008080c053b0c182444020101011200000002b4029324170607520c660705020c000000018c452a045f0c66501c32000534010c7f12029a69020608000d44010c0192140701a901a0300a0005019d0101bb01da0403137f4001020b00055901095801b5018f092d018f1f33240f040c10000712010501001101a10101890401000014293f0d23193903080000007829184f0d230414300a0e1d00051e010e0b7b670b4842020409000528011204484f3b061d241f2f010b000d35010186100631019641185010010a00000029674b0754050701080000005c3e1f571030120601c02d03010c2a000b1a0147503c0557030c062622483710020e0f001201010003047f0401000000000a00
      (by decide) ⟨49, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightOnceFiveonlycomponent_40Block88 : (⟨[⟨3,1,true⟩,⟨5,5,false⟩,⟨13,1,true⟩,⟨17,1,true⟩,⟨41,2,false⟩,⟨73,1,false⟩,⟨97,1,false⟩],353,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 165 0x30401a003d2191c6c2201a20e726a02010c12000d0101053101b5040103000631013c6701e40c335701a2357f0b00065f010700810000010400810900072a01a30100061501a204020300051d01061501950100065e0194040203000b490104080076373456019101b0103070210a0000000d08039602a0019057782d24010a00000001ed02a801ae0a01d2090c0d08310016010100038502000003040384040200000e00
      (by decide) ⟨176, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block89 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨13,1,true⟩,⟨17,1,true⟩,⟨41,1,true⟩,⟨73,1,false⟩,⟨97,1,false⟩],293,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 226 0x2be019f250b4f02a03f2f3d370a0e00072a011a0a02a72201d501232424250a0d00107501dd01000b750106018901d101000601a201d004020000030d12107b5e3030300e00050f014b3101a22319120220100a000510013f5801a2018a1d01182f010b000b01920101bf5f0f4509503106390f120501010e10000f0101054601bd0401030005010105040103040800403f3e651a112a18061e062424250e1300061901b32c29416e021e4c1c090a000e340102b7020000030402b604020000180c5e151e044e0c061600050f0101b8190f114906480612010a0c000c0101000100
      (by decide) ⟨146, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block90 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨41,1,false⟩,⟨73,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_40Block89 (.cons rankEightOnceFiveonlycomponent_40Block88 (.nil)))
      18 233 0xc25010701ff01a3ed0451f70500051e0151f604030400105501338d0419c7050005180119c60200061801062b0105b90402dd020100030402dc04030e0006190101e71962260190028e3615203502010c1000085201126d01f90401000011264f596e0838524e490a0000001c0181061e5c1d01a3360a010a0000000f01ce01d428120c065608330a30000c01010504010304080012018952333506291f6c0b01010c1200110101090c01e10401030008120102a5040100000304080007010100030401d5046b0201092e09133715183f020a056702103010203717300801010a0565020600002700
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block91 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,2,false⟩,⟨17,1,true⟩,⟨41,1,false⟩,⟨73,1,false⟩,⟨89,2,true⟩],217,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 220 0x1201e9029602862f07240c01c3790e366c2410010101121700074d0102a5020300052701a4040200003d01ac02a9297301983f170c0212000658010000010700810000000900054a0102950401040006140105029c147601a6021201d96b010d00115d01f90201da6148121b401c4f06010a05020000040c3f551c17231644250a00000003040800000001d5018348371101cf0401b401b90135000a17013c01a101ac7a455201ec0923020a000010000d2e0101ef0201aa2101925a41481f12080501e9020300000a390e06373f2d3501d6030a21000c0101000100
      (by decide) ⟨108, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block92 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨17,1,false⟩,⟨41,1,false⟩,⟨73,1,false⟩,⟨89,2,true⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 154 0x81b010404080001ca01c1140e01ec6803a32027010a1300105b01a102030a67193502cb411d07010a05020000001300115c01018b01905a486c0975241103013347020e110007140102c40b66280901a6475103040a0d0011500101930201000000001d1e0901be126b3f11018e040a000017000d0c010000000300050401030408007c4a6f018f16140802db660404020c1300140101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block93 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨13,1,true⟩,⟨17,1,false⟩,⟨41,1,false⟩,⟨73,1,false⟩,⟨89,2,true⟩],275,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 314 0x602dc0113f5020005080113f4040204000802b70105e5020006019501e401000501950102b426018766223e606030240636301347040312000000192001f801bf028c0e66724823000924011b01882104a16f4b016b600b000510011a02920297290306483a0e010a0d00070b01010402000801a101053001a104010000019e02b94a0f6001951942240606303030240a0201121b000d5a01058b0200050d01058a0402000004ef0800061101ee0402030006350104af020300053701ae04020000311451019302942b023601a2010a13000514017a028350051901961e3e103612010c0000000013000b3a01048504010400082e010800010700810600072001d9020200051b01d80402000001ef07018f02ae3958060010000b1401c9010007140180010007010100030403a5040100000304000000000f00
      (by decide) ⟨137, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block94 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨41,1,false⟩,⟨73,1,false⟩,⟨89,2,true⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_40Block92 (.cons rankEightOnceFiveonlycomponent_40Block91 (.cons rankEightOnceFiveonlycomponent_40Block93 (.nil))))
      16 207 0x293060005290102920402040006640116e304010400071f01800304008005000848010a9f02000613019e0100061301030400000ad706000508010ad6040300051a01770e028c03ae04038e1c07080c0007120108e3020300051001e204020004000b330108bb040100000304000006e5020d00052201e4040200002101af03875201b839018f12180402010c1600090f01030406df0401000000000a0006230105e9020000030405e8040a0005120101d90225500c070e6f48490805020e000501010063020100000600
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block95 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨41,1,false⟩,⟨73,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_40Block94 (.nil))
      15 79 0x73d01050801d902010300052f01a7020100000500081601029302010400061b0106170100000200112e0100800304010506000a1501050401030408000107008108000e0101090401030407000400
      (by decide) ⟨45, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightOnceFiveonlycomponent_40Block96 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨17,2,false⟩,⟨41,2,false⟩,⟨73,1,false⟩,⟨83,1,false⟩],163,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 216 0xb010105040103040800232d400b5003b81c018c0c0f000531010c464602be3f3d4c01855001890a0000005901883002990287018c31010800000021051f01b20d4e05882424010a2e000e01970187676b0801cf019d0381018651010e00051f010400810300083e010f2a01d50c019b01d302c82001f8290a00000001ad01d50d5901a06e1d190603b10a0000002b01d0680284043301bd470101a404010c36000f330106350153028c02018102e56c010a0e000a1c0106008100040005040104040803000e01010001b5020000030401b4040200000e00
      (by decide) ⟨81, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block97 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,2,false⟩,⟨17,1,true⟩,⟨41,2,false⟩,⟨73,1,false⟩,⟨83,1,false⟩],255,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 222 0x304020008280103810200052801a10e019901cf07043901ad533810250f000627010d01dd01ed0100052301e8053101fe0c69682b7b019f03010c0f00064f010801ba01e704010000010700810000000c00083b01d70100063b01d6040200001c31224f01e9332530063602c4010c0000003e1f337101af3b3d01a90822000a2c0107200102bd020300056401bc040200007a02120901c90a3b5148010a1100080101050401030408003e744c01f46201b57d48632e0a0000004101ae33171c01892330080801c040403f01011028001a010100030402ab040100000900
      (by decide) ⟨127, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block98 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨41,1,true⟩,⟨73,1,false⟩,⟨83,1,false⟩],1503,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 181 0x30402000a17011b8302000508011b82040300052d01008003040400073d01cf04010000601701b53b1504019009671010010c1400086d01f10100066d01f001000a7a01055d01bd04010300063e011795040100005908583901e72049166042110006110117623760572501a06064610a0c0005140144224601e671040190301f2120010c0f00050801030408030005010108200110a10200050d0110a0040200000efb02000003040efa04021100070101000100
      (by decide) ⟨751, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block99 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,2,false⟩,⟨17,1,true⟩,⟨41,1,false⟩,⟨73,1,false⟩,⟨83,1,false⟩],255,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_40Block97 (.nil))
      15 178 0x623c5c195c2c1e06372101804206010f000501be010979012a1e3f3f0e019a120c06080188242424220101011215000514014301cf0862763c700c120602e6030c0f00060101145a01ad0100051f017c01ad306116301a080900103b019d0401000003040700080c010000000300050401030408002d4601b40a14573f3513010a10001135010304028b040100005a3047310c0606072907114205020e1700050d014c3f1d61019301060800120101000100
      (by decide) ⟨127, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block100 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨17,1,false⟩,⟨41,1,false⟩,⟨73,1,false⟩,⟨83,1,false⟩],107,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_40Block96 (.nil))
      14 240 0x1011603a2204120678190a00000004040800103d59260801800c0508000000019701b108013f08040d080000005105535f021a0a6c163b1b38000d018f01413901ab694f381f4d246c240c000566012264127e01a15b120c042b43323a450301100000005618480902df492f01081f000d56010b01010d500101a3040100000e050f3b1c024a1908000000141508023d231602180d231d00051001161b1f36010b1c02302f01010c0d000b14010106008100000307000c3b0105040103040800335c4143050d018301080000000d21140517186c1e2208244701010e0000002b0c164611013304082c00140101000100
      (by decide) ⟨53, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block101 : (⟨[⟨3,1,true⟩,⟨5,5,false⟩,⟨13,1,true⟩,⟨17,1,true⟩,⟨41,1,true⟩,⟨73,1,false⟩,⟨83,1,false⟩],591,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 216 0xf019201b7682e02b3246a380c0007150101bb1c4d01b101c7362401d801d80e00115501050f01af01000601890107850200050801078404020400050199010a3201bf0401000034247e01ed0d164e10100f00050f0103a63f367270320a02060a000565010f36019d0401000003040304080001b61103ac38172940134d1008082020201e0201122000070e01060101090c01a304010300081b0106830401000001f44c5d10501737060c010a1200060101050401030408030005100105d1020300051001d00402030009010100030405b7040100000900
      (by decide) ⟨295, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block102 : (⟨[⟨3,1,true⟩,⟨5,5,false⟩,⟨13,1,true⟩,⟨17,1,true⟩,⟨41,2,false⟩,⟨73,1,true⟩,⟨83,1,false⟩],1165,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 174 0x304008001c70e01e110253601d82424010a1200092a010bf9020300050e01f8040203000a18010be104010400052e018003040300050101071e010af5040100003b02da3001d0019801b80424362802010c1700052c0103040200050f01fd0100060f01fc04020300051901ed0100061901ec0402000511010304080300072c0109d7020000030409d6040200001d02ff531a5104204020010a1900050c01175f0e6b1e78060700100101000100
      (by decide) ⟨582, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block103 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨13,1,true⟩,⟨17,1,true⟩,⟨41,2,false⟩,⟨73,1,false⟩,⟨83,1,false⟩],591,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_40Block102 (.nil))
      14 237 0xedd02000508010edc020008019801062d010ce1020300053001e004020000019403a11a7a5c043201be20020a0430018c0401101a00070e010e42010cc504010400065101412704c52701943c691b2c050a0d0005160101910d04cb5327162c04400f113030010e00001300130195010bcb040100000000098d0a00050801098c040300050901008008c5020500050e01c4040203000b4501b30401000030019201ca02e301901b030606070a000000010700810000019a3a019d681c0c230d29070190010c2d000810010f220108850401000001dc08512201b01e060f001001010003040781040100000900
      (by decide) ⟨295, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightOnceFiveonlycomponent_40Block104 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨41,1,false⟩,⟨73,1,false⟩,⟨83,1,false⟩],85,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_40Block100 (.cons rankEightOnceFiveonlycomponent_40Block99 (.cons rankEightOnceFiveonlycomponent_40Block98 (.cons rankEightOnceFiveonlycomponent_40Block103 (.cons rankEightOnceFiveonlycomponent_40Block101 (.nil))))))
      17 365 0x501b5010500810300050f01db010006660105970200060d019604020000058507000515010584040204000a340104cf020005080104ce040204000a6e0102d1020300054c01d00401ad0400064e01a8040403000a160108018b016deb02000801ae010a18015bcd042deb0500051a012de60403000006000801820102e8c10401b4a9070005220101b4a004030000030800070190010190db0300061f0190da0448bd0500051f0148ad0200081f0100000181970206000501930181960440cd0500051c0140cb040400000304008003040c000623014cbd0426a70500053801269e040300002589080005210125880402040008530124d10401000000000800061b011fe90200051b011fe8040ff702010003040ff40c000828010bdf02000545010bde04043b300f3f32080404034d201e030e1200051f0105ef04040400061e01030401ff04624c1c02153f410f040d0a05010003047f04031800050101006b02000003046a040200000c00
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block105 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨17,2,false⟩,⟨41,1,true⟩,⟨73,1,false⟩,⟨79,1,false⟩],181,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 124 0x97a010500810300077201010100067e0102bf230f062b65150315040a000000240d355e01d24e11018019000a410102b649030e5b20040c01ef260a0d000917017b157b0f01e21d0c726c1f29010c0e000c010105040103040803000c01010001bb021a1b4042286e1d1318010a0502001200050401030407000400
      (by decide) ⟨90, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block106 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,2,false⟩,⟨17,1,false⟩,⟨41,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩],115,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 253 0x3000b028b017bc3043de3050005028b013de104030400053d0180030400000006001201c8010101000501cf01064301f90401000005d06c0701d201902022056c49120008160101a101a10e4601fa1401c92d78010a0f0005140100000304080500070101091f01cd0100051f01a10100061f01a00402000001070081000000000d00050d0183040100000387070005270103860402000079330101b645110d0601a61a30010c15000c2b01ed0100062b01ec040203000611011c2c42091c6b506a24010a0b000a010105190102bd020300051401bc04020004000504010304070000000000030402ad04019702010003040196040300001a00
      (by decide) ⟨57, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block107 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨41,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩],115,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      20 239 0x20008430108b10203000701ee0103c50203000601f2010501e00101a5bb020000030401a5ba047d3c1a3c710602ec22264824250c050100030452dd04042300061c010822014fb10427d905000501c90127d804030400060187010e01830116850200086501128902000a410111d3040104000573010401000c1f010fe902000643017a1e03886a50022461080a00050101090c01d304010300080e010cb9040104000a1e010bc1040104000614010ab502000714018000020009240108ad0200060e01071601c30401000400050401030407030006010100030403a50401d3020100030401d2040300001300
      (by decide) ⟨57, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block108 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨41,1,false⟩,⟨73,1,false⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_40Block104 (.cons rankEightOnceFiveonlycomponent_40Block95 (.cons rankEightOnceFiveonlycomponent_40Block82 (.cons rankEightOnceFiveonlycomponent_40Block90 (.cons rankEightOnceFiveonlycomponent_40Block87 (.cons rankEightOnceFiveonlycomponent_40Block86 (.cons rankEightOnceFiveonlycomponent_40Block83 (.nil))))))))
      21 163 0x1b57e423d5f080406018a24240c3a0101011013000b1b0102fe015401b3363302a30b193501010c0000000107008100000000010600811f000769010c6501d704010000430215307112371f01d80f00050f015b2e0601fc0615443d480a00051001041a643601ba01e41c05030b00050f014001d329161849180602010a0c001201010504010304080004000b0e01c501000a0e01030401b104010600130101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block109 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨41,1,false⟩,⟨73,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_40Block108 (.cons rankEightOnceFiveonlycomponent_40Block107 (.cons rankEightOnceFiveonlycomponent_40Block106 (.cons rankEightOnceFiveonlycomponent_40Block105 (.nil)))))
      18 194 0xf244301900293097024350310091b231000065f013d019c5b490f1e066c1c50061e23020e1000072101030404030005130109363101db01a36102b21d14230a0e000501010651010d2501d302010000217d01d870681505167254186604010115000b3f01050f01cb0100060f01ca010006500101b5020005420101b404020000010700810185574d1b0a2655515c281e1125170401101c00060101071301750201000400050401030407000400060f017302000003047204020900050101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block110 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,3,false⟩,⟨17,2,true⟩,⟨41,2,false⟩,⟨71,2,false⟩],109,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      23 241 0x30401a5019b06a9643601fd0e4204010a1100090101052101054101048504010400094e01bd010005080103bc0200063b0105a902d402d50d7155180d080c000901b40102b70200061701b604020300071b01a1040100000289020800050e01880402000005000601850103040281040100000304060003040500030401e11400060d01e00402000001d5020800055301d404020000030446640802ff018501b50191018268050a170007430101c50201c214755701019b01a801d15b48242003020e0501c1022b22018301c0240a018001ba342c0c010c0501bf02050000030401bd01b4008203043c00290101000100
      (by decide) ⟨54, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block111 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨17,1,false⟩,⟨41,1,false⟩,⟨71,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 257 0x1930200070a010b5901018702302802c4696c2d043926180c0110000601bb014b5803bc01aa018d560183080c00054e0104010008018f010100000107008107000b01aa0108a181f902c6de07000601ad01018f020104000a3a014a423901e1028568018209204d0186356d520e000000030408000000018b027c02d70189066c1512063f3624130c05020031000604010407000381019d1e032c02aa0137080000003601d701a52a0a018b01a713081f000a32018302580a05673b772204484847020c0502000001810201b55a08432d1e024d08057f02032400080101051101018cb1a1920ac3970800081101002cfbe3cee243b29404040089000000001100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightOnceFiveonlycomponent_40Block112 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨41,1,false⟩,⟨71,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 208 0x26ed09a205000b01e00115dda44add050009018f010882dad803de0600050194010b0196010ac1bfc5b822bbbe08000b100107c7b81d9c040300890900076f018000002a8302000003042a8204261102ad4c01f96c01cc08043d0b43051632011005010003041581040400000282eea68b810295baeed8fd01a8aafcf0b103299c06b24300050a0101ce8d0ea605000a1501061701859a8378bf040300890900062e0107260101e69dcaea0dbd9d0403008900000e000511011ec9f6f88f37c9a80403008903040e00050101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block113 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨17,2,false⟩,⟨41,1,false⟩,⟨71,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 304 0x801b001f81c4d274e2022010c000556019808029824752750226c03333501010e1000075401080294014101ba3b01b87617101468050a00000012018901d82d019f1601bc093202fd0a200005019d015101ec02991c4935019c600b020d00052f01c3019b01ad327501cc020406010a0e000d40012401841c01de1f01ce120299019b3c0a00000001810f01d81903910196076022072d640c0000000a04cd01c1080301da63773200077a010a01880107008103000e010105790191040100007334152101910e0d01831f0f021200053301160601df5d1859532108000000621711456a60191730010a1800092501080f0f01c24a3f01914e141e06010c0000000288580d082c5c30190800001e00091201030403040800030408090008010100018702000003040186040200000e00
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block114 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,2,false⟩,⟨17,1,true⟩,⟨41,2,false⟩,⟨71,1,false⟩,⟨97,1,false⟩],191,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 162 0x1ed018802ad582a184902d511020a0f000a3801f70100063801f604020300062101087d0101881e411a02cf067458019c010a0e000562010c690101eb020300056701ea0402000001940f01cf019a561403551401c6121400061301a312603201b92f111f01de6903010c000000010500811600061501741f50130184061401c436240c070c0f000918010304080003040807000e010100030401d5040100000900
      (by decide) ⟨95, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block115 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,3,false⟩,⟨17,2,false⟩,⟨41,1,true⟩,⟨71,1,false⟩,⟨97,1,false⟩],499,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 252 0x30403040400074601c3010008210106890203000535018804020300081001051501df0100062501074201cf0100064201ce040203000501a5018001000601d801068b0401000003040800039b780d7e028c6101f93c5c050a180006300105008103000b5401d10100065401d0040200006701a1113901f71901ef49180c0c010c15000668019002a8771206056a01c32a0d0a0d00067601b35520584e5a01a81e01840d0a0d0011530105a5020000030405a40402000002ad1201071b1f054a58090a1900053b0100005d0d4c302801bc080101c310100e02010e130005110101e501a01f0c01e0080801080c0014010100030404f7040100000900
      (by decide) ⟨249, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block116 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨41,2,false⟩,⟨71,1,false⟩,⟨97,1,false⟩],703,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 293 0x7a01e605816401bb2b0a01ca02010e000702ae01e501be6a4b376c0803f5031808050c0f000d019b0107c502000501c80107c40402040007019101f7040100000701b77401c701ce44337b01051200051001bd364801bd1b492f0c0c010a0c00056801051701d15a02e701ad20102902b201850d000a3501e4363070616976404018040401a0740c01803e031215000818019d3b0801cf03a101ba01aa019e0d000536010634010700810300100101052d01ab04010000030400802e038f7a48526a1002aa0201150006530101050081040006260106af020005290106ae04020000029c2701f001ba060601810188170c0184010c1900092c0105f7020000030405f60402000001817302c60601d375080a05520a1b0005080103040803000a0101000100
      (by decide) ⟨351, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block117 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,2,false⟩,⟨17,2,false⟩,⟨41,2,false⟩,⟨71,1,false⟩,⟨97,1,false⟩],499,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_40Block116 (.nil))
      14 156 0x3040304030400000800071001cf010008100106580109d5020007660180000008d9020600055301d80402000003f333019b019f6001a6626e4c1f0a000000470399140401aa172a35483b0d010c2600071e01613d01ac5e480188082901ba7f7e010c0000001300081601081201030408850401000003040a000701010007e50300050f0107e404020000000005bf020000030405be040200001500
      (by decide) ⟨249, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block118 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,2,false⟩,⟨17,1,true⟩,⟨41,1,false⟩,⟨71,1,false⟩,⟨97,1,false⟩],191,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_40Block114 (.nil))
      12 123 0x1a4e3e311823393430090005680176455a01842a12060192163c0b020c0f00053f010a2e0101cf020000030401ce04020000018909401a019b0d060000005809081b4b2a06443419230018320101ea6964083b6a120f03010a0000003e032e13065041019540040a1b000e010105040103040803000e0101000100
      (by decide) ⟨95, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block119 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨13,1,true⟩,⟨17,1,true⟩,⟨41,2,false⟩,⟨71,1,false⟩,⟨97,1,false⟩],329,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 211 0x4bb01c712492e5776018d01b70d000b01bd01050d018f04010000048107000559010480040200001a2a3c039d02a73c36732f370a1300072e010104008104000b01a001f3040103000616014a0703920f47010190424e490a0d00086a010c5c01df020200056f01de0402000066205351171001bc1c40090a000000535308241e01807c0440360a010c00002400061301884615305a0628041c180d240c0d0005120101a3275001ad62480a0a04010a0d000d1801080100110101070e01c70401000003040000000003040397040100001300
      (by decide) ⟨164, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightOnceFiveonlycomponent_40Block120 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨41,1,false⟩,⟨71,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_40Block119 (.nil))
      19 203 0x60601062b0107b50403df05000501e90103da040304000519010611019502020005350194040203000a350101c2028502860f0a2f4206632408020c10000f0101080c0103830401040008750108005d03c101a148513f0531060309240321241b0802121700123601f70100063601f60402000019333240401f070a10010a0000000180445f1b213d4207081d000b010106150102e9020300051001e8040203000a1001030402c90401000003040a000501010001e9020000030401e8047f020100030474040400001600
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block121 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨41,1,false⟩,⟨71,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_40Block120 (.cons rankEightOnceFiveonlycomponent_40Block113 (.cons rankEightOnceFiveonlycomponent_40Block118 (.cons rankEightOnceFiveonlycomponent_40Block117 (.cons rankEightOnceFiveonlycomponent_40Block115 (.nil))))))
      16 183 0x30402000801c90104eb0200066301ea0402000058513e47028745351908000011000c2d01c9040103000b1f01a704010000554a03b654110c029b01840c010a0000001600090c01cb0401000000000700050d01a904010000048f0700050801048e040300052901008000000005000b3d0103f30401fb020100030401f904030000000001bf020000030401be040200000106008102f86c0c2e01821c050116087d020c320008010105040103040803000a0101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block122 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,2,false⟩,⟨17,1,true⟩,⟨41,1,true⟩,⟨71,1,false⟩,⟨89,2,true⟩],237,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 96 0x766e01df1857196e060a030a0e00050601060a01030408030009340105d807028b1b2f0601d20195080d000514010c0101080c0102870401040005010105040103040800630601be0e42010b060b3d245a0c0501011016000c0101000100
      (by decide) ⟨118, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block123 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,2,false⟩,⟨17,2,false⟩,⟨41,1,false⟩,⟨71,1,false⟩,⟨89,2,true⟩],237,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 199 0x71c01800304008005000c2f0114b5020006100103040200061f01169d04010400050701a70100057b010fa604020005000b018a010eb1040100000304020627048c744801ea0606010a15000515011a1a02bc02da0601c51318302d03190c10000512015301b9029801974d01e50c0b000743017805500f01fe732f3c1842062a04030e10000901010a34010a91020300051f01900402000002e401cc57019901f81c01840d081300090f0103040a970401060009010100088f0200000304088e040200000e00
      (by decide) ⟨118, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block124 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨17,1,false⟩,⟨41,1,false⟩,⟨71,1,false⟩,⟨89,2,true⟩],103,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 149 0x602e81d741b3601a82002030a00000002812e0193381e0607150188019f01010c2100060101090801010500810305000e5001ab0253274401018c57441d5d100a050200001101b7022c35060701ad060402010c000000077101a4536d40121002010a30000c01010504010401000d3001019b020100003c1833104601287b08000011000c100105040103040803000a0101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block125 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨41,1,false⟩,⟨71,1,false⟩,⟨89,2,true⟩],103,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      19 270 0x2000701870191eb02000601860191ea043901344867231e3042070a050100030402c8f504041800061301000008910400050801089002000701cf018002c36d2b176c01b7692a1e2424010c10000513013b730181374e03ac02820c12010a0e000601010d7f010789040104000a710106e1040104000601820105c5020300052401c40402000009651601fd084c02c0100e070a1200050901010500810400090c019f040103000830010589040100003602cd783f4506060a0e330f070c0000000902b3211501af3e01880a082300090101051101d10401030006280104c1020005080104c00200061301051701f7010005080103f6040200000304080007010100030402b1040100000900
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block126 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨41,1,false⟩,⟨71,1,false⟩,⟨89,4,false⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 80 0x5150104c102010400053301f702010000050008180102b302010000060006040100800304030400070014380100800200080c0101050081040006010108080107150108010011010100030407000500
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block127 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨41,1,false⟩,⟨71,1,false⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_40Block121 (.cons rankEightOnceFiveonlycomponent_40Block112 (.cons rankEightOnceFiveonlycomponent_40Block111 (.cons rankEightOnceFiveonlycomponent_40Block110 (.nil)))))
      21 150 0x3040006a0ca19910800053a010706010879010304030404000c018c01030404b7040106000b7a016aa9ed67d005000966010ae6a08b02f5d20700070f0103bae0a3cc12d8bb080007470101b7caa1be0c84c70800050d0104c2fdf3bc15aff20800052b016a81b5cc0992d80403008903040d00060801008003040700030407000039d4d1afed4d88b2040300891700130101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightOnceFiveonlycomponent_40Block128 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨17,2,false⟩,⟨41,1,true⟩,⟨71,1,false⟩,⟨83,1,false⟩],173,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 122 0x16111f4b2a70080404010a0000005702431e15019c0c160005390103260f39780c06360d231107160101011000000001b90136071026480c04090a20000b260146019b160d01ba750301080b0010180110010105040103040800018847029601a30c01d301d801990f2a0a000000010300811c00130101000100
      (by decide) ⟨86, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block129 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,3,false⟩,⟨17,1,true⟩,⟨41,2,false⟩,⟨71,1,false⟩,⟨83,1,false⟩],337,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 168 0x1e807120901b601fe0204cc06010a0f000e6801c5040100001628023c416001be029e02c01004018e02010e00000004ab756501b701df01ce0720100d03d3010c0000004d03f5733b0401f0782422030a3d000c1d018202a626180395701f050800000d00124901a9040100000304080003b1240f01ad2e3c3c0d0814000c2701a1020200052201a0040200004101bd0c542c01ac18310810000e01010003040389040100000900
      (by decide) ⟨168, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block130 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,2,false⟩,⟨17,1,true⟩,⟨41,1,true⟩,⟨71,1,false⟩,⟨83,1,false⟩],283,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 121 0x1f32601d162018d04295a02c41802020c1100062001080c01e70100060c01053101d5040103000d0e011035010a3301c10100063301c004020000019d02019112316b181a2e010a00000015000d2101092a0102ab020000030402aa04020b000501010604010408000301a317106931060b000e0101000100
      (by decide) ⟨141, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block131 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,2,false⟩,⟨17,1,false⟩,⟨41,1,false⟩,⟨71,1,false⟩,⟨83,1,false⟩],111,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_40Block130 (.cons rankEightOnceFiveonlycomponent_40Block129 (.nil)))
      18 280 0xa3d017026753e472c01cb19442d0a0c000b75015fcd0200050f015fcc0200060f015eeb02000567015eea040204000c01e90153b50429e30500051e0129da040300000600051c01800100086a015793042bcd05000518012bc90403000003040800065201378b041bc705000501c4011bc5040304000c018c011bb302000525011bb20401a91f193f322a10140c7410010f010e05010003040dd90404000002fd2000067e01fc04020300096101e90401000010520a7606192f01800f020a1100071d012c0c49482c01a0060627390c6b01010e100008010105040103040800097a01af1e0610504d071e05020c1200150101051101d10401030005010100029b0200000304029a0401950201000304018d040400001800
      (by decide) ⟨55, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block132 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨13,1,true⟩,⟨17,1,true⟩,⟨41,2,false⟩,⟨71,1,false⟩,⟨83,1,false⟩],761,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      18 183 0x304008004000a360123a102000a360121d90200081a01081601091c01cd0100081c01060c011cc5040104000812011bc102000801810108420117a70401040006380113b104010400053a01f50100063a01f40402000532010e019e01b603b6376c6105080c00110101051101dd04010300061e0112a5020000030412a40402000002880902bc4b2d4631020818000c1601e90100071601800100060101060e0110a90401000003040000000003040ad1040100001400
      (by decide) ⟨380, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block133 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨41,1,false⟩,⟨71,1,false⟩,⟨83,1,false⟩],111,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_40Block132 (.nil))
      20 272 0xbef020700050c01ee04020300080c010bd7040104000810010aed0401000003040800093501df0401000001cd0e7a130801c4018801841e0240101016000543012b3338093601831f49080a00104f01cf04010300063b010987020300053e018604020000484201c8296032040c0612063030010e150005180101d40201bd01951e3a023c48010a000f000a0181010a7b01098504010000028d6a0e102039070f0c2302010c1400091f0108c50200051f0108c4040200005a633e192920080908001000091301e10100061301e004020300082a0107b1020005080107b002000a130105f9020005080105f8040200000304080007010100030403810401c1020100030401c0040300001300
      (by decide) ⟨55, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block134 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨41,1,false⟩,⟨71,1,false⟩,⟨83,1,false⟩],85,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_40Block133 (.cons rankEightOnceFiveonlycomponent_40Block131 (.cons rankEightOnceFiveonlycomponent_40Block128 (.nil))))
      18 286 0x1853c0e01e32e01a4018f3003970d10030c12000b01bc0101c9022a470d424810040448183025030402010101120501c7021b1d02811d130a264816030a0501c5020181251404540e3f2008050600001972076d5e0443056c180c430005340127274501b13c01a00e5b080000000a0822019e606d0c6c6c18000b26011d02210295083506055424240c0005018301633d2801b611133f3b5e010a0c00091901554b521b03d33f2701836d01900f040c10000801010504010404080300070101090c01c104010300085f0101ad040100002c022549171e1428080f00050e014b26283c24170d5418010a0000000801d430031b0c2b11161703010c1c000716014253522001090621065a0f0201010e0f001601010003046f040100000800
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block135 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨17,2,false⟩,⟨41,1,false⟩,⟨71,1,false⟩,⟨79,1,false⟩],119,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 331 0x3040800097f3401dd02ab6e0c02aa1f016c010c14000a01e801ef0100064001ee01000501e801ed0233019f7f0192451801a00181080501e902086901f030018a21751a2e1a2c0101010e050426000d028e01e501000601a801e40402000012467c47170a0e0804033a0b4824180b01011200000037026c0b263b481802044e3e0a4701011000002e000735017425763e24312c57160a04010c0000006f02b41b065b0190360909523e01907d1002021024000501010c019c01330290029b1e2f79772c080b000510010401000c120105040103040803000601010c3301db0100066601da040200000105008101c902010d000645011d1e01c57301b44f3a4810390a0d000a01010001c9020110444c300c0606081c0c2808181603100501c70235460601c2231f0c0d080501c5020500290005040103040700000001c3020000030401c2040200001300
      (by decide) ⟨59, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightOnceFiveonlycomponent_40Block136 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,2,false⟩,⟨17,1,false⟩,⟨41,1,false⟩,⟨71,1,false⟩,⟨79,1,false⟩],119,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      17 209 0x601c801030402000b01c2010801c9011102cf019c6007083914080206010c0f00052d01056a010666010b640104b1020005080104b00200067801090e01f1040103000b4101c5040100006c32384802e20663434412481e06010e001600054701005b01b8028c018c6401bd0c3a02010a1000070e01080100050101090c01cd0401000000000700050d01a70100052101830100050801038204030005230100800200060101051701e7040100040005040103040700000002d5020000030402d40401ad020100030401aa040400001d00
      (by decide) ⟨59, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block137 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨41,1,false⟩,⟨71,1,false⟩,⟨79,1,false⟩],119,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      23 196 0x200050c018000000e93020600087e0105019801070d010197bb04010500082e014c810426870201000304268004030000030402df6701bc7c1305480c0c010a1f000501010a2c01210100054d01000020fd0400050f0120fc0200060f011fcf02000521011fce04020000000008000621011a97040104000813010e8d02000508010e8c040300051f010514010404a10401000600050401030407000000000003f7020000030403f6041003115d020d03053b010a050100030401fb040400002800
      (by decide) ⟨59, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block138 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨41,1,false⟩,⟨71,1,false⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_40Block134 (.cons rankEightOnceFiveonlycomponent_40Block127 (.cons rankEightOnceFiveonlycomponent_40Block126 (.cons rankEightOnceFiveonlycomponent_40Block125 (.cons rankEightOnceFiveonlycomponent_40Block124 (.cons rankEightOnceFiveonlycomponent_40Block123 (.cons rankEightOnceFiveonlycomponent_40Block122 (.nil))))))))
      21 162 0x1807b039b5c7f0c0601c724018f2a6611020e1300083101cb0100063101ca0402030006470101902d0f5101b702a302a52d047b130101010e13000e3301b70100063301b601000833012a3a1e2b0380216801855a130a0d00050801030408000000000700093d0102930200000304029204020b0006170101ed025e532f28461a1502080501e9020311000612016702010004000504010304070300080101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block139 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨17,2,false⟩,⟨41,1,true⟩,⟨71,1,false⟩,⟨73,1,false⟩],243,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 184 0x3040304080500074f010800526e01851b4841019001840c010a1000066c01ca01be02b401f01e0c426c150a0a0000007101e126150f6c131c01a9250a1e000a01010f34010304028b0401000075760f04062501830c0a0101010c1600050f0149284601a1223e0a0f0800000c001a3c016d1b08376b5e45351e070a0b000517014621104f01a0120d0548112512242301011012000d250101ff020000030401fe0402000001940184080f162606070818000c0101000100
      (by decide) ⟨121, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block140 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨17,2,false⟩,⟨41,1,false⟩,⟨71,1,false⟩,⟨73,1,false⟩],135,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_40Block139 (.nil))
      13 211 0x3046325620391040a02b101e2019e302c0301010e1500094d01075101bd0100065101bc04020000010400810900050e01bb040103000b019d01a904010300086a014c02e75a01111a01c056142412010c0010000501850107008103000a640102ab020300056801aa040200000702804c1d5c08241806050111000511011c6d13075023062001b80404010c0000003e02f231026a29080b081b000b2b010304080003040800370a0c5f6f116501b41e0401020c1600120101000304029904010000000001f3020000030401f2040200001800
      (by decide) ⟨67, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block141 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨41,2,false⟩,⟨71,1,false⟩,⟨73,1,false⟩],747,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 163 0x30400800106008108000741019504010000533013019e6f626c0d470f00050195013240720193170202592116303030010e1000072e013e01a51302b3080202019b5f270a0e00072d0108002c01b001815003d41c40432b0210010c1200130101092801eb040100001c25326801b506040201903d0b1830010e1600050901010700810400061901030406e3040100000c400e696220040c30010a13000c0101000100
      (by decide) ⟨373, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block142 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,2,false⟩,⟨17,1,true⟩,⟨41,1,true⟩,⟨71,1,false⟩,⟨73,1,false⟩],521,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 254 0x79b0200056001079a04020400094101ff040100002b281002e801a11f2e072b210a000000018a0193062401a441510308000000580291710b23123901de065e0a3100090101071d019301000701bf010000000681020600050a018004020300066301068d04010000000005fb0a00066501fa04020000414d20213402026030080810000724010e018e32040820027e10110a0c000513015b111f30252302c556481206010c0e001901010511019b0401000001070081058b0b00050f01058a04020000000004c5020b00051f01c40402000008029b1f020a535a2103010a1100050801080100051101030404c104010000030400800c00050101000100
      (by decide) ⟨260, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block143 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨17,1,false⟩,⟨41,1,false⟩,⟨71,1,false⟩,⟨73,1,false⟩],135,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_40Block140 (.nil))
      10 126 0x8470108018001416c01bb0b0c040213100a6d0836010e0000000197074f4b0f03380b5f2016010c21000716014c1d351b0d29260d033636290d370e0f000601010b420103040193040100006d0b120202080a08180527050c000000092663180604461d20000816010401000706010304080003040807000a0101000100
      (by decide) ⟨67, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightOnceFiveonlycomponent_40Block144 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨41,1,false⟩,⟨71,1,false⟩,⟨73,1,false⟩],75,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_40Block143 (.cons rankEightOnceFiveonlycomponent_40Block142 (.cons rankEightOnceFiveonlycomponent_40Block141 (.nil))))
      18 205 0x4000b01a2018b010006018d018a04048904000501bc0104850403000768015d01b102d7019041246802a4160c02010c11000518014d0f5602c101931808027b53542448200203100014000874010bab0200062101aa0100082101071f01e9040103000611010b9502000508010b940200061f010632010ad5040100000102008108eb0c00061501ea040200050d0106110108c3020000030408c204020b00080e0105eb040104000a180104890402870201000304028404030e000701010003040187040100000900
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block145 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨41,1,false⟩],73,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_40Block109 (.cons rankEightOnceFiveonlycomponent_40Block63 (.cons rankEightOnceFiveonlycomponent_40Block42 (.cons rankEightOnceFiveonlycomponent_40Block21 (.cons rankEightOnceFiveonlycomponent_40Block16 (.cons rankEightOnceFiveonlycomponent_40Block7 (.nil)))))))
      21 218 0xd9a99e10108b0ca1db004040089030406000d9cc9e90683f5970edffdf3032796069d2300050a010cc68d27f505000614010751010aa3899202f0840700083f0105dea3f1128589f503cde8b1037dca0a8611000618010fbd88b518cac3f52ff1f8b90304f3f416bd120007210101c990ba018ff7070006130103040000000185c7f6ea0aaefd04030089110006450157a3b89d36ee88951dd6a6bf035cf108d21100070c0109b7c31f950500070e010382e4c901c7cc0700070e0133afadda06b6fa040300890b000501010504010304060300160101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block146 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨41,1,false⟩,⟨67,4,true⟩,⟨97,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 62 0x928010e2401f9020100000304070006130102b3020104000924011532010d1b0100800200080c010107008100000600150c010304080300110101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block147 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨41,1,false⟩,⟨67,4,true⟩],83,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_40Block146 (.nil))
      14 202 0x4000631011dd3022a3a018e5001c80b0910022a281725150e0502000003041a00090101085201030400800400090101063d0101060081000001d502010a001b01010e01890103c302000613010080030400800600066d017502010004000504010304070010f3efe30f8b86a50edcbdff0356f308a30403008901efa3bcf9019d8db1fd01f9f5d5c90308e9d91ded2e00062c0144d9bf8901c4fe97bf5783e5e901d7a8be9f0297bcc5ef02a9e6eccf3bc7e2c3072c90be42e1040300892a000d0101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block148 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨41,1,false⟩,⟨67,4,true⟩],73,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_40Block147 (.nil))
      14 110 0x85a0108790109830200085801056501800100060a0102c5020104000b110106008103000601010855019f020103000a30010701000a4a010a1401049102010000060006040100800304070500080d01030402000801010504010304070300070b01018902010400090101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block149 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨41,1,false⟩],69,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_40Block145 (.cons rankEightOnceFiveonlycomponent_40Block144 (.cons rankEightOnceFiveonlycomponent_40Block138 (.cons rankEightOnceFiveonlycomponent_40Block137 (.cons rankEightOnceFiveonlycomponent_40Block136 (.cons rankEightOnceFiveonlycomponent_40Block135 (.nil)))))))
      20 76 0x130101063801018b0e44203a24430c06010a0c0005140101b338701f11019f03240b0106010c00000012000c26017902010004000504010304070300090e01030477040105000b0101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block150 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨41,2,false⟩,⟨61,1,true⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      17 226 0x51e01cb0201f20f73061d4701890f0805020f00053301072f01008001c302626c01801741026a3e032a01010c0501c1021b280201a662340648010a790d0c0504002800050401030407003b15277801ab1938010800001000080c0105040103040803000a3001b30100053001af0100063001ae0402000037019501f63b01fc09040234010a13000b0101050d01a504010000018f0200000304018e040200005a4f0287021426232c4d1c00050f01024421042050018124480a00050f01060d53661e32020801c0010a0c0009170103040200080c01018902010400170101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block151 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨41,2,false⟩,⟨61,2,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 253 0x1d702038901c50185122e120750163402010c0501d3020318000a0e0101cd020100050006040104070003df02fb0e5d1301ee018f05350b11010c00000002018101c901e10191028f6b2e1a010a000029000c4601bd0100060d01bc0100050d01b7020000030401b604020000014001a2019b076b250c0633393636013524110212000000247204cd42039b16062d000b6d0101ad021901b80725430a3d0401483c0d0c0501a7020300000915706e551202f6280183515112018d040e000000002e00050401030408000000019502010000018f0258080c25474c0904131656010c05018b02416f4b0c780204306024180d0c05042f00170101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightOnceFiveonlycomponent_40Block152 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨17,2,false⟩,⟨41,2,false⟩,⟨61,1,true⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_40Block150 (.nil))
      14 229 0x1c038c08505b24095b35161c018236370e00000003e001d01f01f165385a7b3d320a2200050101077f01d3020103000b1e01cb023502ed1001a6412456022c0408010c05021300052f01052b0101b9023819402f3a0e181a01a6010a0501b5025a392701b9030d3f05132c34010c2100066f01030407030005040103040800000001b5022901ce2f2d1b740401080501b31600052001070081030006450101ab02352a035e0189373a3e48010a0501a702030000019302010000018d024501942408482f0c3f500a04010c05018b020a3101df441c09253248190a05043f00190101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block153 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,3,false⟩,⟨17,2,true⟩,⟨41,2,false⟩,⟨61,1,true⟩],159,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      21 286 0x3f63901b03801fa0102c3351401910a10000801f301e10211029e038030102d230601f17550010c0502dd020300001900076c010601cd01cd020000030402cc04020a000526019801bb720d01dc04f4412001020a00000003c3472304b44f602623081c000901960101060200053301b9022b019001a12204019a01863008110a0502b702030017000808010577010304070003040807000573010000028d02010000028902506245624401c51532301817020c05028702030000028976019e4a2601ea01fc4201966d0a000000019b530c1174710601b601d624243c0c010e00000001fe2102b3256002bb170801010a56000b2101028102010400052a0180040407000107008101ed02010d000e01010c0e01030402000b0101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block154 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,3,false⟩,⟨17,2,true⟩,⟨41,2,false⟩,⟨61,1,true⟩],139,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_40Block153 (.nil))
      14 249 0x3040304080500070198010500000004a7060005080104a60200061301057f01bd020200057a01bc040200000304070040018c2d6c019d01a72937060648019048390f2424011220000701ab014a6c01c1590b1f66060191018f0190010c00000001a4221503f501f508020108200009580102a7045a018a03801e01e001d603213c0d0c1200070b010106008104000c670103a3040100006a6c6c02b971060e0b0193074c456c010e00000001af04793b3351212304010a2600052c01000000005575029903ab01e4016b090f0d0a00000001b901917350164901941008010a23000910010801000d1301030402fb040106000d0101000100
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block155 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,3,false⟩,⟨17,2,true⟩,⟨41,2,false⟩,⟨61,1,true⟩],115,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_40Block154 (.nil))
      16 266 0x65f01053f019d040100006d02f32f038a262d3f018d3c01ad13000601ec0101b30390351b4e0e01aa01da131d28090c11000d019a01078502000508010784040300054f0108340106eb0200073401800100072401f30401000002b4360402e0062301ef0801a01808010c1600090101051301e504010300066501000005d5040005430105d4040200006a2c01a56b0103f16502a120336e010c160005190139019d6b01019b01a801d302ca4527074124010e14000e4a01db0100064a01da040200005f01ba160286170603dd03081100051801000001a11201951f02b11802a01731010a1100050d01030408000107008108000e190104c9020000030404c804020b000d0101000100
      (by decide) ⟨57, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block156 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,3,false⟩,⟨17,3,false⟩,⟨41,2,false⟩,⟨61,1,true⟩],111,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      21 191 0xa2301089b0401040008130106010006700106c80402040006100106140105910200081401030404000400065e0104e702000c5e016002bb018f1204316314210195223030010e000014000547011703d401fa3801e206029809080d0005090101020200061b01051701c9020200051201c8040200052301010600810000060005080199040100000304030407000b0006280102e3020000030402e20402000002c2adb10383efad01efa3810329ec07c20403008903042400250101000100
      (by decide) ⟨55, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block157 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨17,1,false⟩,⟨41,1,false⟩,⟨61,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_40Block152 (.cons rankEightOnceFiveonlycomponent_40Block151 (.nil)))
      19 289 0x606010602a3016c56025c02d1033901940502ca5a130c1000064801060100074801c302240f2826019001867601ac55440a0501c1021f69018801c16301a61c221c180c010c0501bf020500001001c22b70029b5b6402c20187010a000000003e00071201000001bd020100000304080001070081000001b302018967373b47156f08046c6c0c1b220e0501ad020300000199022c01994e3f02da071d1311010a050197027e632a018f01a45207246c0b19010c05019502050000019302010000018d02077b018503435f353b081c483c0a030e050271001601010b580134abacccff48dab30800050f01000015d9e3d4ff2ee8cb04040089000ecb8484d526b0f80404008903041d000c0c010e080100800304070003040709000a0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block158 : (⟨[⟨3,1,true⟩,⟨5,4,true⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨41,2,false⟩,⟨61,1,true⟩],225,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      25 307 0x2e90200067501e8040203000601c001056701e3040100000404000002dd0204ab018e2309151e303b019d010a0502db0203000021000501b701cf01000601a3010700546601d96a0201b40717061656600c110005510102c60602a001f20635018347100c2d010c11000c01b701cb0100065c01ca040200001f2f0199637c01d15d066c21032423020e000000018502e049383704042a36203e0101010e00000003b61301a301a1420c6c5616010a3b000b0101051101b9040100000107008102b1020000030402b00402000002a902010000030403040700030400800304070002e145480104ba0601925e062b0a000000028b412e02c503a96c1272240d0a49000a120199020103000e2c0102a2d39dfa9504d0bbd5cfd911cfeb9cb9e50302c1a3f202a2d7040300891e001b0101000100
      (by decide) ⟨112, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block159 : (⟨[⟨3,1,true⟩,⟨5,4,true⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨41,2,false⟩,⟨61,1,true⟩],175,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_40Block158 (.nil))
      18 264 0x1bd03a330325e0190602406561008584618031000001600082b01fd0100062b01fc01000c2b0104d20b01e3018401fc1f112d1b490a0000001200052101e50100062101e404020004000704010700030404000a3c01048102000550010480040200001301d502a902be360c0c0191081300077a015c1b700402a70d5f45031e06010c0e00050901010700810000000700085f01f3040103000b4f01db020200054a01da0402000003d5023501e7544301f51101973d080503d3026102c15401cf03726c2448010a05040000040407004b018701ab018b1f4d6601b7276d0a003d000a100103040399040100000304080b0005100102f3020000030402f204020b001b0101000100
      (by decide) ⟨87, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightOnceFiveonlycomponent_40Block160 : (⟨[⟨3,1,true⟩,⟨5,4,true⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨41,2,false⟩,⟨61,1,true⟩],153,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_40Block159 (.nil))
      16 210 0x30400800400071f01fb0401000009d3020800051201d2010006420100800200087d0109bd0200067d013e03922a095d01ab7401850606606030240a031014000d390107d50200060801d4040200040007040107000304030405002c02873060018a063933271746240c010e19000d760106d9020300051401d804020300074c01094a0106bf04010000030404cd01a12201af01f23c131b02010a17000b370105d7020300052101d60402000040710e02a04125064d73190a1100050a01080100070d01030405c504010600110101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block161 : (⟨[⟨3,1,true⟩,⟨5,4,true⟩,⟨13,1,true⟩,⟨17,3,false⟩,⟨41,2,false⟩,⟨61,1,true⟩],199,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      20 268 0x30404030005019801080100064701bd020200054201bc0402000002f7028e1101f12d6901a801840c130005019c0102d13d01e137105902a0080c080401a001a0010e000016000a0183010a12018f0100063b0108000000000500061b0183040100003b1f01f41c086402cc01fb365b24010c001600061601040100050101076101fd0401000400070601030403040700573802c90c5c02c201b04e0701880191010c000000064d01ed6101b71002d87c04010a002a00061701064d0102e1020300050e01e004020000010700810900050a01cd0100050a0100030402c304010000003b800b810403008906acb399ad089dcfb3e901d2dcd7950312f38646c0040300892b00250101000100
      (by decide) ⟨99, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block162 : (⟨[⟨3,1,true⟩,⟨5,4,true⟩,⟨13,1,true⟩,⟨17,3,false⟩,⟨41,2,false⟩,⟨61,1,true⟩],175,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_40Block161 (.nil))
      15 233 0x806010304070300090401030408030009360104b9020300053b01b804020000028c0f0b02e2251b506c018f261200053b01e304a6431601e44a01825918090a0000001100075401060081030009019a01a704010000101a163b029047029a02ee48010a00000001cc01e401952d09028172043c34701e022700055f013b0184029121570601e40601d001990a100005580106470101a002d66f214202e8060b1a470c18482424120005180103ab01834c01802401bc180404342c164a380801100000000d1d01de681c7801ec55271a01be1008010e2a000f15010304048904010600110101000100
      (by decide) ⟨87, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block163 : (⟨[⟨3,1,true⟩,⟨5,4,true⟩,⟨13,1,true⟩,⟨17,3,false⟩,⟨41,2,false⟩,⟨61,1,true⟩],153,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_40Block162 (.nil))
      17 246 0x30403040304040000000cc9020d00051001c8040203000c01ed010cab040104000601d30109b7040104000543010003040304471102c203bc770809781009110006590122172e786d0b7860100464402018100402031213000a0101086401dd010005080107dc04020000030401a4054c2b611f018001bb1b2b0a00000014018d2f01cd01b801850a02d018010a2900072d0102be7f330420019801e4293b20403e02010e00000060636f2f041a78786014046c0c4830011026000729010704cc225901996601fe0602010a0000004901ea01bf247801ec04530d01820e010c22000910010e1401030406b504010600110101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block164 : (⟨[⟨3,1,true⟩,⟨5,4,true⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨41,2,false⟩,⟨61,2,false⟩],193,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      25 259 0x304010600810600052601bf0100062601be040200005b4101b303f8018501f519350102c50a15000901bc01049f02000608019e01000661010404070001946b04048101953e646c1c02a81200067d01010500810400061f01050f01cb0100061b01050187010511019b040103000711018f01000611018e040200000106008103890b0006080188040200040007060103040304070500060a01e9040100000500053b01d50401000001a02804d201921301a201960301de36361600051201440604c1516167283001df350c010c0f0009310102cb020005080102ca0402000003041297f3c48d1dbf8297dd05f380b7f90305a294259b0403008921002b0101000100
      (by decide) ⟨96, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block165 : (⟨[⟨3,1,true⟩,⟨5,4,true⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨41,2,false⟩,⟨61,2,false⟩],151,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_40Block164 (.nil))
      21 244 0x3040000030419a50800063e01462f4e01ff01ae263634600e12020e0f00086801fa1901d803951e04019a1e04010a00000011000e58010df90200095801053c0108a9020000030408a80402000001b8270c2c3103107d018c04602040611d0006150129727b0402f50b2c042e327b1530010e1000070e01000002000c760106e9040100050007060103040304070005ce2321039f551501933051220a0000006c210130022601f8019a5501c1602c04010e00000002b00186300c02d3029f7d080c6030010c3d000b22013a473902894c755902b337070a0d000509010106008104000a1001030404d1040106001d0101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block166 : (⟨[⟨3,1,true⟩,⟨5,6,false⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨41,2,false⟩,⟨61,1,true⟩],231,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      20 285 0x304008004000c01da0104937d0290028265282024380d03250c0000004c02952603a13401c4024d71610a00000001b101b501bc250182184d1878190a0000003802e901a4018126245701c91d01bb24010c480008010109320102ef02010000018623038d6303ed06473b32250a0000003701d001e060134d0901b36437091c04010e0000000107008100000000043500080e01db0100063101080100057c0102cf020284160187482c19018f4d3f0602010c0502cb0203000000288f098a1f00053501c7020100000304070007080180030407000304000002b3020100007dfdd1911999909d028be1a7b10302b3f519ff0403008902a6e28189a4f5028bdf829a96a10286ab9c83f9dd030c83ca3a91040300894500250101000100
      (by decide) ⟨115, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block167 : (⟨[⟨3,1,true⟩,⟨5,6,false⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨41,2,false⟩,⟨61,1,true⟩],193,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_40Block166 (.nil))
      17 261 0x292503a602b7313b01d860060648242416260a0201120000000201ec048120019e382a2001c0010a2800145101cd0401000002ca01b15101ca2a2501b301a80c246c115b17000501bd0102ce08276b3601ab01a018080c00065e01a601b3019a02ed700314019a0c000a01a1010106008100000600070a01ab0401030006660104a304010000040407000107008103d51000063f01d40100083f011902a87c01ba01f8341801cc0c010a0000000191038861029b01ab7104403e430a0000000025000a3e01a3020200051201a2040203000525010a270195040100000607a30953333a7e066c24242202010e1500050c01080100090f010304038f04010600170101000100
      (by decide) ⟨96, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightOnceFiveonlycomponent_40Block168 : (⟨[⟨3,1,true⟩,⟨5,6,false⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨41,2,false⟩,⟨61,1,true⟩],159,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_40Block167 (.nil))
      18 206 0xafb02000508010afa02000701af01053f01053101ed010006310101c2370501b202c401d801b401080000001100051c0113510108db0200065b0100800304000007970800065f01960402000001b31602a3785e705014583d0a1200051601453e02cc012324018c320218301404010e11000f01010512018b0401000000000304069704010d0006110105f3020005080105f2040300052c01070003044a3f4203810194203d2301a01c64610c1400071c0101040081040006110104e1020000030404e004020b00170101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block169 : (⟨[⟨3,1,true⟩,⟨5,6,false⟩,⟨13,1,true⟩,⟨17,3,false⟩,⟨41,2,false⟩,⟨61,1,true⟩],193,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      31 258 0x103008105990600050d0105980200050d01ed0100060f01ec0402000004040483090005110104820402040006390103c7020300050e01c604020300064601051a01b70401030005380180030404040005018901010300810400057f018b04010300066b0102f30201ac02d1330601b7641a01a66001c10a0502ef1600062101000002e70202b601d801c12f0e0c4601bc0444740602010e0502e102031d00054201fd61039b0c02f302d230010800000002a403c4481b492f760201d81801d30518010e220007390101030081000002db0800060a01030402c70201000003040191c2eecc95019fd7b1e68976fec78a85035ac80e8c0403008924003b0101000100
      (by decide) ⟨96, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block170 : (⟨[⟨3,1,true⟩,⟨5,5,false⟩,⟨13,1,true⟩,⟨17,3,false⟩,⟨41,2,false⟩,⟨61,1,true⟩],145,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_40Block169 (.nil))
      23 137 0x68fd020005080168fc040200000600060e0117fd0200080e01000003040b8b060008280104d634421e095651019c16630a0d000f5301030408c9040100000304030403eb6702d63101de4d1401e008010a00000003b72901930401bc02e0097701c0310a2e000b160105b1020000030405b004020b002001010006d5fc1fc304030089000000000e00
      (by decide) ⟨72, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block171 : (⟨[⟨3,1,true⟩,⟨5,4,true⟩,⟨13,1,true⟩,⟨17,2,false⟩,⟨41,2,false⟩,⟨61,1,false⟩],139,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_40Block160 (.cons rankEightOnceFiveonlycomponent_40Block163 (.cons rankEightOnceFiveonlycomponent_40Block165 (.nil))))
      13 150 0x61e01070002000c2f011cd504010400084f01030403040080060006110114bd020005300114bc04020400070101064301053d010b968d0405cb89020100030405cb860403000011e1150005080111e004020005000704010700030400807c02bb7022370186038229081200050801050000000400051101fd040103000614010dd102000003040dd00406ed02030e000d0101000100
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block172 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨13,1,true⟩,⟨17,1,false⟩,⟨41,1,false⟩,⟨61,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_40Block171 (.cons rankEightOnceFiveonlycomponent_40Block170 (.cons rankEightOnceFiveonlycomponent_40Block168 (.nil))))
      27 168 0x30403040001eaeb10d2040300890e000b500107010009250100001ec704000550011ec6040204000a2f011daf04010400051b01800304008001e901cf02f201e73330019c01081300070c01080101051301b3040103000813010f8d02000003040f8c040200000d000d170171b5c80181ff040300890a0008010105170101cecdc6b50ec5a3040300890000000010000613010023cbc7a4ff3bfaa1040300890304000000001300
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block173 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨41,1,false⟩,⟨61,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_40Block157 (.cons rankEightOnceFiveonlycomponent_40Block156 (.cons rankEightOnceFiveonlycomponent_40Block155 (.nil))))
      28 191 0x304030408f3060005080108f204020400083c0106ff04010400050701b30100060801b2040200060701850100050801058404020400061e01070100080c01d70100060c01050801a501000a0e01030402eb04010600062c011c01010e34010304020006100136bd0401000003040800081c012cbb0416a30201000304169d0403000000001200083901072f010483aae8b11495900800050f01000001d5d6b7e20cfe85040300890005a1f388c01787d10403008903041d00070101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block174 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨17,2,false⟩,⟨41,2,false⟩,⟨61,1,false⟩,⟨97,1,false⟩],193,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 182 0x1ce480f0f42510d5f01a60f0a00000003c6019e1605032d432e6d071d10021f00051401120190563910287d492d2c019c0501010e11000712010501000a0101080801072b010800039d02f5391b2501ef2e4a060e00055901010700810400100101055801e5040100002b01970e4f0c6e2e31080f00051b01062862018e0f01364c01fc0a1a010c0000000104008116000613010d4901c2018a492f4c5a02010a0d001201010001d9020000030401d8040200000e00
      (by decide) ⟨96, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block175 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,2,false⟩,⟨17,1,true⟩,⟨41,2,false⟩,⟨61,1,false⟩,⟨97,1,false⟩],335,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 149 0x3040295011f286401bc0d170d0b08046078246a0201121700064601950d7f019c1b01e601cf040c010a0e00110101052901c30401000003814d01d002a201c835236e3a0d0b010c16000b32010493020005320104920402000073018201a801e306160201081200050801070e01040802000a01010003f70300061101f60402000509010000039f0200000304039e040200000f00
      (by decide) ⟨167, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightOnceFiveonlycomponent_40Block176 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨17,1,false⟩,⟨41,1,false⟩,⟨61,1,false⟩,⟨97,1,false⟩],119,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_40Block174 (.nil))
      12 202 0x391102e22a24032c085905018b0d00055b010e71623001d77b401c01b5010a0d000523010d5301cb0100065301ca040203000501010d2a01211a454f161b360802010a0b00051201121377244a104e18252c0f0b00067e0105040103040803000d720101c1020000030401c004020000050c02115a122c3c6f020a0000001e290f265846420708000000422407650b310606240c1824090f0c011038000b2d01343642601521150f0c3c072f670301021000000001ec084d0320041956456c6c010c2200140101000100
      (by decide) ⟨59, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block177 : (⟨[⟨3,1,true⟩,⟨5,5,false⟩,⟨13,1,true⟩,⟨17,1,true⟩,⟨41,1,true⟩,⟨61,1,false⟩,⟨97,1,false⟩],1315,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 217 0x30439ef040005080139ee040300051d01085b012bd90200074d01800000000029ab0700055b0129aa04020400061001218f04010005000b7d0120c3040d1001875b61743e0e0a0f0a050100030410a104031800070e01a10100060e01065101178f0401000003040800063e0116b90200050f0116b8020006570113c9020005480113c80402000001b301d35f0516340c410800000001a302b61b2b019c093f1503010a22000b0c01080100070101050f01d1040100000000119f0900051301119e04020400070101000fbf02000003040fbe040200000e00
      (by decide) ⟨657, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block178 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨41,1,false⟩,⟨61,1,false⟩,⟨97,1,false⟩],119,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_40Block177 (.nil))
      18 201 0x601010c650168a7020005320168a6043497050005440134930404000003040602c528356a015c1c28010a14000d61012f8b0200056b012f8a0200106b012bb10415d90500056b0115d80200076b018003040300061a0113fd04010000320192018f4d0310603b05010a00000000170005040103040800000006000e1f010fdf040100000bf708000531010bf604020400060101071a01040aa30405930600051f01059104030000030408000501010003eb020000030403ea0401fb020100030401f5040400001800
      (by decide) ⟨59, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block179 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨17,2,false⟩,⟨41,1,false⟩,⟨61,1,false⟩,⟨89,2,true⟩],135,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 177 0x3040200073001ad040103000a1701676e029c2631280623019e010a0d00110101053c0197040103000627014f018b052612181b1301a20301d52424010e1200050f01030403040800010700810a000a3e0102810200000304028004020b0006290123353501ee036006018701ba040a0000002b38018f2d3112030360184818120501011023001201010001f1020915470b018006300729180c0d0c0501ef0210174e117f48113106010a050400002500
      (by decide) ⟨67, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block180 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨41,1,false⟩,⟨61,1,false⟩,⟨89,2,true⟩],135,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_40Block179 (.nil))
      13 166 0x656010901b101c101000a2101089d02030005019e019c040200056a01074f01d90100064f01064101069504010000650501bd01802f01b20f1c12030a14000528010855010c505c0201d7193d01a013010c000b6601093101058d040100000304080006200104810200000304048004020000000026033a185506125a24010a1a00091001070e01060101050401030408005f501b2e127f30210186020a1000160101000100
      (by decide) ⟨67, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block181 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨41,1,false⟩,⟨61,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_40Block180 (.nil))
      16 90 0x80d010d56010304000004000a530180030403000e0101055201f10201030009010105040103040803001a0101062701060801030402000501010007e9020400051001e804020000000001870201000c00050401030407000400
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block182 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨17,2,false⟩,⟨41,1,true⟩,⟨61,2,false⟩,⟨83,1,false⟩],287,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 97 0x3f756e71221e250c02887203040c001100092d010b25010f4401cb0100064401ca04020300050101050401030408001101bd06019801807212130f0006100101902d6d018848631102080b000e01010002b7020000030402b6040200000e00
      (by decide) ⟨143, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block183 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨17,2,false⟩,⟨41,2,false⟩,⟨61,1,false⟩,⟨83,1,false⟩],287,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 176 0x53b01062401990100062401980402000001d8018b414557421f123b1802ac070c150008018001910100060801900402000624010408020008018101fb0100062201fa0402000400075e0103850200050f01038404020400055f01f10100065f01f0040200000a3f22024801b41e0d251b254824010e1500080101050401040408005d1b2b26134d0c480e01db13010c120008010105040103040803001201010002d9020000030402d8040200000e00
      (by decide) ⟨143, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightOnceFiveonlycomponent_40Block184 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨17,1,true⟩,⟨41,1,false⟩,⟨61,1,false⟩,⟨83,1,false⟩],149,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 157 0x70101050401040408002670582a325a0c0b000701a101196101c62301a20b1e28361c0a000000790b01857801861c040192132c3e1201010e0000005a420b02cc50013c5202010a3100052b01000000030011630101a3020000030401a20402000c000b0c01093a01050401030408007719050c0b141819080000000d1e044e2373212724250a1b0009120121504e3620164801080900100101000100
      (by decide) ⟨74, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block185 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,2,false⟩,⟨17,1,false⟩,⟨41,1,false⟩,⟨61,1,false⟩,⟨83,1,false⟩],149,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 285 0x61f01079ee10403cfc507000602b001cfb00200071c018001000866013cb1041ea50500054e011e9804030400062f012201000601d3012201000501d30120eb0200061101ea01000801c60120bf020005080120be02000c01c8011cd30200052b011cd2040eb705000501c5010ea9040404000b7b01a3010006320103040000110500065a01110100055a0101a8087801d1655901cd4040210a0e0007010105110193040103000611010e8502000508010e8402000a2a010da302000508010da2020006170101060081000000000bc5020b00050e01c40100062e010632010b810401000009c30800061301c2040203000817010995020005080109940402000003040800070101000304069104038d02010003040388040300001300
      (by decide) ⟨74, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block186 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨41,1,false⟩,⟨61,1,false⟩],85,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_40Block181 (.cons rankEightOnceFiveonlycomponent_40Block173 (.cons rankEightOnceFiveonlycomponent_40Block172 (.cons rankEightOnceFiveonlycomponent_40Block178 (.cons rankEightOnceFiveonlycomponent_40Block176 (.cons rankEightOnceFiveonlycomponent_40Block175 (.nil)))))))
      21 253 0x28f31022c3e6c185424010a0e00053e01010200810400053601c7020200053f01c60402000002e775018957144801315e1602010c14000701cc017f123f4404111701f8241212010c0e000a1a010c3901b1040100000006000621010a23019504010000140183190d1760301020010a1100050c01080100050101066e0103850401000003070007260102cf020005250102ce041427124e1c041405151220010c050100030401a7040419000651017702000003047604020000168eeb850ad6ebcd0ed2dbc10351a816ae04030089200009160104d9c7a604849c07000817010304020005110109a3d8af8e2597af040300890c00110101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block187 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨17,2,false⟩,⟨41,1,false⟩,⟨61,1,false⟩,⟨79,1,false⟩],163,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 222 0x3040304030404000000049d020d00050a019c0402030006180104930200063201056f01040502000a2c01e904010300071001ff0401000400054f01071201d901000630010801000a1e01d104010000040403040500030400800304051200070101050801b1040103000518010401000501010642010107008103b90600060f01b80100061c0103970200060d01960100051e018b0100051101038a040204000501010002ef0300061701ee040200040005040103040700000002db020000030402da040506031d30500c1c180b23030c050100030401ad040400002800
      (by decide) ⟨81, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block188 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨17,1,false⟩,⟨41,1,false⟩,⟨61,1,false⟩,⟨79,1,false⟩],163,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_40Block187 (.nil))
      12 136 0x26010106018b017003511b2d1f0d019844070b00063f0168630b36060e075502366c370c0d000c4201b902065b5922054b0d11190c0a0501b50203000000007b06011c442d0348480120000813014701881c2a020a3e2411140a0c000c01010001a70230080a1e131d0a0e0c0604020711201c06040102140502001c000504010304070000000600
      (by decide) ⟨81, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block189 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨41,1,false⟩,⟨61,1,false⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_40Block186 (.cons rankEightOnceFiveonlycomponent_40Block185 (.cons rankEightOnceFiveonlycomponent_40Block184 (.cons rankEightOnceFiveonlycomponent_40Block183 (.cons rankEightOnceFiveonlycomponent_40Block182 (.nil))))))
      21 159 0x3000b5f0118a1020005018f0118a0040c9102010003040c90040400002301a7681103010b2d05730c010c1e0008010105040103040800020e01bb6c2a12323a16030f00063e012818480501884418650187110a0d00051601120101052701af040100000f72040b330630602d1c0a1000070101081301029f0200051301029e04020000060006110101950200000304019404020b00050101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block190 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨17,2,false⟩,⟨41,2,false⟩,⟨61,1,false⟩,⟨73,1,false⟩],537,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 219 0x60201061201070e01bd0401000003040700065d0109b30401000001cf5101f92730052a018041010a1400060180018d0c7c02930c013c01d80c010c000c4901076b01d90100066b01d8040200056301030403040106008108000e01920108d3040100004b4f7b02a7083201c4403c050a13000e4f01a3040100000c7858562a100404213f3304291818011016000509010107008104000622010797020300052201960402000001954716018e30067a10582c0c010c14000d2301079104010000066d01a8035a683a27081000100101000304068d040100000900
      (by decide) ⟨268, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block191 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨17,1,true⟩,⟨41,1,false⟩,⟨61,1,false⟩,⟨73,1,false⟩],195,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 162 0xc5c016401986b06362c261a6c010a0c000c5101eb0100065101ea0402000044036d24060144460d00062e017e3b14266c061a1c0a030a000612010401be60620201e0040d01010a0d000c5d010d3b0101dd020000030401dc0402000004030b3d2d0c0802020a0e18181402010101120000002113022002481602075a2d00072e010c0c0108010105040103040800272902370651292110390a0f00120101000100
      (by decide) ⟨97, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightOnceFiveonlycomponent_40Block192 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨41,1,false⟩,⟨61,1,false⟩,⟨73,1,false⟩],75,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_40Block191 (.cons rankEightOnceFiveonlycomponent_40Block190 (.nil)))
      18 244 0x5301b3029d2001bc28033c71010a001300071901f27d01b13e272401f81f06010a000e0006040103040000010300810800085d0106b5020005080106b40200071701084701c90100061301c804020300065401000005c50400063401c40402030006200104f3020300055201f2010005230192530f20019e18786018010a0c0009300105a3020000030405a20402000001bd78390124175531081700051a0108005b43375b10364f1c08000c000f1c01d704010300071201d50401000005000c1a01049904028d0201000304028c04030e0009010100030401c30406031027091f510808050100030461040300001900
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block193 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨17,1,true⟩,⟨41,2,false⟩,⟨61,1,false⟩,⟨71,1,false⟩],211,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 165 0x303671201c206080192082401120c00000015013b6c4001860c01dd011d0005018401029608101a092b043c44152b3e01020e10000b2f0153019b22531024026a531306010c0e00072001030408000304080001060081030408000011000d4001030402810401000001da13072c0d01394a08000000019f6f1579141d5201081f00091401104636302436191d24010a0b000c01010001f1020000030401f0040200000e00
      (by decide) ⟨105, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block194 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨17,2,false⟩,⟨41,2,false⟩,⟨61,1,true⟩,⟨71,1,false⟩],1111,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 184 0x30403040080030408000816010f9f0200091601b904010300095301a1040103000749019b04010300095e01850100065e01840402000001f501eb038401ca0d013e031100060180011801d601ba3b414702ae019002010a0f000b0101052801a90401000075018c01f4283d1b1a0186200e02010c15000b47010b8d02000003040b8c0402000c00092801241001cc10215d1539040a00071301018a02903d154e0192481630010a0e000508010304080300100101000100
      (by decide) ⟨555, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block195 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨17,2,false⟩,⟨41,1,true⟩,⟨61,1,false⟩,⟨71,1,false⟩],677,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 176 0x304030404000601980109b704010000290f01991f6014293b600828010c1400057f0100000304040408005801880f722a02b83d2020018020010c1800100101061501d10100061501d00402000004060007390107d5020300053601d4040200000c51028677092a16010e00081d01052301b70100062301b6040200051b0103040803000729010304079304010000000006890c00060d018804020000068b0200000304068a04021000070101000100
      (by decide) ⟨338, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block196 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨17,1,true⟩,⟨41,1,false⟩,⟨61,1,false⟩,⟨71,1,false⟩],211,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_40Block193 (.nil))
      13 136 0x324670e1815571632090005018d014f1c5024033416073e020a000000400101a3203d0191020118000c4301340b540b2f0207274f140a00055b010d1d014f6c2101812d06033577091e0203010e000000001400050401030408000005000d2c01030401df0401000014472c062b053001080000003426521804050f0f09010a1f000c0101000100
      (by decide) ⟨105, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block197 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨41,1,false⟩,⟨61,1,false⟩,⟨71,1,false⟩],73,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_40Block196 (.cons rankEightOnceFiveonlycomponent_40Block195 (.cons rankEightOnceFiveonlycomponent_40Block194 (.nil))))
      18 169 0x40006020103010007019f01050c01cd0401000003040000030411e1040100000f6c0285562802401501b4772a170c20000879010500810300093101cb0100063101ca04020300053501001b1565200a11351b200e02010c0e000901010a3a010ca70200051b010ca60402040008290108d704010000000005a5020000030405a40402db140005190102d20404040009010100030401d3046b020100030469040300001100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block198 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨41,1,false⟩,⟨61,1,false⟩,⟨67,1,false⟩],69,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      18 191 0x61f01060a01129d0200070d01000002000501ad010101001101b4010501bb0107010106019701083c012ecb0417b7020100030417a5040300000b01d401d7736b310188091b000611013601ac01b2262d01f7080108000d000e6101228b020006300120bf020005130120be04020400084001128b0200052701128a04020000010700810a00050c01df04010300092501c10401000002a5020800051801a4040200000304008009000b0101000304028f0401000800050401030407000400
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block199 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨41,2,false⟩,⟨59,2,true⟩],103,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      19 307 0x107008101e9020d7f06357b04db160712010a0501e502030019000504010304070010454002be0802c22861071002010c1300051701083c01020100050a01d204020300076001cb0401000056067464028a1201b6593510000511011601ae430180262702a01d19010a000f00077d01d3130901ea0301e73101cb5002c5510f00053b0101e21801c80258028e480c0801c50a0f000a01010701890101bf04010000331a01bc130902d001b601d401ea061500076a01050401040100086a01a1026530334c0c047d4f08050a05019d0203000001070081001900064b019b0201e72410230501b66e01d302250a0501970225151443025e4212018b650c010c0501950205000031431f02db02df2d757a01aa1d03010c000000003d000504010304080300050901019302010400190101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightOnceFiveonlycomponent_40Block200 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨17,1,false⟩,⟨41,1,false⟩,⟨59,2,true⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_40Block199 (.nil))
      21 456 0x1ff0202018b4b019b0e019c02ee74320511000501a801fb02030300072e01f3026f697b01db5a3a6868056932070c0501f1020184059117250301f66d3811020a22000b02f001010600810400053701db0401000001bf01e501cf705e0601c3117036082f0c00000034301301b40a019d0d7f3502e90a2700050a01040000000005000501d30101d30401000004040800000001c7020c73056f01f30c243b556c24010c0501c50219144d6e4801a6320501f72202010c0501c1020e1801df1f637a01b3012c4024010c050600000102c00c019b01a9496b02c45a130a00005800057c0105019c01a7021b221902ac2c191402b1080501a31000051b01a10229022801f1018801082d434e1e471000050187019d0203000001990201850b0e02f32067096c0c300c010c0501970252018d01fc4a69015904221001010c0501950205000035121e0901c801c701fa02d1100f06010c00000003040800010700810000019502015300180101063d0101f3023e061b02842a019e14706e01353501010e0501f102255201fc2d1b019c097757075a1001020e0501ef0205002f0005040103040703000501010075b2eec709cffa0800060f01000fcbe0d7c027d7bd0404008900000f00
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block201 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨17,2,false⟩,⟨41,1,false⟩,⟨59,2,true⟩,⟨97,1,false⟩],131,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 262 0xa0186028302625e03a2018840340e00060187010a355102c93c01d35b30300b000502820101a4256c03c12b0506018d1501a23f2e0c00000012623a03c31e0402c40c14050a21000c01e801801241681a03c836039e0e050c000614012064018a0903ef0801b201c630070a0000110010590195040100007b5a22270101da03362b02c80212000512010264454b543c01900190057318010c0000004a02e6012f6b076c082e32010201010e22000910010b1e010b1a010287040100000304080008100100000003000d19011602f60c7f290a196703040b00051b010504010304080014100301ea1c1301ee240190010a12001401010001e5020000030401e4040200000e00
      (by decide) ⟨65, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block202 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,2,false⟩,⟨17,1,false⟩,⟨41,1,false⟩,⟨59,2,true⟩,⟨97,1,false⟩],131,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 246 0x3042c0430091201a23c01875408041e01cc66305e0201121a00050101051301f50100061301f4040203000801980106dd020005260106dc04020000480c2b4301ee15270d350a0802a00190010e180007320105a5020005780105a40402000036416101831d0e019a56301100051101321601993902f93701a20135010a0e000601010c5b01f7040100004c018a1d07019701c01101c63601910a15000515011001af12091b01db02dd2c244602010c1000071d010a3a0104e3020300051801e204020300080c010801000a1d010404bd0401000003e70900061501e6040203000901010003cf020000030403ce040200000e00
      (by decide) ⟨65, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block203 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨41,1,false⟩,⟨59,2,true⟩],99,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_40Block200 (.nil))
      13 180 0x3040cc40ad500820006d4da44ab0e000f5c0112c8f1dd04f68407000a460107c5c3e90d8fade50baac7dd0301e2fd119a040300891600055e01d19bd92288b6f515caca8903098ae026bd04030089150006160197b8a501f6b206000a17010001000510018f93ab8c11dfce0700081c01030404d281bf0de4a5e702e0edfb0301dce10ee61400090e0116b5f435ae050009100108af89cc02d5d707000911010199c2c1e70b80e5040300890c00070101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block204 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨41,1,false⟩,⟨59,2,true⟩,⟨89,2,true⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 184 0x80a010a58012dd104010400060c010304008004000842010eb504010000301502c902ac474a0293018808010a0000001800050f01d50100060f01d40100060f010b9102000521010b900402000006000a2c0106fb040100000304000002eb0c00060d01ea0402000002bf020800050e01be04020300082001030402ab04010000000041019b12060b117636360a62010c18000e010105040104040803001001010001970202081a6c40020b1b042448010c050200001500
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block205 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨17,1,false⟩,⟨41,1,false⟩,⟨59,2,true⟩,⟨83,1,false⟩],169,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 181 0x30400000400050d019104010000048507000534010484040204000b5401e1040100001c147301b4783c019038019f46510c12010e1700083301af020200050c01ae040203000922019504010000263e093270297943291b120948246c6d1016000b3f01038d04010400082f0102f9020000030402f80402000016301201d8471f040208019a092b02010e1e000509010107008104000a1e01030401bb0401000007572e731134330101d10a0a14000e0101000100
      (by decide) ⟨84, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block206 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨41,1,false⟩,⟨59,2,true⟩],85,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_40Block203 (.cons rankEightOnceFiveonlycomponent_40Block202 (.cons rankEightOnceFiveonlycomponent_40Block201 (.cons rankEightOnceFiveonlycomponent_40Block204 (.nil)))))
      15 151 0x63c0180030400800000000004040b000f7f01990201b61d018017291201010805020010000504010304070300090a010000000300073d0106b90401000000000d450f116e7d361308000000241309082c51010c1713084024010e230009210105156105622f01840d0900060e0103040304080003040809000501010a1a010183021050073c163e0c0108057f02031000090101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block207 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨41,1,false⟩,⟨59,2,true⟩,⟨79,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 245 0x2000501fc010400810300061f0106890401000003dd661302e22401da5a01904401ca12010c0000001b00056401061701f70100061701f60402000004040304050a0005280105a5020005080105a40200084f01242b1d02ea04018a247e2d0901922002010e1200090101050f01c9040100000000048f0900050801048e040204000c5c0103e7020005080103e604030005580100800200051b0101000001db02250a0401916c11223a7c370a05021400053201c302312514160c584a2b1b030a0501c102313a193f480c5f01190c0a0501bf020500220005040103040703000601010001bd020000030401bc040200000e00
      (by decide) ⟨40, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightOnceFiveonlycomponent_40Block208 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨17,2,false⟩,⟨41,1,false⟩,⟨59,2,true⟩,⟨73,1,false⟩],233,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 172 0x30403040304008008000a28011e8904010400060e011dab0200061e01071001ef01000e01910111a70401000003040080030400000bf71000053b010bf6040200007501ad60181c283405441718010c140005110137070d6201f2544341180a00063a010b360109a7020300053101a60402000019029b38451004110183652c0a0000001d4c2b26018a01914d01b652010a0024000c1001099d0401040009010100030407c9040100000900
      (by decide) ⟨116, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block209 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨41,1,false⟩,⟨59,2,true⟩,⟨73,1,false⟩],75,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_40Block208 (.nil))
      18 184 0x291f3f3a114e0d29210f01cc130c120013019d0153412b12019030033c6c0c27010d000613013976172516018716361e7c02070d00063b010b6a2501747d2901961363081101010e000000019c2a142e01c8082e5101f20b47010c00000001b3737101bd1c184801903d0b40090c000000003a00194801028d040100004e760b2b16042d3106010a11000708010000000300050401030408004e3b022e6223012448010a0f0016010100030401e9040100000900
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block210 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨17,1,true⟩,⟨41,1,false⟩,⟨59,2,true⟩,⟨71,1,false⟩],255,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 119 0x171d019f52363d4b501c1b0b000a3101086a01420197563e1a407e1e1204020c00074d01262001811501ae34025052010a0000000011000f450102ad020000030402ac04020000487536135e0d0c0715000620011d4f072a580d0302282048010c0d00050e0103040304080003040809000e0101000100
      (by decide) ⟨127, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block211 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨41,1,false⟩,⟨59,2,true⟩,⟨71,1,false⟩],73,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_40Block210 (.nil))
      15 144 0x60101061e010a3a016eaf04379d020100030437970403000003040080030400001dcb1a00050d011dca0402000011b70800064901b6040203000a4b01100100054b0110140401e11a614c0801c05806030c0f00051201347b01ae0c2501ab201618030a00000010000a150111930200000304119204020b000c10010bff0401040009010100030401ff040100000900
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block212 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨41,1,false⟩,⟨59,2,true⟩],63,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_40Block211 (.cons rankEightOnceFiveonlycomponent_40Block209 (.cons rankEightOnceFiveonlycomponent_40Block207 (.cons rankEightOnceFiveonlycomponent_40Block206 (.cons rankEightOnceFiveonlycomponent_40Block205 (.nil))))))
      24 151 0x4000f2c010533010921010800000003b7020700056801b604020005320100800200080101052401dd040100040005040103040703000f790102c1ab020000030402c1aa0401a0f1020100030401a0d5040400001d191062018b01019f3d100601921050280801102f00071001030402000e120119f902000612010a0e0111c902000a0e01030401a904010600130101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block213 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨41,1,false⟩],61,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_40Block149 (.cons rankEightOnceFiveonlycomponent_40Block148 (.cons rankEightOnceFiveonlycomponent_40Block198 (.cons rankEightOnceFiveonlycomponent_40Block197 (.cons rankEightOnceFiveonlycomponent_40Block192 (.cons rankEightOnceFiveonlycomponent_40Block189 (.cons rankEightOnceFiveonlycomponent_40Block188 (.nil))))))))
      24 195 0x80e010fa702000a01c701075b0181db040104000a4c0154b5042a9f05000534012a9a04030400085d010f9f02000508010f9e04020005000504010304070000000bd302000003040bd20405ef020100030405e904041b000b1801a304530202050009010109140101a76300820500070901083a0100800304030400800800060a0102f3020100000600091201bb0201000001070081000a0007290101a9020104000501010615011199c3f6e022f8fc04040089030406000304061300060101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankEightOnceFiveonlycomponent_40Block214 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨41,1,false⟩],55,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightOnceFiveonlycomponent_40Block213 (.cons rankEightOnceFiveonlycomponent_40Block212 (.nil)))
      18 165 0x2883a2afe7d4cb0104bb01ba040300890404120005019d01076e0108640109eb0200053e0109ea040200002801ca52023030061c3e1d13010c14000514014e0957450d0e302e4a06420b25010e00000012000c380107b1020005380107b004020000446c1b01b604036c20163303010c14000508010800020006210105d704010400070101051b0104e3020000030404e204020000000e0005040103040600000000000800
      (by decide) ⟨27, rfl⟩ (by decide +kernel)
end

theorem rankEightOnceFiveonlycomponent_40_closed : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨41,1,false⟩],55,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  rankEightOnceFiveonlycomponent_40Block214

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H2 := by
  change rawFangClosedBelow [(3, 1, true), (5, 2, false), (13, 1, false), (17, 1, false), (41, 1, false)] 55 3 (10 ^ 21)
  exact box_closedBelow_iff_raw.mp rankEightOnceFiveonlycomponent_40_closed
