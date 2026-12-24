import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
  private theorem rankEightThird13component_55Block0 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨19,1,false⟩],273,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 626 0xbd8c8a7f13584edd79f0f9fc8f0db0e8ff9a9cb24c9cca5d711d6f9f2b518e4fb848905f2a8d0e71cabfbccf309b9a999d10a03ee8021860302008949c0c38ccb22ebd49095018bc2e5bec942f7c3edc901abced59bfd0184f9e69fc752fdbbdca32ca8ccdfed01aee2fdb6c50194ffde8ea101888e8eba8f6eaaef91eb61b99fbdd90d03d9e220f703020089018d000602e8016ef2f98ff130d4fcd1bf7db6eaf2cb0187eca7a1db0bb0aea4f70196b09984b501b3b7fcc9e9759a808bb765a6d1ecef01c1fbeeacc32788d5aebd0183ddf1ee9101b288c08dfb0d038bf71fa80302008927b597d1ad2bb6e8de8333ba8af7af2fdcf4e39f37e096fccb3be1e889a10ff4a6f6b513f5f8838b1bf99a9cb71ffaeba98d0a02f6b31f8e0189000a01bd011602ff010ebfa7fe9f16c8f7f98126dc97eec52cebbbaea53cfedba3e907c2fda8ab37fcdd88f702c0ff8db912d49f82fd1addeefddf0a03d38320d9030200890203030302030aeda6f28d178abadfb32fc4e2b9ff2786ea85cf3fc191e09b07d8e8f5910d82a3acc5199fb799eb31d9def4b73df6f2e1dd0a0386a51f8b0302008910b2c4f1d70dcbb4fbb30d8fc7d2ad0c97ed80a10bdbffd79b0502f1891ef2019d000a01a8011801a6010eecda9edf3197a8a2c175ecc4aa8532b98caa85778ea8b1c90199b8f6b5ab0199eeed8d9701bc99bb90f91cb39b81f133a4f9d9dd3edde985d355cfc7ddbf6188b789b50d0383c41efd0302008929e9c8bcb31186a5d68d24f2ddb2a138f0a0c28107a9daf5b533f9b5b7ef2a8bdfa3cb11a8bcbda52594f499b90cb1d1b3930a02eebb1ee403020089018a00161c01020303030303010300810a00150101000100
      (by decide) ⟨136, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block1 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨19,1,false⟩],259,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_55Block0 (.nil))
      22 755 0x3031791809bf515c99ded8b12b9d98fb730d4acce972dc4e7f0c32bfd85c1d922ceb7a8dd2186d4f9f31df7909c9f1cafadedb50a04a79722c4030200892598bc81af2afeba91d136cab6b29522c4d8edb52e90d58df933f6d39e9b1ea7e89ba7248de6abc92fd9e2cc8d35bfe0dcaf0a0493c92294030200890dedb998ad0bb1b8b28104cf93888f0a93b7feeb03b192d4f9050488a621f50302008935b2c0d7c131fda6efbf2b92f39fbb2e8e9cbc9b27a3e8ec9723eecf84950fafb494890bfa9aac87058fe6dc8301daccf4810a03f2fe21e501d5000803a601020321b195c6f320add7ec8d1ea6dcb6c10def8189e10be885d4950ae4c7f9af04cfd5d8cb03cc97fde501c59cc89941deedb30a03a18020910302008913f6b6c4c908c5858b8d0de7d1808302ecacaeaf088ef8a3a505038aaa1ff7030200890ed4d889b136cfc1eecf43989bd88b2183f6e1eb2dccd0cba7129ac0cfc537f4ce8bf91cc2be9097298b97f9d30dd987fdf10a02f2f61fa00198002e03950103036de1cc92a714c8d7f4d910bfaee4bd019e9da58ddd019a93fbfdc140fb87dff334df8caf9f0189eed7bcd101879391b1e90185e5aeacb52dfa9d949b2cccba8ee7018389e8a1cd0d0483f021d30302008911ffbcdcab1f85d1efd53991fc96a91e92c88fc9389ef2b69d0aacc5fac71dd9839fc32adf98b2ed09f3818ac116f9969deb0a03f8f821b4030200890887f9dcc93bef89f6b701a3bdaaaa9365fd87c1f31bc1a0a7cf4fa8b0c1bd21ff82c0d155e692dabf5fc1d0b8a70baaabc09b0193a8e0d2953f91bbda891585e99e830d03e4a121a50302008902030303030301b7dae48ecb519095dcb548ece9f58906d28bbaa901c3a0d0cffd5cd6829de743ebfee7e301a293a1b2cd19afe3c5850199eff5cba177d7868fef33a5a7998b118cb7ddd90d0394d91fd40302008915a0b6caaf14ccdca4d113a5a7d99508ea82fdb507c2ceb1f906eef48c9b02f8d6a9e702a4fc84897dc7b8cd29ed92ef0a02fed81fba030200890103008102ef00250101000100
      (by decide) ⟨129, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block2 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨241,1,false⟩],243,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      31 619 0x30306001191d3cd8913f781f98d2da8a1b3a705db9bef831f8cbba99d21f1e9d5a10ba5f8c78b075fb70e802c0008300130c589e98f0e89c588db15b1dfa1a1109783a38517bf9dbbcb268fd1ecd72db7ec859d075b960deb280008430103030600518cc9d98766e6fadaf371d4939be91b8498c8ad25f1b189a334add1dfeb3bcbe28b8f3f9aeaa0e146b8facc854a8882e1d70a55f60dd13b000601bc01000040c18c813fe4c8d73eabc28332e38ce331aa868f30cdc2e52ca2aee92bc5ebbf0f9ebcbf2a8ce4eb0ec1f99529b0a1c10de5b5eb0d04c48c23d70302008930b6e7ed811bd49bf0852bbf8fa7ff21cfde9dfb31bad1d5f51cd885d8f92cc2f990f307518e0db268000602d7010184edc4c7b73cc2a4b6c94aa3e5a4cd19f7eb858d27d9abf3917de68cf28308d2ceacaf5edfafaba167f5dac9f96cc0f099a51fcabab98b2495d088b775d79bb7fd0d04a0c523a748000601db010303030301a997b9ebe55b9ba298ab6eb994ca87599285ff976caff8b0f31eb3e0ddb9588db7f2cd0a91a09f9316fac1eafb1daf92d0ef7894cbf0917ec99cd6852a98b49cd70d03c78921c90302008904a9b996c115bcfdd7af37e486d98b22c68fb4db09dbf292e71aefb6d3d50bc28591c91cd5c9d2b703ebacb0c314fef0f1b10a03aea921ad030200893486c4efc72499eff1d904c0c5f5fd79ad93eddd59d3e9f28149e794f49301a3f6e5ebdf01948a90edf17ef99fc68974b0e6f2956f8ccac89b64c491f4a75f9ff5caad0d0394e420d203020089020326b6f9d5ab36a7ac95c71df1eced850ce7d39cb9358dc5859704a2c6b4932cc8b89cf10735a10c86030200890287003b0101000100
      (by decide) ⟨121, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block3 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨239,1,false⟩],241,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      32 456 0x29ceacf7a704859da79307c980f5c91cdfd6cc8d20a3ba9ac327ab81b7af2aeee585e5076bc30ec228000c460108aee7b2b70a83fed3b90daead95bd0f83c4b6bf04609d0e87190008210109a498f8d10cd0ccbcbf038c88a89b06b8bbec89045bf80df319000834010303060013f29282d9298cbafded1acf98a7b72889a4f0f319cc829abd2ee6ab95d120a988bf9b0756d20dd82c0006680100000a9896c51ededcdf25cbc9bd0304c8f923ea0303008919f18ac111efe8930204bcc623ca030300890ac084bca913ecaef4d726c583e5b31ef9f6f99331d2cbe9ef06cee4fc9d0aa8d2a8b113d4fce0df26add1d1bb2fd9fc89e90a04a58c23b962000701a1010302030b96a7bbeb0183f4849526d3b5f5e93289f99e891de592aedd13d2def78710d8d38a8306c69fd2ad2c95e1c4812283ae8cab0a03caf021db030200890cb2e98ab10dd8bacf950ad382f6bb04c893c58701c2dbecad0503b1f621bf0302008903c788cc990ceee5b8e71fbe9f928339ffb29fe30fb1cedaff18d9abc7cd13aabbb5a11cd298a1ef2fa1d1fb8b38c9aee7d90a03989620e403020089020303eddfe6d50cc186defb08b5ad8dc71188d485ed0435da0c8c0302008901bd003d0101000100
      (by decide) ⟨120, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block4 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨229,1,false⟩],233,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      36 682 0x203060030ecf5eb1fdfb2cea70581a1cbc50ea28af6f91df9ade39712f2bfccd322c9e2b8f10775ed0ef22b00097301b8f3c3e57ddde2a0b96d9c9ce28b0a92fbebf779f9b086f90eb282a2f158f6a58a9d7e98b6bdf348b4dfcbef6dd6f0ffc50a709c0eea36000c640129c5b980852589ecabb90c85def78b2c9fc78db7139bb9d9890edfed84bd23a8ade49f0764b70eae28000830011ee3f8a3f30283bcc6cf22a7caf8bd29aef0a1d11afed2b2ff2cf2c2f69b1ec2a587c9075ffa0e992800084301030306005c8bb6d3cb73eb87f28737ccf1f7e57eebe5d39942cdcfd8f752b885ed9f5aada0f7b31699eff2fd1e8f8afd916a97d78bdb0a5ab70dfe3b000602ed01000013f1d6cd4ecbd3db1ff7cec744eba3df16979ecb50f19bd916f98bf551d389831799db8322ff83ef51f3d8910bd581a53ac9d5c70d04e2bf24cd03020089188dd5c31ac3bb910204d5c624ac030300896293b5f2bf0185e6fc8eeb4cabc6aeb120dbe7a6957deae3a2fb63b4ac96e30af3f7e28729f8f6b6a96882f3deed018787f2b38f0a51ef0dd803020089000002030303030314adb6a5f15e80fdcabf4ae9d6fceb57edd7a6bb44d6b0d8e7018ea9f7fdb554e48494b9019eb7cbb98722d3e3cbaf018ba0a4ebb36ca7aaeffd2eb5b6f9910fbcbcfddb0d03def522b80302008922ebc8bced2084ffc0b31ab7edc7bf25e8d9908f209bc7979b1db4fe9ae10ccdc8b08509e6ffb3cb0499edbad701b3a4be9d0a03c4f0229c030200894db3ecc0eb4b82feea9546a1a3bce92093c8d2891bb1eda4dd1980ffce870adbedc68308aaffefad0594c2fbe503c9a4c28102e3d5a58f0198b6ebab32e7ceb90d03aa8021be03020089020306cc92d3bf13a4c7f9cb19d0e2ccd10299b0f19508c5cbc49b159e80eaa71bca9bbdad0738870cae030200890303039b00450101000100
      (by decide) ⟨116, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block5 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨211,1,false⟩],241,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      37 738 0x4dae8adb93239ea4d7cf49a7d7f9bd419af2b69167a4a5d7ff72cffb98873d94bfd4bb22b6e1f2d5639df2f6a948c09594c30a79e50fba37000c640101d3a884e312c3e59bdf05fa8ec4ad0ec7dbc3c101fe84ec8f12eec2838b06a4ebabd9076d800efb28000830012394a2f58514b29fa8890d819dc1cb0bdc8bd1d704ab89eb9920c9ff959d1998fdaedf0768910ee528000844010303060071979bbaad4cdc96dfd13abed4b2a35284eacc8f3fe7a89ee101808fbda8f91baca3c4856df1fafbcb098ee196d75bd4b8ce9d0a62920ec93c0008400151edb3c3f709ac83eaa36cf9fbbb991ba4bbebfd7ef2b3bcf321a1f9979b36b183e39f0184eff0e8911290abf6b560cf98fba70a5ed30eb5380008300115e9f4c2fb19b393a2f71b97e2d2f525f3bef2e927d88ea2e72ba1ad82e32d85fcb2e1075cd20ea72800064201000029e1babd4deed9f342a2c9ef39a898bf2ddc88bb51e9a7f12f84f7e55392979b2fbd9cf347c6879753cabca917ecd7dd23f18cef0d04edfb25dd3c000601de01030303030188bb8292a773de9ad6f94aa4cbe09d31ccf992fd0893aa9ca1018cf195959310c4a8b0ff0195a293a9f179d189b0896be8c4b39564f4a1f4db578bdcf7e75097bab9ad0d0487e3234d000501b80131acb9a99b03ffa4d68510f2f0949910c1d7a0f91db5a2df8d23ef88be9716e2f0c6b31d9cd6a5bd2a90a1e3d130ca87c2db0a03ebc123d3030200891886abc7ed7b94aad193019f8fd4f49f7aa8ffadff019ea4a9d18b5f91d4eaf128e2ffe4d5018bf0feedfb01cd9cc0c30dcbd5a1c764db9bc9e970d9d4aaed25c8c6e3cf0d03ceab22f103020089020326eefa989907f4e787ad31909fe7b70cfaa8ddb33695e1bdbd179bceacd107dec4e49b073ceb0cf00302008903033887ddefc331f2878cff11fcb3aeed3990ffe181199bac82ef1385d5a0ab2ce5d29bf9073a910ce20302008912afdbfce50ea58ed2eb068ff3fef70285a6d4fd0437f50cd403020089028300470101000100
      (by decide) ⟨120, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block6 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨19,1,false⟩],213,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_55Block3 (.cons rankEightThird13component_55Block2 (.cons rankEightThird13component_55Block1 (.cons rankEightThird13component_55Block4 (.nil)))))
      36 442 0x3030503000506010000020305000303050007a8858b9f07d094929108a0b29ff508c8c1a6e70455bf0db323000601dc010000030334ae91deb32ba499b1cd1990a8d88129d4c6eca117c0d692d50eb6dde5ef0df1c2a48b04e7c9f7a528ca8fe8d91fc097bbf30a04b48622f8030200890591d8d3990ccea18bf71bc7b1fdb324f389bef333ec9ab0af049a8b83fd3185bdd8b101b3aeabff10acbf9dbb17e987d6990a049ffd22c778000501a001a7f4908b12bfceead7068da6dad912cbbc97fd06999487ff050494b922a70302008909f5bbbf8779d2afb927a8f98fbd08b9d9949d2ee8fff4a125ed96e4d328ad99869f1fb1aff6d10db9ddd7b504bdf4c7e70a03fed22298030200890203030302030abfeaadd53892dcc1ab16f882e4f706a3b1899723a8f6aed312dbc9c0b92bcbfaaefd1afecdc0e3388492e69f27b6e5f8850a03aadf20c10302008912b1f3c2bf13f1f4c2db0690d1969514d1f582e906f0d1d6a3050393c420a6030200892d92f1d9b726d8ffdca919e59be28d369981b0ed29a59db6d122ebabb9c33df9829b8f37bf909e812acbaca3e52491baa6d70a02fbcb1fce0302008901030081028200450101000100
      (by decide) ⟨106, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block7 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨199,1,false⟩],251,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      37 715 0x30306000acdbabedf1ad48684ab22d7abe79103c4be94f50bc7e3f7db1bceafbda723d1d5a08d0773c90fb42c00082f010ef39bdce955f2eebd2290cabda72081fbf8a318f3a7c18d0ad5fed2e103c7aa9bcb076eb50f9d2700084301030306006fceafa8b176a6bef7a53af8bcecdf4f80ebd9bb13d2e9cef541f4a5a4ed1aaaf99de906c6a39aa75cb18af7a348ccb4f3e10a68880f803b00083f0164dbd184e342e79ab7ff31ecff91cd4ca5faece13babdfc6af7a97d0949719b7a8f9cb699db4ede508bd8dd39958a399c7b30a64ae0eeb3700082f010db5b5e2f7058192caa36780fdf912f5cf97bd0edbbdcb9306a79ab2bf028d88e69507629d0ede270006420100001bedcc9119daedff15b5b1db46f09eab42cae28740b883f533c7cf8931b4f0f72ec6c8df2d8fb4d32cb3eacd2afcd6c12aa18cbb0d0593bc26ed3c000601cb01030303032fab86c4d7338688b08334f3c9a5d94084cee7dd41f28fddb344aee6a4fb45cd91c8df469ca79ad147bad2beb54889e890a70a4edd0dfb3b000602ba0113edcca8f727c5f0e5c91e86eac0ad02fe87b58d2aaed0aeb10d97a5ccc321c9e1fbaf04b2b799c12be38092e50ecbd5b0f70a04899324da030200894cc9c79bf10cfedef78f26f297b8cb5d84d2b9ab76f88afae737ada2d685018587cc9ab945bce3f5d756df89cbff5fb09cb7931794a1a79d1fe5b492b170d2c28dbb0d03ea9c230183000501b001020323be9ba9cd1e9da5bff11bcceacb830bea898def0999ce998103f8d8afa501a89dbab70740c00da10302008903032987b984bf2f88afda8b3288eb84f10dd7e8ac9510d8a3d6fb16d99aacc719d9d5d7ad073dd20d93030200890fe5f183c902859082c70bb4eab4c3108cd7cdc1043ba50d84030200890199d3d9d5f58508f3c196fe8977c18cedbecb339bf39cd1d701a1e9bef392991189a6b49b9d7fd6f28adbdf07038002fa02f60302008901b000470101000100
      (by decide) ⟨125, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_55Block8 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨197,1,false⟩],253,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      36 191 0x8060106450106000daea3eeab07a9eabe850986d688b903829cd89304698f0f8a1b00094501dddd9f8147bedfff0aa7d9db8b0891bb9c890465b00ef5170008250103030203000032e1bddf09f4c9a6d110f5e9f509d2ddd2e7045f950ee11d00064f0100000200064b0176a3e3dd07e5f8feb305cef1e5ef0cbec780c5044fc30e84030200890000030305000499ed9f95109dedbdc901b3a4b58705b4cf94c307b5a4c4a10503ef99248d030200890246000a0101030100450101000100
      (by decide) ⟨126, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block9 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨19,1,false⟩],199,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_55Block6 (.cons rankEightThird13component_55Block5 (.cons rankEightThird13component_55Block7 (.nil))))
      15 371 0x4885f2c0c53dafd887c93884caeb8b1881fbc09712d6eea3d90bc887a8b10880d3eadd069cfa8bf302d5c6ce9f71ecefb50a01a68211803700064c010e01dd01308cc2c4b3218effd58f19d09e9dbd56dd97a5914f9eb5edbf45a089a3a740a0f2fe9b3de1a7ebd538e291c6c936a2c6b4830a0192b410a9380007370107019701168dd1c0911cb2b9ea850d8c9fe4ff1ffad8e2db10d4beddd516f9a787c907d38d82c3070187cf0ffd290008400155dfddac8f309ffe8a9b1dc08eb9a11ccac9e48509eada938b1683b8acd353f4d481d703a3c8dbd94194e4b0dd608db29b9f0a0181910ff438000866011a0198010203030306000203020306000b85fcabe70dc9b0d5f3478585fae94ecfa2f98d17d781fea364a6c984eb1a9ab6a8af2daea88a8153d68bcda566e9fdaef70a018a8a0fed44000834010203060014dd85fd8d0da7f9a7b11d93d2d5c306f4acd4af16e08682c10faaf9ace51f96d2daf7077ff40fc20302008902033200190101000100
      (by decide) ⟨99, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block10 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨193,1,false⟩],251,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      37 671 0x303060001ee8fbce911a0c493ed05dc9b83d70db8b291b301f489819d11a6bdd8a105e294c88b0777950fd22c000901b201a591bedf1e91d2b6eb16b1908c910f9bc7d9b507bb85aedb1fa7c6a6e717c783fc8d0771ed0fbb27000843010303060029cbe3b3d71ef6b0d98356b4fd8c9936b4e4fc9d6df3b1afb315d8dd9cfb639dfed4df4d97a9d0912189ffc6f50b83aac2a70a6ba60f9e3b00083f012adda1f6a55bd3f5c9e9748f9fb3cb0e9f8ba7b726dab5919970e29a8a8157d188e4dd0cf3bcb0b3708cb2cebf25aee69a950a67bd0f89370008300106f1bfd0a10c8c8be3950ed9b1eccf1ea996a5ab20f6bcaee5269188c1d928deaecb930765a40efb2800083f01799891f1fb0993b7a3f75092cdc2d57d8988a9e94586db82e74f84cbd2cf5483c3fac317829eabcd1c8196d3c15e81b4caab0a61910ef437000601a7010000020303030303249da8f54cb9f1d3409fa8a73b9eb8af2f83ef8357a0b7e132d0dbdd5aeda4bb52dbc8f34ed2db8f1ea4b6e91a9bc98546c0ffc70d04b8a025c10302008917fba0e312b4f9d9020499ad25a3030300890189e4f4c5d715cf9784c9569ea3b3ed09a1f7cb8d49f183fab16a98ca9283038ba7eeaf23b2ee86817ffc8298b96481fab5a50be6a4d7ab0184a9c0ccf72c8deaeefd0d03f9bb24bd03020089020301f9a3c1fb01d4acbcf701c1f0fab5538beba940d0a8e71bd9a3e3099de1a10742c10dbb03020089030322dbc4afe911ec92e0dd09b4b9f9970bc996e5a30391bdfddd2784fe88811ecda5a0bb073fc70dac030200890eda88f1bf0fb4d6acb110e9f1a29511c4bedd87043d910d9e0302008950d6de8bb7a34ba6a5d3f3bf01a1adcbe1ad8d01919ca2bae1e135e4c3f5e4af30b48bbea0cb0186bbb1cbda9907038c038002fa0302008902d200470101000100
      (by decide) ⟨125, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block11 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨19,1,false⟩],195,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_55Block9 (.cons rankEightThird13component_55Block8 (.nil)))
      19 159 0x48af1ca937695f29d04df89c3f101caadebfb0401bbf711cc030200891d00055b01d6e888e763b1f6a906bd828ced09a9ea988f0401a7da118b18000a2e01030306030007280106feacb4e10883b39ccf0a8dc0ecab0b92c7d499040193f210b41a00082e0102030203060003030203000008a5d99e850996efd8ab0af99cccf70beab3879d040182b90fff03020089020300000303063100220101000100
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block12 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨191,1,false⟩],253,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      36 468 0xa84d283e70ad089e2890be6f99ecd0cb2b0fcef0478b50fdd190008210105cef8fea105e7eabcef0699cdba8b06b2bef8d90473850fc6190008340103030600158799c1a923e2f18cfd038084d2e70782b395e30eb09efbcd1d8bf6c7a124b9e2ad8b076cb60fa82c0008300118a2ea828b199df1ffc7059ab688a5088bce80d91d8a91f5b71e8599f2f30a81ddfbd10768c80f93280008210104cfc9a3ff089beba8f101c598b6d50591babbc70466ac0f8519000830010bb0aec4a501f7b3a6a91294c9b3ab1fdcff91b70686ede6b926c19a80bd0ceb88d5bf0762930efe280006018601000002030303030328f1fcba9f03f9aac7eb1fe6ef82d10dd0d493b529be98ce9b04c5c6dbe720b38b96cd0752830ea030000601b3011bd3c7d51e88f5b702049efd25bc0303008920c3f1b6e92decbcba9717bfeea8f328d28dfed312a5bfedaf1fce8af0dd0dc684d4f11aeecfd89f04c281c6fb11eacccaa90a03fee024d50302008902030aa8aa9ce50fd0c5d2eb0992a9d6f70ebac58cfd04439a0dc46900061f010b98f5bac70ec1a683a903ddd1e8ed078682b1cf04409c0db50302008903032accc697e8dd0dcec7b0cdf30e99c287f89f2be2bbc6bdb5040390038202fb030200894200450101000100
      (by decide) ⟨126, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block13 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨191,1,false⟩],193,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_55Block12 (.nil))
      20 291 0x13b08fc7a70883958c9302acd7eec919c593c58d13eed6a7c308c1dbecaf02eb9ecee50701d688129329000a01fb010203000017b4f8e9e10ebdc1c49518e2a4b9af1bbcfbd8cb08a0e1bde51ceaa7a89909ce8d8db30701c1eb11f02d00082f0141c6a29d18e1dfc18115a085fcb315ece0df1bf7dfc49114f4acbaf511b2d2f6a70701acfc11ae27000a3c01030306030007360105c59fafdb0dc2a2d1d74582dcd518bc8cc2c90bbeeccdc713bbefefc306becffac1070198c410d428000828010203020306000887fddb8908f2b195870ac79889830bb1cbc38104018da710a7200008310108cde3d2d708d3e8c3831ac3f48d991ad682de9d08ebfc84b308f280f4df1ae28cbef5070186c6109f03020089020300000303063400240101000100
      (by decide) ⟨96, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block14 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨179,1,false⟩],253,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      36 232 0x806010645010600069efbea8d04edb5d2c3028aa9a3af58e38be50473d80fe91a00094801fe92e8f70882b295f905a2a0f69d0aa6c0a39f046fc90fd3180008270103030203000006aac6aab907eaf0c6d70aebc4ff930cabef9bb10468de0fbd1f0008270106770108e585829b0bd4dcd0f502f781d68905e6d9a4e30457c30edc190006540100000ea6fbe119cfb1bb0204c3b026da030300894de9c4cd4cf7f8e34b94e18f3cfba3ef3b988c9b3aa6c0b134fcf9b5348badcb32f3f39332a895f73282a7a931b6ca8d3190dbbf0d04a0ff25f0030200890253000a0101030100450101000100
      (by decide) ⟨126, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block15 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨179,1,false⟩],181,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_55Block14 (.nil))
      23 191 0xc01a201048786f7e3088fe1c9ed07a8a490e102b88c85cb0401e4b512df1a00072801077a0107a1c7d4a507d9a3fdab08c8dccfb70980b8f8bd0401ceea12bb1a00081e013dc793d12ff09dbf14c2b19b06ebbb890401b8c911f716000a2e01030306030007280109d180abc702e3de87a90aa3f3b6ad03b6d1928f0401a2e1119b1a00082d0102030203060003030203000006d0c2a893199bda9d09d2f9f4f1039bd3a6fb04018fc810e3030200890203000003030630002a0101000100
      (by decide) ⟨90, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_55Block16 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨173,1,false⟩],253,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      36 455 0x9f5a2d19d05fdec9303a78bc5df04f7d2b2c5040184f810c3190008210105a3bcbefb02e683b1f509cd9a8fa9078fe182a3047f8110ab1900083401030306001ea1e6e4d30ca7e4cdaf03aae3c1dd169afcf5f10d9dfbea9f1fd389cffb16d688c4a90777da108c2c000830012296d09ae910dcccafed1acabeb1a70bb29adea315a08cdfdd03e688f4e10dd3faf69b0773b80ff52800095001aff69bb50684d1c6ab65a7b3e704ba82dedd0470ff0fe7170008300118ed9deae70fc5eee4d30af297a1c914f8c9eded10a4f2aae306fdc3a4cf02a9ebe1c5076caf0fe02800083d0102030303030335ffd1f311fff0d124f199930304f9f927cf0303008907b8a184f10187f7dcef02bdb5d6fb0aa39cf9890455d10ef03500064201000028f19af33b9c8cfd5ff1f1915fadb9a12287d58534b2c78f40b8ab9b52e39da529f4dabd15bdb9893c9fccc727e8ab934ecabed10d04b3f226c30302008902030bbdc9e5e705bdeabfc908ffcef9ad02ffefd38f044a990e9c5b00061f0105e2a6b9fd02ddec8be30cb8b7db9f09b3fdad850446f40e8d030200890303198acefbd7cf0dceb9a788a12bdeb38084c520a29dabb5970403ba03960388030200894200450101000100
      (by decide) ⟨126, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block17 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨173,1,false⟩],175,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_55Block16 (.nil))
      25 332 0x303000004000a01fc0107d792e4e305fcd5dccd02c7dbcca16d9ec48b0401f3e11395190008310115a6a0ecfd109cb6c5810dd7c1b18318b29bfadf15eda6e6e110e3bcbee50e9ec7aae70701ecab138929000a01fc0102030000139ee1fcbb13ae9dd7f70686c2ecb506b4f5fee913ec8cc5e713fbc8a1a306d3edb5e10701d68012e42d0008300118c5cce68f7afad6fb03abe299c111d0cfa8e51481b6ebab18e385f0b71b93edb2fd0701befc129e28000a3d0103030603000737011d9cfbdff9128881c4ad0cbdc4b6c709defecad30494c1bced17dff088911295b2faab0701a8b411c1290008270102030203060010f3faf30685e595bd0796b3e9d102b291a39b04019c8011911f0008310106f8d6ea9d02a8eae5b11097e187a302a89cf8df1097939ad10bc7a795e519b69db7d7070194c61188030200890203000003030634002e0101000100
      (by decide) ⟨87, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block18 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨163,1,false⟩],253,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      36 616 0x108987e99302ed87c5cf0cbff7ee9d05add7f8b10f80c8a0ff01e4c7fdbb0bb7b8a68907018d8c118329000831011cafc7aed50beca7ea9903cad887fb14c684a0c70ca4b4bea91d83daaced14e28acacf070186e710ea29000843010303060045b5dfa7fd42e0ade5e141b5d584d339b5c0bdff388ae7dcf136a79c868935b5b69ad534fcc3a4fb348addb9c733d1eac3ed0a7f8610ca3b00083f0143db88dee735e4e5d7b363b09bfa8939cdb2e3ed6798e986c317ebf1f98b59a2c5ff8f45b7a89be11de0ecd58509f5cef1d70a7ac310b3370008300118a1bcf7cb13acf6e1e722d58d8de513f7baccb9239fd0f8b71eab8ae2d30a8eaea0f10777f610a42800083f0140fe90cee91bc2d8b2fd3ebcdae8e739b9ef9ce35cb3f1d2cd1fd1e2bdc536f8b9b6e142cbe4f3af59f2bbeccb65c5e7a9990a7382109c370008470102030600030303033b8b9d93cb0f94b9f5876ff4a8d38562eb9fa4d94cefedd5b75794b6a5bf20f98ab6f3419984d69d0afdd8e7d12b9dd386fb0a608f0fb6030200890203000012fc9fc91b96bdb30204fca028c70303008933d2e0e752c3a5ed1bc18ccf0304d6be27d803030089020314a2caa0a91691f69ebd0192ea90a706e0ee8ae31dcfa6978d1fbed295a10abfc6878b074ee00ed303020089030326aecdfaf327a58ae7cf27e0a99dfd2ac3dfe4912afefe9abf2bf5bb879b2cb0d9bdc9074ba00ec30302008906fbf2acb50abaf6ec9b02a9a68ee705e8aacecd0448b10eb40302008945f5e1c38ec17e9fe398a7f504aeffe296cf17a7a0c184eb33bca1abd1c56be6a380eaf90187fba3ebb7d30703d503a2039003020089029e00450101000100
      (by decide) ⟨126, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block19 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨163,1,false⟩],165,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_55Block18 (.nil))
      29 716 0xaf39ea8dbc88f0ce0e59fff9ab103c2bee99db4b507a8c59385c3d50b83d381cce8990cf199f8f0babb0b898f9f9d9dc70cf6d696c0efe90b8af8d3e2da8103d8afdfdf89ed0cf8bfcb86aca305c5f6d782dc8f01ecd29d80f4850d0deb04a903020089030306000cd2d1a99f07c382cbeb04fb9b9d910bc391929508fba9e3bb03ebdb868701a3f3d7ad0701adf314e00191000a25010000019bee82e106e9ffc9ef02f6c8fb8b7cedd3d90401adc614b303020089000021000501bd01a1bee68f9797049c8785ddfce90388c0c6d7efcd03fdbacaeeb6ed02e9f48be8a9d104e4bcabb78fa301a9e8eea4e7cf03a4b18df3cda10290eaceedc085048bb2eebca5d70a0ad503fe4a00062a01060004d6e1ed04d7cb910e90d0e30e938ccf04daf0a104dbd9c50e94df97070282db13e0240008400109cea094b330f7d0dbaf1ff69fb3dd039a8adc913bc4eccadf24edd5c0c719c289fbbb13eca498f508c0d8d3e902eaf2f1a30a01faeb13d238000901a201caa3a5b703edbbdff906b3ecd4fd07d7858fbf0401f3a313b9190008400115ff94ac9542abfcb2d932db908dbb20c4c6ff8710f3dad9e947d6b5cec13da0c2e0ad3885c9a9a32dcfd6bb8f28b4dd84850a01e39113ac380008400107a6f8c4c126f08eacb50ecb8bbd8f1d93b1aeab04eeaebf8534d09bc6bd24b7c4a6f91cab98d7970c92c1b7d3048695e7f10a01cad812e538000d01c3010746013bc3c089d74cbcc5fc8354f988f59930e9f6d5bd39a6b9ced30ad0a5cbdb4a9fbfc0ff138ce8c4f152dc82ba951bc9abbe870a01b2de128438000a77010203060007dfb8c4dd12f5e6a7c109b1a3bbf30cd4f9aa9f0390b6bed10ea6e4a1b504e2a1b5e70701a5c911d42d000840014db58ffcc319a49cabdf5adae1afcd19e785a9c15b9dcaadaf38bcfda297278cd6dccb1eb4c3b9e50d849cf49904ac89d1b30a019dd411ca030200890203000002030303064500360101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block20 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨157,1,false⟩],253,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      36 631 0x3c58887fd14b5b8bdf10d98f0ebc3019782d7ff19a3fae0a10aeaebbbc503cea3e997070192bf11ac290008310115c9e3a8ab05a991bca70d9c9883c51cc7e0b4b904b4888197149a958fd31c8d9bd6f107018bfa119329000844010303060016bd87b5c32994efcfdf32c0e3dced07bf82bcc110eaf6c9cf3ea8c4d5b723c2dee3eb47d4b8e2c52ceed2f0f95180acefd30a0183f310f23c00083f0120bbebadf948d4c9c0cd5ce0f8c9f70ae9a3e4d31ef5d2edfd17fb94b5c5478eb180d12c87c3beef5b9ae089fb4093f2c8990a7f9a10db37000830010695ffe5c506c3a3a0f917e993abdb18f0fdddf707f8b18ec908a5d4c9fd19cbc4d4df077cc110cb2800083f0160a3a5d89718c5d8fda328b39da6f9208be1f2dd2ff9a69cb322cde4ef9b4fd4aeefdf32bba998f15fc1f399b542a8edc2c70a77b410c43700083a01020306000303030302030e82e692b124a0bf91b51c88afc49f11c5ca8ecb09adbac1b51fcb93c0b917b383f3a3075eae0fcf3200064201000027b7d9f332a3dc8d47fbe0c131c4f381479cf7b55288f9cf3195bebb3c81c0d529e8abbd51d9c58934d4add75cc5c7a33fc0aff10d04edae28b903020089020328a484a7f707db8583830cc6cfccf929cc8f88bd0497c599d30deedaadbf12daa4f7b50751e10ef703020089030324c8f2879d22aaf7f9e1219bfaf3831ac28ccacf19b38fc3f1179595b6b5168698afd7074e910ee6030200890ea0e8a78b07ecf0f4a509cdf38c990399fbd9b3044b930ed60302008914f0c6f196ff21ecc381a4cb70ce89c7f7f106faecfb87d555dcb3c1dafb62d8afd1e8c720f2e59ba2ed0703e703aa03950302008901ee0010120102030200350101000100
      (by decide) ⟨126, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block21 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨157,1,false⟩],165,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_55Block20 (.nil))
      29 704 0x2fdf8b6c388910889bba4ce8d8f05e3de9eb1d6ab0cafbbb1b3a1cb0a89deab96eae702d8beb6efaf8508a48a86cccbb972ea92a58fd70bebe49b9a819f0b89efeebb99d304bac4a6f2c5bd03d8cffa93ddf109c68794fdcabb0d0eae04b4030200890303060003b08fcac10eceafb2e509d5ba98df01908598eb11a79a9b9507b5afe78902bcbacd830701a4f815920190000a250100007ae695ff03fdf6e5f102dfdfc6f505e2f096e70401a78f14e403020089000021000502d401f4e7c098ace903b6a0c4b38a9704b992cce8c4f302eeb0cbd5d79303f1a2d48b91ef04b2dbd8a5ef9d02cab8cfa6fdd1038bf1d3c1daff048ee3dbf795db04d09ce091f3890a0b8904884a00062a01060009c68ed308eacbaf11f5badd0fe2f0f105fcbe9f05a0fafb0eabeaa907028ccd148f24000836010faa8dc508e8d49905c7f7c32ba2f6c7288299f136e1828121c0e0c533c0a5ab1ea083ef309fc8d50a0284b614822e0008210107bee997893dfaefa702bfcddd8303c0b793f10401fcc913e819000840012e92cb90eb24ce988ee744a29987c527d58081b947a980fa9740fbb4a3bf3de4cdf89317e380a8dd14cc99fdb137b781a1bb0a01ebe813db380008400121effaaddf05fd84c7ab459fba86f13ee2c986b530e98e939b04bdefbe8314f698ace743e0a4fdc906fcddb9cd35e6ea8aaf0a01d2b7139238000d01c3010746012084ccc4d905c985e7dd229ce7a28726cd9cdce343a0fe978d31cecf83e528e5b7ba914ea2b0be8f45b998f4bb179388a6e90a01b9c912b038000a77010203060006b5c4e2e319fcbd92ff159788adcd15c8adc8a110e2f8e2ef07988f988b02b2dab2d90701abf311fe2d000840013eb58cf8cd0add9992e11cfac1e8a33297f0d8bf44b599ae813fabb8c58910dda5c89551c8e19acb22face9dd70bd3c4df9d0a01a3d711f5030200890203000002030303064500360101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block22 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨149,1,false⟩],259,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      35 450 0x5f09ac3e303b8e5988d08dca5c2a106a4f096cb040193bc11cd1a000a01b7010303060001adb1abfb1ad9cac0f70882d292b515ad93dfa902d69bb0e71c82b4c5e309abbc97a107018afe11ab2d00082e0103e18e9de10399eaf89502f699a5af01a0afb4cb7cdde1e535babc9911e8e9b3070186851193260008220104eaaaf8fd06958f95b308ead7ce9f0a95bbead5040183991119000971010fbcbf84cf09c5c2dbfb16f989fbc105949581c512c7dca18b0cd0dff8b71a84a797fd077de910fc2800084101020100050401060003035cc5c09b1eecc0894886d1f30305e0872ad9030300890a9cb6afd907f9d4fab703b4928ff30191b0dad10463b710843300057d0103000050e9e0b15ca0a5db1ee08cc903058edc29c203030089020309da9fa7af0c80d5f5a1039e8ab7e505c4c185d70456930fa93400061f0107f5a9a5f5099782a2bb0bdab49bc70cfc8d988d0452aa0f990302008903030186abe495971592f2f7bad90fcccba0c6dd23d992b3ec9f04048103b5039c03020089028f8092f29b0af4d8be9702b18581fa9502f58ee08a89059b9f89c687039793cf928305bda3f8ce81074c9b0ef303020089740012140102030200310101000100
      (by decide) ⟨129, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block23 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨149,1,false⟩],175,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_55Block22 (.nil))
      27 427 0x303000004000603be01019fbd989cacaf44acc19eb7cb778ac0ced1c516e495dfbd9949c2958fd793050bd504962400062a01060011b4d78b0baaeec711decba512b2b3d905f4eeb712dca7f3069ee2d107029b8314d4240008360133f0f29503f4e49108c6b2d324b089df2981d8a11c8edda132a4f5a520e0abe336f6c3e725b1faa50a0292b414c62e0008420103f78bf101028a9114ab03030c0006300104f9c0f6a366c0c3bf15e3e28acd09aae0f2a107a1a0d8ef038ea0a68b0184e08cd90701f8bc149e280008310118b1fed59701e2ddd6e302d780ff990890d4f1dd0984f89a930aedbeeaff0be1e293b50701dddd13d329000d01950107360113b3aa999168c4f1851284c2d2af0fa6f3c4eb0681c0f0e50df88bfe8904d2d9aa830701c3c412ee28000a59010203060001a6fc879b058eb8fd9503c18bdc8907a8c8d2830401b59112bb1e000831011984dfdae509fbad98d910afef89db1af8c48bd705bacfd8c912a3d3bacd18d895abcf0701acbc12b1290008280102030303060006d2dbabc506a2d2e9bb05c2c1e5a70592b9a39d04019aad11e70302008902032600330101000100
      (by decide) ⟨87, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_55Block24 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨19,1,false⟩],151,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_55Block19 (.cons rankEightThird13component_55Block17 (.cons rankEightThird13component_55Block15 (.cons rankEightThird13component_55Block13 (.cons rankEightThird13component_55Block11 (.cons rankEightThird13component_55Block10 (.cons rankEightThird13component_55Block21 (.nil))))))))
      32 518 0x301000501aa0109e2acdbaf17e7b4f89b7af7ebe12b8a90c2a5149dd3b5eb31c0af85d322a2dbd2d71ad3f1f9990bb69ec69d03e7b4ecdf0a019c941536000501cd01000002000a03ce0104f6ad9cf3dd09cbf38fe3d308e9b3e1e1ef02d5b8f1d3cf01f2f9c3d1eb06c8bfb6c1e104a181acbcb508f6c79facab08b4f2abab93089487f1aac702fced8ab9b902dc82d0b8ed07d2b2fda9af0d0ccc049902f0030200890303055c000501ae01050005b9d9e2f509daa8b0cb08b09498c702e5b1b2ed0401cdba11ef1c000840014180898edf0ca780c6eb1ed6f9f59133bdd6e6b545edd094db04f4cc83a31194c7cce717a4c5b1c923c4c0fb8d29d4bedfef0a01bfea11e438000840012fc7e292c33dcadf819f44cc9db8cd0feda0dbc116eedf92ef3fe8d8eab724f1dc81cb46ea97a1e52bf39ab8f94debd5d9930a01ab9711a238000a4c01030306030007460111f7c6db855085af8d993bd58fce8b28a1fa83e713f1dac4d93da5cae69151ffc2f6ed28f5aba7833dcfa3b7df14c58be7f50a0196fa10c93800093701030203060013bbdbd6f71cc18cffa30f928098f906bec99cfd1cf387abd30294eddeff18c9abedd507018beb109c2e0008400102fe998dd91ecd9486bd62c3a19db74992f2d2d320ebe0b4bd33a0b2afd53cbadbada10af9a091bf1493c98f8b4eefada8b90a01859310940302008902033e003f0101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block25 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨137,1,false⟩],277,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      39 511 0x8f59795cd14d999ceb11acb9aeae302fcb2b1ef08eeb3cea114d2b687851ac4b7a3b7070191e311f1290008220108e1c787a90983edcd8709c8bad8c309eae19ea104018ed811e11a00083101078de4d58313b8a4909f19cdc3eded02afa1c78108c4c1a4cf14ef80dfeb1b84a0bdb9070188ec11d929000963010704010303060049ccafff56a6ccc55ac4d6870306a0c42cc3030300891eaad6b31efba5810205f4ff2c9f03030089149991fa9312c187decf07e8d09d1e99fdfef10be0def0bf0a88d4d4fb1ae9e9c7e90765dc10ae030200890203000002032baeaba301d0d69aed049ba5fa8105c0cde9cb045dd90ffd7500061f0108b9dfe8910597b2daaf0b94aeeabb07f281dcd90459c50fec19000601880127d4d0dec48b07bbdc8c9da51b9fefddf1d92591f9c6dbf30404ae03c803a80302008905c2f2f486bf03acdde6818b02a1d39efeb101ebd0fc829560c6b4ffbb04d6eeae8e8703cbe3e78bad0752f20fc55100053101fec297e8ad52acf0cbd10595bc8da5e301aa9687f88f05eda5a4d2a102c18ffdb5c56b85a9e7970750a20fb52c0006210153b2a0feaf22d9a590c101d0e3c694e501a08acaa6f7044c940f9b03020089030303cca9e4a2d510fcc7ae9904ffb38deebb0199b8cc8bc70687ef92cbe902ccc1f5d7ad6eeba79d8f0747a30ef803020089520026280102030200250101000100
      (by decide) ⟨138, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block26 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨137,1,false⟩],193,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_55Block25 (.nil))
      27 412 0x358ad9f10fc4dc95368188af37ede5ab258ae6bd329bda8538e493e91fb8db97268194fb0cd5dca90a02aab815b72e000a038901030303030500020300002cc8cfa739d1bcf322d4f6c90eedc58d32f2f98327f899ab04f9ecaf10fbd38128ffa0a5358186f70a028e9e158d38000901ee01858ccd8b139effe7c704eeaec88508c0f2bdf910cdec8b970aaa94b8f312b78e86910701f19314bf28000d0196010737010dcee3a2ad13dd9cbec10acbbefea304c4f6b68f13e58d92c101c1d2928510e1e8eeb70701d4d413d629000a59010203060001b0e2c1bf04ec8cfbb103a4f18c9506e09bc6870401c58013a11e0008310106d7aa9f910da5f1ae8510cd94f5bf0ae48590ab0e8ba8d7e514d9efe6d9188193ae930701bbca139629000e490101818deeb103e9c398cf2b84cfbb0393b9f9d90401a7f012c9190008220103a5caa3e708e49ad989018cc3b6cd06cb93ebef0401a0b112ae1a000837010203030306001bcddfdc9f08c7eea3eb1bf0f4fed11cb79fc3b512f4a6e79b1cdab4e5e71397bc89cd07019794128b0302008902033500350101000100
      (by decide) ⟨96, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block27 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨137,1,false⟩],139,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_55Block26 (.nil))
      20 232 0x203030306006cd1b7cd038290b8c30286b7fcbf049bf6fdb504028f8118b20302008923000801830102030600049282a4b506819beab906f8e8cdbb0cc6b59fc70dbe8282c90fad9bc8cd10a4e8abcf0702999c17e12d000a018e010888b7b322f9d1f12bf4dadb0302a0ed17a9030300891600083a010bf503d4008203030600409caba531f9ccab15b48eb70791afbd040182b216d103020089002500070c01030303030500060006380102030aef03a600820203060012e69fef0982bdfb0490cd810cc7eba507d5faab10e3bab70bf1c9bd0702aac415c50302008902033400250101000100
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block28 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨131,1,false⟩],283,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      40 538 0x68bdedc90fd0f6a79d178592c48709eff5d48311a491f0ed03a5a79c810ad9c3b8eb07018f8e122700095d010201000704010303060001e0c6c9cb10ea96c7a708b8ccf8a515e8d9d5d90db79086d71cc0e084b3148f96b5b10777cc119a2c0008210109c0fcbaef0699cf9ca10aab92fce50783e5de9704718c118c030200890203000049fdfdd759fcafbd3ed2d2cf0305e8d72ca303030089020301b3d3a3c902b388f08704b1f4898305b1a9d5c10461fe10ac52000701ca01ae8297b3039590b89d04e3acf9f105cabb9adb045dd2109a180006018a010cbf9cdecba124c782e98bef049589ca998b1c9cefd4d9d90404c803d203ae03020089018cf39fd1bd05bcd5f189a104dfa4b7e1932efbdff0bf05bc8fead0b10481acf8809503a3fbbed8870756d80ff20302008905d0838ea6c703d8ecfae1b305d8cfd39da905e9e8dd8aed01f2eff189e305f2b5a281cf01fbbcb680c50753f80fe10184000621016fc4fff18d01ca94c1bbc37bde9190af01d6add2dae5044fd30fc703020089030302cb9fdb8dff04e38eea97cb02dbacced3f102fbc6b5dfd573e49a9bfb038bd3a9a5c70183f18de1ed074ac50fa40302008971f9b8dfc301efd381eeed01db9ae098c14988f5b2eb0448ad0f9a0302008906aca5cba5eb4bec99e6a7049baf8881c506b9a1c8b3f903c984efd49704a8ab858fd301b88eacaff107459f0f870302008901a4000e0101202201020302001f0101000100
      (by decide) ⟨141, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block29 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨131,1,false⟩],199,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_55Block28 (.nil))
      28 376 0x24a1d6ed33b7998f1192b38503029ace15ca03031400080380012aa5e2c90e8ccbc32eb3d4a10301fc9914fb030314000b01920107370114eb879af70aeb92c6a305eb989bf916bfe6bebd11bfec949307bff7bfbf02bffd95950701deb3148f29000a55010203060036b3b4bd2aa7fe93129191bf0685db950401ce8313d91a000831010191c4ade30fc1f18aff16da87b9cd10df94bfe117f7aaeeaf0de1db82eb14f9f1b1b90701c49613ce29000e490102f2ca81930498ada6dd06e3f3f1f10889d797bb0401afc812ff1a000821016dbbdfb504d0f7ce9b03a1aae2e70784e6d1cd0401a7de12e3190008370102030303060015e3ce93dd05a2a5aec10ae7afa6f310baaea39f15ffb89bd105be8fb6b50b8399aee707019e8a12bf2f0008300147a7f2e705d99393b316aee0dce909caf2ccad1aa0c095e30398fbc48f13eec98dc5070198ba12a528000822010796b5daab08e191d9e502b291f3b903fcedf2f30401959c12940302008902032000350101000100
      (by decide) ⟨99, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block30 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨131,1,false⟩],133,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_55Block29 (.nil))
      26 302 0x601c801080184010303060003033ac2158100820c0006390103030203060005d1c8908f0cc2aeaffb07f989e1a10cc88d83c507fee8b4eb0eefced4d70aa6aa85fd07028cfe18a62f000a6f0120eacab0f128a59bb7e501d2af9efa9f01e8df928efb468fdfd3b54dcab0daa901f7d4b49ce3075fd517ec2b000501b5010a4801cb03fc00820303060006d6a9e7089ca6b308ffa4d90dd19abd0eb498e30ffa95af10dd93d507029ccf1793030200892f00167d0102030b9503c600820203060008ecc3cd06eb9bf10fa39983099fa1ef11d79f810fd5f7a5059cd2b7070296cd16840302008932000635010f84878fb30efeefedef0590f2e9dd0581ad85910eea92e7df0ee4fbc69b04f6fec28907018ae515f503020089002e000c10018203030500020307002f0101000100
      (by decide) ⟨66, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block31 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨127,1,false⟩],307,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      41 760 0x504010306000390f0eadf4e94fadaab1783a4ea913ee88ce8f507d6b6f8db39d992ede352dac0e8a702c7bcfdc91bc8eaf88d2889c1f5af0a7bae11bd3a0008300117f881dcb305aab6e68f0bd5b7befd12b3efac9118def084ff0691a58edb0cbca5e7c90774d411af2800083f0101c1e2c495348b87d7d94dafdaa1bb2194b8fc873ab98bc5e95c94cefdc10b86e8a9ad13bdd997a324abbaf38f2ce2abe1850a6dde10ff0302008902030000020335e4aaa51796d6eca929eabdab11f6e3b70bc2b084b905fcf6bd0bb6b697bf07658910cc6500064b0120989e97870ad3f9a6f311a69c9ae916ab82faad1cfda5eea307b980fe8f0e8ba3f2850760cb10ba030200890990f0a4c109dcedeacf0af4e8f6eb0bc0e6bcf9045cf310a9450006018b0106f2a1cacfc908b1a6a8e09d0990e8d7e8c70dcdf6f29ac30eadb9a1a2ed09d8f19e83a50fecbdffb3c10ab8b3cd8bcf10cc80aebbeb0b97f5fc93f90a59b510920302008910c8c784c1ab0e8eb383ebe70cf1a983c18505c2ed81c0b904a5e38195d708b487d2d1ff01ebcf80c0930796fdd2a79d4ec58095b105f9f3d1fcbb0a56cb1081018500073501a2b397f8d903d4a9cfd3ed03eda4ebc1b705838892d2f3059c83aec0bd05cdf9e69bd105e6f582899b0752940fe62e000601be0103fbc6f0cd8306e3a9cd9f9f11adced5f8ad07b88fb78f811282b4bfe88f07d4b1afdef702bdafe7daab129ed6b8b8850d87d4f0b3b90abc948cb1930a4cf10fc24100057701b6b4edc6b704fd889fcde302d4feb8e1b9019291cf97bd0580eee88b9330db9ab2bf049fb8b3a695074ad10fb80302008912cdd9c0f1bf06869df8d08b12d690a8dfb112e6fdf8bb950cc3a094aabb0aba9395c9c312efb4e0a9870496b5b1b8e90ccbd6fc98ad10e6a7e1c88f0a47b60fa572000646011291e6dcfbdb10968982f1d705bafddbfcd513829dc1bec908a7929ac9c741968da2ef06abb4c0bfc309a0c3da8ded0f8ae28daac111fff1a6f8eb0a43ba0f890302008903034600200101181a0102030200170101000100
      (by decide) ⟨153, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_55Block32 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨127,1,false⟩],201,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_55Block31 (.nil))
      30 565 0x10e8abbd35db859128f0e5d31abac1af0dd0a1f111afd5b932c2fbc504c5b5fb25d8dc8736a2af8d0a02849215a42e000d01c20107460129bbcab29b41be97ba9709d0b7e6950de998e68919eabfaa8729ec9dafaf31ed8cb28335edc3f3ad3deeb2f68141eeeab7ab0a01e5b414b738000e03d50101dbd7d6c915c98a939d13d8fe91c708b8b687c306c8aa85ed02e89282c1788680eb0701d4c1148028000902df01909bcf9732b4928dc33dc68dacd938fdcc9fdd448fc7bef30bc8c7a0bb12ff99b59f16dac2bfd11e9194d4b521ecbddee70a01caad13f537000e680114fec2eca70e8fa6f5930ad7d8f9c90fba9eec8d0c82d0f0c30593b4f9af01dbe6fde50701b58c13a529000831010c839f9de101cba5d89509ad98a5af04818ab4cb0be2fd81e501ab83bc99098cf689b30701ad82138829000a01f7010303060026f7d6cce947e7e5eebd308f959fa742be92c4a32ae5c1f58d0b9a818bc54bd5d196e143e2e0fcaf33fd80c7cb2c8a90ad990a01a38712e43c000840012ba4cae0cb09c3e0fc8721d5abf5e50eb6eea09926c8b999f746dff2bc9f04e7cfb5b30cedbdddfd1cf99aaf9124ff88d7db0a019da112ca380008310114ccf4d8bf0395aab38b1697f398b119adf0989510d28b85bb1af8eed887129d89c5ad070199f612b929000840011cd4adc9e51ecfbaf1e91fcd81c5eb25bea9bdf726bbf091f90bebdedcd128b6fdb9fd0ce9a5b0d329b4c48dff0de6ec84d50a0193cf12b00302008902030000020302030645003a0101000100
      (by decide) ⟨100, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block33 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨127,1,false⟩],133,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_55Block32 (.nil))
      26 374 0x20008140103030600030329ac19a900820c000647010303020306000d82d79303c591d7ef05a199989d0fc9c69ab111a5cddadf13cb82b0c714dddcdbbb15a789f0f516b9e49be9178391b1a30a01fdfa18d73d000a42011b93a7f3ad08e58fa4d13080a28da329a7f7b18f2090eb89e103e1a5cff90de2d2bb852afcb8b8cb04cbc693d721e5ac919d0a028b9f189c03023a000a35010bab049d008203030600028b835981020293a717c115000b380185ca95010290b8178e09000a240102030aed03e00082020306000996c4910fd382db02029fb116b003031c0008380105b6dd9f13bbbe93378dc49127fcbbe512af96db08d2c8fb20b3f7cf2ca4cef90ae6d2c516d7a9ef0a029cb416a12e000a5e0101e0abe1fb049fe5bab502dfe193a9059f9aebe3040181db168403020089000020000638012de0b3c136a39c951d83d3af36cc8dab1dacc4c536d9dddd25efad991dba94f70ccfe4b3049acc910a0293ea15f50302008902033400310101000100
      (by decide) ⟨66, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block34 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,4,true⟩,⟨19,1,true⟩,⟨109,1,true⟩],375,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 1005 0x30301d3bcea9ce30484e093e1ff149ca7e4cd029ef0e3d4a103b7c2b8b6ef5fd0a19c8b01f8a1f5fed9075fdc11872f000601bc010dbc82fe83d104bbbfe4c5c50fdddf8790ff04bed6aa819b0fe0f5ccccd50f81b3e0dc8d06e0b2b38ec90ac19293fd8702a090e6afc30680f0c79e810a59cb10e0410005028501f8aee580cd44f3e8abf104d2e2ebe68302dffeb7ccaf01c6a0f9a28104bab2beb1e503a0d58087b70756fa10d5030200891e84caada566ccdffde9099ac8a3bfeb0af4a0e4b1b70388edb6bff903b99dc4f5d103d1b5cc90bd0bed9988b7d30c85b18fd2bf0481e5dac6950a539c10c070000647010ce9ada9ec9903befda99bad0fc6829cafb704a38f8df9b310aa94818dbd0fd7a8a796b506ffe480bcd10b8290a6edff02aacc80949b06acf8a6c5c90a4ecc10a241000601df0103030290d5cfd1cb06aae8a09b871193d2c3e4e50caac8bef79905dbf0ebf6f70eaabdf3eb9f09f683bcc0b307dbe6a0eafd03a7abe9c091018d8ecdeadb0a49aa0ff743000502d201d182c0ab8701cbd8b3fbf30480a9e59be970abc08ead03a4fcf1aea3029fd2e4ff8f04d4a4969f850747d90fed0302008901e8bdfb89dd60a5ced0b34dbfa9839f01c2f1afefb50445c00fe003020089128885b295f501f8f5fba2b90c849599c09b128f9be1eca70a87d486b2c905aec1b582e10c8babc996cd0fb9e0d3a0c30483e3eddcef07b298f7e6e50a43d90fce0191000646011289e2d4d309d3cc80dbaf0eb4ad8fdedd0696b7f4baf10af79983be9f0b92bb99a4870287bda6e8fb0ff39ca8a7b506e89eb5eca902a2dfbccee30a41fa0fc140000601ee0125a5c3978302eaaebcc99f7795c0e6ad029af5bc858127dcc0a28f02ece5b9d4ab79ccbdf1b9073d910fa0030200890ca3e588fadb09dfa295f2d71292bddbe5d50ac4f582cdc912f890c8c0c7119fe3fbe5ef10b3cdd5b8c306a885c2eaed05bbef9cbdc10edba188ddeb0a3bd20f9070000501ad019df2abc3970292ac86c2c305acb8d7bfd90589e5e8bddd01e492f2bff301d8cccdbf9f04f2d99ebcb5073a9a0f880302008908bfa99ea8af129f82eaf7bb0d9afbd0e3c102eab8b4e2e511ce999bc5eb04a697cdd8f307c68ae79df71389f8b4bbf902c283cd89fd0e85f19aa7ff0a38e90ef803020089030301b2a3b09ce104b6feaac7d502caa0c3ddaf04fa9aeadecb038dbd83f4a5069297fe9f9904a5ba97b4f30735e30ee503020089029684d2f4f501d8a087ccdb5cd6f0fca71ef2a5d48d0434ab0ecf030200890988bbadfff710979ef0aea309adeecf80f909f8d59182fd038fa4efd5d30ee4a8c8a29b0a9e88b283ff07faf8a6f4f103b4d890d6d50191c885c7c70a32b30ecc030200890290005b0101000100
      (by decide) ⟨187, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block35 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨109,1,false⟩],265,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_55Block34 (.nil))
      35 738 0x601fd013beba5ce9328e0d0d6ef1f9ba69b9d2af7ff8cb121b2d4d0df42d48190c70ea7ffd9bb398ed6d4f504e2d59de92fc9ac99a30a01bdfe14a3380008400117f9f683a91781f4e9ed39e5d08bf736fdccbfc313a1f083fd12d1ef9dd512a9eeeac135b5cabfdf358dca8ccb11d9ee84990a01b79d1487380008310110cad7d1c50f819bd5f902a6f7f9cb15b5cfc3f708dbabe7c90791efebfd12a2d7ccdf0701b3ab13f4290008400145c7fee8c745f6c4f1b3468de7f5e94799ba90ad47b0dd94e317cea6d7eb47dfa39dcf17e5c9dca147f6c6a28517fcece0d70a01abff13eb38000a01c20102010009060102030303060027e6d794a527e6efcac927e6fbe5db27e7c588c727e7d1a3d927e7e1c7f127e7e9d9fd27e7ede38327e7f5f58f27e7f9fe950a018fde12ef3e0008310113fae088d10288ea9bd506c8958aaf06d3cad89b0b92f5c6f51491cba4a918d0f69383070187f612df2900083f0129cf948cf720aaeaa6c345e4e1bff929f7e48cdd4fb1dba6934999bfb79b468db1bfdf1abb9eb7b117af90bff53ff595d0e70a7fed12ac37000501f40103000002030eafb6c38705da9ba1b301afcdd0c904e59296ad3ac4c5c3159abfcecf10eff1fde50775e211f50302008903031ba2a5ffed0da0c2b3a1159ad6b8e3098bb7aacf1185cbb0910383e7e3c50afdfbe9870770c511e20302008906ced7ba9b51bf909508fbe4bf8902fecc9583046c9f11cf030200896492baf2eb8f218ff4cc849b64a0c899c1e164bce2e6ef8542fbbfd3bbcb64caf08dc5d74389ccfa929d0705bd03ff03ca0302008908c9b0e68ab30a80b6e5f08f03b6e2f0d8fd07dbf4f08a910192a0faf2ff06fab49e92e702c9a6fad8db30e0a8fbd50aca80efd5c908b1ba9df8c30a689711b60302008902e8d9d2cec902b3a1d9ab9d0298c5dcd9c7789df0efc35dc1f49ded0aaab595c1a52889fafac10a8fd998efcf0dadfea8eb09f4fd9c9df90a64f111a40302008902b400161801020302002d0101000100
      (by decide) ⟨132, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block36 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨109,1,false⟩],181,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_55Block35 (.nil))
      27 416 0x20308dd04ef008202030600030332e116f012000a0e0136a5159a0400080e0103033cd712c800820800064201069697fffb2cda9ac3b726ceb0a1b50287b2d5a92ed79fbae726c7bcb88f22bfcaf6e320bbd2968d1cb3e0d4e11aafe7f48b0a01e9b917d438000a02c201078aa7f9e8cf068485cba9db05c0f4b48aa102ae8da8cdc501eafc91ae8b06de9fd1ee9364d9e2ef97069b8ebaced921c8cbcfdd05d7fda3af9f0a4f9e16fd03020089000002030000490007018e0107220120f7b3d10afd919b30f3df990301f88f1687030314000801cf010203020306000e8780f3119bf9cf12e6b5fd04d7d5d106a291ff09b78adb0b81c7890701f7cd15cb280008360114fa8bb509f593f1288ceab306fe83e72595daa90680feb91a90e2e52498d4fb38a8b9a742b0abbd0a01ebe215c02e00093701030303060010f6a9befd12baa8cf9108a8cd92b30cf4cac2ef02e2ef869104a6ee96a50ffcc8e3970701d38014e92e00083001029188d4fb158494f715bfadabb50fcb9feba90ecd9dcba70cd1998ba30bd396eba10701c9cb14ca0302008902032e00330101000100
      (by decide) ⟨90, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block37 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨109,1,false⟩],111,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_55Block36 (.nil))
      24 158 0x4af90a0af0ddcaef6d120b6eca39513e5a6efb506858de3f90fb2acba9b06ccb7cfe70ff9d6a68906e49af3e10299bd9acd1091b9ca830bc6dbf0ef19bed8a0a50d03baaf4eae03020089000004b3a393b101bbe186bb0204e2944d94030300890062000b0e01062a01082e01020100051c01082e01061801020308c505a300820303060b00050101080e0103031ac818f8008202030a002d0101000100
      (by decide) ⟨55, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block38 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,4,true⟩,⟨19,1,true⟩,⟨101,1,true⟩],451,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 629 0x493c7b2eefd04e4adb2bde1058ce0b2a59301b197e6a4ff01d9cae68cb102aab0e5db9502d2e3e5c2c7074987109c2f0006340104a9d9b5fe8b05ca8fe98bc703aed3e2f0a501b8c8bcd4d904f4baf5fdb73dc2e9c6f303f9b5a2efd1074797108e2e000701a601f8fef7fbbb6e878980f552ffd2d3e901c2f08ba1a30441fd0fec1a000501d901de8190d4d3039fe3fbf3af0480d5b1c2dd02c8ffe0fcf103a9f196cc9f04ebd481eafb05ccc5b7baa90740af0fdb0302008911f4f8faef01f2b9ffa48101b1aea19ca50190e8b298b7043ee90fd34e00053201ea8a82f3c703f8c881feb377f483dba901a3ae80fbed04b2bffea9e304c0fdfdb4cf01c0a9ff91c5073da90fc22d000701b801a1c1b4f0897dcfa9908735eb91d08311f985f081043a850faf1900060198010596c1a5efcf06a7df9b84db3af8c7a0a103eed2a6dfc504b7a1a1aa8b05c8bf96bf9706918e9189dd0736b20f940302008901da9eabf3a903f4caf89bfd0581e19eb0a704ff95d6f4e3068cabfd898d01d5879cfca102e29dc390cb0734810ef46100053101ae89b1b1d76fe9ff8a8306abdfc7839905cc86d1999d04acf6f885b301eed7c5dddf4fc7ecc9f50732c20ee92c0006230101baa2cec98701b1cfd3abe901a0a9dcf1ad0197d6e1d48f0430850ece1d00095a01f3c7aba5a501f9b2d1a4a901bca8a4a3eb05d7f2fee3b7059ae8d1e2f904a0d3f7e1fd03e3c9cae1bf072db80eb72e0008230101daa29384a301a9e1d5f58d48e0dbd6e118a09ec7cb042ae00e95030200890303030302dae1f898c10198e6ace7f537e8c78fcf03b4b689cdab02d3b8a3f5850191bcd8c4b930bef2ec930728d80e800302008954005b0101000100
      (by decide) ⟨225, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block39 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨101,1,false⟩],315,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_55Block38 (.nil))
      44 606 0x7bccda1890385c58e9702beef8b8306afa19ae1040192d813bc1a0008310116ba95a68f12958082fb038180e3811094aa96a50180aaf6ab16ddfeeff707c9ffcffd070189fd13872900056a01030000020302030600078adfa6ff3ad9d7d105b296b7b507edf4e7a7047f8c12ce2100061f010692e6b6d506eb8497db089bbfd9e708f3ddbaed0479ba12ba190006018a0107e1ccbe8ea709bf9acbb6c90cfab6e6878d0ed884f3afaf0405f5049303d50302008902cacac4b9eb03c4c49abea70481c185c0c502aebe9381f902ebbafe849703e5b4d488d304a2b1bf8af10770b7128c0302008901a5fad7f2f10391f8b7a5e50487f7a6ff9f37a8f2d0fb01ada7e2aab50399a5c1dda9048fa4b1b6e3076cf011fa01840006220101c3cfc2ef9b01aeb8f3a19501848bd485896ef584b7830467a711dc1c000701bb01bdfed7b1f902cdd9f0d58d0295c7bda6d704b4ccc591d303fcba91e39d038c95ab86b102d482f7d7fb0760d711b3030200891bd4908c95018a9aed92fb0195a0f9a98731e0a8b8ad045dec11a80302008904c3d6bdb0ad038ecaaedfd102b484a7b7a30397bba0f5cf02bcf599cda10187e98afcc52da383d4970759e811927f0006350104ebb0aba1c104a88f9bf5b501bbdd8cefcf0587bcedcaeb029b8adec58501d7e9cf98f90480facef2d30754e910f32f00065601030303c9aea99cc302ec87c0a2df0596a3c298ed02feaf87abc105a8cb89a1cf04cba4a0a7eb01c3e1b5b7f9074f9210c60302008944df98efdf1bd89ad49101b1cadcb5f50188c3de9aa7044db010bc0302008903035600360101101201020302000f0101000100
      (by decide) ⟨157, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_55Block40 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨101,1,false⟩],231,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_55Block39 (.nil))
      28 380 0x602d60101b4b4c9eb339283c504d39adbf903d1f895d30401dbe516b719000a320128a4fda50a8d9ceac90effd8e19b06b6dcf2e70ba998e9b902929efbcd0784daf29f0701e1d616ab2800087a0108410111ef81e516efe7870201e3db15d0030310000802a2012995c195b301aed2e9fd3bdaa5c19113f3b795db0450bf15b003020089000002030022000801c601eec881cb0d99f3888703db9192e50add92a699019eb0b0f703c9dbb7b30fb3e8b3910701cd841588280008310104a0898fb10fdcf99a950ac8eda4ef01b5addabb1286a9dac507de91eff902ca85fad30701c5de14ea29000821013be1a8ad04bab3e6d30588d0c9af01d89aede50401c1c614d71900083101098adafedf15e0b7cbcb10fad5b5910ab9a9a89505d3c791db12a9a3dec70dc3c1c88d0701b9cf14ce290008430102030203000906010203030306000ac29ca2bd0791b784c105b984b5c313f4f2eb9f129cc09ca10eebdafea50d93a8afa707019b8f13cc0302008902033500350101000100
      (by decide) ⟨115, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block41 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨101,1,false⟩],153,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_55Block40 (.nil))
      27 82 0x121c0106b905be00820307000d1c010842010785058700820203060000000c001414010a3401080e010303218e17ee0600081a01020303030600020302030600030337b412f0008202031600330101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block42 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨19,1,false⟩],103,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_55Block37 (.cons rankEightThird13component_55Block30 (.cons rankEightThird13component_55Block27 (.cons rankEightThird13component_55Block24 (.cons rankEightThird13component_55Block23 (.cons rankEightThird13component_55Block33 (.nil)))))))
      28 263 0x5cfc18cbf01efeb84950257f908d303fc0303008903030500021a00091801050002000c01ee0103030303050003030203060006e0888b8905e086f1dd05a086a58702a082d98301e0828cad6080f3812080a6ab0701848e16e433000c330149c8c8e702cbc1fdf30d86a6e2c918c2edcd0ad3a7d2a30cd5a187af049cb5d7e507018ec716ae27000c780101abb78fc2bd9901b5da8ac59ea701caa080cae0c302eecfb0f6f2a3038395a6fcb4bf038db8a1ff95cd03cb8a848fdca103d5acff92bdaf03e9f2f597ffcb03f495f09ae0d90a0f9104c203020089030306006bc2d78901b2dac8d702c18aabf30388a29dc104019b8415da03020089000002037400330101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block43 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,4,true⟩,⟨19,1,true⟩,⟨89,1,true⟩],509,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      46 329 0x303030376a1ecc0a301c7adf1858d77f9f9d3e101c985fe98cb043ddd10930302008917ccf8a0b5019d97e38edb01aebb9597e73a93dcb2cd043b830ff00302008943abcde98b01c0df81c2a501bef1b9c3d93fd0bdebf30439aa0fe55d000c280101dd84f2c88117ef8ffccf01a2c19eeeeb01e7eaa6a7f90433c90fb01c000f650191f690daad76d88b89e35ba7b09e8f01db94db8385042e970ef51a00063c0101bcb5d1bec3538395c8ed019e8bd9f0c134d99dfaeb042cdc0eec0302008902a9c4dec701e7b5bba96396f4ed2187d1cf042b970eda030200893a0009010103029b8afae8bd01baa1ec94d302a9ebdd8ebf01c982cebad50427a10eaf030200897495aad3a101c1f7e6d1af26dcb8f18b74bef4ef990426ab0e9e030200890183c5d09c817ae6eacf8f69a99fb5ab60cab9e8b90425e30e990a9b030200896000590101000100
      (by decide) ⟨254, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block44 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨89,1,true⟩],361,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_55Block43 (.nil))
      48 332 0x3033cfdd4ff8f2fb7899be114a9f1d58506e3a5f1d7047fcc13a4030200890193a1ab9c9d4c9be2d7b36ac8ace79f23c2e4a2b5047bc71390030200893d00050101030abbc7c6850196eeb1a68b40d3f0c79715c6d097dd046ddb12c51b00061f0135e3bd80a93eeaa4faa750f7f4eea359fedce8a10465f612a2190007650186bfa1bbad68cdd2f5a32ceab5e98f0ef8e7a3850460a11280190008220133a6aab08701c5d7be83e954dcacefad1c9ee4a58f0459e811d01a0008460101b380a6bab944eb81d4973bd5b7be9301a0d5928eb10452f411a31b00074701d4848786af018d92aef4c101d5a689e4e5018eb4b1d2f70450e411951c00062401030372f68e83d7018bb189cc9901bca780dd9d01d4e1fca5df04498610de1e0006230101caaae0bbbb01d0ccdd92f501dd90d6c1e901e3b2d399a30445cb10c403020089030323005d0101000100
      (by decide) ⟨180, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block45 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨89,1,false⟩],265,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_55Block44 (.nil))
      30 84 0x53801070c01121401030302000a5c01062001053001090601020303030005240125d014ef008206000606010203000003032cd712b700820203000002030203060016000701010d0e01020302002d0101000100
      (by decide) ⟨132, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block46 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨89,1,false⟩],183,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_55Block45 (.nil))
      27 55 0x510010f18010500000300162a01060e010b16010201000a1601060e010508010303060000000600060801030302030400330101000100
      (by decide) ⟨91, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block47 : (⟨[⟨3,4,true⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨19,1,false⟩],339,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      46 872 0xfc7a1f19fc73280a7b6afc31684f1b69eed10d5b7e7bac127a1b498e6eb050c8f05e404c025000603910109afbb96f6dd12daf3d5fff1038fe987d29f17b0cff5c4bb07e5c5a796e9050b9205d304bc030200890983e5e39dbb0babda949a8703e3f3b1b3ad030ac505c504b90302008933d2a3c192935aefc2d9c1bf46d6dec5cfb12be0aeab8cc91ea5969deb9517c7ca979abb0a8cb289f98703aee683a8ad0809fe05b804b5030200895eb9f4e8cea93fe287b0daad018c93dfdfcde30185aaf28c89ab0181f6bba2a78f2edbf59fefa12ba7beb68d857b8dcdcee2d70809c905ac04b201bb00062b0136e1ff97bcc30fc094db95af12a0d587e9c117e1d5e191e51ac2968de5f70508e1059b04ad25000603e4017ce6fab0dff10198ce95ac8fd529ccfe909ffb099de5c6988301a6c1e2e9e7c747d897f2fbe937c0cbcdf7ed018692ca9fdfcf0807fa058504a603020089049ec3aacfad12c0b1f3a78101b4ebe3c58f19d1a997d2eb08c5e387f0f90507c504fb04a4030200897badb5f29cc567f685f0e4f9298f91fbb4974cc1a4c997bf5e9aadf089930ddab0d3e6dd1fb3b9fad8b10181ccc0bdecbb08079704ee04a1019f00063e017cc8d7d0d7b91b8e9cdaeafd01a491f194ae9365ce8f98e5db46ac9e9b81bf36dba5dc8fb117b9b4deab9507e8bc9fb9870806cc04dc049c38000601c40103031ebfcab4cfab7ad3d0c985b74a8bb599d4b9018997c9c0879101a8ddd3d3a0bd58cfae90d6937895b8a3efbf288792e1a5950805f704c70494030200891e8cdc83ebe7168ed78ba5e30a849ed6cecd32affbb0e5a126a5c2fc8e8b0505d904c104936400055a01c7d9ebfcbd01c3a6c0c7d1418ceaed9b0305bd04b804900302008907daa8b4869501aeb3b7b69789458ddca4edc70180aaa4c8a3af3a9192bcdd831784c9b6f9ed0198baa3e5f68175addae092eb0805a704b1048d03020089030358b6a2b8f0b35fd6c8acacdf60f1a3ffcc9162bfc8eecba963a6dba68af563daa4c1eadb64c1b6f9aaa764f580958a8d08058004a9048b03020089020334ec93afeee30cd7e2d0e0cf28ee8983b2a11bbcce8eadc537d2f4c0ff970504c304950485030200892481c5e59d2fa880c2b131998aa79f33dac2838734fb9df0fb35cbcbe7f536eca7d5e937bcd5cce30804ab048e048203fb0302008901f600550101000303000000000700
      (by decide) ⟨169, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_55Block48 : (⟨[⟨3,4,true⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨19,1,false⟩],283,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_55Block47 (.nil))
      17 539 0x601f70164ea9099bd01dcf1e3d0d903c09888aba70181b1b4eff30298f5cdaca702e4d7d9cac103fc9bf286f504c7fdfea58f0801819611f1030200890193b887b9d93f988398dd778fd8a887158881889f4cffd697c9057a9311e2030200897dc1e0dee301f1d3cfaebf028581a1e6b9029ee8e586b102abdcc6d6ad02b296b7beab02bf8a998ea702c5c489f6a50872f311b2019000063d01699dec81c8873ee497c7c98375ccb9f687ad42f3dc9988e567b99de2dd8179dbfec7c78f22bddfa0f4ab34e0c085deb9080f8f06b504e837000801c1011c02f5010501010301e2f490c5cd619fbdf9a101e6afdadf8b20b594d38b01a5c5b1b8f5056eb910f30302008902dface2f09d059dec858dd504d9e1ed8de71aac80faf703d1cdbd8e8b05ad9e9b97d5038dc3a58e9d04e9948397e70867f210c45a00063e011cf6a0db87e50181d9cbb88b9909d28af3d7f77ba2eeeafb9f2b9deebdaeb3039baea6c7fd3c83e0a299d11481a08bb39b080dd5068d04d4030200893c001201b60101bbe388b8c550bcdf85f90190b2c6d9bb1ae9caacd35adfb280950566ca10b72000062b0122f3c5c6d98115c7b9c190e50bd19797c8ab25fe94b8a1f71c87f28ed9bd050dbf068804d125000a4b010a470133e8e69ae097169ad0b084d311a2f7b3cadd6b94b1eaca9507b3c5bad6f1669cd8ee909f02bbecbe9cfb61a4fff1d6a9080cf605f704c9030200893b000a0a01030302001b0101000100
      (by decide) ⟨141, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block49 : (⟨[⟨3,4,true⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨19,1,false⟩],273,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_55Block48 (.nil))
      21 502 0x398cceb7eb4cc4dbb5b34fe3b2f4ff56a0e1f49759bfb9b3e30501a4d5138a1f00053a01eee4ad8499048ed4ded68d0493fce6f98b01ac81c4dadb049eccf7bf8701b1a9ccfdd904a3f4ffe28501b6d1d5a0d708019df61381350005019b010602a401d5ae94dfdb02f789f1d49b04b2a2fbafad03968693eee102c7f7e08ebb04d19f9dc9f3048390e9e9cd01abdaf8cdef080183fd128a030200891adbbbffe301bbcb97cecb0191f3aee7e53ec3dd9a9914ebf4b3b3057ce611fb5900050283019b85e5aa9d02d6a4e0b09503e0e1f4929715e3bdcedb728ca0908701a0a0d1b0dd01fcc9b3f28902aadde592df0875b211ca3200063d01559fe5e9e8c924c4bdf6bf8d1cb5a1f8cdc311cbd1fbb68b0c96e9fceaaf09bcb5fdc4c10487cdfef8e501ad99ffd2f7080fb906be04ec37002a01dd015da48cb8d50192ade1c1f9019b9a8583bf01acf2cc86cb01b5deefc89105019bd612f00302008927000501010317c5d8f19d27bfa980e307ecc8a5df0196b19ba1b576debac6b10501828c11f9030200892df4cdebc93bb0e58f95428ef0e0fb037b8311eb0302008901a3dfcbe1f107ffd99a9d36cac3f5fb0193e099adb701c2ab8489950573dc11ba5e0006290143e9fec3c5068a9c9ef9b916cdffc1971dabb99dd89317b7eafe9ff1050f9d06b804ea0302008903032900270101000100
      (by decide) ⟨136, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block50 : (⟨[⟨3,4,true⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨263,1,false⟩],265,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      24 291 0x3034d9982e9f3099ec2dbdf51afbdb7913adbfdb2b50182ecf88de70501b7dd13f82200053e01a4b4b9ed81018fc9d29dad6fd5dcb3a32fedf0df8f0ff9faf5850501b19813dc030200891fa0def3cd0db2cd9fa104bbc4b58b0301adb713ca03020089018f83a6f4b73da5feb1f32fd6b7d1bd14b7aa90d106e7e3b09b0501a6aa13c103020089610005010103539c9083955adc98e2d9019c99d9e4975ebc9d92bb019ff9de93f905018b8012c60302008912caa8d9f111a0dee2fd318f88bb8f030183b812b7030200897cbfabd0e7189ff9c1b36db4c9a8bd4bffb8ce8101a19488b58b057bd212855e00062b01058ec3f99f9b1dcb9780cae71ba388b4998916d2eb9bb5cd14aadccf83ef0510a206d404f70302008903032b002d0101000100
      (by decide) ⟨132, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block51 : (⟨[⟨3,4,true⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨257,1,false⟩],259,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      26 314 0x1afa8cc4c50bc6cec1f903ecefc0d30301c7bf14bc1500060185010cf2f8c2c505c3c5f7f904a6a8969701ebecd2d34ecef0f10501bc821495030200891fdbb89d9b0dcbe19ee70ac992df8904c3f5dfcd01c1a79fef0501b5a913f90302008906d8e4a4c7238ac2f3bb31a3b29af50301b1bd13e70302008942c9dbc69534eecbfda54efbc9caf3018395c4e68f019da2c2b3dd0501aa9b13de03020089018300050101035cada1a2df5db18be7af1ee4b5e0f55df38189d71fa6ab839d05018e9f12e20302008929cfc6edab3694f9c4df3cb7d2f0b9030186c112d30302008901beb6b5cfa96e86fefcb901c49ba1eb9b01a9b68fcfcb38bcdac599057ec312a05e00062b010df991a5aafd0baab9eaaed11dd1c6b291ff1ce1fec9939b09cbaa98b1890510d306de04fc0302008903032b00310101000100
      (by decide) ⟨129, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block52 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨19,1,false⟩],273,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      21 50 0x20302030400080a01164e01030302030400060601061c011b3c018201000a1201160e010203020302030600270101000100
      (by decide) ⟨136, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block53 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨19,1,false⟩],243,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_55Block51 (.cons rankEightThird13component_55Block50 (.cons rankEightThird13component_55Block49 (.cons rankEightThird13component_55Block52 (.nil)))))
      31 390 0xa1201020302030400061a0102030203001502ff0105019701f598c6c9f1019ff89e9fd57cb2ecedfb03acc5ef80a335a88a8ac7038980bdcec911e2d8d8ed02e5bb8c9cef0801abfa13b60302008962debd918d2aa8bee2e15cac9ae7bf0e8dbfcbcb40919bd0a90501a8a813a5550005750186e2c1ccdf01d3d5d487fb2cf695eef502e9a49c8bcd01fa8f9da5c901c2c4ddf2c753afdf8cc31be59fd9c10801a1b5139c0302008936000501010302c4cae899dd018b8de3c1f102b2dceb86cf02cbd7d7b9c72eafa195fb03f3a6defea501d5fea8dad947aa8dc8f3080186f312a30302008901af8ceba18911ccbbfded3aaef98b83018bf3f3a5af01b4d6b0b2c5057fc812945a000534019fa8f4acef01b1ff9fca8b018ab8a6e4a555d9db879d3baab598d92e92e2a1b713e3bcb2f306cbe9bbd10877ff11e32f00063d0143e3a089aff360e4ffa4f29f3e8decf6a6d10feeff8dc1e96fa5eef2d3b563de93b8ba9b4ccedcc487e741878189eecd080fe506c704f10302008903033d003b0101000100
      (by decide) ⟨121, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block54 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨239,1,false⟩],241,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      32 380 0x479486b5708dbee947a9c5970184ca9b835be6a1b10501faf216970302008900000222000502d001030314aeef8e950fcac4a2d92596f791930301e0c515bd0302008914e892ed9324fccda6bf2d86eac3950301d6c3159d3000060183017fdedeb0ab628cf5c0b75d94ced8b953a48188bd4eabdaa0bf0501ca9614f5030200890695b3878102d2a895a502879182ab70e2dcb725cbc9bd0501c2fd14d80302008919bbb59ffd12b3e79da1298c99d2ab0301beec14c50302008930bc9fef9f0185f8d7cd9b44fc8affd561baf2f4a920bea6a6e30501b78414bc030200890181000501010340bac8b3ad0198dfedf9f115be98918f6da7aff0eb01999bfbe0d9050198fa13bb030200893a93b69932f0f2a3bd10fafbb6bf030190d213ab0302008901a9bbe8a6ef13daf1cdcb769d92b0c5018286858bd92bacd783f30501888712f65f00062b0120c3d9d0fb9303fda5a88abf0aebf39afeb118c98f80e6951fb7dcf3da870511f306fe058c0302008903032b003d0101000100
      (by decide) ⟨120, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block55 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨19,1,false⟩],231,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_55Block54 (.cons rankEightThird13component_55Block53 (.nil)))
      36 517 0x30300000205000503f401030305b0dfc6dd40c0db9d8701e5cac29f15c09eb4ad67f68381a30501ded61520000501f10117a8a1fee51f9ac4a4e107e2e0d4f76db491ba9b55fcadeab10501d4df15921f000601ce0102b6dccee8b502c9f289f7b90280cac0ced7019eeb89c2ff6dfbadfd9355c3c09a9d24d3e4d4b10c9bf6f1bb0801c8c014ea0302008901fcaa9cf0cf298fb1d0f9038cf086b7d901f5d7d39cb101aa8bb9cedd0184a5ace7f338d9939a9f12f386b3b50801c1ae14cd030200896e9cd6efbb0189f1b7d2af018ebfc7e2ed0197dbe883e9019ca9f894a70501bda214ba01900005380183edb1b5991da4efd1b502a185bca2d7019c8df4b1c302c9a3d292af039feec182e56de19bb0e501c4ac8aa19b0801b5c114b1030200893700050101034be9ccf0b16c9994ff9302fac5b7968701d18d8de1850385aacf9afd03dfb9aff7f90181e3c588ff01dbf2a5e5fb080197d813b003020089438dcfa9cb0182fdabbd8f018dcffaeb8501a2f599c6f101adc7e8f4e705018fb813a10302008957f19484e525d588cb990392e889f6df048494b390ff0cc782eeb302c183efcce902f9da8499f97df3ac88d3080186f612ec019200063d0152b49ce2cccd5fcbaae1baa13ed0a68188af58ffadebce976696f1e0f18b3884a98b9ca5459bed80bf991789a4aaeab30811e006fa058a0302008903033d00450101000100
      (by decide) ⟨115, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_55Block56 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨211,1,false⟩],213,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      41 372 0x30302000602ec0106280118a317d9008203031ac617cc0082020300000303030329f116ed008203032edc15df00820303030334a512e80082030338a2119500826e91e0999956f491c7a524dba088b34ba5aa9eab198cb8dfb90501d89615ee550005380191cba5f9bb34938fb4f7039de2b9a6b9389aeb99a102a9a5878fcd03a1ea958ae301ef86ae849702e7cbbbffad0801cfa915e4030200893700060101038ae6b0e3f101a999cbe1d50183cce5cbfb51bbddaf8338b399a0c72beef799a912e6b38aed06a29183cf0801ada114db0302008973ffc3a6b9018ba1a7a1ed018f91cda18b0196f2999fc7019ae2bf9ee50501a3eb14ca0302008902f793c5a2eb5ad4e3c08f7d86c1e0f901aaf3bfb7b101c1e9fea2cd01cda59dd89b01e49bdcc3b701efd6fbf98508019a8e14920190000635011980dad1e70ef8b2dcbb1298b9f6c50cd5d2be8518d8c8aad90ff5d9d88f1bf8cfc4e31395e0f2990814a307b705a703020089030335004f0101000100
      (by decide) ⟨106, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block57 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨19,1,false⟩],201,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_55Block56 (.cons rankEightThird13component_55Block55 (.nil)))
      43 587 0x602eb015dd7b0b162a99a8579dbeddb20e388d73895dcad050292ff1619000503a9012eadbea313eef68f0198a8daeb01c086f0b106cfd28502c4c0d58d018b89b6e12eade7cb080285ed16d4030200890203000003037db0ead1ef0ea9c99ebf29e5ce9ba560ddd894f17c99dd91d70501eaac15f80302008930f9bc83b979e5ddf5b56eb4dc988357d2d8dd9f4ca1d6ffed0501dff215d876000601cd0101e0d6f2d1f121fbf2aec501dca88e80cb20c1d0e8e3019cdf8df4e701daedecbae902d78ba9c6ed03959a888cef0801d38015af3400053801c4df9aa9b314cfbdf9f901d69ae7efff01af898c9eab019bc09eb5c102f0d4b694b102dd8bc8abc774aec2e3ed0801cbbf159133000501bd018496929ddd0dc8f0aa952c87b0df9f6984b1c9b30187c2f1febd0501c79714fe0302008952e195e08d01e6d7e6919502cba189b3c709ecb599bb4cf2ccdb876eb5d8bbed01b1bbeffdb901d2fefbde9f0801bf8314f4030200895a0006010103cea38cbfcd039dfabccadf019a8bd9bfef018fadaba5f30189fe9498f503838ec989e902fddfb1fceb7f9fe5fef908019fd113f10302008906ffa685ff4bee9485a902aab7acd519a4dc81e379e2ddafc5050196fa13e00302008901e8e3abb7a9039485d4909d4dcbe3e7e301aee8d684df03e9d6e8bcd702fcee98af9901a39cf8949d36b4a886df08018e8013aa019000063d0154a0a2ceeab9248deaa1e4bd1c8ae0efce93549bbbddf6db0c84ce8ba1bf4c98b2abe0b10481c4d98b954495a8f9ca870812d7079105950302008903033d00530101000100
      (by decide) ⟨100, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block58 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨19,1,false⟩],199,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_55Block57 (.nil))
      36 280 0x6060105028f0182020300000303030318bd17c4008203031e8217a1150006220124b516f500820303298c16d5008203032be616c0008203032d9116a200821e000501010301c8d3b6d9a50291d784d7c101d4eeaea7cf0295e081f1cf5b9d81c7eb01d8f7abc1dd1eb4ab97f9019c8ed591eb0801b7da15aa030200890188accd92a13ab7d7f5c55edda4a3e313bd9da79737e2e9d5b50501addb15980302008902d980a7bcd701d680ed89a373808d949d02a3d7e5ffb502fc83d2b58101c0d7868aaf029982f2bffb5dd6a695a90801a3b414de0191000635011ae88e9d9b1bb792eaa708f884df890c96a89ef11bded590ed15c9d0b7e3099fc785cf038ac2acc50815c007d405b50302008903033500450101000100
      (by decide) ⟨99, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block59 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨19,1,false⟩],195,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_55Block58 (.nil))
      36 125 0x77a018202030000030303030900061e0121c2178400820303269716e30c00060a012a9516c4008206000501010310bbdbaa9d1bd9f6ffdf099dfcfff50301b9c915b81600061b0103eae7c7cd2da6c982e90f8cedd6a30301a58814ec03020089030301a78a9cef0115dc07d905b70303008903032d00450101000100
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block60 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨19,1,false⟩],193,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_55Block59 (.nil))
      33 187 0x2030000030306000606010000000004000622011af217a2008203031fef17810082030322d116ec0082030324a216e200821e0007010103349511d60082030336c510f400820294d6b8869d76c9cef0b101f1f8bc80f36affd099a327c39aa5bb01e6aebda9e501a2f287b5fd02e1ddaabaa70801a8be158742000635010e99cdc0dd0de8bef1e90de0a78fab0dd5b28c830dcff7caaf0dcd9aa9c50dc7dfe7f10dc582c78708169507e305bc03020089030335003f0101000100
      (by decide) ⟨96, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block61 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨19,1,false⟩],181,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_55Block60 (.nil))
      35 134 0x30303030500020300000a00080e010608010770018203031cb71791008203031fc816fc0082030320f416f10082190007010103328212e900820303348611fa00824d8993979f0beebdb0fb7cbcb8fcb535ac98b5a911e48891e30501aaa01595030200890303068aded8a50283ca9db70216b307e805be0303008903034b00430101000100
      (by decide) ⟨90, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block62 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨19,1,false⟩],167,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_55Block61 (.nil))
      28 89 0x303030305000000030303030c000846010838011d89169e0400063001265e01060801073201820100070101031f8e16bd00820303030327fe15ee0082030301ddb0dcb90117f3088905ce0303008903032500350101000100
      (by decide) ⟨83, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block63 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨19,1,false⟩],83,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_55Block62 (.nil))
      27 179 0x72a01110c010c018801103901139b83b7aac914d7e7b5c78d14f7a2dff6c315b699b4d5af15d5d4df84e50515ec08a205fb25000c430103030303050000000589dffca1158893afdd01d8cad48b0ccbc6c0f70782dbe59f0fa0cf89c109d7e4ade911f5d7d28b081ba008cf05ee370013450182030305dbb4deb71686faf6c309c3dc93950fd9e894b507acfea7c10396c9b18711d9bf9f9b0dc38aa8e1081aa008ba05e50302008903033800350101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_55Block64 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,4,true⟩,⟨19,1,true⟩,⟨79,1,true⟩],549,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      46 204 0x30317b010cd0082030317e110c20e00080c0118d810a80400080c0119dc108104000826011abb0fea0400050801dd0fe3008203031ae40fe000820d00050c01bd0fbd00820500050101031bdc0faa0500050801920fa20300050801870f9f0300050801ae0f8d008203031cc30f870082030303031cde0ef400820303098081f691d709aff5f5a28309c7eff4ea990ad7cbf29b9d0aefc5f1e3b30b8fbdf198fb0b9fb9f0f3df0ba7b7f0e1910bb7b3f0bbf50bbfb1f0a9a70a26cc0edc0ad0030200896000590101000100
      (by decide) ⟨274, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block65 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨79,1,false⟩],333,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_55Block64 (.nil))
      47 97 0x2030203060000000800102401081a01141c010814010a060107380182030311f311c5008203030303139511af1100050801a511950082030314c611910b000508019c10ec0082030316dc10e000820d004c0101080a0102030200070101000100
      (by decide) ⟨166, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block66 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨79,1,false⟩],235,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_55Block65 (.nil))
      30 286 0x6b2fffdbd03da9ae7c30d898f83cf0e9df7fcaf08ecadd0bb0693c8bac104dfa7fee50286c2e8eb0bb5b784f708dcd1eefd0a03c3a9438d3800064d010bf195e2a31ba7e38bdd0dc4a6f1d1259ac9e7f117b78dcde526eddaf79f2a93fd95fb0cf9f3d2b512d2bde5ad2be78ea5a922898b8ee70ecd84e1e304ef81cba10d03d3ab42e9030200894b00084b010fe0ac84f304a4eab38d0d8a879dc1048d9dcde10cf2bab89501b6f8e6af0bf8bf9ecb3cfdcce509a29ab7990dd4e8ecb30a04c0f740da030239000b5801062c01170801060601062c0102010009060102030303060056caa6911cee8cdb47b1ebb9030685b63ad118000820010203000000005ab8b8cb1e92e8994badfdd303069edf3982030300891c00390101000100
      (by decide) ⟨117, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block67 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨19,1,false⟩],81,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_55Block63 (.cons rankEightThird13component_55Block42 (.cons rankEightThird13component_55Block41 (.cons rankEightThird13component_55Block46 (.nil)))))
      19 144 0x20303030500030700095a01020301bc853ea600820900064b0103030603000704011e7b01059e9b86db01dfb3d7c9026f9609ba049103030089020305000203051c000648018220ace295cf22bbe0c2eb0ae4a0dcc523c39fd9b90bebdff3930502c6974eb103020089000002030303060001b0fc9ecf0105ccd24b9403030089000003030203064200220101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block68 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨73,1,false⟩],75,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      37 597 0x2000604830102034efc42c4008202037c9541e5008202030189f23e9200820586c5de928105ca9a8997ff06d1c2dfa3fb238bd7a0db01aab4adacd701ee88d8b2d5058482dad6c905c7d785dcc706a1f294b9ef06ceffdbe8c306e5c6bfbfed0792d486eec107a99aeac5eb0d01b28240eb6c0006430101f2b5e2a59d439a94e0e325bdfcebaf78b7c0d3cf5adba8de9b01ec9adeada101938696cd8502a4c5cc9c8b0286e9b4a6d757cde6e29d0a01cada40b03d00075601fab4b38d8f04bfbbb9b3f14f8682b501f6d0aaf1d50580deb7bf9906c5e5bde5fb529ae3d0c70297a1e9f7a906e0fedd808105a1aff6c4ed5d8ba3a7e306e6b6fcebcf02a292a9cec50d01d69a40934f000901ea0109060102030303060025babde5fd05e88bbab331d48be3bf19b9acebaf0fdcfad4ab25d2fae8f108bde4a3e51eb3e4b8ab29e3d3e98314d7b2a1a70a91a1bdb92acdb2b5ed2087a1d1ff0d02ddf63cff4d00063e010fcb8bd7e90ccd9cd18706d1bec3c30d93ac84d30797cdf78f0499def0ad04b18ed6f101b39fd08f0dc28bd1db0ac49ccaf90a02f09e3cce3800064d011bd9e7b3df189e8ef88111a6de80c512bd8eb0c50bc5ddb989088a84fdab2bf5aa82d728b9d1c6f936dac3c5f121c2a0cfbd339eeb8a931e86c893df2fe392ceb50d039ce43ba84700065d0102030203060003030800060601054d01820397fabae391058ae5a9ed8506849ae1b1ff0187fe93cbdb0281b3cb90d503a3a5bfeccd03f49eba9ac9049cdaf7b1c704edd3f1dfc3059690aef6c10a27fb0f900af40302008948000e100102030200390101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block69 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,4,true⟩,⟨19,1,true⟩,⟨71,1,true⟩],1189,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      46 67 0x121401122e010c14010a08010a1001060601052b01820100050101035985f2a0df45a183c4911dd7a68af509f2b7aea7040baa0b900b81030200892000590101000100
      (by decide) ⟨594, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block70 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,4,true⟩,⟨19,1,true⟩,⟨71,1,true⟩],1011,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_55Block69 (.nil))
      47 37 0x30303030400140a01181c01060101080e010e0801070a01820303030305005b0101000100
      (by decide) ⟨505, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block71 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨71,1,false⟩],73,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_55Block70 (.nil))
      36 143 0x2000c01850102034cd53ff5008202030196d833dd008202030303060026c596a18d639f9f98e133b9f7f6af47d7faf3cb17f2d3d1990501b2903dec3600052901052f017282f0848f1fafdec2ab4ee9e3c08533a3b2ffb962ddb7fd930501f8e73c920302008900000203020306002b00080c0105010103010011060182010020220102030200250101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_55Block72 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨47,1,false⟩],201,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      21 298 0x2d86c3cd84f93cfd88a08fd342a4c9e6bdf10326c90816000522012eb4dabecd0fbc9e94ef025fb40cf203030089079be8d5b7010e94ed38991e000a0187010291d197fbef02a7f7b5bde502018fc90ffa1200081e012fcabfa29702ce849b90bd6fac8985bf030189ac0fd616000a019e01039302a7008224ccaeb118e4fbbb020cbed535f8030300891800063101077a01e4029f00820d80abb9f9014df80c8e0303008922cc9b8cfb010bc8f734e61e00063001075f01cd029e008231f9c4a7e710d396e2cd024a9b0c880303008905b1b2fca5010b829034ca03030089270006450106dad0e9db8705a386ecec8d04e5ee98c78f03648c0e960303008903030600030302a20294008201032900061401030302940290008200000000010400811000230101000100
      (by decide) ⟨100, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block73 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨47,1,false⟩],175,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_55Block72 (.nil))
      13 473 0x585b3dbfbd901388208f3030300890f000802e101030304eafc899b0108a8a926e50d00066901018caf80b704a6b1b5bd020297ba13f00303008914000802b40154dda4bb8701a3a0abd1ed0202838013d4110006500106001086c1b1eb850ca4e8fcd3d702319d08ce0303008907e299d4c90179e40dc603030089218b91b6eb011289fd3b883000082d0110a0badf1593eff526c3b3a70307a7b825c7120006700154c48fc1f10102d7bdc80281bc0d000a77013eacc2ed91fb29e7efdff0e90df7facad0a3032fdd08c9030300891298dea6b706889fb7bd02768a0d29000558011d8783d6950111c3c03ae10b000834012dd7cfa11efbcc8b29e5fcd903078af925ae12000601b50104e6a6fbf18f04cab39ddb850202cd82c102809114000a01b90104ea909bcabf012ea508bd030300891fceb9d123dbeb9b0210ffed3a941d0008120146d1f1ed0106efcd24fd0a00064801030303030605000579012be4dd96cfed39fa91cae6cf13a8db98f7c5032b9c08b803030089258b93cdd133daadaf9b026af50da30303008927bab783010fefbe39ef38000838010baa9a9723a096dd1bbeb99f0306b59e24e503030089030301e101da00823380b9b9b911809393930202adc6a201fc9f030300893400170101000100
      (by decide) ⟨87, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block74 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,true⟩,⟨47,1,true⟩,⟨157,1,true⟩],175,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      26 222 0x3030200070c010b73010700204b630807164d3e300a080501010e11000801a401ff020c4d211f01051a340d0c141010010e0502fb1400053201f70222084b3c14282804020101010c0502f502031400093701e30207324c4c072d0f010f020a0502e10203000002c302011800096e01056601050c019f020100000303030307000291021e0504580c0f2d3020110a050200000f494e425b691a010800000001931d0a0b190c3e2f381b150318010e3900092b01028f02273c1013160614191410200c020101011005028d020300000303008003030722002e0101000100
      (by decide) ⟨87, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block75 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨47,1,false⟩,⟨157,1,false⟩],159,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_55Block74 (.nil))
      14 188 0x15feb3bccab718baabeaf5fd0893b9a3d1ff033bf209c00303008928db96cea30dc987c4e1020194940ef90303008924b7bac7990115ff8b4193030300893e0006360122c18b951b9ee08728c783ad030ac3bb29b6030300891cafe6d7048187829d020393b016d50303008903030800030308000032000a2a010304c504010000030300800303070003030700517d0e555c0a0a0502240a030c2000091e0103e30223062231240c140b150308010c0503df02031500130101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block76 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨47,1,false⟩],139,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_55Block75 (.cons rankEightThird13component_55Block73 (.nil)))
      16 406 0xa01870108ea919f93cf0de497db99c50239dd09e0110005028c01a599fbdb01018ee60fab0a0005029a01d7fd9ec10115999842f00a000c440102feafdf9d0792a9fddf020bfcd22ac2100007018401e38a95c704c3a591ed0203e3b917f003030089029ff8b5cbd30104b2e2b702a3c12100063d01063b010801a20114e4e0b6a38906f6f5bce18302a7d1e9cb81033aa509a90303008922bff8a724d7808d0215b3ee3ff829000a01a80138dba8a2ab3b9dd283b927f492fd930309f2e328d31500062d0101b7ead5d73da3c79d0202eda215ea0f000501aa01f5f3d0ade505d799e4b9f70203d192d80296da13000a01a40102aacf9ad8bf029082a590f55ad68cb0a70302cff415a71700052c010306000303060011b1f6f4a38712afb987f5ad023acd09860303008904edd9d4b3010190fc0e9e030300890395eb8bc90115c2c63e883600084801030303a401fb00820796a09c8502b28aded70208d9c527bb180006280103f3fefff701a6d4fffd0202aec214c8030300890190d186d3eb010398f0b9028ec40303008926001d0101000100
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block77 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨47,1,false⟩],109,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_55Block76 (.nil))
      15 495 0x30320db07f0008207f0f4e3f302d0a6f6d10262a611f8030300890a989dc689010ecbda4e9826000a480118caccc527d5d2971cfaf7dd030cb5de31db12000502b90184dfb2f702a88680fd0205adbd20d20f000502e301bdae8b8fab04eff3849ab90204c7dddf02d4e91300066a010841010303060003030600129edc8ea8c513fa9ab2989706d3b3bbb2dd03358f0ac80303008911aabef08905e3bfd083020183b410cf330005410103010009019201ad02d600820693d2e29f21c3a9cbb50b96b8c3e7030ca1bd2e871a0008300101a6cad5cf04af8ffcc50204e8bb1c821000053501de888689b1019fadacd8bb0204e3d38402bbe013000c01850106c6d6b490e906fa85fea9a30235f40ab30303008903b1c383fd010185ac10ae0303008917f6bee7c70113e5d247a9030300893300074c01030c8402c8008203b79eb4cb06c6edf099020ccef32dac17000828017cb7ac9729bd8edd0204d9c41b9403030089019186ea8bc50104e7d18f02b6f220000c7c0103bda0aafce30692d3f2d2e10238ed0a96030300890b8ebbd9ff01018cd210802000052b0180bdb5ed0114f09c45df0a000a410112c3959915f4e3b31785a891030d99a22cac0303008904e7a5869f03c8f2c7b50204c3c319fc030300891597f897970104eca3ce02b081030300893b00190101000100
      (by decide) ⟨54, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block78 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,true⟩,⟨47,1,false⟩],423,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      34 362 0x3030200070180018004ae030008740108c504f6008206d9adebe30897bcffa10215d9f062861600081e01088b04f200820adacbe9ff09c2c6fed502159c8161cd160008560107c604ec0082030305a604a20c00062401000054e8b9dd4bf0abcf78c0bfa5031484a3608c140006019901058104990082060006240106e604df0082068aaf99ab0df6eb94b90213c2c35fbc160008240103030600030305fc04d2008203c3e9f0db0790a6abc902128bf15def1c00061e01030305df04cc00820ef4ad89f310efbfe4d10211d3a45d8c180006018e015aef94ff4df2ca857996c9b703119cfa5cdb030300897ccedce70188dffaad5d9896bf0310e8ad5bfb290005280103060051dcc5cbc90199d8e2ce83020ff5955b87030300892fdfd1a09d010fbed15a8003030089039bca8befef018998d9a5a501f0cef6f0f7030ef5ab59ea03030089019e8ed5d3a901fea4beb78354e1bfbd81030ea1c858a9030300895e00410101000100
      (by decide) ⟨211, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block79 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,2,false⟩,⟨47,1,false⟩],403,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 148 0x30338eb138d0600060a013be911ce0400086e013fc70fef0082030340b00f0b00070a0142b30ec60400060a0143da0e96040006220145cb0da70400050801b60cf60082030346c40ce00082030347bf0cb51300060a0148a10c850400061a0149950bc90400050801900b87008203034a930af300820d0005010103558bd8e4870156a613dc0c820303008911005b0101000100
      (by decide) ⟨201, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_55Block80 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨47,1,false⟩],359,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_55Block78 (.cons rankEightThird13component_55Block79 (.nil)))
      23 328 0x30325dd18050005080154bd05ee008206000502b20107460129d018cc008203032ca518b20c00060a01308e17fb00820303030334cf15800082030336c014a8008218001a029e01030353fb05dd008201f184fb8b06ca84d9d9021eeaba6b9e1800080188013b9205d200820bb6b3a7910fdaecc3db021dedc06aaf16000636016893f6ef0181f78385018ac2dcb7031d89dc69c314000634011cfd05c0008205ca9e8abb0de1bae4e9021caa8668fc16000634017ab3ece158b491fb7cd78c89031baa96689403030089030311e905aa00820b97c6d79909d6eff8b3021ac1bf678d2e00081e010fa105a400820dbcfeb6f510b2b09ea70219ddf766cb1600081e010ccf0599008203efd1a78d0d98cbeeaf0218d0b665ca160006240103030303060003030aac058a008211c08bc4a111de89f88b0217a1a664900303008922002b0101000100
      (by decide) ⟨179, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block81 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨47,1,false⟩],279,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_55Block80 (.nil))
      24 251 0x3030fef06dc06000530010522014dd4089200820cfd82aa9f109d86efb50222cd907a8f16000c0196010fb106a90400080c010efb05f9040005018a010601b20109280151e406f600820cd9f6aaed049dfce3cf022493a8748f1600132801cc06e6008207d9bdefa908c297d5e30224a3cf73b115000f018c0182030352f006b700820697f699af0287fcdde50224c4ca70f519000636010634010dda05ad00820600062e011fa119a50082030353b8068a008201d0eaefdf06bfa6d5f50222ecf96ea41e00082e01030303030600030322c3198900820303558205fc00820ae0f9dae50fbeaed4f70221a6fd6dac030300892a002f0101000100
      (by decide) ⟨139, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block82 : (⟨[⟨3,6,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,true⟩,⟨47,1,true⟩],1173,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      46 2794 0x27e0f7fea130a78edc9d07a2e9c4950fe980a2913194b4fb8f39dacbd98b10d6a6c183199cbd9eff09eadca0eb12b0f2fee723bda0badf2c83b798db139e999dd91be4affbd52cf0ddb7cd35b6f495c91cd1d69ac72597ecf8c30cb2cefdc1132ae813f664000604980128f7a5ccf52cd8cf94a1349ba2a2f937fccbeaa51cbf94dffb20a0bea7a727e391b5ff2bc4bafdab03cef3868707b09ccdb30ef2efdc8b12d499a3b731f2f9f58d35d4a3bcb902badeef91069c88b6bd25bae98893299c92cfbf0ddedbc5951329f213e90302008944aee7d38901a0cf8ab8cd01a7e3fedfd552d8d0a1990bf78ab0ed6897ad96b16faca1bdb91aa0f2fefd01a186ed83df4bfbbec5a35390b2ecab01afb0d5d1ef68cf8fe1c313c3e1a3871ad8d5ca8f76f8f8afd301a98ba6c18b53fff882cf5b94eca9d70689bdeb9b70d3c99eef1bc89ae0b322dd8f87bb7efdb1ecff54b7dacde101b0d7fdb3a506c1a0b6ad62e1c39bf11bfffdabc578a0a091897fb594b8912aa9e5f9d501b18fdffeb75c84b1bffb6399a5e7830e8df7a8c70194f3f1ada93fe8c2eeed15a2ebcfcf27299a13e103020089018c96dfa5ad53d180ad810195d3e2f8a95d8e83fffd01a8cdea9ea170888ba5f501b28aedf19d79c58ef8f15da29fbcdb24dcc0c4af66dfa38fd72e99c497ab79d9aab5cf4193cbbda3018396ae88cb4ad0cf909f01b2c7c0a7b77a81e1af8b08f6a3beb30183bee582871bf0aae4ab0196b8eca7ff25adaeb7a7019ff5effafb0183d380bee54b8da1c6b9018d908491e154caa599b501a08a8bb7d967c4acbfad01a9c78f8ad57181b092a954dec0d6931c98e1dde75e9bc4a98f25d5e5b0e309b2f5f4cd0183fbb7b8a167d8c7fc8b2728d413d404920008049b01069cecd8b101cd9dbded34ece5fce5309d96e2a10fd5fbdaff0b86acc0bb01e78e8bb339d6a5e4ef22c899e09b1df8cac5d714d9ac90cf1089dcf68b2c81a8e2e927b1d9c8a51e92bb939d19c2ebf8d935bab7e5b730eae8caf310a3cdc3d11327d613c464000708b501b6bfc0e6d514f2efc9c93f80cae7b15487b8b6a506d69dd4e91bdd8ba3dd45eae6c1c55af1d490b965b58af7f37abbf8c6e701a4c9d3e4cf02fd82c7c36c9fa6d2870181a694a0fb01abb3efbee309e79ea1d779f3de86af018efacbd5a302b4e8878b17bbd5d5ff0180ddf9e0c30195e4e7afb7099f83e19f1ea5f1b09328e9a897cd3df095e6c167fdf184a97d84ded39d2fd3c3f1e144dab1c0d56ee88cdebd0183eefaadb1018eb2b194eb01a3b99ee3df16f3bb95c72bfaa8e4bb36bddfcbf54bc4cd9ae956888482a32726ec13bc0302008938e1ebefd90dbdf587dd6fac95bbe544889ed3e9248adacffd01b19cf1ec815ad5849c892fb18db48d19df92808f01a6f1a99c9350a9bbcc9b2585c4e49f058880e0b301929a97fcb73bd2aaacbf10aeb3c4c301948feca4fb68ebf5bcff12a487ed87019fb69f898b7fb8db859f5494e49da301b68384d1ab018adf8de9af758d92b5b149e99bcdb501abd7bc81bd0180b3c599c160b68195d535928aadd9019780aae1e16bdcb3f9e5568ab8c5e72ae6c1ddeb018cd4e291f361b0eba9f74bdeeff5f920baf98dfd0ae8fdd9ff27269613b003a8000603ab01030301b491adb2c733caa5dbc301ac95beadbb2bceb6d6b7019c9de0a3a31bd6d8cc9f0194a1f19e9713dae9c79331edcfdbd16e939c84cd29f1e0d6c56697acffc119fa82ccad569fcef5a911fe93c7a14ea3dff09d01a6ffbcade526b8b4d6e1019f83cda8d91ebcc5d1d5018f8bef9ec10ec4e7c7bd0187908099b506c8f8c2b124dbded6ef6181aaffeb1cdfefd1e35985bbfadf0ce891c7cb498dddf0c704eca2c2bf4191eeebbb5fa4d4fff9019bcaa1a8f557a8e5faed0193ceb2a3e901b1e198b8a7319a90e1a34facf6f5e12724ca1392030200891aab98c1bf2aea80e0c30cd4f3c6cb1d93dbe5cf05e9e1899116a8c9a89537a699e69d08d2a4ada11bf9cff0b52cb8b88fb90ea3aaf5c11ee29394c507b898b88717f780d78b38f4d195930aa0dbdc973289bed7d903b5c99edd2b9eac9a9f1324a5138f0302008918e8a1bb952fab89ddc11cf89a869933bb82a8c53edcb6b9db15e6dec08703b3eee8df19f6d78b8b0bd3dffee72296c8a1930fe3d8c9eb26a6c0ec9731c7f4fdad08d29d83d935d7edc8b10ce295cedd1883c9dff32ec6b2829f39e7e693b5132489138903a5000601db0171b4f8fca943dddfcaed01a7eff7cbf57a98de9ab955a5aa878d27ce90d5d1018be0a8d6d95e898fa59d479dc2ccbf19c6a99b837dd8c19c8b5081a7eacf2b8df3d7a301bcf7a589e761c8f2a6ef33f1d8f5b301b2afa0d0eb0184d8879faf29a9d4bcb701bb9385eefb01969fd1dbcf68c8b8aa930d9a85c79b019f83b6f9df018897eaa1815ac0d0efc501bed2e8f0cd0190fbcfbf916c889babe53eb181faa901a2c399fbb174ec80c9f55e80b3f19730a99abfdb0194bbb2c0e366e4998fa74ff8ccb6c922a1b3858d0bb5e6acaf2723c9138103020089030301bcb1f1a3af16e5c281cb4cb0c89e8367968bac9f2cdfe8c3ab47c5abd1c77d90b1edff0197f5f4fc9b458fddaba95ff5a0b9c50195c0a6d5fd01b0a5e9e49975efc6fba50190d58a89c105ee9df5f920d3e1849516fda7eb9d31e2eaf9b967adf195f1018293b4a48d47dd91bb9962c2d4c9b501988ddae5ed01b2f39df489608d86a3977af2c9b1b301b0bdcfcdeb0af1a0ac870190eceff39301abd2b381af20ebc6ede73bd189fc8301a99ce4db9103d0b5b9ad399bbbd5e55480fee481019ae7938f1c80aaa1ab0189cc8580b927239f12fc0302008929abc2e18724a8f289eb1aa3d0dbb315a180849732f4cbccc92df1faf5ad23ecd9c6f51eea88efd905dcf5bbcd5aa4e4b136feeb9df931fc9ac6dd0fa5fea78f0aa3adcff31e8ca1bb3bc5a3b29f18ef8792d113ecb6bbb531c08283e71322e812f8030200890ce6f3a9fb358ce4c38f03eded95b72c93deaecb1fec80c395079cc4eca916f2faaed13f98ebc7e50580ee85c92da6df9edd3cfd94e18524add98a991885fb9ee340abecb7f70f8cf58a9f37b2e6a3b32b8b88b7fd12bbcce1910693eef5db1322b912ed0302008977d3ade09170ded3bff562f59effbd5c80c4dfa139b981be9532c4a79df924daf2ddc11de698bda51aabebad9713b7918cfb05cddcccc301c1deebc0a7019f97a89f9b0198a2cdfeff018ab999bec70183c4bf9eab22e2cfdba31bedf5bb870e84c0facf078fe6dab301a7ce8ccda701a0d9b2ad8b0192effdecd3018bfba3ccb70188c0f6bca90181cc9c9c8d73e2e7dbd56cee8dbbb94aa6ca9aad43b1effa9135c8bbb9d92ed3e199bd2b99b489af24a4d9e99316bba5a8db0fc6cb88bf0c8c9df8b10597c3d89501dd96c88727229f12eb030200895fbbe38b971ab6d3dad354a3c5d9cb0f9eb6a9873df38af6b301bce58ca5ef32daedc4e701b1cceef4a3018f8aa79c814a8597ebbd0183f289eab53eecfab9f16dc1cf879d28bcbfd6d962a9b1d5d11da4a2a58d2ab09eddd501a9a2a08d911f9881ac89019e8a82dbc508e7c6c8f10187d9c7f8ad01c1c6b9f7a57cc1aac6e159fee2eebf14f9d3bdfb4ee6c5bcf309e1b68caf38b68ad9db01b7a88c89972d9deda88f01ac8feed7cb0189cda6ffa944c897cee57eb589cddd39affa9d9916edb2c4f70195dfb3f4b3739cec9c9127219e12e6030200893fd7dbfcad20dfcec5f925ed92a59106f584eedd18f7edb9c33cfdbecf8f428b82aea72392f4f7f30eb5eeffef32bbc095bb37c983f4d318d0f6be9f2ad3df89850bdbd1d2d110e995b1e934eee6c7b503f3f0c69b27f9c1dbe739fcaaa6cd1320a112c703020089099900590101000100
      (by decide) ⟨586, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block83 : (⟨[⟨3,6,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,true⟩,⟨47,1,true⟩],993,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_55Block82 (.nil))
      47 2673 0x1a5e5f2c531d8de98f90192becee5e12fd2b88095018eb282b4992bc5ebcecd018cabdc9bb529bfc5b5e9018ba8c98f8328bcb2a9b70189a2a2f69f26b68c90d3018595d6c4d722a9bfdf8b01838fb0abf320a399c6a778eff1afff1683dacab376e9cb979b13fdb4b1cf72dcfee5d30ff0e8808770d6d8ccef0deac1e7a36fd3c5c0bd0ce7aedaf16dcd9fa7d90ae188c28d69c0d2f69106d4bc90c567baacddad04ce95f7e166b799d0fb03cb82ebaf64b0f3b89701c4dcd2cb63ade0abe541c9c69962aacd9fb3273bd515d8030200890185eff6f8c90dedf3b88d47eda8ff9564ed83e2d960e9ebb0ad7de9c693f122e79db6f93fe6f89abd03e5f6ba9f20e5d19de35ae586e4eb77e4e1c8af73e1c996830190e1a3f9c735defb9ccf52ded6809329d5b285cb46d58ce98f0180d4c2b09708d2beefdb04cfa6bdaf21cf81a0f35bceb6e7fb78ce91cbbf3ccd8feba159cceacee50193cca095ed1bca9cd5b117c784a38534c6df86c96ec694cdd1018bc5efb1954fc4edd0f76cc4c8b4bb11c29fd7c32ec1fabb870187c2d6fee90fc0d3bead68c1b0828f273add15c703a00006680112bf92fca70abee7f08b2cd2ffffd324d2d4f3b720d2bfada918d294a18d08d1be88d55192fcb90ae4a9e7ad02e3fedb9124f896ead91cf7ebdebd18f7d698af10f7ab8c9376d4f3db2b8b988fbf278b82c9b11f8ad7bd951b8ac1f7871339d815b96200066a0113f4d0df9b09d681f3af27f997cbd71ddac8dfeb18cba1a9f50eacd2be892ccfe896b122b199aac521f8c2bfa917d9f3d3bd039cd5fbe52bdebabff926cf938a831cb0c49e9707f3a6c6bf30b58b8ad32ba5e3d4dd218794e8f11bf7edb2fb1338ae15a90302008968000501010368a0bff5bb588df1a38737e8d3fe9f27d685abeb7293efc7e76281a0f5b341dc83d0cb31c9b4fe9729c08dd4fd19adbf82c90194a39595e1018490c6c3ad33b3bda7a923a0eed4f502fbd1b08d018e83f695d9479a9ccc813787cdf9cd16e2b0d4e506cfe282b1518dcc9ead40fafdcbf920d5e0a79110c391d4dd08b9eaabc30193c28f918f739cf1eca7638aa399f312ad99fdef029acbabbb7d90a1bed36cfdd2ec9f64f4abc38554e1dcf0d134bcbfcbe924a9f0f9b51ca0c9d09b0c8dfafde70484d3d4cd2735ea158f01cd000703ac0103439ad8d6bd32e3ceaad111f5b9d2f901beafa78d4d99e5e7f13ce2dbbc851bf4c6e4ad0bbdbcb8c15299acb0cb41e2a284df20f48dad8710bd83819b5c98b9c1ff4be1af96932af39abebb1abc9092cf7096d3e4e75fdfc9b8fb3ef1b4e1a32ebaaab5b77a95e0f69b69ded6caaf48f0c1f2d738b9b7c6eb7f95a7bef56ede9d93894df088bbb13db8fe8fc5018994b4d0a978ddaaa4bd57ef95cce547b88ba0f9018e93fb99837ddcf0ed975ceedc95bf4cb7d1e9d3019393c1e1dd0182dcb7b5f12bc9bd91fb2733d414f8030200890ae0a2a887019cb7e897837ee1b1f4fb6ff696e3f725de8f8ee316f2f3fddf0199df9edbd7018af483cad3339d85c29124b1eab18d06dbb48f850198b2f9fe814e9af2a8ed3fafd797e921d9a0f5e112ee85e4dd018496cbf6a575abb0e5a157d4fac39948e9dfb295019f94b8dd810190a99dcbfd72d2e7a9f563e7cc98f10c90ce90af019de893ffab018091dddda371a6c2cc9f278ebaf78b18a39fe687019b8fcac3ff018ca4afb2fb34cdb1aab925e29699b5088bdff7ad0199e3a5e6a9428ca7dde733a18ccce37c8cefc4a12732ce14e203a5000601d40103ba87b1e516c7a185993ce1d4ac814feeedffb50dfce5d4b92189ffa7ed47a4b2ced55ab1cca289139e94e5e326abaeb9974cc5e1dfff5fd2fbb3b31de0f388b730ee8cdbeb5788c082d36a95d9d68732e6afcddf45f3c9a1936c8dfcc7fb7f9b969baf3da98df0b350b6a7c3e776d0daeacf0189ddf4be8342cabd81dd55d7d6d5917bf289fbf9018effa3cfad4d8d9ba4b1609ab4f7e50186b4e89ecd0199c281f28152aecab5db65bbe4898f018bd697aff7019ee3b183ab57cff9c7856add939ab923c9dbde9327328814db01ce000601d20122c2abc5b303fec7e8e733c2a3efcf14fec0938305dccea4dd1dbebca89116dcc6cef92ebeb4d2ad02b6e5c3b11a98d3c6e513b6ddedcd2b98cbf1811bf6da82db33d8c8868f2cf6d2acf70eb2eed0ab35b6cec28516f2eae5b907d0f8f79313318914cf0302008927fcb5eec921e993cfa515c2cf90dd0fafacf1b90ca5dbe1e70692b9c2c330b7a9a7fb2aa48788d70bc3dbeca305b0b9ccff2fd5a9b2b729c287939326b8b683c120a593e49d13fecfa5d50debad86b10ae1dbf6df04ceb9d7bb01c4e8c7e91330ba14c801cc000603ad0149b5b294b31cc9c193df68dcaddab73bf0bcd9e301bfd69ebf7abeb3e5eb20e6d1e4c30199e5afabef0183afb6ebc556c3c5eaf101a2d6b2b1c975eac1b0f53bb9daf5d10ecde9f4fd5ae0d6bbd52df4e5bb8151b8f1d1e924cd80d19570dfed97ed43f3fc979909c395dbf50182c1f3a3a128ea91a1f901a1e8eee9a5018bb2f6a8fb5ec785a8a704efa3a6ff7dee80eeab43bd9ab38716d1a9b2b362e495f98b35f8a4f8b71fc2acb88d0198c189ffb93ee9a7fe9111fdb6fdbd01a1b28d859374c69c84bf5e90a3c495272fac14b7030200891c82c4fdd14b8eae93b502ca8aaafd31d5f3c0e176b58b99d501a5c0f4afb95cfcd0c781018c88b9dce501a3ceaea7d72bfea1a9bb018a95f3d58312c5e6d6e757a4feafdb0186b0e7c5bf3decc3dd876cf8acf2eb65ae94d3e30194b9fde9c74bf5da818f7b81c396f31984e4dbe74890cdf1cb01a6a8a09d932ed8939ef7469e87e9e975a9f0ffcd2ce5cd97955bf1b6acf901a0d0ce85ed2980c187d101879893b3990fc886b4fd278dfaffef5699e495d30dd5c0ad9b3ce1a9c2ff54a79e8df10183b387a3d5019af8fbeec7272e9814b003020089030350a3a5dab90187dfddbdbd4cb7b8bfc50183f3f0a2c944dfde89dd7c9c95ece140f3f0eee978b0a8d1ed01948ec4c3af21a9e7e2b30190a2d7a8bb1dbdfac7bf0188cafcf2d315e6a091d70184df8fd7df11fab2f6e371c3edd19b01a980a5b49f6dd880b6a701a594b899ab6680a680bf019dbcdde3c36294b8e5cb0199d0f0c8cf0b8df7f69142caafd99507a28adb9d3edec2bea101a9ebc4e9b53786e888b901a5ffd7cec1339afaedc54ef996df870186b5cec28b4b8da9c4930182c9e1a797019ea7fd98d92bc3a0b7dd47a1bca99f272ce11495030200892ee7c2f4d71b96a1d6fb2d938aa3c319c1e985e70fd998b6f935a7a2a19d0e84dfe5e533d2e9d0890adbeec3bd30a9f8ade10987b5f2a92ed5bfdccd24ecef8ddf119bcdf0832398b6bccb0fc7959eef05dec4d0812baccebaa521c3fdebb7132c89148a0302008958d9a2a8834ed9f581ef3adb9ab5c730dbed8fb301abd495f8cf01a1d4e8d2bb018dd68e86930183d6e0dfff289cc4b8f51e9d9792e10a9ebcc6b91f8fa0a57b97b889c171988ae3ad5d99b09785539a82f0f174989482d96a98e6dcc5569a8c909d4c9adeea891a9dfcaba5109ecf859101a994ffe0e9019f95d2bad543dbb693cb39dc88edb725ddaea18f1bde80fafb0196d6a9e497018cd6fcbe8378d8a1f1db6ed8f4cbc7139ed8a4bd099faafea901a295dbda81019896aeb3ed3cdc928ce332dce4e6cf018497d3e7c5272bb314810302008907c6005b0101000100
      (by decide) ⟨496, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block84 : (⟨[⟨3,6,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,true⟩,⟨47,1,true⟩],823,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_55Block83 (.nil))
      47 2119 0x46b2fdd58f4b9ba5d2ab54ebf5cce359d49dc9ff71dde5bc8b76c68db9a706cdcac3df0bb5f2c0fb0dea86bfc912d2aebce51ca2feb79d218ba6b4b93994eea6c53dfd96a3e147cde69e994cb68e9bb516a1ab84bd1b89d381d924daa2fc9129c2caf9ad41cc92ebb946b4bae8d550858ae38d54edb2e0a957a1c6def75c89eedc9365dabed6cb6ac2e6d3e709839bd5f30debc3d38f17bc93cdc71ca4bbcae31ed8cfc9b123c0f7c6cd2d91c7c18531f9efbea134ae83bcef3996abba8b3bcabfb8d927589817ef01c8000601ce010199d3c0ad1881f6b88145d2bca7a95cbadf9efd5489d3b9a16af1f6b0f51e8881e49d34f0a4dbf1038798f9db19efbbf1af47c081e0d75ea8a4d8ab55f798f2cf6cdfbbeaa31ff5c79dcb36ddea959f06e2a3ecb71dcac6e48b4b9b8cd3b36283afcb8759d2a3e5ab70bac6dcff23d0d290a73ab8f587fb08cfe9a5e51fb88c9db94d88d28ce163f0f584b55bbfe99ed972a88c96ad25be97c9d53ca6bac1a90abdaedf9321a5d1d6e74ef697c68f65debabde333f5aedbcd4addd1d3a118f4c5f18b2756a617e40302008901cc000501010339fff586fb1ad6b392c75af4afe1df3bcaededab1deca4dfa77db3e3a2f33ee0dfba8b1fb79dc5d74f9afce7bd2ff1baf389708fb7c2a150e5f5cded3387acbfe913ddeacbb553fbe79acd34d2a5a69979d18ca8c15aa7cab48d1bd4c6cba57b9c858ef15dbdbc80ed3e93fa8cb97eb1f6dbd15f88b4e79d0ffb93d1836fc2d294cf30efceabe711c68cb7b372d8c3e1af53af81ecfb14dbfe849374a3bcc7df25969bb1c505ecd9bd91468ad68ca926e19497f556c4f3b9db379bb1c5a766ff90e78d2750fc17ae01c9000601ce01198999f7fd3cdecffe9102c4c4eeb92699faf4cd578091f7b17ad5c7fdc540bbbceded6490f2f48175fbcdf78b188c8ce19f5fb6f8edc701c7b7d7db32adcedabf568384e0d31be8f9d0fb3fbeafd78f2cd6c7bda750abfdc3bb1691f2b3e339e7a8b9f76acdbfbcdb0cddfea6ef5488eab39777dea0b9ab088484a0b52bd9baa6c97384a6b2f11594e59d8545fafc9fe969d0b2a5fd2fb6a796a5538bdd9cb964f6b89fc30786f789d74eb1e395ff7287999c9302acfd839d2682b389b137ed8e8cbb274dd8178f01c8000703b701031aa0f9dbeb08fbdf8dbf1287a0c0e76285f2bb23e5af9ba512c094ccf91bcbd680a10aa6bbb1f50b98a3ca9925c8ffcbed02fecaaf951dafa6b0e914dcd989d303b7bebba70cc2ffeecf26f3dbf0a31ea18ec98d0cfbf3fae104a9a6d3cb134ace16ff0302008968998cfdb722ddd9d4bd0248d216de03030089030369c39bbeaf44d590f8cb0182d7889d835de8fdd79f2da0d5aaab08b2cae4c746b4c288ff21c6b7c39b52feb8b8a92e90adf2c56c92a596fd47a49ad19916dbf2a4a579cbf48ec12fefdf82f90b81d4bd9525f4f2ac9d0186e7e6b93f88df8af11a9ad4c58d71b0b8c8994cc2ae82b502e698f6ed65d69ae1890fb08fa69772a09190b328c3fc84eb03d5f1bf875aebd5c29335fdcafcaf73ffc2a0e74f91b7db830180c9b8d0915bdbae8aad11ff98fee574ef9ae9811ec98fae8f0181b99198ab2b9385ddb92746a716cb0302008926a6c0b89d1ecbded2a90f969b86c107bbb9a0cd1abd9cc3d312e2badddf03acf791f729b0bdd88302ead4dabf28ee9ba0cb19b8d7d4e311ddf5eeef24dfd991f51d84f7ac810dcfb3e09905f4d1faa518f6b59dab119bd3b7b7249db6dabd1344fa16bb03b0000601d2010392f38bd113a0e5988d0592dbfd8515a0ce89c11da7c78fdf2db5b99c9b1fa7b08193018bb4d9cf23a781e3fb058b86bcb725a6ead5af078aefadeb0f91e8b4891f9fdac0c51191d1a5bd219fc3b1f929a6bcb8970b8ac190d31391ba96f11343ae16a90302008910c686eecf0ac9fc99932da1b6e69b27a5ac90df0cffbeea810783b494c529daeee1cd23dee48c9105f2aee0e52ec5f483a922cdded8b11cd1d482f502abe6dc972affabfedb1f8796d3e3198b8bfea72db4eecfc927b8e3fa8d0d92f6d3af1342c116a001cc000601d20132a7eebcff2489b885db07cccb9793018896ddefef40fecddbbb32e097a49716a3aab5cf0884f3feab75d8e2d90181bfebbbb56582fecced56e4c895c90fccb8819501ae81c9f173d9ddeba965bba7b4852cf9f6be8d1edbc086e9029ed398a10182e8e5f0fd3bd0d5dcc92db29fa5a510f5b2b6dd02d6fbffb9018ab0a9f3e77c91f3bcc35fd586cdfb51b6d096d70a9ec082a3018ae8d2daff6eabe5ecb7608dafb59358fe9499c14adfdde29d2ea2f0f3d52084babcb118f59fa0df0ad6e8e9bb03c7cdcde9273ff6168203020089030307a1adc3ad2dd1ccc4f91a9991b09110bcf3e5dd23d583a6c319f8e5dc8f06c0aac7a72cf0c9c8f32caff2a0ef22d3d4d6bb0f9b99c1d305befbf79f18d78bb8850efaededd12bceefa4e921f2d1dab504fea4cf9b2baec3d0e70eba96c5cd133ec015f4030200890ac6dbd28b0ecddedadf16dbe4ec871ae2e7f4db04cd99f18508d49cf9d910e2a38b8114e9a693d5298cb5bef92d93b8c7cd04ef9fc8f508f6a2d1c92392f3ddf32799f6e6c72fa7fcf7ef02fce0f0c31d99b1fced21a0b585c10b8ae781eb133dcf15eb030200894b90aacae72cabd6bce301819095e0db62abc1d2d75ae284ccc33bfdb0bebf0190e1efe2b771fd9bd4b362caf1cdb143e69dbfad069cf5a3a579e688d5a1729ccbcf8d53b7f7c18915eecfa5810189b7e2d6fd0191bfffd2c572dbabc4c1359283a8b916adaf9ab50ee3f294a10182ad85c69d44e3ddaa9525ff899c9116ccdf958f018a95f2c78b4ccccaab832de7f69cff269eb996eb07b9e588e75c9ea4acdf3db9d09edb2e87a697d90fa2d289d5648791adcd45a2bd9fc935f09398c7178bbf8ac307d99583c1273ce015e00302008904f4005b0101000100
      (by decide) ⟨411, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block85 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,true⟩,⟨47,1,false⟩],655,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_55Block84 (.nil))
      46 1314 0x53c982ed01c8fbf8cf02039db32e9a0303008904efe8afbb01cff88fe945a885a3030394e62e9127000519018db5fcd704ec9499dd05e188f8df03038b9e2ddc030300890280f782eb0287bcf6b9020385b92dcb2800061b0104beecc48d03cfefe0ef05bb91dfa50302f3e12d8f150006280173e8be8b02bdf8f0f90381a981f30302e1a02cc5030300893b9986b90102d8c02c9e030324000506b801aaa1bd8d109188cfe129ded6f58936c5be87dd0aa280e9811788e7fbd530d6b6a0fd3dbd9db3d10dddf0befb1ac4d7d1cf3492a5f6f740f98d89cb14d5cfeaef21bcb6fdc33b8a85a2eb47f0ecb5bf22c58ec2d72fabf5d5ab48f9c3fad355e0ab8da729bcedeecb36a3d5819f4ff1a3a6c75cd88ab99b2cf8ddc4c539dfc4d79953ad92fcc16093fa8f9533f0bcf0b940d7a4838d5aa4f2a8b5678bd9bb8937acacc6b3449393d9875de0e1feaf6ac7c991833ae89c9cad47cf83af8117efd6baab276ee819a50302008936f4d6e7b351f6a5cadf1ae2dac9b735e4a9ace34fd5cad5bf6ad799b8eb33c3ceb7c34ec59d9aef25bad0a8c540bc9f8bf109a8d48ac924aaa2edf53e9bc496d1599d92f9fd2289c7f8d53d8b96dc8102c6c3aae91dc8928e9553cbafd4ed01b695f0991ba7b798f536a985fca16caca3c2f91a9789dea55ea3a5b3fb0c8e8bcfa74291a995ff5d92f7f9ab09edb0da8724eeffbdb35af29d848b08dd839fb74ce99ef58d67eaedd8b930d7a2d7914bd8f1babd22cea4c8933dcff3abbf14c5a6b995276da91998039300056801cbebb4bb1dbcb3e3cf0886d0e1f721f799918b1cc9e0b0d511eeeeefe92184c5de9116a9d49da505aed6c9891f9f9ef89d09e9bbf6c523da84a5d91eaccbc5a313d1da84b722e7b0f2df188cbfb1f312df86d1bd08849590d102d6dcb09b136bc9198f63000602b60158d894d6b536f18fcca9638de4e49141a6dfda85088ea5d3c95691fff5bd12c3f5e1a560c7d083994fd48dbe932ded88b4875a89ddcbef38a2d8c1e36ef4fde7a74d8df8dd9b09bfeec98357c3c8eaf73dcbff8dcf1be4fa83c34881cf9bab269aca919f5cecefb6e33b85eaacd767a2bfc4bf45bbbabab334c7f7f5ad12e0f2eba13efdc883891d96c2f8fd53e8e89ec13281e394b55e9eb8ac9d3cb7b3a2912bc3f0dd8b09dcebd2ff35f9c0eae71492bbe0db039ef99bd551a2d3bdc940af90f8c327689918f10302008919c9f3d2e51d94a7e6d124a9908ea902b6e2e695049bfcf08b07e6b183f70efb99abcf12c5cdbfbb24b9d2a2d702c7a4fac309dc8da29b0da6c1b6870f8bdbbffd12d68fd3e919eaf7fbc11db5ac8fad1f9ac699a322e4faad8f24ca94b7851366c918e902b0000801d0012ba2e5938347eccfd0ef0cdeffa4c729a8e9e2b343f8d8efcf60c2c3adbb25b4f3819341feddbeff50a3d2ddf56cedbd9be131dfecefb94ea9d7ada568f9c6bac111a28bd0ad4ab5e0cc8566ffcb89f1268488cbd942cdf389c507c0a2dd9d248a8d9b893ed9fca8a55ba3e6e691209696b9e93ce080f7d54b84f696cb67cee0d4b72cc190a88f498afae5fb63dae9f3970c83af898345978484db61e0eec2c77085e3e1bd18aea8f7a951c1fdf3816e8be8b0ed088fb8a7e324d9a2e5cf32fe9884c5275fd918b40302008901cc00050101030ceedda1e915c0b4cdc526e3e3a4fd06feffecd90ba7ebc2c713f9c2eea3259cf1c5db05b88e8db7089a88848310ebdfafdf228f8e879702aaaacef306d396a4e10fa4edd0bd20c89ca7f563b8efd1058ca4c5bf0dddfbf19b1286e7c7891358eb17f30302008968000601012a2c0103030200290101000100
      (by decide) ⟨327, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block86 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,true⟩,⟨47,1,false⟩],503,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_55Block85 (.nil))
      44 397 0x30303031eb51eac00820a000602fc0133f884bf010594f033fb0a000501e701f3a0dba503edb3efb701a4bbfabd0304fcb933ee1400051901b29ae3c304e5f1c18101ccd0c0ab0304e0c232ff140005019c0181d685bd0382e9e5ff0180f8ccd50304cf8532db0303008918000508010003020005350105a286fcd701e0d7d49d4af2c6df030493d631b0140008180101c8b2d1c101e0968beb0203f49b30bb100008740103c2c7e3ab019697f6b902a3d0eab30303dc8f2ff4030300897394ccbf26b1c4950203d7c02fe00303008902dfdd8885759f82d7048ef8af9d0303cd852fd60303008904e9d9e9e103c6c6cdcb039095c4990303bd9c2f9b03030089019adbead70187e2a0bd0203b4f42eec030300890303030309a0d6faf1099aa2b6ad098db9ada5098784e8e1198ea4c0bf1987effbfb18fb86f2f318f4d2aeaf18d4cbd7db18ce97939718c1ae8a8f18baf9c5cb08ada5a9a908a6f0e4e5089a87dbdd0893d39799189af2eef71894beaab30886ea8e9113018bbe1ae603020089030301df00550101000100
      (by decide) ⟨251, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block87 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,true⟩,⟨47,1,false⟩],369,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_55Block86 (.nil))
      43 326 0x1ea8b9e9db0a8dbdf8c90201ddc73db51000081701030306000bb3a6c4e90101f7aa3ccd0f00061801030308e5c8acb316c0cad8910202999b3bc31200065e0152b590e75098c9ed0208c9fd3b9d0303008902f181b6cf03bdcfb78502b5eccfb703089ae73ad327000619016be1838b01c9f9bbf943a8bed30307e0b739e71300074e010311f5f0c3a131a098e18b0202e0da38ce11000615017b9dcad5019dc4aac7020789ab38ad0f0009019601820303050079f4b6bf01dcea9bf549ce89a70306d6e137bd1800061b010381adc0b902b780de93029e9cbdb10306c0eb378f03030089030351aed3c91b8fc6c3020683fb36982900051901f2d7a9d103d0f1c19b02dafada890305f18c35df1400061401b7d28501b498c3d70205defe35c3030300890199a3888d01f7e7c4ef0297a983e50305cdb9358c030300892b00530101000100
      (by decide) ⟨184, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_55Block88 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨47,1,false⟩],243,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_55Block81 (.cons rankEightThird13component_55Block87 (.nil)))
      19 221 0x550018203035cbb40cd00820abd98ebf5010186ab3fd60303008918000801a6010b9ad9faf701019cf53f900b00061c01030300000000178d92b9d907d9dbbdf30201cbc13df516001c01bd010a33010fec089600820600084f0145e30a8000820bedeeb2c50fedaaf2970220f4ca01809317000e4e01488009bc00820ac09bfed309b9e1daf10221c0ad7ed7030300891a00082c0103030603000524014ac508ef008210cab8b4eb0bbd95ecf902228a8e7ce516000c240103034bee08bd00820cd6e0acf11090a69afb0222dacd7bb7030300891c001d0101000100
      (by decide) ⟨121, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block89 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨47,1,false⟩],195,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_55Block88 (.nil))
      20 217 0x62901169415ab0082039e9f99810cfdbb94ab0211d4e10192af170012290118e1159e00820fd697e193059cdda0b10212b6cc0191d1030300891b000e01990126f814cf00820591c0978701db95b2ad021796e6018db717000e41010f8d099a0400060c0103030fac0985008208000a2f0136830eaf00820faaf2a7e11181d6eecb021c9cdb0187e1030300891b000a330103030603000729013cab0ca70082030303f6b0a9d28b011e8ae00184f11500122b0103033e820bfd00820ca39ceb95048bdef987021eacfd0184aa030300891d00250101000100
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block90 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨47,1,false⟩],83,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_55Block77 (.nil))
      13 224 0x30302000a5e0102efad28c9008203030ad205e9008202a28586c90107e48137821a00085d0101c9fc9dbf02bf8fcf950204df9227fd0303008914000a01b0011dc4c2c3af1da9e1fac5020da9b924d710000e01840116c50beb0082030345ac09fb0082069690e7b1010b9ee2519d19000a410125dfeacd1ca8ffef1996dca5030bb9a733d20303008902f9c08fe77deadacd0205a9ef239d030300890190b7a89ca301049a85ae02e288030300893b00082d0121b598d4df0b91ddc6f5020b93dd22c603030089030306001800060601030306000303060700140101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block91 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨47,1,false⟩],49,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_55Block90 (.cons rankEightThird13component_55Block89 (.nil)))
      20 186 0x601010b0199010d2601030340ed3cde00820303789427bd00820303639cfd1af2008219000e01ab010a8ef3c4cf1785cfa1c511c299bb970303fc923ab21500083d0102f7e70ae30082028cf5caa9810394b1cfb8ab0201fe809e0390ac1b000e610105b6b397f901038380019c980c0006270103030200074301820303060000000389e185fb03b3f6f3a9020ecff40194d318000a200106a1a0f39509a6d1a9f70aa8b6e6ed030fd0e80193f0030300891a00250101000100
      (by decide) ⟨24, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block92 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨43,1,false⟩],257,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      23 295 0x4a6e6ecfb8304cf9bfafda101c589a8ff8b0365fd0ebc17000a028901619da4e743848acd5bcbaaef030aa5ee34d01200073f010901ed0104a802f1008278fac382c528a8ebd69701a0cae7bcdd0341af0bf203030089089fcdce9f47b9f79db50209da8333ec2f000c3a01048302eb008243a2d6919f61cf9cb6b520c589bce7033f850be10303008921aefebdcd0b8fd4e9ef0209ade933a32e000c2f013af9c4dbc32d89d6acc1023dda0bd7030300894599cb95f91788c3dcd3020994b632f4230006240106590103ce02e6008246c4f5835ce0f9816494faab0308e4b432dd030300891c0005370188d6a7d6d5bb0182f28d9cf1e92bd0d9defba303439b0cd9030300891c000606010604010600030302ea02d2008200000000030310002b0101000100
      (by decide) ⟨128, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block93 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨43,1,false⟩],199,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_55Block92 (.nil))
      17 545 0xddbacfdc4f510d8dd8880a70230ee099c0303008957a1f2a71d8ba68d2ca8e0af0310b4fd3cc0270008400126c7c4af0ced96e51482e3f70307d591289b12000601870103910294008209b1df81dee51484bcd8b4f717cadbf5a6fd0302c9cce70287db20000a01810108ddf38cb5e109aafe9fedcb022e8a08fa030300897beac9ade929a3c38fa30de196afe10368a40dbd0303008913efcd8dcb28fcf38699020fbdbe3ae03d00083a012bc3abb31e9fc09119e8f1db0306ebc527871200063a0113fcab8391910fcefcef95db059aa9cfdcc90302a690a702808d1a000a01a6011bdbaba4e3099eb98ca102019cf610d71000081f0106ffc4b7b2eb02aac1bd90f963c0bf85d30301968f10b11700064701060010eb81eaeab713c6d8a0fabd0228d108cc0303008928808efd2ffaadff559db6d5030dd3b038b22900063e01259bfbd50cb3fec713efdbed0306848c25be030300890303029501fd00821cbcc38f88c71cf7a8e7f2ed13aed6e9b3cf030283b0a001f5ea38000631010a019f010281f7d69cbd0125d208b5030300893b9880bf58fcd29540a3ef87030cd2d8379a21000818010182d6e9871481c5d8ad0205cb9e24d9030300891400055a01abbfeff5ad07f087a6a78f0201f0a39201f0d11300062401063a0107ff039300825b82c8e140fb96cb5af38499030c85a636fc18000618011bf5f29928e489b30dcc83910305a98524c5030300890000000003030303061f00200101000100
      (by decide) ⟨99, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block94 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨43,1,false⟩],175,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_55Block93 (.nil))
      13 422 0x3030f9db8c2c9016d9c0ed10303008925e8d3feeb0ccdc6d4f902109b943fe520000a46011683f2d326e8def12cb582fb0309f7c62ab303030089099d8ec9cb0df2ccab990fb9e0f6b30302b1ba142a00050293013da0a5bbf10103ab94c70296870d000a7d015398bdbc9b1bddbf948902029b8c14c603030089030306000303060005d1bba4e1cd013281092600050290012de4acef31f18da555efd6b70310e6b33de012000a01bb0105d195aeb709dfcacfbd0208ddc8298610000801e00103c6dcb58cbd06cc82c5d9bf0202f7b7b1028d9714000a47010cd7beb482b3049d94e6d6910231be09af0303008924c3b3cbcb758ff5bd992785a794b30370800e8c0303008935e1d8859134a2f6d8db0210d08f3db73d000c660137dad28ec92ab5f7fdc33dec8bf0c10308bbc328eb1500061d010b9de6b2c30ec894a3c10aa1eabfeb0302ebffe2028be4030300891b00062a01089c94c58f016fd90df90303008907d7b4b49d02c7e6e6df0210caa73ce71e000a2c010303028783d4f501089aee28b50d00061501030327d69befa70102e182ff028986030300891300150101000100
      (by decide) ⟨87, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block95 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨43,1,false⟩],151,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_55Block94 (.nil))
      14 434 0x30302000a02bf0125d005d8008269beb68fc72394e7afed0bdca2bacf0365e70fd00303008958b4a9c4c51dbc8dec97020f8eb0448e2e000c02ba0108e002f600823895aca8dd12dcb9b89f069ee8bdb5030adde92da31b00083b0101d389feeb05fae788f901fea2add303039fb517d8030300890c8580f6ed9f0481d5d2a4b50881faffcee70303fdc4f702a8f333000626010801d60127bc059f008239bcb5fb58b3b9a962db8fe3030fa09942ec030300891c000601b40104f4b2aee301d1bbbaa128efd8b68b030b83fb2cb71500083b010df5ffa5eb04d1ffe1f90caef288d303038f9f16e9030300890ad0b698f7a10abcd5edcd8b0ab68b89e9d90303fcb59602a3b133000b5801e2eab0ea9302cdb681ec916f9280cedb0302ef9416a3030300891a000604010600030328e904d800821b8ce4df9728b4b9b3dd026bec0e18000514014aa39eabb55dbb9291e70210819540f110000a5401030307d802d1008211eea0a0cd0d8aeda0ef020ab2ac2b9018000632010ebfa2c38b0a9eef9fd90e9decc7f30302cad515c00303008928d6abb5ef02c7a9a7afa50203bef4f9029aeb030300893000170101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_55Block96 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨43,1,false⟩],115,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_55Block95 (.nil))
      15 413 0x30303033f8409c2008203030c0009018801db048b00822d8bce92f70f83efb0fd24be88baff0309d1b332ab030300891e00053f018da3e1830184b6cb8105e0cba2ab0303e3eb1da5030300890ff1a9caadfd108ed5abb9ff0ae48097e8d50303e087ad02ca8e32000626010a01cf01459e08a700820bc6ef879b03ecfaad89020b92a44ac816000c410109c803ec008207b6c7e38302bceda1810209e4f431c81600081f010afcd98e810988d6e3ab08b7abaab90303d9dfd102c58417000c2f0105c2a4d5f30ea486fad102538d10dd030300890583e8c7892483d1c483020caaff48f523000c3b0102ebdffd810ca18bd8ab020aacd930bc1000081f010f9dd9b5ab0ff2e5a4b9108f93f4930303dee1c602bdea17000a390103030200060401060003031cd2b69c9f09c69289b5025ef41085030300895980dd8dcd1dd5c9d9ef020e8ba345f527000a4d0129adf2a51dc382b729a8b9bd030bf7c82ebd030300890eb2b8989b0fcf84f08910839eb8830303b8eb18fb0303008904daf8aab3b701c8fdb8e6bd02048195a102b0e2030300894700190101000100
      (by decide) ⟨57, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block97 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,true⟩,⟨43,1,false⟩],693,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 334 0x30301a0da90d4ad04c5d8ded0cf03c9faf6dfe5030986ab50d4030300891e938bedaf0108e9d4508c290007019b019b8ef8c5f5039a83c3fac70188d6c1a8ed0308c28b4faa030300890284b6c9e48b02ea83daec9978d6c8f9b30308b3b54f810303008906a5879fd701bac8e0ef9d0208a29e4ee54700051c01e4c394998f06a69acfe78506bc8d8eabd703088ed54eb00303008905c8eba6c2bd06a1b8cdc3ff028b92ef96d5030881824e880303008969ae83bbc90181cb96ede30207f1824ded480008200102aafdf594db0388ddf2b98905cd8792a2830307adb44cc718000a610120b3bdc3fd01d6ceb299bf0206e9f44afa0303008904e39acbcc8701cbde9999ad02f6afe5a88f0306e3c94aef0303008911fdd9a9b30106dda54ad8030300890db3c9beb504eded9fa3a70483fd8de8ad0306d0fc4acc030300895b000901010301005b0101000100
      (by decide) ⟨346, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block98 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,true⟩,⟨43,1,false⟩],541,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_55Block97 (.nil))
      47 425 0x3b884aba2f502dca185d1c702bdd5a3e18d030fcbb15cab0303008954fb86a28b01e890f58e9903e5808d8ab3030f92885bea33000502a801c3ad98a5010edafe5b80030300895585ced9bb01a898a1eae9020eb3a35ac21f0008200104c6bcfadec101c294a8f4eb0297d896afd9030dcfb359b5180008190131e9bcece701a5b08b8fcd020ce8a057e111000801800102bf8fca9e8d02ceddddd5cf02d3f7e492e5030c999c56e0030300891fbeb5d2d901a3dd80abb3020c8a8b56bb0303008901d0daf4d4c302ac94bcfa816486e9d3ab030be7e556aa4800055f0183b1a3c6c70396ecc499ed0187ceec88cf030bb3f355c0030300896f9596ccc174d2d5cf8b020b98d454ea2b000678010303018aba86a6e501d0a7b590b7020adc9754861400055e01cd9e90db01a4ec9deac9020acbca53d50303008904b6afaad49d05a99affd79f01e388fff2b5030aafb053c50303008940c998d5e115c3889ccb0796adb499030a908152e5030300891eb0b2a2ed5e978190af0209fd8452c603030089030301a7dcbe8cbb02b9a3a392a968b6b6b0e30309c38451da030300897a005b0101000100
      (by decide) ⟨270, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block99 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,true⟩,⟨43,1,false⟩],433,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_55Block98 (.nil))
      31 369 0x303059104f90600067c017bb1d29758de898d7ce5898f0317dca566c11200065a0124950daf00821fde93bbb32ba7acca910eb7e498db0311c7e366851b000a660104ecfcfb8101cefefeab21a2a5e0b90311c0b465ae15000847016083bde94fced7d379dff8d10315f2e864bc120006710104f704d300820600062b01259b0cab00822ac7bec4af0e97ea96e525bac9bdf70311f1d763e81b0010018a0126960bd6008211fcd4a19f26dc97c1b52dd1adf6e70311e6d362911b00083a010ab5975f9ec2bd4fad83ef0313a5ba61a903030089030326bc0b9f00822c83fc8f830ed6d4858125cfc28dab0311fbbc60f732000a250126e80afe008214fefe82bb27dcfae1e92dfca4aca30311dfa560931b00085801030303030600030327850ad800823088db849520b1c6dcc72bc392ffed0311b2d55f992300062d0111c9c1c0d90110f7885e8c030300890485eccfe4e302efc09eb0e102bdb1b8ca8b0310a6f95df5030300892b003b0101000100
      (by decide) ⟨216, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block100 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨43,1,false⟩],333,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_55Block99 (.nil))
      33 331 0x702ad01a69d8493018cdf81b1020e988e73a60303008913000a02bc0148e4e5e2a1449388b2ab020eb4a572a810000a69011999d088d7010effa271ad0b0008540159db88bc8b0185e8dad9890235f911f40cb01200071c01a58bb89a8f61d992de8520c8b0f4d7030fa7e0708e1500061e0102aaf9eebcdd02f9eca8ccdf028985fa8b95030fdbc46f170005018a010701bc018203030600018a8fc9d7ff018da09ed2d5021084f66ddf17000635017be9f7dd0188beadff5d8cfd85031defcb6cf3030300890386c5d1998502969aa1c2f70384e4988bbd0310c9e56be52f000616013cc0a2afb177ebdebefb0210d3836ba01000061d013bd48bc9a902c4ee8081a3039da1a6e9a10310e19c6a9a030300891b00082b010303229d0eef008226d28dd5ad1d9facf7cf2abd8ab3c503118c8f68d6030300890000000003030303062a003e0101000100
      (by decide) ⟨166, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block101 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨43,1,false⟩],83,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_55Block96 (.nil))
      17 306 0x53001820100084a0101fdf51cbc0082030301d4e510b300820196c5e7cebb0101a7b1a7038aab1e000c7601278a86efc30d83acfac1020ec88c26ad10000b76010501f701078c05cd008209def6f3d5039fd2a6c70205f1fa38b916000834010ddcc2b1bb04c9c0e5e90cac87dfa303039eba24ea03030089379ad98bc701caaadcebed0202c783e902f2952c000c019f0126878ea3f338cbc48791020c98c4248f030300891400070a010b01830113f2acf2f506d0e4a6a7029af6e28d0303a0d251df1500061d01030302afedf58d1bebc280af09a3ebaae50307cbcd36ab1700083b010af4e28e8b098684b8d908b6bac6f30303c2ba2290030300890791c4e7a3af02b0c1cd8be50a8bd2d0b3f70302ffcbd102e4a903030089370008110103030303060003030609001a0101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block102 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨43,1,false⟩],45,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_55Block101 (.cons rankEightThird13component_55Block100 (.nil)))
      30 235 0x80801060191010303019ca70185fc0082030302defd63eb008203030490c840ea0082029de9a8faef049cb1c6f2a50392d7def5b70304c8d00182bc35000737018cbce99d9d03bcfac7c5bf0194a8ed97950305e4b80181861800061801458be8a38901b0edd1c2c30206c1c60180901200061b0105fad5fba301fe9cd3e10b9cdefaeb0306f59f7fd615000b62018201000a060103030303060008a9b4f58108cec5fb8308daf6a7d9030b96a479b31b00061601039b9dc2bd018989ebbf020bd3b178d11000061b0107d4c18c930ef3ac82d111a8a4ffbb030ce9957687030300891900390101000100
      (by decide) ⟨22, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block103 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨41,2,true⟩],223,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      46 535 0x1b9da68ccf13d5c5c7e506c79797f70306ff9527eb0303008916b4b7a5db1287f5fae90682d1fea30306e7da272d00054b011ec587a3dd1faec9bddf1fd1dfc6b50306d1a127a815000502b8018db8a1891bc6d9e7c313e3ac90e10306addd26fd14000501fd01bbfdca9f16abc69ff507b997b5a7030692db26be030300891bb7f29ac11eaa97e5ab14d9ebbad90305ed8d26a92d00051901a0d785a309e09d81e118b7d0dd8b0305bebb25c714000502c601f7abfff11f94d5dcbb0ab1c79ee903059eb5258e0303008914d5f4d5e706f1fc9ccd02a5fedeef030580c124d8030300890ea6f1a5950fae89a5a70fdb91a5ad0304edcc24a3030300890794edd1df17c996a2b507eddce0e70304dbd324920303008928def9de96ad24caf2deebcf2399c5df88850304c69523df03030089108bd7daea990d929aff9ef30204b9e923bf0303008945b6dfb8b3e317929fe891a107dbb5a2db8b0304a2be23af0303008901b1000501010348889993c6b94bfec283b79319aa968192b10303c8d921d00303008913e1a1b698851890cbfdffd70203afee21b50303008951d0ed90a8b352948681ae911bb1acd5e4db0303969d20da4b0006180108a2e48ca7a302e0f6d9b7e10202f6961ff803030089030312b2edbdfdd10690f9e9ff9b0202e5c91fd5030300890593e3fcd6e70102d7f71fb3030300891dd2f09297cb1ef3aa9bc0d90211b6079005a1030300895500590101000100
      (by decide) ⟨111, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_55Block104 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨41,2,true⟩],43,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_55Block103 (.nil))
      44 586 0x41a4d08eb715e1c5afbd27a5deeeb3034bf810a909dd1a0008049f010303018dcd339600821ae2c9d2bd13c1fc89df1bd89b8ab5032283ef3b9a1e000501ce018fdf86870cfbd8c5cd04a99dc1ef03208fce3ad014000501e701d1ddf0f318889182910882db80db031eada439c214000502b201f1bf91f509d0bfdba7039aeac98d031cdefe381300054b0117f6d8bda112c8d6adab06989ce4b90318d5c737fc15000502fc01c4d6e68f1b83e3fec50981a1aa970315a3d834e60303008919ddf0bafb1395deacc910fdd8a7e30313dcf133fe2d000502b101a696c6e90dd8c0b0c319dfdcc2810312cbc83213000501ff010303030306000fcb92928d0fe4e9c9cf1ab994f585030fde8630df0303008907b19386d70d86e9f0bd0ef8dc93df030ef7b630b5030300890ee5bd9f851a8edbbc9708da9ebedd030deada2fbe4d00054b01fe86b1db1896f3ed891d9f98abc3030d80d62ecd030300890aa5aca6a703b78ee28d0192afcbaf030ca0b92e850303008910aec3d3f51ad1ddcde713bcadb2ed030bb7a62d9e0303008908c4d99f8b02ec9ddfd90bc5988e93030af6d02cbc030300891cfde49ced09d4cc89cf18b3e0b585030a9ee02c9c030300892cbda8cf15a6b0ea851ca4acd5970309cda02b8601900005190186db90b112ce81f3db10e5e494e90309a7e82aea0303008918d8dcdedd089dc9ca9f02df98c3b5030983f12ab20303008909e0cad8e718b7dffa8d0892cad3af0308b7982a960303008911e4aac2ab1b8eaac7f90984e3c2d30307c38528fb030300896300550101000100
      (by decide) ⟨21, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block105 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,6,true⟩,⟨19,1,false⟩],111,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      23 213 0x30302f189d8cd04a4c8b6ef04e0b2d6a50341f508b30495030300897ceaefc102ce95eecb023c9c088b048f2c0006100133bac2da8f0130df07ca0a00073c01e1d6a5a7c70287ffbef4fd022aed07b11000051501db84f5cbc902e2a4cdc6a30228a4079f10000610015db5f1bf970123b407840a00063901206d01030301f0c6a3af01f6b4baad022ac4079c03f90303008903030480d1a1e709c5b7a0bd039792b5bf03239306e203f0030300890b99bea7d103ddea8d9b019fa3af89031ff306c803ea030300890103008151001f0101000100
      (by decide) ⟨55, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block106 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,6,true⟩,⟨19,1,false⟩],91,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_55Block105 (.nil))
      37 406 0x6c6c898d5ece30297c2ddc7a4a10201c4018e7e1400097001cfcac9019ac3c30786cbc9030186fc0acf11000702970103060003e4f4eb07f4dc8102d1c9ab0378e20aa9140007018a01e9b4a6b702afefc3cd0259b409c804bf10001002bf01188dcaacb483830884c3b9bc818102019b01827903030089180006060103030500030304acdbfbcee10794fca0dfcb02b1d48af5990352ec099a1d00065c0186acbef534828eeaa7024ce609880303008937efcebc870299bc96b9cd0248b008ee220006170101a7d7e1eab301c6dfc4d081023da108c0110006370104b4d483d7db08c384f0e4e909f2bfeabec30335ee08a403030089019cfbb2e3d534a990f6c707bac5d1bcad0332d108903100062401728d89a8ab02f1b9b7f899022cc107f10303008969caefcfc5012ac507e0030300890303038c82e6eba103f1dab3b18b0225b207c10303008936b3e2a0df04bcb2edabe505e987f184e70324a007bc0303008945a7e2d19301239407b2030300892bacfaa5ff0180ddce8e952af4c4da870320e907ad04b0030300897c00470101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block107 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,6,true⟩,⟨19,1,false⟩],83,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_55Block106 (.nil))
      43 245 0x303030305000382ad9707d3eee50999d9ff0301aca70bd40303008907b8bdf30990c9d906af88b70301a2a20bb6030300890199929d03dccba307f1f8e9030199960ba84400084901060005fdbaa308d29de902f0dfa3030189870a1300055301098fd59f03859cb50181dee70375d00ae61100051801b2bc829507e3f3de87099f86a7ad0365bb0a9813000e26013ce2d6abd70141fb099503030089328be292f9013e8108ff030300891c000901010353ced7a08b012cb308a203030089030374c8de98fd01289a0892030300895a94bcd4e90123f007f30303008908b8d9aeab0121ac07d804d8030300893d00530101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block108 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,6,true⟩,⟨19,1,false⟩,⟨79,1,false⟩],97,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      44 443 0x291d4c907aea6cb098d97a10301c28f0cb0030300890ae0c4bd9903caec94b30254b80c9025000b03920182030306000788a5b70980c1c509d3a09f0301a3880be40303008904bbbcbd04e8848301cdac8103019ab30bd62d000501c4018cf5f508acdcaf02e49ee5030184c20bbb110005180198d5a1a301889cb5e10780bec4cb0372a70ae81300051301b2eecc8f03b5c1e2e50269fb0ad30e00051301a8c783a502a6b99aef0263ef0ab40e000616014dfefbc8a901e9e3f8dce30254c309fe10000801b70105fec584fcff04d4a3cbe3d506f0a582eac70345ee09c6170006240102a3eef7b5f161a4fd91fb023db409a2030300891cda88aaaf013ad9098e1e0006740101e694a09ee302d6d7aacaa10233cb08e8030300890581b980c69d01d5e8aaecdf47a2e3cef503328208e30303008953bdb5d9b90130c108d70303008907e9a0acfebb098cf1a2bce906a3eeaac8a3032da508d2030300890febe6ad8f06f6a498f38505dff6eeadd70328b508b2030300890303030302a0b0e5c69904be83dd86b308fb92eae0910323d20887030300891abcfbb9dd32b0f4e59f10e5d1ccb503229307fe04f00303008901ab00550101000100
      (by decide) ⟨48, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block109 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,6,true⟩,⟨19,1,false⟩],81,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_55Block107 (.nil))
      20 403 0x3030303050001dac08f8148eadaab019da198d9030484f61499030300890cacea8d01898cc8cf01b2d792e50303e6e813e53200053201a395b09702c0ad859d02f4dfcc9f0303cbc213cc1400054901d3e1bba302fb9bdea10388af94cb0303b29c139d1400051801e3b1b6a54be5e7b7019e9fc7dd03039b951386130005019901b0fca9d13afee39b0198d2c6a90302e0f212db130005019801d9f8adbf73a88f9526b885870302b0b311d30303008924f78aab0191a5a8d902bab2adb303029a9711b02a002001e20104a481aef788d901b6d5e4fd82f30204cd01f601b7030300891900050191018e96f59301df85a1d102d4a7d5db030394f612b21400054701c4d8fe8f41c8aa8515edb8d70302fed112861200051801debbf0d902fee4c5b37fcc97910302eaa811f10303008902d5cbe99502fbe9edc77ecdf9ed0302b6fb11c8030300890103008133000c45010ac08883e9f1a90cc7b1d3c3fbe30203d201e101af03030089030305000303050002c3ebda8d02f5f4bdef7cd1bfa50302a09210f40303008939001d0101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block110 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,6,true⟩,⟨19,1,false⟩,⟨73,1,false⟩],83,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      23 252 0x303030306006992d798d30131f90db810000b01e501820303060002e4e6bb07ca81f105ecf0bf0301c5eb0ccf1700054201c183c107e8e0f305f790950301badf0cbf1100051601e9d8a908f6a7eb09cfed810301b0bb0ca10303008906aae7df08e1acfd069fa9c30301a78c0c92270005530199a59704b1fca104e4eecf03018fb40bf61100051701b3f7dfe53bfd9ff703bdc4a3fd037bda0ba00303008901b687819902e19f9f930272d60b8a0303008902b4ceedd301ffe6bea9026c890aea03030089030303a5e4b701a7a9d085025bbc0ab10303008905c6b3cb8b01ece6c3d904bafbc2c30356e80aa80581030300896a002b0101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block111 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,6,true⟩,⟨19,1,false⟩],75,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_55Block109 (.cons rankEightThird13component_55Block108 (.nil)))
      25 345 0x3abbeaf07e1c9ed02cb98cf030281b90d1100064f01b7c0f10790a083098395890301dca50cf511000c02ac0102c996ae8d01f2dab4cf02daeedc85030684ad17961500054801a5c4c6ef01e6e9e7c54cf8cd97030594f116b01300051801d7ee859747fa81dd019cfbd0bf0304c6ae15b713000531018c94da8b01b3d9edf93bf3a4d30304a4b815801300053101debbfef101f9e6fa9b02dd9dc8c9030485d714e61400053101b4e2e9e502c69c98b76cdeddbd0303e99814b41300053201feb5b6b30389b7dcd102889099bb0303cf9b149c1400053101eadcb8e702d89a888d01f7dbd2cf03038dc713ee03030089028cc48ae959c1aea302a7e6afa10302d6f712dd2c0005190193d3d3bd02bb9790ff01ee85aaf50302bdf312b90303008901c4c1f5df41c0d1f5019ae8c0c70302abcd12840303008940c499c515c1b397029191869d030293bd11f40303008947002f0101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_55Block112 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,6,true⟩,⟨19,1,false⟩,⟨71,1,false⟩],99,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      45 292 0x7d298bd099992c70388b0ed0301cbb40ce512000801b701060008fe83df02ffabf507d2eeaf0301b5b70cb70303008907adc4a905e3b1a701f6bb8d0301abe60ca80303008904a2d7c501b69d9703e6a4a1030193b90c8c0303008902daea95cb73ce879906f9cf8ab3037f980bb4030300897181d79701b7f9d78d0275f40b9d0303008901a29d85bd02e7f7b5af026f8f0afe7c00073301a8e7b7b903da879aa3025e860ac40e00061e012ccfa3feb90152d80aa10303008924c1e5a2c7014dde0a89030300891c00090101035ddef8cff50137d309a00b00061e01229796bfa30132b2098e030300896afbf894d7012cfc08ed180006120103037d80a688d10127d408bf03030089030307c1ad90b50124de08a80587030300892200570101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block113 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,6,true⟩,⟨19,1,false⟩,⟨71,1,false⟩],73,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_55Block112 (.nil))
      29 440 0x2e4bd88e70380e4f88d02859fa2cf030597eb1a8817000d6801825780e7f102a6fbc2bb01e7a6e6890304f8de19140009460101cdf98b03ee989d07f7e7e703029ebb0e8e0303008907e3aa9902cbe3b307c1d6990301f58e0dd00303008906a7f9f108e0b38309c8c6890301d7ff0d870303008942000a02bf01066601718bcaf725d998fd0cc8b2ff0305dfac17cd1200050199018ca3b3bf02e3b1dbd576bb9ec7030587fd16ce130005190187f9cab3038cceb8d1038e95b2db0304e29e1694140005190180abb58902858c8ca301dc81d4810304c08215f80303008903030303060002d59cbffb01f6dcbac901d79cb8e3030483b415aa030300895ccd83af01a3ecd18502c0ca90970303baad14f94b00053101f2cce1a102daea95cb73ce87990302fdc913e11300056301ab92c79501e8d992a702d7c3d0cd0302e1dc13ba1400053101cfb5dbe701ca8fc3ed01c8adbbef0302cdae1383030300892bdae7bd0193c6c7df02bb92e2b50302b2c212f12c00053201b1a9f38302c5899bc102f6a8feab03029a94129f0303008902d5b6bcf901f6e58ef302dc9cfa9103028be3128f03030089010400813500370101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block114 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,6,true⟩,⟨19,1,false⟩,⟨67,1,false⟩],83,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      26 218 0x80e0117df0e8200820600062001054201d3b6ed05f0829308cde0b90301d7c70d9511000901b20182030306000500061c0101d8c3d103f1dbdf01a5f3f50301b6870cd612000644010303060007be9b88af0992be8ae5038694d8f7030186e40bdf1900051301e0c7ae8b01dd90f489027cf90b0d0005400101b2e19df13bcb89fb0275e00ba70e0006140101bdd590ad3f9cb08f0263d50aeb0e00051a01030bd1b3b9950c8b82d2f70890f9d0f50357d00ac80303008903edc8efb101a4c2fabb0298f4b4f90352b00aae0593030300893300310101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block115 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,6,true⟩,⟨19,1,false⟩,⟨67,1,false⟩],69,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_55Block114 (.nil))
      35 479 0x1e3d0efd502d5ebc58702fbf4b6ed0304dbc01b9a1700061e01053a018ecaa2db01df96b0e94ab290a30304eabe1aea13000a03a6010185f0eabd2cd0a3bf0298ebabd503059ec119e514000803880102fe96d3a10389adbbcb038d8ab3d903078ed8199415000501c40183e58d8b0181a1d9d92b8b9df303068ba018a61300053101b788e0f33d82f5d1029ea6f1db0305aed517a31300053101ae9bd99702eed9e89d01ff9bc7ff030586d516e7140005300191a5a89501b5b4dda73cbc9f8d0304e2b316cb1300053101c6a496d901f1df829350caabb10304c0e716941300053201feb590df02dee2a5b502fef1aca70304a29615fa1400054b01b8bec1c302f2908b810280add3cb0303d4e215c81400056001a1e887cd02bff3a2af02f4ccaba5030394ad14ab03030089038ab4d5d10288b9ecbb01dd90f4890302f6eb14832d00057501e4e0c0fb76f5c0a927d1eae30302e1a213cb030300894c8bd1d919aec5f30292b5b7910302c4e813b82900052f01aa86c1a701bdd590ad3f9cb08f0302ab8012e3030300894685d0a517acc5b70291dfb6fd03029be212d40303008901c7c099af02ccbba8a56ee98db7030286f012a50303008902b0df94d101eac881bb02d893a0a90301f79111fa030300895f00430101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block116 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,6,true⟩,⟨19,1,false⟩,⟨61,1,false⟩],83,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      32 475 0x1e68dc9ff01d1d7bdf545f2bfa70307e8a21aaf14000502a801d28e97954684dd8702a1a7beed0306d7f319bb1300054801d8fabacd02fcf9b3af0388f986a50305f29a18b2030300891f8cdba90aaef3e30188b7f6c10305c6a317f42b000502d801bdcfcb0199bceab901b891f3b303059eb917d61300056801ecf5a18779d1e0ad01adc3c5af0304f9c5179d0303008935e0be82ecfb0180d0aa97dea92af08e87f4e3031fc905a3030300890ccdcecba118fdc0828b31f18bd2d90304d7f3178103030089000001e1c0bbfd02d590debf02fbd694d5030482f016cd6300053001e8ecf6b301fda1f7b102deb19cfb0303bc9015a8030300896a99f5ef23b3a7a50190e487d703039bdb14fe2b00051801a5df94e561f586f702aaccf7bd0303848214c31300057701b8bd93c701ed92818d4f8680af0302e4e214b01300051801add99c9939f389b3029da1cdd10302c8b413d713000575018eaae49b02b9b496c968bc87c30302b7d613c60303008909ebe9d10188a1c8bb02b7b18da90302a0dd139603030089498ee2af02a2aaeba560e3ceb703028fb812e80303008902f4aecc8b02818d93f901dad7abf30301ffe012cb030300893d99a899e1018cf4f9e9cb0201eecd12a2030300890104008178003d0101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block117 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,6,true⟩,⟨19,1,false⟩,⟨61,1,false⟩],63,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_55Block116 (.nil))
      35 349 0x2e4c19bcf0380e6a9850180a28dd70303c9cd1dad17000a1e010191b0ddab30baf4b9019591a1b30303ed9c1cc114000a1d017289a7a502affeacf765aa8efd030491f81c8f13000a1e014b8e80a302a2fff5a101e5fdccab0304d3de1b8414000d01f801820303148d0de5008203efc0c504cedadb01c4f3c90301dfbd0dd51b0005019e01faa59d03fcfca304d399a50301d3970db40303008905f9848b01fdd6d907a7d1fb0301c7fb0da427000644010303060003f6b1c501a7bb9703e1aea1030194850ca70303008902e2c79aa50288bbc2e70201899e0c8f2a00051401b582998f02aaccf7bd020181ab0bec0f000614010281afc1a355e595e1026dbc0bae0e00053201030bfcc8cfcb03feedc59909c4ebaca303609f0b89030300890182e0f1e508ee84a49702fa81b6dd035abd0aee0303008903fcb7e38702f7cce3a50499b8d0a70355a00add05a8030300894b00430101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block118 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,6,true⟩,⟨19,1,false⟩,⟨59,1,false⟩],109,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      45 363 0x30317930dc0008202f8cae507d0cdff02c5c4d50301b1b80da203030089088edca302da9ee1049cfa8f030199870cc2300005018f01e8d8cc8302f28fe2e102018df10c0e000501d40102f6898ad90295cf9dab020185dc0c0f0007450101ad8fc3bd01dff7c5870271970bc70f000630010c95e7d3f50ca1e9b1970898c6c5d50363c00ba0030300896bbbd59323e99cb104ad9588cb035dc60b862a0006100154b4dcc2ad01529d0adc0a000852014ccb97edd701458a0a9a0303008901c0dfa884e90289e695e6e30242fc0a931f00062b0102abfddaadcf02b3e3c2fec5023cd209ff030300896ee792fad3028197e481f102368f09da2500061901030302b394e1b8d501ddeeb9f9a7022fdc09a913000524010351c6aadaa7012c9a098f0303008965fef6efd9019fdab2eb93022a8c098a0303008903c59fade315fadaf8a1020d94059103dd0303008942dcdde4e9169ef4cca30227bc08f305b0030300894d00570101000100
      (by decide) ⟨54, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block119 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,6,true⟩,⟨19,1,false⟩,⟨59,1,false⟩],79,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_55Block118 (.nil))
      38 500 0x2a6848d956281af8702aad184ed0304aefc1bbe030300891a00080101070e0182030313cf0dd0008209000c03c60102eeb0cff97a909ad301add8ae9103088a961ae8030300891bf3d5f30293a1e79101e0de9cfb0306f4f419f22c000603880106b201f700820303060001c2b7e6ff40e7f7d5019acaf7e70305deac18a71e00057c01e98ad5ad01fdabecaf01d9b6f4850305b59618891400051801c2dbf9f140f3fdfb029fccc9e903058f8217cf1300051901bbbe92e701c3bd80ed01c691faef0304ec9e17b314000562018abdeb8b02b88fee9901ed82f4d3030494aa16fd14000502810189af95e5038d8afcb70184aea9bd0303cb9715d61400051901ab90f4a901e8d8cc8301d2c5e9a10303a9d515ac0303008902d8a2dfe372e0f5a126a0a78b0303919514ef2b00051901ddd2b2b102d3ec85fb02fb9fa1e90302f0ee14dc1400052f01dc93f6cf49b1a7c518bb8d970302d3c51481030300895d88a8dd02a8fe82df02ecfacbb50302c29f13f02a0005310191b4d49701b5b9ebfd01c1bbc99f0302aac213bf030300897af6c7c902b2f88d8301eba5d4a1030298d213910303008901deda8fed02d499a58f01f6b0dca5030288b612f30303008963d6eba7219cf98d029584f2ef0301f6d912c90303008913948ed5d90101ebe512a10303008903037100490101000100
      (by decide) ⟨39, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_55Block120 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,6,true⟩,⟨19,1,false⟩],55,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_55Block117 (.cons rankEightThird13component_55Block115 (.cons rankEightThird13component_55Block113 (.cons rankEightThird13component_55Block111 (.cons rankEightThird13component_55Block110 (.cons rankEightThird13component_55Block119 (.nil)))))))
      36 463 0x28dced2b702e3eae5fd76cea1ff03028fd41fa316000b1e01cee4c9a902f9c7b8a37ded92e103039bd01dec13000a390102ab88d68d01e8d5eccf02d7c2c4850303d9ff1cff1500081a010887e4fb09ab81b109e1b5c3030aacd71ccb12001202f001079481eb05daf0bd08c6dac70307add218da030300893298b3eb10ddbbf9028fc589930306c3eb188d0303008952d5b39902a5c2b0f301e6e98af10305cb9a17a3410005190184f6ccb101dbfabedb02d3a48a890304f69d16a61400052e01d1bef5fd70bfd1ff25bff0d50304d1c215ed0303008928b8f9a70dbdd38d0189bcebcf0304b09e15d22900057801e7ca9b930381e9a8f10180cde2fb030491b2159d0303008976ded39502b1c5bbc702efe7dead0303f5a415842c00052f018b9ffaa102b8b0c8cb689098990303ae9e14d4030300893d89b2ef14ade6a5018be29cd70302f38f13be0303008901bb8ed29b3eafc6890199e2e7a30302d88413984200051701c7b7a1a96d92b5e324b0e7a10302c49d12e11200051701dcc6ca937497c3b126dd96bb0302aa8f12d00303008902b58c818d678480af01a7a9d085030292b611ff03030089038897edb70182dda4bd2bc9e1bf030284b811ef030300894600450101000100
      (by decide) ⟨27, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block121 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨13,6,true⟩,⟨19,1,false⟩],75,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      36 798 0xea98be1bb04c3edcaa5448dcad90fa6a2da990ba6c2dacd01c1a4c3b7058ce0f3b30af29f8afd0db5fdf09506f2bf8bb103d0dfd8ff0cd7fda2fb09b69df0c90d11a905bf03d60302008900004d000501bd01099abdefcf0388e9fac5030ddc03d802a5110006019a0111ec818acd05000a01e00101da80d7d705000501db0104e0b2d6a505000501d60107e6e4d4f30809b5039602960302008910000a01f40104a9cbc5d304a6dae3af04a5a2b29d0508cd0387029316000502a6011104e20102030303050001b2998d97011ca2068003c403030089000002030c91aa95a30485e3b1e10239ec06fa03b103032d000501e5010312ca8febdb0698dacec91ed19ceff303299406b203a60303008902031ae390edcb23f6a6e9b504adc4e5890192faaea913b9a6a5fd1cccbca1e721d0b28ce32ae3c888cd058e8287850b9ae684a10ea19882ef14adfc808b17b4adfed90d1ca005bf0391030200890dfa8c849705acd6bdb905a48496cd04def1dfed04d69fb9810d9b82d8f30d818be4af04b3d69dd104ab83f6e50cefe796d70a19e705a5038d030200897aa4c7ed06fef785c30192a4fea7088ef9cc9f02a2a7c58308a6fa82d908d6faefcd0edbcdada308eefba6870ef3cde3dd0a16d80591038701de000601f7010383c8a7b18101cfe8a3faff01edf4a29fdb59888fb4db77948dd9b702c9808fb4951dd88591c901efc486eca7028dd085918359f081db810a129d04dd02fd3f000601f70102eac78f94f9069383acc4e70394ece6b7a30890e5b892e30592cef2859f08bb8b8fb58d098fd6bdf9e102e983dabcaf079efed6fc9709b9fc959c8b78abf3bee50393a9b1ded904a0e890eed30d0f8804b702f603020089068bb7f0f7c704fdbfcbf6b902e1cf81f49d04fea8ddd5bd02e2b893d3a101d4bfeed29304fedda6c4ff03f0e581c3f105ddbf8295c901d4f4b7c1d504cfc6dd94bb46fc92c0c703c1ceb893ad0d0dd604a602f103020089030301d5b9f4808903bba3cff8b703c380919db33ceda4f9b344c9e69eaf02aab3c296dd02c1c98685d163bbebb29f6b98acd79b02d18288cfc90a0bbe048302ea03020089020301f700450101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block122 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,6,true⟩,⟨19,1,false⟩,⟨47,1,false⟩],109,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      45 548 0x1fd1d3d3018fc3c19101b4e9bafb03068acc1a9b140005018f01b6aa88e73ce3adcd01999edf8f03059c9f19df130005190199cccfc901e2ecbfe301d0ccbac10304c0b618a41400052f019a91b99d02e881889f7880adb5030496ac17f5030300896dcfabbf01a9c2deb538c0f4e70303f7cc17b12a00054701d1d3a78570c6b7d701aabfe2bd0303cf84179b03030089628ecabb20da98e90294eed2e30303aa9e16b62a00052f0185e6de8101b1cac4cb3b98ec99030394c216a31300054701e0a6c7c375b7c2c12792c0eb0302f6de15ec030300890180ecb7bd02b4f4dcff01ebf9eef50302e0a615b8030300893aefd0d113cff09b018bc2f5a90302cbf7159742000501f601e2a7c6f3768d97d102b1aaa7db0302b5d71412000646018bf689ed0183fcd8cf01b0fcc2e50302a7ff14ba0303008945dfd2fb02a19b90e902eaaefae3030295b314ac0303008970a5e4b68901aab4f1b2830202849313e7410005600187b0dff2b702cc81a8b5fd0481e2c986ff0301fc9d13d9030300890df5aee78b0101f4cf13c0030300894baa8ea591198e84e1db08afaca0c90301e4b213b3030300890590a4c2ed8d0593a1d1d6af0594a0d6cee50301cbe712eb5b00062001030304f6c7c8aaeb01d297edb8f902b581d7b5930301b3dd128b1a00073401a6c3b1a3b901ddde94a9930201a6bf11da0303008902d7fcfadda704e9bfab8c8d03c99ffa8fef03019ec411d0030300890303010400813700570101000100
      (by decide) ⟨54, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block123 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨13,6,true⟩,⟨19,1,false⟩,⟨47,1,false⟩],49,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_55Block122 (.nil))
      35 351 0x833010abaa7d3d3ff0d8c979f8ed5024be62084110006160153b1e090993d85a9adb30201c0b01ee5100006019c0106060108080105018c018203030beb0baf0700050801aa0ba0008203030dfa0b980082030311a30aef00820303030301d297edb8f901a5d29fa0d3023bf40ab803030089030316a1dcb9930137bf0a9c030300890e8bdbd68d04d99ec7af0234ec0a960303008913fb99d5bf0efbcaf1950210c205e10482030300894dabd8a5bd4c8899b0ff0231c709fc05e677001401c5012401b50101aba9d7cd02c38992af6bd8b0e5030a929c1e85140005310180b2f8af01afe3f88502c4c79d970308d6ec1d8103030089029eb7cd975fbd99dd02a9e4fddf0307d2ee1be50303008901ebcbd3ab02d8bf90f902fce5d093030799ec1b9e0303008925adaab10cb9e3bb018990f1890306e6931afc03030089209dacc50294daaed701e19bdfbd0306b6a01abb030300897800230101000100
      (by decide) ⟨24, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block124 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,6,true⟩,⟨19,1,false⟩,⟨43,1,false⟩],159,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      46 459 0x1cde3bff944cbead3019bec9e910303818916b514000502df01d4e5c09d02d0f2b59f01f5a3e1d50302eae81692030300892bfee1b70193d2c5dd02bb96e1df0302d2be15e02c0005180180bce2a901dabcc68348e9c2810302c3c315120005570102ebecab9f79a48eb501adb4aa870302af9a15a2030300897fb0d4a2f52abaf1b6a702029cac14da2800052b019ca482afcb01b48c80e59903cf90e6c1b3030293d814cc0303008930d9b3fdcf01028bb014b12600056d0193dda0ecdd04d0e7d4d89f01c5cd9c9db50301f9d114a40303008919ecf6a1a901e4ef858ee34ca581daa10301dee213d9310008530104cd98a4f3ef01c4b2e1d1a502b0b5a8e7f70301c4b912f4180006330101decde1fce54a99f5fef70201b5fd12c10303008904dc80c791bb01c9aaed85e904b9f9a6c4a30301ada412b72d000801810147f7d8a59d73b3ccafdf0201949411d21000076901d09fd6ea8503b5aaec8cd705c6f9c2ac9d03018bd111b1030300890182ffa5c0df04eda6e3d1f503eff5e28ee7030186d511980303008958b3aea58301e0e4a69281020183e711890303008973b2f5919104f4c98cabdb01d1c3848ec9037eb411810303008903030303010400816e00590101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block125 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨13,6,true⟩,⟨19,1,false⟩,⟨43,1,false⟩],45,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_55Block124 (.nil))
      29 401 0xec98eeeb332c8f1e19127db9ca99b03119d05f904921800057a01eac7ad8ce978ed8f84a328a4afd6e10333d80aa705fc16000802d4010303229b1fb3008203037dd80ec5008201eeedddab02d9cabef902fd948a930308adf61d87030300890383b2ccef038b8c8ee5038dd4cfb70307efcc1cbc3e00053101aadbf0bd01bdf1cadf01c4a3be950307b78c1c991400054901cc8eef8102f8d5c4eb7dc796f9030782df1bd51300051901c9caadf702cd9484bd01f484a6df0306d3821bb41400054a01d0c8cddb02cfbe8f896fea85830305dab31af51300051901a19ebff501e5b2bac701d1b98e8d0304f68519b214000548018fa2cef902e4b1ba9301fbe3b8d10304c88719800303008901a69aadd337b3b9f1029cb788bb0304a6b818b9030300896da494c101a9b4ac8b38bc8ed90303fa8e18a24300051901ef82aeff0384a6da95038bb2e8c70303d1f117b81400051901c2c3bbed01f0bee3ef01d592c6c50303ba9317a4030300890288bb97c701dd91ad8d02d3d6aeef030399cc16eb030300893100370101000100
      (by decide) ⟨22, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block126 (hcut01 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩],53,4⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨13,4,true⟩,⟨19,1,false⟩],33,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_55Block102 (.cons rankEightThird13component_55Block91 (.cons hcut01 (.cons rankEightThird13component_55Block71 (.cons rankEightThird13component_55Block68 (.cons rankEightThird13component_55Block67 (.cons rankEightThird13component_55Block66 (.cons rankEightThird13component_55Block104 (.nil)))))))))
      33 211 0x1c8cc91bc8701cc95a6ac9a01d6f0e4fcd3018e8891d8b10191d1a6c8c405178602e401ad25000a3501082f0101c78491f5bc36c9e2e9e702a0f4de97aa01f0e1a3e8e360a6f4dd8e050dab029b019703030089030305000303052e00150c010a0a01086f01020301989a42f8008202030303060e00075301179e94b8f70fffada88901c1df86ad0cf588c5cd28ecee92f121ce87828320cad08bef19abe8fb810fd88a8f990aee9ad9a508b9a2feab03cfb3c8b7019abbedbd0d02eb8144c6030200890000020302030652003e0101000100
      (by decide) ⟨16, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_55Block127 (hcut01 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩],53,4⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨13,4,false⟩,⟨19,1,false⟩],33,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons (rankEightThird13component_55Block126 hcut01) (.cons rankEightThird13component_55Block125 (.cons rankEightThird13component_55Block123 (.cons rankEightThird13component_55Block120 (.cons rankEightThird13component_55Block121 (.nil))))))
      22 141 0x65a0108d38bf701209703b801ca030300890fef9af20118f3039a01c71a000665010203030303030f9ac1ed9101099802a101b10187030300890000001b00187b010b59011bcec9adad1ccdbff7fb1fcaa3d7e509c4bffda90ac3b6c7f7050184d606fd02c40303008925000a2c010a040102030200171e010305000303050600140101050401030303000400
      (by decide) ⟨16, rfl⟩ (by decide +kernel)
end

theorem rankEightThird13component_55_closed (hcut01 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩],53,4⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨13,4,false⟩,⟨19,1,false⟩],33,4⟩ : Box).ClosedBelow (10 ^ 21) :=
  (rankEightThird13component_55Block127 hcut01)

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
  change (rawFangClosedBelow [(3, 3, false), (7, 1, true), (13, 4, true), (19, 1, false)] 53 4 (10 ^ 21)) → rawFangClosedBelow [(3, 3, false), (7, 1, false), (13, 4, false), (19, 1, false)] 33 4 (10 ^ 21)
  intro hcuts
  have hcut01 := box_closedBelow_iff_raw.mpr hcuts
  exact box_closedBelow_iff_raw.mp (rankEightThird13component_55_closed hcut01)
