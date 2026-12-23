import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
  private theorem rankEightThirdlatecomponent_103Block0 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨41,2,true⟩],85,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 726 0x58ee1f0bd0b9b9f82c52dead7abdf030cc4f922ef15000c0196010a93a08f0143c807a6090008019e0107e5ade18f03abb897ab018ebdb2b90304e08815f315000610011bf1b3c5010ea0992509000704bb010682bfbf0103b0c512bc0a00084401000023d1e388ab0138b506d60c00053001ffb7f7ef012ae0cb41db030300890e000804e10119a3c0f6f944ebc39eb132828f9a8f030995d11edd15000c04800106f7c6a94df5d9cd3cf9b9cf033c87078a11000804800127eff3ef01f1f1a1ef0585f3fdef06cff5abef05f39d95db07bd9ec3db0282c2a3c703ccc3d1c708bb98dd9f01b6bb8f8b04cabdeb8b0694bf998b05b7e782f70781e8b0f701c78c90e303918dbee3089dbdd3ed0198e085d904ace2e1d905f6e48fd9059a8bf9c506e48da7c501a9b187b102f3b2b5b107e287c1895da9f2f503f1accef505bbadfcf504ded5e6e106a8d794e16dfaf4cd02b7fca2cd06eb9b9bc108b59cc9c102fac0a9ad04c4c1d7ad03e7e9c19905b1eaef9908c5edcb9901c18ffd8506afe588dd07f9e6b6dd02bf8a96c904898bc4c903acb3aeb504f6b4dcb5088ab7b8b50185d9eaa1069289ffab07dc8badab02a1af8d9703ebb0bb97038ed8a58304d8d9d38307ecdcaf8367fee0ef05d6d3ecc707a0d59ac701e5f8fab303affaa8b302d3a2929f049da3c09f07b1a69c9f2cc8ce8b05b8f8e3950782fa919501c89df18103929f9f8102b5c788ed03ffc8b6ed0793cb92ed0eedc4d9059b9dd9e306e59f87e301aac2e7cf02f4c495cf0880f4aad97c96dcc50688c6f1cf4f049cc415a00302008900001de9ede3010cd5cc24e8039a0008130102c395ffab010ae5ae21fd0b000a150138e386c183016190a165f80b000653010303020006550104fc80f2d10107dc921d810b00061d0106000303060050a7819b51fdadff1ba9e4d50335de06f1030300890303000005f484ddf703e1c6b9ff06ffd6e68d0303e3d414d4030300890000010700813e00190101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block1 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨41,2,true⟩,⟨79,1,false⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 873 0x6080103030200051d01085e01b3020200051e01b20402030005069c018003030303040000000900056301b701000d4301082d01c7040100002501af270d47333d210c4709040c130005140108000303010700810000000b000a1801a701000618010303070003030707000705f7010303018104010000030302f496930ce3b2ff3a88d2d50301f8ef0e811c000603a30108858cf88f07f5a7a39f07d5dbf9bf07c5f6a4cf06f6f9fc9f06e794a7af06c7c8fdcf06b7e3a8df04dad484bf04caeeafcf04aba385ef049bbdb0ff03ccc188cf03bcdbb3df039d9089ff038daab58f07ace788e1079d81b3f106fdb68a9106edd0b5a1069ed48cf1068eeeb88105efa38ea105dfbdb9b10482ae959103f2c8c0a103d2fd96c103c397c1d102f49b99a102e4b5c4b102c4ea9ad102b584c5e105fc9baa8505ecb5d59505cceaabb505bd84d6c504ee88ae9504dea2d9a504bed7afc504aef1dad502d1e2b6b502c1fce1c502a2b1b7e50292cbe2f501c3cfbac501b3e9e5d501949ebbf50184b8e78505a3f5bad705948fe5e704f4c4bc8704e4dee7970495e2bee70485fce9f703e6b1c09703d6cbeba701f9bcc78701e9d6f29701ca8bc8b701baa5f3c76ba9cb975bc3f6a73bf8ccc72c92f7d704cbcfcba904bbe9f6b9049c9eccd9048cb8f7e903bdbccfb903add6fac9038e8bd0e902fea5fbf9079de2cfcb078dfcfadb06eeb1d0fb06decbfc8b02afa9d3c9029fc3fed906bf80d2ab4f05eace18a2038d000601fe01229ed7cb0111bfea2a850a00061e0107e79dc70148ba07c7090005028c01a5ee94e9012cdc82439a0a0006028f0134ecf6e49d12bef38fb112d8e3c6f935a0d7d3ad13a6b4edd135eea8fa85368899b1cd13da95dce102c393f2ab258b87fedf25a4f8b6a702f6f4e1bb25f2c9dcff03c4c6889303deb6bfdb26a6aacc8f27dbbdd18705adb9fc9b05c7aab3e3288f9ec0970694fbdabb28dcefe6ef28f6e09eb706c8dcc9cb3aa7d2c0b517f9ceebc91893bfa3913adbb3afc518e190c9e93ba984d69d3bc2f58de51994f1b8f907fdefcec32ac5e3daf72adfd492bf08b1d0bdd33c90c6b4bd19e2c2dfd108cbc0f59b270186948874b303020089000003030000000055c8d49d47c6caa940c5c5af0334bfc048e80303008907a998d4bd010fa4a727a50303008902ddc3b1a6930109b7b4ce02dd9b03030089028d000b0101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block2 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨41,2,true⟩,⟨79,1,false⟩],85,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_103Block1 (.nil))
      18 172 0x3031e24010238302b1e1114190948180a0101011215000e4801f704010300093c01e904010000782e1930350811253e631546100213000614014624431640684505113f4a30060d000d570108100102c5040300055101063c01030301fb0401000001cb026c1d461463240436054824600c010e0501c702030000030308006f111f04290c018501843b09193e0c010e36000801010512010195020100050005040103030700000000000800
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block3 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨41,2,true⟩,⟨73,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 135 0x8480109ab02000b0c01fd04010300081c0108850401040006280105010103040200050101061401068f04010400053801800303030006320103030400000003c90800060801c80100102e0101fb0200061501fa0100061501000100061b01cb0100061b01ca040200051301030307000303070000000000019502000003030194040200001900
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block4 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨41,2,true⟩,⟨73,1,false⟩],85,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_103Block3 (.nil))
      21 918 0x30300800400072001e50401000024019f039102d1048c06867e03b006e003b10a180007340106b7079b01ec01d003961a03b003ae02010a12000f06e70104e30200063301e20402000000000700052701bf04010300063c01030303e9040106000805f70102d30200061301d20100061301040000000281060005080102800402000003030800010700810e000806850101af020216682947061e25080501ad0203001200070401070003033490a4d516abc6c907b997c303028da90ec90303180005058c01d08ff69d069abca8f902e0b6929d05aae2c4f9018182ca9d03cbaefcf911a8e69d02dbd598f904b1c6eeb106fbf3a18d03c1ed8ab1068c99bd8d01e2b9c2b104ace5f58d72dfdeb103bd8c918d04e2a2aabb07accedd9703f2c8c6bb06bcf4f997029394febb04ddc1b19701a3bb9abb03ede7cd9705c3d9a2cf088e85d5ab04d3ffbecf079eabf1ab02f4cbf6cf05bef8a9ab0284f292cf04cf9ec5ab0786c792f7018294c9bf0696edaef712bae5bf04b7b9e6f70781e699d303c7e082f706928cb5d307e7fe8b8b01e3cbc1d306f8a4a78b73f1ddd30598f0df8b07e39d91e704a996fb8b06f3c3ade70898d9c7950294a6fddd07a8ffe39501a4cd99dd05c9cc9b950893f8cdf104d9f2b79507a49ee9f12bb1c39502f5ddf5f1088ab6dba902868491f106ab8393a926d0c9f105bba9afa90885d5e2855c8cff9f03a6b9b1fb08bb9297b302b6dfcdfb06dbdecfb357ac85fb05ec84ebb308b6b19e8f018ce8bba903d794ee851d8ed7a902e7bb8a85048cd1a3b306d6fdd68f07fc93efbd4f06a7fd199f0387000601fe0129aeecdd0112f7f72bdd0a00061e010784fa970154ed08970303008901d797fdef0130b2be45f4180006028e011ee198dfdb0289a8e7c70dcfc0d8bf35edc8c1cb30a288aba713ca98b3931f90b0a48b02b8c0abf716c7c4a0bd3ee5cc89c905b5ec99a12dd3f482ad2888b3ec890bb0c3f3f516f6dbe4ed3f94e3cdf906949ba2812eb2a38b8d39f8bafc851da0cb83f117d58aedcd3ff392d6d906c3b2e6b12ee1bacfbd42f0bec4832698cecbef31dee6bce71586f6c4d30fbbb6aeaf37d9be97bb439fd688b326c7e6909f3ad6ea84e51dfefa8cd129c591fdc90ceda285b520fca5f9fb04a4b681e718b3b9f6ad27019197bc798b03020089000003030000000034bbc5fb39aed6bf3be89ee10338e7e54bdf0303008907ccfb8b8d0111f38e2ac2030300892487c0e1b5010a9ad39e02eba303030089028c000f0101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block5 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨41,2,true⟩,⟨73,1,false⟩,⟨79,1,false⟩],227,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 111 0x303030304000303151b181a01be05114b09282e0e381802180007170101b8021840112d721801011406420101011012000f510102ff020005080102fe0402000500110a01060601030308000303080001060081030308000765019d019f046b4905130702030c1f00160101000100
      (by decide) ⟨113, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block6 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨41,2,true⟩,⟨73,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_103Block5 (.nil))
      20 129 0x200054a0100030319a10500061b0118fb020300050c01fa01000a6201188b04010400082b0115e704010400081d0110ff020005080110fe040200000600050101030080000005000810010a9b0401000003030800081b0104d304010000000001e3020000030301e20402001400100c0105040103030803000a0101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block7 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨41,2,true⟩,⟨73,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_103Block6 (.cons rankEightThirdlatecomponent_103Block4 (.nil)))
      19 145 0x17dd020005080117dc04020400052b01800100061b0109c704010000000008c10a0005640108c00402040008100106b102000e100103d3040100000303000900074e0102c504010000382601e613012a0701cf120b13010c000017000b3c0101cd02052a6a172e40051f482301010c050212000c160101050081030308000000000b0005040103030703000a0101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_103Block8 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨41,2,true⟩,⟨61,1,false⟩],85,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 867 0x8010105018301c50401000006a3070005080106a20402040005069d0109410102c7040100000600080c010e370105e7020005080105e6040200000600050101030400030300800303040a00050101050801b5040100000303030307000303070e000505fd0101f5020005080101f4040200000303198d80e90ae180ad03cb808f030280a90ff91a000803a40108a5cdab9903ced4dac902efc2b5bd06e7a8e181528bc69904c9f1f1dd03eadfccd107e2c5f89502c8c5f4c106c0aca08505e199faf9018aa1aaa903c3e38bd507bbc9b79906dcb7928d0285bec1bd0481b1d79f07f99882e3079a85ddd702c38d8d8704fcceeeb325d69de30895a2f4eb03beaaa49b06f3899cdb029c90cc8b01bcfea6ff05b4e4d2c307eea6b3ef0397ade39f02b89bbe9306b081e9d70487d9abbf07ffbfd78307a0adb1f702c9b4e1a70582f6c2d32bfdf283089bcac98b03c4d1f8bb06f9b0f0fb02a2b8a0ab01c3a5fb9f05bb8ca6e307f4ce888f039dd5b7bf02bec392b306b6a9bdf708b29cd3d903dba4838902fc91ddfd06f3f889c15edaeed904d6c19a9d03f7aef59107ef95a0d502d5959d8106ccfbc8c505ede9a3b90196f0d2e903d0b2b49507c898dfd906e986bacd02928de9fd048e80ffdf0885e7aba307a6d5869702cfdcb5c705899e96f332a5c6a308a1f29dab03caf9ccdb05c6ece2bd6ff491ed10e1ece10488c898a50684bbae8701adc2ddb703a9b5f3994f06e09e1bcf0302038c0006120132aec5f901169cb82feb0a000802af0106cd9cef0179c309e50303008903b38ba1f30139f58a4cbd180006028f010e9ba4c1ef1bab98f0eb35cb81cee342daf5fddf3fb4c487ab07cec0d58721eea9b2ff2efe9de1fb138b9c88e9209b90b7e53abaf995dd02d4f5e3b944a4bbcea50cbeb89c8126dea0f9f933ee95a8f51ceb8b96dd29faffc5d9449ae8a3d10cb4e4f1ad098eb2faf9169ea7a9f530be9087ed3dce84b6e921db82ddd72eeaf78cd30494e889ab11a4dcb8a70dfeaac1f31b8e9ef0ef35ae87cee742bdfbfde326cafaa4d133daeed3cd0984dfd0a51694d3ffa13f97ca87af07b1c6d58b30b4bcdd992701addf9e0184bc03020089000003030000000078e9b4f356d4cf9745ca9ca90343fea752ee0303008907c9a3c3f50119d19932f1030300895fd7e682e1010c9bd98f038db403030089028d000f0101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block9 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨41,2,true⟩,⟨61,1,false⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_103Block8 (.nil))
      16 131 0x12af040005080112ae040300053501060101052b01bf0402000a3801053e0100807302310f036c06217b307427521802010e0502000003030303080003030820000713015f02010300093f010b2f010800100180120d693d462105010a0e000511010105008103030800010700810c000d010105040103030703000a0101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block10 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨41,2,true⟩,⟨61,1,false⟩,⟨73,1,false⟩],75,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 208 0x400050101030100082601108f0200050801108e040300050b01000000000ded06000515010dec04020005000945010ab702000551010ab6040200001f01bc5d0d03012c0a314822030c000000092a5367497b3831171c07020c00000062018e300b640c2964090d02010c003600090c01070081000000000700050f018b0200000303018a04020000000001ba4009022117320e28018d03130c1d000601010504010303080300080101006f021e39140d20131a3204050a056d02032636410e42171a08056b020500002000
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block11 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨41,2,true⟩,⟨61,1,false⟩],73,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_103Block10 (.cons rankEightThirdlatecomponent_103Block9 (.nil)))
      14 166 0x61f01200111018e604a1c2d0124360230010e1000050a010a27010595020005270107008104eb020600051601ea040200000303008009000c240104b304010000018a0801cb01d35a4e010190121300084101092001790401000000002d39037049030901f618210c0603010e170006010105040103030800542103a8080626011125010a10000901010819016302160f60151c3e0a1304010a056102031100070101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block12 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨41,2,true⟩],63,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_103Block7 (.cons rankEightThirdlatecomponent_103Block0 (.cons rankEightThirdlatecomponent_103Block2 (.nil))))
      26 244 0x2096b9b4d0ebe70102ca01990c000633010831010cb99a8ea4bf970101ff0188030300890bf382dd8f27d2add7930d9bb9f2b1034ec4fe4bdc25000801bb010601b70102b9018d06db06a6018806e001d8076e550e010c1400050101050f019f0100060f019e0100060f0104830200050f010482020007220106130103bc040300050b010000000002bd020000030302bc040200000000030301f3040100000303081e0009500101a9023b4a3e0903054301140f600a01020e0501a7020300180005040103030703000727010698b8c8d50ac0d1edb52892a891df030fdba025b203030089030306000303062000140101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block13 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨41,2,true⟩,⟨59,1,false⟩],83,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 654 0x3000d290104d10200066501d0010012290104010007380106000200050184018f01000644018e0100061f01070100063e01091d0109e1020005080109e00200061d010080030304000303080006190104bf020005080104be0403000513010603ee010701000503d301029b0200000303029a0402000020f3f3cdcd0104be028e030300890fb2f1d301028981109b0303270006038f0103bbb5ff9b08c79184db01c18997b306cce49cf3069b8ec3f702d88acda304a0e1dc8f5ddde5bb038be0d19b0897bbd6db0191b3e9b3069d8eeef305ebb995f702a8b59fa303f18cae8f2e88b7bb079ba5b8a503d8a1c1d105a0f8d0bd01ddf4d9e901ac9f80ed06b7fa86ad0880d1959904bdcd9ec506ebd08aa503a8cc93d104f1a3a2bd01ae9fabe97cc9d2ed0688a4d8ad07d0fbe799048df7f0c5068ca5aea502c9a1b7d10491f8c6bd4ef4cfe91d9ef6ed05a8f9fcad06f1d18b9903aecd94c505dcd080a50299cc89d103e2a398bd1f9fa1e908bca8c58104f9a4cead06c1fbdd9902fef7e6c5019db5eb9b06a990f0db07f1e7ffc704aee488f303fd8eaff73a8ab9a30282e1c88f078ebccdcf6de0bd9b05f9bbc2db07c292d1c703ff8edaf303cdb981f70ab58ba301d38c9a8f06dee79fcf04fda5a4a501baa1add10382f8bcbd088ed3c1fd07dcfde9810499f9f2ad05e2d18199029fcd8ac53e8b8f9b05c9e694db0792bda3c703cfb9acf301edf7b1c906f9d2b789059890bbdf4f069b841c8b03020089000000000180d7e1c6bd012f8c06aa039a000c57016899d6f297010991921eaf0b00084001063c015bc5ebd74a8ec28b41b2eda5030198bf0afc030300890d96fbbbf10146a5a654a103030089000007cc91cda5011bb3b634cd030300890303063900100101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block14 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨41,2,true⟩,⟨59,1,false⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_103Block13 (.nil))
      15 138 0x303010500817b0700061301008003030600030306000000650d000c2f011f019602c4296d0a01913d1c0e230611020e1200095a016f0201000000005d02010a00051c010718010701aa4a75171f7001ca445f09010c0f0005080107000000000500050401030308002101c80401ba01a86c1b130837590c06010e000000010700811d00190101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block15 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨41,2,true⟩,⟨59,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_103Block14 (.nil))
      12 195 0x61f01000008a1040005080108a0040204000e018301057501ad040100001553019e32453001d50e00050c010303030304000303080000000106008103030800010700810000001b00072401018302000508010182040200000303254115500601066c0301d857130c0017000652016d020a40120c33081808700c183c0107040110056b02030018000504010303060300052c016902180e03271e260b551a090a0567020e2e110e130514341818011710040201010112056502052700050101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_103Block16 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨41,2,true⟩,⟨59,1,false⟩],63,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_103Block15 (.nil))
      17 258 0x5010103070200073d01060183010105008104000501ca01a50210660617156801b007080501a302030000030300800303061a00091b017f020100040005040103030703000901a9010601000501870126c302000501ac0126c20413a3020100030313a104040000030c2202191f02d5340190050a0000005601a405232016405e480c15040c00000031000657014c37284c0416055101320d018c0c010e1000055001030304000000143d164f73019902877301900c010203010e0000001a665701a0180801944e1e01900b0d08030101102f00091001010600810303080000000a000c21010303019504010600060f0177020000030376040209000b0101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block17 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨41,2,true⟩],129,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      19 649 0x1b5c9958f018281a0ab01d79ae5b13cc387850191dccc8b5e94d7a701b3ae9cad071a9005a4030200890dc78cfa9903fac0b5ed07858f82f709e2fcf2f30cedcbbffd06bac392b503a0fefbd109c591dfbf06abcdc8db0ccfe0acc90a01b6f30dfe620006038f0111b7e4fecd9508c5b59ec1d9048c9daebbfb1481abb899e70fc893c8948906d5e3e888cd029ccbf882ef07208e05ee2f000a0190015beec7ed010a80a825820a000a01c9015391a88ea33f98f2c28d38c68ba8db12ecd98dc90401cac90eea1a000858010303060042e6dcaf16a29ee52986e3a703019ebf0dca1600063a010638014b99f8d51e90969f23e982af51afe3af5788cfbf29feed893b89b1b90dffcf8313d8bb9346bb89d90a01b7c90ecf030200890303060000001edf8d8748f2ef8b01dc8bae815ea9b8a501f1c1f79b1fb8bdb701b2d0fcad070191f20d8f0302008920c59deb011a9bd23ef50303008900000ec19e970107fda422da0303008903030400000002afb4c58d03e5d3cbb104c0e38ec302e4dd99cf03bfecdce102b9e0b3d904f68be3850394eff6eb05d19ba69703efffb9fd0a018abb0d840302008917a0f7870103c6f917cf0303008940a5bf8c8b4e8fd791c715fdbc9aa53fbc84aad907a9e9b3b7159481b8f35b90b4b5d10718f0d33ebf01f8000a660104c09ec6b703eaefade303c097e1b901c08a97bd0195b2cb9304efebfdeb4083b2bf04c594b1c115abe695049abce5970a0180a20ce3030200892289acd718c5a1e327fa84f90bade49d1ae2c7b3119ebcbf20d39fd50703a5ba17955c000a3e01030302030600010300810303060001e4a8eaa701a1fe82cb02938e85a14c8dce8d01bd9dd0e37af2e98701ec82ebdd076a800c96030200893800230101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block18 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨41,2,true⟩],85,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_103Block17 (.nil))
      18 1053 0x1de93bb8fb171a8ab83c301d3ae8cadc330c892b8af0192cdf3e2af25e2e3d6c110988692e501df88f7c8d301b798e2cedf05b2d7b0f74aadd2c2f101d4a3c8e6e502999ec3f8df0d05afeb16ea4e000c02d50120c5b4e7c96696aef73e99f6c6e735ef83e19773a2e3f98753c3c5c0b511faabf5dd6f8daac69f2fceedd4fb0fefcf9ca90a04ac8f14f937000c5d013dbbe3f3d50199a3ddc4ff02d0f3d0e7d301b5da9bbdc302edaa8ee097338bf4c1d501c3f5bab9e5029fddb48b8f018bb99eacff41a793bdf701e7a197fea9019d8f8d8fa102c38991cfd30d03f6fe148f510005058c01030600020306000580cfcf03cb858302f09fdd03029a830fe30303008919bcf2f701079ed51ccd0303008925f7a3aafb4f82dc91f763c8b8c5b560dc9586a975a1f1b9e7209edcace334e4b8e0a10732d6d84bd60302008958000605e50139eb8cf511dbfaf321aa87eb3eaebeaf4dfccba725edb9a554d7e08d2cc8ce8b3c96db831487c9810a10a4f429df2e000a05aa0105b8d2f5e72d98ccf1f53ab8caf0cf2995dca0990403a7be12fe030200891e0005040103060003a3e8c2d131abec8d018dc79fb7018bf8969b01e893c9c501aa91cef503a0cab0990286ad829f03fce5e3c302e2c8b5c90a20eb05380005650108e2d68a970afce0e9c30c89e6999902f69cd8dd0483a288b31edba8bb069dace7df01abe0d89107aab297b502b8e687e70a01e5f10fab37000857010ac9a1e70efe87d31198bac91eb6ec8d20d19f83258684ef27a0b7e50706ebd41be6030200895bb0d7d4d16ec4fba8c53987e698bf72c4d1949b3d87bc8495509bdfd8891adecac883072ff1cf49c74f00087b01020303c301c300820303030304000e000601b40106a6c7a501b6eea5d101afa5e3eb0181f2d9877aaa97a16b9993d563d0d1ef0720d605d8030200890fdbbecbfb45ab81f708dc8afbb50abf8db8e902f483d3e703a6bd8c8f03bfd9e8a30bbd9d85cd0bd6b9e1e103f293a0cb0a01e4dd0f885f000802810116d6c5918edd02eeb3e8f28118d8949dbbb31cdbb2b694df12e7a9e286b11edd81c2c1b514e8f8eeb387072ec706e52f00060280010600000059c49b87010cc19027ed030310000801ec0168c1c2a302e08bf9bf0199848b8d01fa899ce13381aeaf03afa6af9702aacbe5cb01e89ec0e563c3f7992196d2b30a1c9705af0302008902c882a3b501ccd88cb908fff7f09b068df9aba70dc1998f890ceefcffe10cc5eef88d04c0b385830497a4fdaf0bf3d2e8e50a01c5a60e9a6f00063d011d9eefbf010588a419e1030300896a9df1ca8363eb91989f60d1e0ffad4db9bfea814aa08fd18f43edaf9fab40d3ff86b90723b9fe449303020089000000001982d2f91b99cbff1fc7be8b42b6ceeb46e4c0f748fbb9fd568590a1589c89a75cc9fbb35ee0f4b90a0ae59025cc0302008903030474001e0101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block19 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨41,2,true⟩],333,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      43 245 0x1debfea02592fbdc28e6baba0303f69324f20303008916000c06010201000502950103030203020301f6bc8ee132ee8ef502d1dfdceb0190dff0f7309ffafd0539e50d93220008710102edf38fc7028fc5add301ffe8b2d501e0aebcd901d0d1c1db0534d80cec1e00064b0102030303018085e3af01edac9ec302c6c2f1f54f8edfc101a8a5b2f3052e9d0cbd030200890203030302fe9ac6dd24fbfab17fb3c29f02b4a2d1fb038eda99e9052b910c9b450006260103030388e8f98b01eaaebdaf029cfbe991038296c0d503b4e3ecb70527e80bfc030200890303010100812a00430101090e0103030303040500080101000100
      (by decide) ⟨166, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block20 : (⟨[⟨3,4,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨41,2,true⟩],251,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      28 530 0x303060004edcee0ef4ef6f2f601cf9aa0a503cfe0fb8304d084a8b20502f4aa1bd40302008969ffdd9b0386a9a8fb0214aea8499603033700055601e6fdb9e70390c5c6b701a2a9e8cd0884e0ecc50696c58edb0502e3dc1b1d0005310102b6b9f3a301ade3fbb701f093f3cd67bdfbe101fb9bf2a60291abefd803a589e69d029cb3eeb10813ba8548ab2d0009019501050191010c89c4f5c00ed2b890aa048396fcc0178187eafb0ff6f1dddf0cb1e6d79105a7d0c9f501e2c5c3a70802c3a81ad22e0006250108f18cf49a05b49fc4d302fb84a6de09a383eeeb06e9e8d0f60502bcbb1ab91f0006340104d996899910c2fddbf31891cab6c70bdbedd1a305c0ff9ed113aabaabf70d8fcbf9a51af98786cb0802afc01aad2e00062b01030306000303058ba281af0b84d9c8c705ea8c99c107e7f486c902cda6d7c3050282c3199225000633010f94928fae0bec808bc911c3f490e1148880b31cf3dc9b9105ebfc85cb22cbd0a0a90bc3f08ae30801fdd119882d000625010ab186958d09eee9b38207d6998b9e03a4f8bbd6018ca893f20501efec18f31f000634010beab4bbbf26ffc4f9b703f8e6e99524af80b3a90cffeca8bd01a8a2a38711c3af889105ebe582db0801e1ce18af2e0006340126f4d0d7f10594f2bba727eae0c09112f3c59a921ccaebe1a30da3caeadb16faf1b1ec07d3d0bba40801d79a1893030200890000010300813800330101000100
      (by decide) ⟨125, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block21 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨41,2,true⟩],243,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_103Block20 (.cons rankEightThirdlatecomponent_103Block19 (.nil)))
      28 235 0x6290109acedd2017c8e0ffc09000e60010303040300077d01067501060100057701060018abf8a605b6a7e1088ed2e217b1d2a70dbfa8e41a89fda81097d3e51ce2a8a9086be20fb0030229000a15010adafa8f0169be0fa2030300890d000a2b012d97eda13ca69cd56ec9a4db01d38fb4e70285b2bced0565950f9b1b00066701060c010000020302030600061c011088dfd2239682c118f6a28a0304cfe926a4030300890303030304000e9c8a87248091d519fabfa9034b9a0e89030300890584ccefd530fbad8d01d6eefac704a2d695bb05c8c9e2f505048eb6259d030200895300350101000100
      (by decide) ⟨121, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block22 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨41,2,true⟩],201,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_103Block21 (.nil))
      16 583 0x20301ebd48ba29303e2f8c19dbf4ec6d98bb104decadc9b9501ca98f48987051ac70a9624000802b901000002000601f901efb4e579f98ee703e9f9b68b01d1fd979745ff87dd0536a109dc030200891e000601e90109f981b0a48b08c1f1c7a3db0884eca4a3cb0317a006ae0302008975c2faa320f6d8932796a8e133d5c9fd39f59acb050496ec1ec3350006019601349483dd01fce7f2f0021d9ff750e10f000803b10102010005018f010201000501bd01000010afb1cf11a890c518ee87f519e6e6eb1a8f86bd11cfc48a11f7e3dc1cd183cd1cf9a39f12f0c2d21df2829513e9a1c81491c19a0d03f1931dd83c000501b301918e9ce201d4e0b88e01ae82b7b301f1d4d2df03c9bffaac03bccba4e350c6f0f50194998ca1081b98854e2b0005029c01054201c5bba50101a1af10fe03030b000701d001052c015c83ef9316809cc347afa6fd3083b68d61b2c0c70503e48f1db71a00057a01091c010001000b060106010007060108018a0101e8bcccc703c0b6d5f34dbeeeed04acb3dac901b9bbf3c30503b4f51cd70302008901abe593dd02bafc99de02acd592f003bbec98f102aaa3fcb302a5c1cfb90193f9b2fb02a390b8fc0817f2b84bf103025200067c011d9ddfbb19cde9c409df9fe908f893eb08c4cdec17cc8bc91798c5ca07ddc1ee08018ad610be0302008903030303040000001c8dba84cc0c85e281fc1ccd88cbba02cc81c9fb0481f680d41393a893b914c99cca9206eddeee860803a0841cc70302008904a291a58702ceb6edf50216e09c4bc80303008978001b0101000100
      (by decide) ⟨100, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block23 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨41,2,true⟩],175,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_103Block22 (.nil))
      13 532 0x60c010201000546010a28011680ec9818cdf69e0ef4859511c18f9b19a8adad0505d7fa20fa03041c00061801060100061801cf9ab10101d09312c30303008903030f000801930103036cdca4970105aad8208a0c000601d2014eabfb8c6fe3d6ed02fba1b4f5039cd990d601e6c6bbb8048180a3f902caedcedb02eca5aabc0825aaee54f12c00082401020301b0c8eaf34bd6899f7c8cdca9199cd8b549d3abbf056cb212b61c000802e7010198d5abae038dbc85af01cdebd58b029fb8c8b65fe89892053ed80a951d000701cf010502bf010ba2fcf4ccbc08c284a09ad102ebac8ade9b031ce306d30302008940ccc8a53ec8a0d166f5c6cf3dc68ce765f3b2e5050595f31ff535000601cd010484db9cea03b6d196c2022499a854b8030312000601eb01678ffd8efb588f9da8eb01efacb8a5d101eaac98aea14e8eddba8b0516e705fa2000065001060016eff49914cebc9118b8a8cb1591a2f706efbedb18fb8fb10ad9ab9503c8b9870801c7e4129228000522019585ccbd01f286d68502a6e195e3039096959f03c4f0d4fd053ce60a8103020089030304000000088dcd9cf0a50cc1cfdeb6df0dfdd0c9ce9d031a8706c60302008938c2849b29d4cbe312ebac895fa2f2b948b9d2df0504d7ad1fb75c0006340102bd86bac302cec99acb03dadf9b8b03eca1fb9303f28dc5eb04a0ea9bab04a6d5e68304b898c68b0820e3bb5394030200893200150101000100
      (by decide) ⟨87, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_103Block24 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨41,2,true⟩],141,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_103Block23 (.nil))
      16 541 0x4ccadde0101c09314fc030300890e000c03c9012087a6e553bfdd8933b0b9c36d9bf89b4d8cd4d50504f3f124a9030200891e00056301c6e9b99a03ded3cde10238d5b3608d030311000801ab016ee9d09d19cbad915887d6ff3bd2f5fb7a8f9fe9053ad414ea190006520101f6a195d902b9d4fecd01cbbf80ff02dbaef38701ed98f5b9053c950bbf1e000e019e010ec207c2008216ded18b60f8f08330a2f2a54980fccd18aafeef0504f9d9248a20000836010489c2d0e2048db4c8f904acc48ab104b0b682c802f0b6e1bc04bc8beb8d02fc8cca8102fffec2980837f5aa5fbc2e000a02bc01069dbedb10f3cbc40ca3aff10301cb9414b70303008901a2ceb3cb45d8bad7369a9199179dbe9d07df94df053dea0ba20302008934000801a40102030fc206f60082349983cd6dc8e18d3a8bd8bb4d9bccfb19dec4a90504fecf23b1220008019e0101ddc3c0e258ce99f40235e3e65dd0030311000501870105530106001cbffe95d30fc5b7b69116bac691b309bfffb1f1059792bcdb49c3daae33c5b990f119f58dbf8415cca0c9ee26caf2b1af08d1d9eaac19d0abd1ed15a7bedcd70d24c10783030200890303064e00070601030303030400060005240103118399c15ebfb3d12eaf8ab74898bde7188894cd05058caa21db1b0008360103ded4eff703e5b4c3f3049bb1e3d304a291b7cf02e38c8aba04b6b0b3c302f7ab86ae02fe8adaaa082cb8df5998030200893200190101000100
      (by decide) ⟨70, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block25 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨41,2,true⟩],109,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_103Block24 (.nil))
      16 397 0xc590105d5aac9c704a6d3d8cc06a1a6f38210b9e1a00a96cda7ee028b8cfbd60c91a0c2a40485e0968c0802a5af2abc2d00074901bee195ea048ed0a681022ef88c70af0f000e01b501086701053c017e84ace00400053d0101eba6d8894eb7c8830502e0f929db0f0006340103d1fcfcdf04809d91d802aeaedde502dccef2de02ec84a4b103e7afb1c903f6e4e39c04a584f8950830c3836eae030230000a4e010552010b42016586ddef19ef958f7388f8bd31a8b3d110b8919b0503fdb327ac03021c0006180101f1f2cb8302c8dac2cc02378197688c0303008914000a0101067c01040100064e01036efeddbf0104978f26de030300890000000002fbefd6c803d6c2ebcf23fcdd917ecff298019cebcec5038ec9b1ad03ace58dda0487b8a2e10802b28e15af3f00062201040100075c0103a9b3ccd902f0f1fee202de86e4e50343c308c8030200890303060002031de215da008224000a2c010d97df9f139bbecf13fbfac519ffd9f51ae095eb1d81c9cd0607f3bb25ce03030089030303030627001a0101000100
      (by decide) ⟨54, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block26 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨41,2,true⟩],75,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_103Block18 (.cons rankEightThirdlatecomponent_103Block25 (.nil)))
      17 639 0x980ced4f106cae2fe8506979184f302bbacfae305afed92cf0287db81d104fc9b99bd01d48988bf0805ef880183fe03020089350006019b01068edee8c506fafdda890fa282828b0284f4f8970aabf9a0990af48debf10b989891dd03b9a8b5b303ddb2db9f0be0acddb50a01b2aa12823800083f0117c197af0106c5ca20d4030300891ea6a0cef302baa9e6cf33cbd5acbd5e96bee7d111999cb9bf73bbf3c59b26bed19789072de78756b437000a02e8015883d7f50111f29c2fd5030300890303040000000015000501ed0114a70e9000820303060005ccb482a40288c3a7b905b2d7b0f701eee6d68c0b9b9f82c508b8f5f9fb0280e1b6a90787e1b5d64fccf2840ea1bdcbc90cf0a987a40addccf0de04a5b8ad8c0d01e5a30d975000083a01053601c1f0ef9104f98584ee03f3d6d89405aaeaedf101d381d6fa03b0ffc1e705f8be98910190aac0cd0801b9af0c8c2d000c53010affc9a0f103bfbfe39d04b383d9fa1199d4e8a507f7b3bab405f0aaa1d710f4e3bfe50f8092fba805ddf1cdb709b4da829112c4c2dbe201f4d0c4bd0cf989e2cb0d01a7d40bce47000e01850103030000000055b5f0abc732e3d7d6a33dc4d781cd5386d5d8a15de7d583cb0501b3c32bd825000634010399f0cecf03a59b9ca303fff089c3048b9ad797018cb3dee104ad9ac09301aeb3c7dd01b9de95b1082bc38b73cb0302008932000625010391a5d7ec0290c9c3b55aedebe703018d940afb14001568010b5e0111ea87eba508e9c1d6d30289d095e0f379c7b396d367c6a6edaf5ec5e0d8dd28c2bbdcf11fc1f5c89f13c19882870dc0e99efb0ac0d1edb504c0a38aa901c08bd8e30d06ddfb18bd030200890303060003030653000a0101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block27 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨41,2,true⟩],53,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_103Block12 (.cons rankEightThirdlatecomponent_103Block11 (.cons rankEightThirdlatecomponent_103Block16 (.nil))))
      18 241 0x5a0aff2d3b5a70107f901f40303008901808debb70101aeb1f265b70303008920000a5d01063e010303080300097201028b0200050801028a0200061d01008003030405000515010400000001f90600061701f8040200000500050101030800000001b5020800051601b404020004000504010303060300090d0101ab04030008140103030200086c0177020103000e68012d8d02000003032d8c0416c7020100030316c60404000000002c6301cf3c1210450902d0030a2600073401010500810000019702792a5948601d2e0a6b1a0a010c05019502031b000612017702010004000504010303070300100101000100
      (by decide) ⟨26, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block28 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨41,2,true⟩,⟨47,1,false⟩],83,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 227 0xd4601ff01000601ab01fe04020300113f01af0223034f0d424c0224263a06070c0501ad1200073d010739010610010400000001d3020700053901008002000a01a9010199024a4051232e3c03241f030a050197020300001500081801010600810400051601bb0100091601071a01051d01ad040100000303030307000b0006580107000000018502070005310184040200002689b4ad21ceb9a10b9a938b0305d0f617ec030300890492c4c2cf010288dbbb01a3c10303008900000303018372008203f3e3b4aab7010181c5a272b103030089030306000303064d000e0101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block29 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨41,2,true⟩,⟨47,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_103Block28 (.nil))
      15 273 0x57a019d0c01019a610a0d3f390d0a000d00052d0100192d01b601b42769681b116824010c10000d028c0102cb0200061d01ca0100081d0103030400030303030400000002a10e0005080102a00402000003030080690e01ca2d3a01a4160e0c0501010c000000001d000a1601cf04010004000504010a01a801030301bd04010000030303fae0df01019d8712951400092f01b0f99dc903cbeae88d0199a3cdaf0303f8fd1fbb140008120132edaecb010e8a8f36c00a00084401088bcfdfdf0109e0ec26900b000844010840015ab0a8c315a5c7b32fe599dd0301b9a30de203030089028ca8f985014483fb5eb3030300890000000005ddf3f5dd0128e1944285030300890303063b000e0101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block30 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨41,2,true⟩,⟨47,1,false⟩],61,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_103Block29 (.nil))
      18 164 0x200082c01093e01082401f1040100000500050101030702000739010614010a590104970200083f01077a010661019101000661019004020004000504010303070000050005200100800200055501081a01f301000a1a01040003030303040700073b01039904010000030300800a000804010303080300092a0102870200050801028604020005000504010303060300070d01030301eb040106000d0101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block31 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨41,2,true⟩],49,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_103Block27 (.cons rankEightThirdlatecomponent_103Block26 (.nil)))
      18 463 0x3035bfeb8ec0118f4eb26ab03030e000902bf010901a301018ac493ac8508ad84f098a907d08a82a1ab03a2a8eed7b702c5ae80e0b9018bb8a4f2bd2ebdb6fbbf07288b0d822e000701fd010516015aa0a4ad010db3d437940a001002fb01030322c214bf0082278681b50103b0a62595030300897e899eeac11bfed69ff52a80d8f4cf7e8ce8f0eb0e809dd1c52a84a2faf93886a5cfd30717d28e62aa0302008943000b02af018203030303040007000a029a010203020306000203060009dccaaf8e418cfe8f0493da88e0038bcbe4bd06de98ef8e0181dee08d04d4abeade03cc9dc6bb079eead18c088cffc8c604f4d4dbdd05e2e9d39709b5b6dde808dad7f0a602a3d2d2be08ada8b9c501f6a39bdd0391e7c9f802e4b8939703fffcc1b207d2c9cc83150b9c921ccf03020089030306000303060000000297bad5fb0297c4b7ff5cf6a19d5d93c7a90297ebc08f019bbad1cf0297f5a29302d692cab55da78bb1019bc4b3d30a0192bc12df01bb00063d012586c2990105edfd21fc030300891f87f1919536be8e90d942999cd0bb0aada5db871688b49ae92dbed19aad3999dfda8f072981f159f1030200893b000617012adfb2e30112e2e431cb0303008903030411001c0101000100
      (by decide) ⟨24, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_103Block32 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,2,false⟩,⟨41,2,true⟩,⟨43,1,true⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 183 0x570c5f6b2532170d01837a035406010e100007450101f102512f723001cd3016190c010a0501ef0203001500095701010c6c171d063d06324048572d0d0e0000002127016a0901a539281e4814050c200009180104010005040103030803000a0101061a01e104010000030300800303040c00050401030307000000030301c90401000007c1d4db9109959390f5038786b0a7030b9f9e23d20303008907dfa3e09d87010282ceb901aaf90303008939000b0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block33 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨41,2,true⟩,⟨43,1,false⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_103Block32 (.nil))
      16 241 0x303020008700102ad020300053801ac0402000014350186035e6b3a01a706070a1200050a01040003030805000701850103030803000701010a7f010283040104000a19010700000001b1020700051c01b004020300071c01094801094a01ff0401000003030303070029360b01a8240c092c73610b36019c070e0000002e2102ac04170f2401b214106c180c010e30000910010800010600810600082d01030301e10401000079b8eae69f0121bc05b703030089108d889f95010681e91a882100082f010a2b0101fd9ffccf01019ae1d17d83030300895a8fb982c50133fee6b906b3eb030300892100090101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block34 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨41,2,true⟩,⟨43,1,false⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_103Block33 (.nil))
      14 740 0x30327eecde52ab9e6d92bdfb3930302a8d420f3140008120122ebfedf0109e7d238fd030300890e000603da01229596e58b01bb8195d704fccdd88f2998afe9fb0fc1b39fb733dd95b1a3379ee1f3db16c4cca4a70697c1bccd2ab3a3ceb92df4f090f10d9adac1bd38b9d5d89917dfc088e51ba18ccb9d3fbceedd8913928eccf137adf0dedd3aefbda1951a95a7d1e13eab879d24da8d9989289bd9dbc107c1c48c8d3c8ab185d31bb09bb69f1ef1e7f8d7438dca8ac329b6cdbfff08dcb7f0cb0c9e84b38330b9e6c4ef208cdbdd9544a8bdef8102f492d099278ff4e28516e2e9faab3afecc8c972ad1c1a4bd2701fcf4188701c8000802860102a7ef82b50120a4eb5b8b0303008908e4c0fd94b90be696859ebd11e9c095b2c514eb959dbcc90c9af9b0b7dd0f9cceb8c1e1159ff8c8d5e94988bba8ed0df695ca89af10f7ead293b316fb94e2a7bb02a4a4d4fabf11accdfdacd314aea385b6d702d9888093df05dadd889de340f9cebc9b03c2ced6c69f09c5f8e6daa70cc7cdeee4ab03f7b281dfbf06f98789e9c30cfcb199fdcb0ffe86a287cf05d2ce9bb19108d4a3a3bb950ed7cdb3cf9d11d9a2bbd9a1098986ced4b50c8adbd6deb9128e85e6f2c1158fdaeefcc50ae4a2e8a6870de5f7f0b08b13e9a280c49316eaf788ce970cbfbf81f7d90fc1948a81dd0595dc83ab9f2760eec1019de303020280000861010801a5014fa8f2f356a88f931ce2dab10301a7ce0f860303008928f9f5a3ad11c6c4c68105ecec97ab0338a7a362d92b000824010488a297850127e38348970303008943fad8d797010daea29203d9aa030300892000070101073c010c1c0103f504010400071201b10401000400051a010920018704010300056201075e010080030303030600085901030302e30401000001f5020393203d019b174a6f0559140a0501f1021e4701e8595d22160d24130a0501ef02052d0006240101d902022852113d0c025638241f060c0501d3020300160005040103030703000a0101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block35 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨41,2,true⟩,⟨43,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_103Block34 (.nil))
      14 131 0x30303030600065a0107e1020005080107e00402040006470105d70200060d01d60402000005af020800051001ae040203000c5301058b0401000002f9020900050c01f804020300093a01e30401000003030000000a00050401030308001f292e1f5c3e0f27271e06010c1100110101060c01030302ab04010600050101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block36 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨41,2,true⟩,⟨43,1,false⟩],45,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_103Block35 (.nil))
      20 207 0x72801076201083101282a5001ab1206410c01850601901e28030e12000721011f116c1b4842674f0a1e47010190010e10000501010c620106b70200067601057201bf0100067201be04020004000504010303070300087e010304002c27465701d401880f5d021401020c12000637010003030300081301129302000533011292040204000c43010fab0407d7020100030307d5040300001000050f01ef0100062f0104af020000030304ae04020b00071601d5040100000303008009000a1001030303af040106000f0101000100
      (by decide) ⟨22, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block37 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨61,1,false⟩,⟨73,1,false⟩],85,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 109 0x3030200060d010d140103030100008106000b01010704010700030304000a17010104020008110103030400000000010500810b0006330102a08fe8f902d9addd9d02f5fcd7af0319d704c0030300896ca4d1ef2eb4a38b0fbc8bd9034d8507e6030300892d00110101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block38 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨61,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 75 0x1030081019302010800071101054c01091c010303040000007d02010900050101072001071d010927010106008104000a0c01000000030005040103030800010400810800110101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block39 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨61,1,false⟩],75,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 98 0x30303030800030301040a000a31015902010300070e01070a0100000003000504010303070001030081030308000200008110000d01010b2b0107c1e2d89d05edb3b8e905839be98f0301bfe40bc6030300890303060003030620000a0101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_103Block40 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨59,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 77 0x508010719010401000511010104008104000d1b010626010185020100000007000e340100006f02010500102b0106060105140108000105008106000b01010504010303050300090101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block41 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨59,1,false⟩],75,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      18 116 0x3030200062f015d02010300071201070e01010100062a01050401030307030009120103030500000006000510010300810303080600091801010702000e10010200008104000901010b2b01069aaaafb307f6edcccf08e58f9b9d0301c6a40bde030300890303060003030620000a0101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block42 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨59,1,false⟩,⟨61,1,false⟩],85,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 489 0x303030304000b2a010a03ed010704010701000508010603cc0100800303050500060b010303030307000007000510010301000510010903b201010600810303080001070a000e03a2015dfe84ef011fe305800303008901959496b767f9fea30dc5cdfb0199abc9cb70a8e4cb438eccb701a1daaff374c097df26d280f301b2b7fcc35883cc9b2ae9b48701e6cf87018dcccad733989aaf05fe829b01a8b189f57b96f1e120e2c1b901acc8bd890183c5d88956abbff501b4f7a3b10187dd8b9d39eef4b10cd4dc9d6ba0bfd93e86a7c51583c2c501a0e9be9546b58ded199af5d915eadd8d01a1d0d8dd479ca8b51a8290a101a9ffbf857ce5a6f122b0f6c901ae96f29960a8dbad338ec3990191daa6d564c08ec13bbda9c10ea391ad6ceef4e93fd4dcd52987d0cb01b4edcc9b5ab99bf32d9f83df049c9edf0190829aaf35cdea8708b3d1f373c5ceeb46abb6d701a4f79a9377dd81ff4eda9cff21c084eb01808be8a752f1d0933ca4c4890f8aabf56dd68fb140bbf79d17b9929d01a39f8ded48eaddc51bd0c5b10583b9a70190e9b4f736b584cf099aecbb01abcdf4957eb3dc8167e6cff74f5fa908d603020089000006f09acb01029dfd0f82030300890000189c80f7f3016fbd09b00303008903030500030305000000010500810396000d0101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block43 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨59,1,false⟩,⟨61,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 114 0x30303030400053401fd0201275956312f440c3e030a050200000303130006340101cd0200061a01082d010b4801b70100060a010000019d02010600094101070101060601052a01080100051d011401010509010106008100000000080005040103030500000000006b0201000000000f00
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block44 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨59,1,false⟩,⟨61,1,false⟩],73,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_103Block43 (.cons rankEightThirdlatecomponent_103Block42 (.nil)))
      16 130 0x65c0102d50201000006000d7c01074801f102010300054001e102062601aa1e0753550208010a05021000051a010001bb0201000600050401073201b10100063201008002000630010303040300060d01010500810400050f010a1f01061201018d020100000303030300800303050f0007010105040103030703000c0101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block45 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨59,1,false⟩],63,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_103Block41 (.cons rankEightThirdlatecomponent_103Block40 (.nil)))
      21 489 0x303020008210105ffdcafb904c0a4f39503e0c995830307df8b17e3030300891900060401060003030400082301670100063a01080001070081000008000e17010626015f02010000000600070401070100090d017102010000030300800303050c000602fe01030303030705000502f30156cda7bb011ac604c90303008901b4b29c9b5ebbedeb6bcfa4ef15d8f6bf019389c9fb3d939bcb4aa6d2cf01adb0b88350b8a5bb01b3c28aef07d5ae8f6adf93c32f8fd39b019299b8cf019facefd349b6c1a37afbb3fd258585cd3298bcd10195a2a28559d2e1dd03dcb3ad10efeab173f9cfe51781bd9d7a8ba2d101879ed9d531a8aba501aed8fee158e2d0b165f687b50fffd985088de3c16b97c8f578aafff922b4d1c9019fe5a58549eef6d55782add9018bffa95d9480c5079dd29514b1899977baeecd3bebaea5019ef593d901ac88cadd56929cad0187d78f8731e0e0d73ef497db01a1fdfd8f66aebce710b88eb71dcbc5bb0180d5aaef23dd98a70186e6fddb0193fab4df3e8486af02b4c68765beabbb72d1e2bf1cdbb48f4ea0a6e901b1aa8c9d05bdafbd68c794f12cf7d4c9019081b9fd019d94f181479ec2d178e3b5ab22ed86fb3080bdff01938aa3b30bcf82a96ed8e7dd01a09ddab74f4fd307f60302008900000105008102ee00230101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block46 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,4,true⟩,⟨23,1,false⟩],61,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_103Block39 (.cons rankEightThirdlatecomponent_103Block38 (.cons rankEightThirdlatecomponent_103Block37 (.nil))))
      23 161 0x3030200082001688fbfab039fc2cdfb018ac0efa90307becc17b00303008918000604010600030300800600073e010a27016b02010000030300000000610201000f00056b01000100050401126501084101083f0105d797c2ff02b7d39cdb67f189c90305e49715af0303008902e2a28cfd0681fee0ad04a191e48b03058b8014c503030089310005010105040103030500010300810303070b00160101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block47 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,4,true⟩,⟨23,1,false⟩],105,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 202 0x303030305004cb6a19553a5848154b7bf9356dcb5b757eef0c9051f9805c803020089030303030400000035ce9388852eeeaea39511efb182d72bbebbf0dd0ebfbed09f055dca09d1030200894d00055d018599dce901b8e0ebad018fd9c5a3029fc789eb3dcaf98f01f6bfe3e114c3d38501cdb8bdd7081af4059f2a001a4b010c63010d3f01c1e4854a93fcb9458ea0d73b82e99335fd8db10519fa0593030200890103008120000606010000000003030607000d1e01080e010a08010103008104000d0101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_103Block48 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,4,true⟩,⟨23,1,false⟩],83,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_103Block47 (.nil))
      22 389 0x1e7c3f8bf03b4b8c6d306e081a9ed049af2eddd07c6bbd0f705119d03ce021f000501b801052e019af3caf308a4d1efaf01dea6c3d109e9c181cd03a395d5ef050d9a039d01fe1f000c2d01050005819fc5bf0292e8f99b069b85d3b95bcdd38904e3eaada705098e02e101ea2100063601050003030303060047c0eca901ee8e8c9d68c288cb57e0a2834fafaedf01c499cbe901bbe8d8c53ecdc8970826bb05e930000c5401020301b6018b00820db897ab08d7dca304bdb2b910c69ed90cabf4ef0573b10a8b0302008925000a01bb0142efd59528cdb0b14e84a99745a3c7cb178bed9905218105dc19000c59014c84d58aef3795e889db19ac9caea52cdeb1c9910ef4e5eddb05638309f4030200890000000001dbb5c18335e6bfef4991eb810585a3996fe8c1a518b0ceab018393ecb72bdbf9bd081cbc05b2030200890303030304000000010600810000359bd0df24d1d18b3281b2854ce0f3f95a90d4f3051ab205a8030200897c000812010303060300070601010300810400270101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block49 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨79,1,false⟩],115,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      20 277 0xcb0e3bb01818de6870194c7fbe966a4abc101bbbca7ad79dec1a301cef6bd8f018d98d78508258f06942a000c5b0101f7f9f10299daa0d56deffdbb02bdd7ccc35df3b5c70191eda9a901f9e190ed02addb84cf086faf0ad62a000501a301040100066d013089f3d709fbc8f341d6b9dd1c92e1f109b0f5fb0522b50688030200891d0008520120c2cff54ea6fdb10aebc5a76599948f21dddc8505679f0ac1030200891d00095d01b08cef1783b3e507d6bbf7031de905f2030200890303060000001a000a3601020303030405000547010f95d1bc830fd89fb2ef05879b94810ff9c6aea505a8c28fb7051a8605d3030200892200061601070a0101008100000303060800070601010300810400230101000100
      (by decide) ⟨57, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block50 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨79,1,false⟩],81,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_103Block49 (.nil))
      19 663 0x504ac0151a3d6e1dd05000504b10149a4bce7eb39ea87d3d703ffccfcf950dfd8828d1af59dabaf08159303ea1e0009058101c9cdd5cab904bad5bfaebd4399f1ee9305f399b4a0bf01fbdde6e0950510f003c921000731010701b70107d3cfa8b4d105db9fb1ceb502c6c58dbc9b04df87b69ba701caad92898d050cac039323000803c70161e9d3f329f6b69f5ba4c29127dfb0a90dfce7b5598dbc9b3faaf3a7018abbc88d08388506ec26000d018d01d282ae03eaa088038dadde04a5cbb804d8aad601d7cbf9028aab9702def4c90391d3e703a2c8f104a9f1c104bae6cb04edc5e90d01a8900bed030200892ab98ac537f28ab8020998f21fae03030089000051000601d001060055b9f9e93f9c9ebd5ac5f5f340f5c7eb019199a4df5c9f9fa101acc2fc9577c8f6d708329206d329000d7501e1f2860283a5c102c9b1f801eae5b302b0f1ea0483978f060196b70bc30303008928ca8bb22cadfacd4accf4a54eb0e3c04fd288c959dcb1915afdd69a5ee1c5b508089d871ebe470006490100002088eef532bfd8a92090c7b73bdb8d8329abfc91052b8406c403020089022000072a0102030b9ed0a70ad5c6fb0ac9b0890ab182a50aa4ebb30501818e0ba8030200890000030303030427000d01011201d20118bcc9be830182faaffd1cfca0c527faabb1d92794ada2a10fdade949b0da8e3e5f323fcb4e4c123b8b684f12396b6d5890bfee6f6eb0bdce7c78322d2b7f5b90d3fbb06d24500085f010303060013adb2bc85bf14e5f6b0f7c117d6fe9adbc50dd293ffbca510c39be9a0a911fbdfde92ab1acef79bbeb71c87bb90b0b912f9888988d11ef8c2fa94bd14b1cbfdfad320b186ef86bf15ea8ff2ecd50d32d2069803020089035c000b08010103008102030600020100810c00110101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block51 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨73,1,false⟩],129,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      21 403 0x379be49d17d586b112b3f6df07f1d7bb02d0c7e905259f06a819000c01aa010c868db165dbb381048284bb21f3e6ab30ecd7a3056fdd0a1800052a011aadccd559ba8dd40ac5b8a249d1f9a15ed68ef644af9d9059b3b2e5379be49d08068e8e1cf7030200892a0006029e010303060005b4928101e6dbab15bcfab10320a206901500063c010600000015a6b0db078ce5c924c08caf0360e80ace1500084b0117c4efff0a8b9ddb21f8adcb03aeb4c91b9bc4b9051dda05f519000c4f0146a2ecd7a148b3d0c3bd17b6a49d8b49bc82b9cb18bed693990559900aa01e000973019dd2c6c50f81e5b901df9bc29704ffcefbd306cfe8d8b1051c9805f00302008903030303040026000801840107aab7ef9f05acf3948b02b8e7fab50c8bd085f90997c4eca3051a8f05e2030200891eafc3cd03f8d5da0a8febef16be98991cd5aeae0501b6ea0fa1030200890000000005f5b89102c4cef50adbb3889b6c9aa70ad9dad3cd0518c705d4030200890104008100006800070a0101008100000303060800070601010300810400250101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block52 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨73,1,false⟩],83,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_103Block51 (.nil))
      19 615 0x28f5c0848e05ad83b5a30dd1ead6da51c6b9e89c1e9bb999c804c5f8f29e26c0a0baff0ceae093d50816f203fe2d000835012894adb4aa2d9ac980bc4edb8c88f03a87bdf1fe2fddd6e6c55bc880fab2519e99eef91b8a88cfd30812a203dc2d000731010701bc0103c5cad89daf0792c390bef306b7a8cde3b50580f3c8acb904a5d985d0fb050dad03a32300062e01060039a3b4e575cbdff9138be6f768eec5ff0193dff5c306aeccfd319ffcc146d8d4a3083cd3078f28000c01900130d5f2b9b8f9109cd0e8bdd32589c3d7a2f90307f402c90302008911cba8af0101b5f90caa25000601b7015ef4ea8a389499c725fbc48460bf838853c9bdc74dc1a18640cbdbc519eb8b820809f9cf20d026000501d4010501b0010303060045c2e5bf4f8096bf50cab3ff52d885ff53deeeff54a2a3bf55a98cbf55ecc0ff0836a206f529000c790104ee94eb02ea9d8701f8eede0584a6f704add4ab0494bbe903bde99d0487efc803b19cfc01b9f1b901ada59804c5a9d203eed7860d01a2e60bfe0302008955918ac00eccb4a50208f3ce1fdb4c00085d01129abdcd18e6cbd50688e9ef1c8cd2d909aef0f3052ec906e619000c6c0103030bf0faed058bebc111ced3c701d9a3eb0e9c8bf105018bdd0be303020089000014ffb8ff1bedb3c10207d28b1f93300008780142affc8d55da97e1019bdd8faf01b6a591975fafa5cb33f4afe501a5b29d9979f7a7b308289606b40302008903030303040000007ba5eea7029ef3d2e30196a9f9cd01bad7d78501cceec5e1328dfdef44a4eccb01f19ca3990878c30b8d030200890eecf9d453e289f40206cbd91db1030300897400210101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block53 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 386 0x501a10105019b010401000501970125a1a3cd69b7d0915ff5fbcf7cfec2e74cf2d2cb73bceea543b0fe8969fb99e30842cf0890030200892900065f01066b010998c48b0101c7ee0e8a03030c00060289013bf8819b24be8f8b2bb79d9913fdab894d828fb32ef3e4a006d4b98350bed6ba084cbe07e225001602920101cd02010000020308000701f801051801051401000000020305000601e2017b02010000030307000203030304000203070006d5c0a98d18000549016b949ac31ca8c8aeaf1aafe4a9c117e489cdd916be9c9fe515eba5c8eb14c5b89af713f2c1c3fd0a20e3058a2c0006018f0102aba8c9fd02b6d28ea141e6a19363e2edff02e3f89fb102efa1e3d57ab5f6c7076bda099c2500062e010ddcd9bdab13c3bc8fe701a2d8f58512d780ecb9369dd1d7069d80a4930990b1cdb10705f1f818b2030200890000000005db99a906e382f308f2d68709e5d5bb0bf5a8cf0cfd929903a1f1e904a9dbb306b9aec707c198910a01e5ba0dba030200890303046500120101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block54 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨17,4,true⟩,⟨23,1,false⟩],69,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_103Block50 (.cons rankEightThirdlatecomponent_103Block48 (.cons rankEightThirdlatecomponent_103Block53 (.cons rankEightThirdlatecomponent_103Block52 (.nil)))))
      19 754 0x13b8cebe01d7b0bfb001d0c99ed7019a8f998f0193a7f8b6019e81b3a201979a92c960e08d8159f8eca845c38a9d7ac2ccc2668ceab75fa5c9de01838e8cad7ca6ebd428ebc4962284a3bd67f189c90dcec1b253bba7be4cd486e51569de088a0302008966eedddf018ae2c3ee06c083f51e90a39e729bb6a20187878ae202e4cae91ab4ea926ebffd960192b3e3a576eea324ead4b278f5e7b601d0e597fb4cc2d8820190c686df0ca3c6e670b6be913097acf50194aaa4a01087e4a7155d8007e20302008901c6000701010301f9affaab0600055a01059489dbb10689b5d2c506c48bce8f0512b803f602a8030200891a000e03aa0116f5e4a6991f879ce4eb0dc2fce6cb08bdc0e2db18e0b1dfff20f1ea9ed10e8c9b9fb5169dd3de870ac5beb4c704d9b3dfe712d6f6f3990ceaec9eb91ae8afb1eb0d52c607c903ab030200894c0009010105040103030500278ee9ed9501dec7c0af1398c3808b14c0bed7ef25faba97cb4a97eae506eaea9da50fc7e7fd930bea84f8df2181e3bcef14c782d8cd29dee19cdd1da480b8bb0d44d706f44900075e010501ee0108f6e7e68a8914b793eeefaf0ce8a9b8bc830d90db959d9305c1f0dee9e711829ce7cf8d18e5a08cb38105d689cd9aaf4c97fea2e71cd6e1dee4fb0c8cc487888d09c7cb9fcca917ccf08fedb30d36e706b852000602800106000195abb6c7a90bc8c6a6a7970891ff90e3a304fac2d9c7d301c3fbc483df0bf796b3e3cd01d3c0f397f10c86dbe2f7df08d094cdb3eb06f4f182d1f10a2ca705f4030200890203064a000501b701020306001ecebeafc503bb9fe0c928e2e0c5cb0a9a94e5972fc1d5ca991db4ebeaf114aeb6fb9d0feb9cc3b306e4e7d3df02a1cd9bf50a17dd04ba03020089000000000303064600080101156c012b92899cf922dca3c1bf11f0d88acb15bbdcf9a704d091c2b32aa7cbf3cd25f289dbc51dbca4808b21cea78aaf0cd0d8c9971998c1aef5049af2eddd10e2dbd3bb0d33d806a103810302008903030500010300810303055700140101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block55 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨61,1,false⟩],151,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      20 412 0x52f3f5e178fdebad5e8cc5a37cdbb0c328a9f98f61ea8ab90db8d38546f8e4af0821de06b725000c6c0102a2c38aef02daefa89b02e4a1ad8d01ef899ef102f785b6f101f8bba3e30380b7bbe30281eda8d508659c0b9203020089010433000602c4014b8398b702c5e3ad5e8c8e8b4dfebb9745f7d1dd01a9c4e5f501a1bdfcbb35e9fee9081fa006a703020089032c000701e10101b5cf81b64deb80ce01c3af9ac301d99ff8ae19f9809a02cee492a3018fbd9a8f2fe9de85085de20af62a00087301078b98a4ed04fad49ae102aeb2e1cf0acef4bc8b0882d382f9051db106980302008907bd98d31685a1c318bbf8ab1da9a5fb1fdffce30501cdd910b03c00062f0127b1fa8501c4e8caab02a583e7b301bbb08941cdc3b961d6cd9101a1e8e0c101c1f1ea990858940adc29000c30010301000530012cc2d4afe93c96eafcb50eebc6e5a34480f6a2db16d5d28bc9054dbf0ab40302008900002400062a0102030200070601030400000003d4e2e90293fac003ba9eee030193a20f8703030089000003030600010100810000010300812b00230101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_103Block56 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨61,1,false⟩],109,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_103Block55 (.nil))
      16 556 0x1088f0d10182c8d3b92bc2f1930331a007c9120006038f010a01da0107a70283008206c9e09114afdffd0298cadb06e59fff098bcad10501c2ea0d8e2000062c013e8fc8f819c6e18318ecd0b055c7f88228f8faee4991cfea1cc2d2d6599dfaa8080ad3e622d926000801da0110b19fbb23c0e3bf1689f1ff2d88c5c11fd1d4810537de07b71900095f0105028e010694e0d9149984e50fdacaeb06ddd6f7029f9cfd0501a79b0cf01a000665010535010503890179effbd91c9fb5dd60cbfcf30183e0ddbb41b1909f2099a9d10185ddd7b564c5f0e708308a078127000c7b01020305d901de008210ce8af30cfc96f70caec3cd0b939cf90ac5c9cf0501909e0c932200062c0113ceba9c46989cc055d5f0c426fbc3a137e9b9ad5db4dac60cfec18b3fc8a3af0807f1d620920302280006590136f4a1810fa4d9e912a6e0ab18aaedaf1bacf3f1052cc806f419000c01a7014badc0c340bda4d3198f95c13b8596db13d787c9050185da0bfb0302008913a39dfc428a95a90207a7fc1fd32c00084e01030100051b01108ec1a90e8ef0970db9d5910326cf06da03020089020303030600000019bedbef08bfc9a524fbd8a30373ee0bce030200892794df9236c9f98a0206ab881edd400008580118e6f781308dffcd33ff96af3be1c3f33fd2dad50523c606bc03020089030303030400000016c9e5f61bfb8df13298dcb95ed3f9c974f1c891056ad40b9b0302008923f0dfc30ead8cce0205eacd1dd60303008954001b0101000100
      (by decide) ⟨54, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block57 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨61,1,false⟩],81,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_103Block56 (.nil))
      16 803 0x13efa2ab8c12dcd6deb536a1dbc68e06af978bc635f0ed81f129f49bf39f11faf9d5fb05fea8c7a9081bb204ae2d000835011a80c5e48e2eaa97c7d308d5c1f6da43f5ade49a0fb8dd97f11ea0d893a13bf0ce8a814ad8c985b10815ee04892d000731010701bd0105e2f4cc8afb03b5acb1d8df0c000603de0105c4f4e0a5e5069fb7c594e7050ffe03cb11000801f4015d9be8c114bb849d1f89a2eb018895dea334a5e0870aade0f93ef3fed514fbffc7083d9307e526000601c6010303040300056201020306e60296008211a6a1ab1098bbfb13b5e0b105b2e9a908d08ddf0501ce960dbe2200082e0141dee2a81cf789e31aa5f49056e2ab924abfe2fb49cfb18a3dace8f318c590ae080bf49623d826000804950103030303060500150494012cc5c6c59501a9ccd38f078c9988ab0793dca5b70cf6a8dad30fe7cef5a1218fb494f52480daafc327ed8da8ab29e3a6e4df2adeb3c2f92cd4ccffad2dcfd9ddc70d529807c746000852010303060032b4c4cbd908f791d19b1ff3e1c7b703e9f5a2e71ae6c5998326a4ed949101a3a78bcd0ce1cf86db0ab690d8ff23de9efcf715f4b8d48d2f9cc6f88521b2e0cf9b0d41cb07864a0008029c0165bac9cd0ae1b499cf09dfb184ef01cf97deef4d94ca8f0ac98e9a9107c384dbf111befeabf310bcfb979305befeb2b10a358306bb3500085b011e84c697b0d50cae83df98e30a80bbc4e6c71893b6c7d2af15e5eeada093048fabf588a11e868ffbef950cafcdc3d7a315e6b1cedfd30a8285a9a587048fef96c7e119aaffc78add13b8e9b4adb70d2ffb069b030200890203060011bcba92b129dcfdc5e520c4e2f0df1484bbcffb0aeca0faf51b81f8c7ed238ce4aea911e9ddf2e719f4c9d9a308d1c39de10a1cb304ef0302008905f3e8e501058d9b17af03030089000005b3ccad0101c6e70cf2030300890303040000000198b8e38e930294b4cac8e9049faa96cb930396dab187e90428b005ee030200890303060001838292a30cc7feea8f28f0aea08d1eb3c293c10dd08fb5af06a4ecbec719958c8d9b22cd9bf4c508b1d9af8911e9e996b30a19b404de03020089000000000104008102a200190101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block58 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨61,1,false⟩,⟨73,1,false⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 382 0x4adf85e7208494e359d0b08104d1cbe70ad6dca13e9de78544a2f7bf16e0fd950833f709a00302008929000668010502a1010304cc03aa008207c9c9b5098cc4811096eddf09ee81a710f8ab850501a59810832100082e015a8bdeba3a92b1f05eb3fbf53ebacfab33e7c0bd3ff2d994359fcaa615a69ddc080d8fcf2ab3030200892a0006028201030300800400082a01028f0268196e150116010e380101010c050212000b1c01ef0100060e010601c90101dd02010005000704010700030303030400020307001b88cf958f1bc6c9ccdb1be5c6e8c11d9fb68fa51dbeb3ab8b13d9b78c831dfcade2d713f8b4a7e91e9baafebd1497b1c3cf0a2ab905e44300057001a2cdbd01018bbe0abe03030089049fcfd6a90286bdcdfd79f4c9e70fc2d2f4e30eb689f0cd0c9cf7e8a10b90aee48b0707d0b51be0030200890000000002909283089fb18904b3d5a905eaab8101fecfa1088deea70cd4f4f302d9fa8d0ef8b89904fdbdb30a02a9950fa8030200890303047200120101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block59 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨61,1,false⟩],75,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_103Block57 (.nil))
      15 331 0x4ebfd4894ecef4fd1a959c833d968cfb1a9aa6ff08dcb4814ed98af53d9b97f7083ac308f20302008929000a4c0102030ee3b8bb06aacf8712ca92e1028e9aad0eadde870501b5f20fb31c000801f1013690b6ee5082d2bd020d8aa228e0030300891200071101c101000619010701df010b1c01c902010000020307000601c60101b50201000500050401030307000203030304000203070010c1c692d907ff8b98ed1490d79db71baef9b2f306daf2b4bd16f2ad8ff51efe8abdd1029ea691bf0aaa83bf9b0eaff296890a279d05c803020089030302dc9aefc93fb5eadd0182f4a2877488fac301b7c7b1ed02bec4a0c1038282d7eb070180f20a8a7200062e0107b3fdcdff69b6a2cb088e9ceef109c2dbb0d510e7c1fcfb0a9cfad1c711c1e19ded070786a01ad7030200890000000005e9b0fd010292cc0edc030300890303044100160101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block60 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨59,1,false⟩],153,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      21 263 0x34b4d6a516bb92d93e85b59f07beb0f32f88d3b90520a806b503020089031e000701b70102b0a993d302e9c7d9d301eca2cba201cc85fce7038696fcd34ee0eeb60288f1eea202e5faae980860f90b8e030200890104008134000657012891b8a71199e1a323adadc705ddf5e117f1c2850501d4d510d41a0006330101d3c1c0d301d2cdb6cb01d2ba8a9f02de99eebd01d293b1c702de86c29101d280859b02ddf395e5085b920af30302008931000e100103030200073c01060c010742010203030304050005240121b9e98024cf92d20b93a3802699e7bb0cddf7e9050198a10fa7030200890000000003030600030300000000010100810000010300813600250101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block61 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨59,1,false⟩],111,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_103Block60 (.nil))
      16 533 0x701cf010501c5010bc9fcf30ae890f70ad7e9cd0ab79af90aa6f3cf0501acf10d8c1a00062c0144f580e946e78aab55f7d6bb57e9dffd17cd83b95dbffcc31da39fff1f95a9c10809ba9722d3260008750122f88fcf0efccfeb0bd2dac504feeff901d4fad30531da079019000c02db0103aa82ff03f9e68f0483e2c104d3c5d104ddc28304fbb799060195900cad0303008945df929a0d9aef8c2fada3ff588d90b845a184de0fe4b6d55e9cbac225d897b4080893f320d748001201910164e8ffad5bbdfaf721cdd58f1ebfa8fd55a1a2d305018a9f0c9403020089428cacf054e7b4f10207c7d9209703032e000853010303060300074d010600000029fce2950dfef68715ddc7a30377e50be703020089338ff9b849d4a0943baeb6e651f2ddc238fdbac9349bc28f1ba69f9631eac5f20806c6c71f9f3f0008550103030203000770014bb4cae232cdb98d6ebcb8c4669a87fd2288d7ff056ea30bb30302008935c8f38b52b6bdb315b6e19e32a4abc65caa9eeb27c8faf751ceee9c0d98a8fd080683f51e9643000801820105a1d4b739b1b3d32cd18bdd1390bbf106b093fb0522f106c503020089030303030400000002eea9e3f165b48fd102fdc3cae302edf2b0df01a3c1c4cf0280f1add536c0c1c50193f0aacb0868d30baa03020089489881af22f9a6e11cf080c658f5b5bf2c89e7b84abdb59c1dd1e79559d79c8e0805dcca1dfc030200897e001b0101000100
      (by decide) ⟨55, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block62 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨59,1,false⟩],83,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_103Block61 (.nil))
      16 279 0xec8a8e3a902f9bcf2e70cc4fdcdf108d5aefddb12a0efd8e5051ca904b81e000825010993f2f7bb11fd869d0bf0cae68b08eff8eb8114cec6caef0516cd04910302008921000906010760010295f3bf01efe7af5cd195028ff7cd4ff7e57ce1b301d6b4cf02839e9d083f9c07f5220010570108f5c4b90101bdd50ddb0a0008160119c0e6b25883cf80020ca7eb24a5030300891200062d010303060008da8e8d2bd0a5b902f3afaf0ec5b79314aebb85053bdf07d90302008903030303042600055301030307bf938f0691c8971093b0fd0fd9c2d5059debc70501c9b70daa1c00082e014a8fb7a63ed8e5e344c7e992399197cf14f2f7a116eda38653f3929f48bcc0dc080b828323a4030200892a00190101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block63 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨59,1,false⟩],81,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_103Block62 (.nil))
      18 438 0xa8decd3ab26f0aee4c9049af2eddd03bed482f50ef6b898dd2bd8faa9fb1ff386dedf0ec8a8e3a906e98bc2fd1a808cf99123cbcdd49b08d5aefddb12a0efd8e50d54fd07d74600094f0103060014d9b3d8e302f9c282e114b5b9cca901a1e5b88512dddd81cd7debabcb35f792d723d1e0b2a11dd0bcbc8d11fd869d0bf0cae68b23ade6a5e72f8cb485d50d43e70795030200890303060003a78bd8ef108cbec5b114ddade9d10ff0bba28914c1aac6a90cace6fe8705a5beb683128af1a2c501e1ea92810ec79cfec30a36e906c9018500084d0113a1c1e28b3abf958d9d5bcdd3890fab93bbad19d78389b540f4d6b4c71be8ee96c34386c1c1d51cc491f09d09a2fa87c143e1e59baf30c0cdb2d326f081bea50d31cb06a8030200890203060008ffd4aaf707d585bca306ffde84f902fff1b8fd02aaca81d37ffb92ff2ad3dbd5071dae04fa7300054e018db8a30105a3ae17e1030300890d00060c01050003030405000544010303060006b49f9be507cec7ace9089bdbb5ab0bead3e8b70cb7e7f0f90dd29081fd0e9fa48abf071aa304e80302008906b1f7890104dca6178c030300890000000003034400210101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_103Block64 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨59,1,false⟩,⟨73,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 290 0x6490104010005430127fd040100000203030305000c00082d0102f3020100001d98c9d510fdfcb51495c6c31ac4dadf1ddca4ed052fb309b4030200892300054e0107440113ccb7ab010198b410a503030c00062e0149ae819a4afa939d57dba3b559a7b5b859ebbbb95e8bebc15ecff1c2609c83c5080cbcda2b8e030200892a00050101082501bd020103000c110106018c0107040107000303030304000203070008b791d0b903c7af878d018fbde2b706899c9ef303d1aafa9d08c68bbd91068e9a98bb072bf205f10302008936c2b0d4958d4ec399e98db15ac3ceb3c9c336a28ed1d1ef42a2c39c8e815aa3acb186a566a3e0fbc2b707118e03d6030200890303050000000aefd5d90102b39f0fc803030089030304018200160101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block65 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨59,1,false⟩],63,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_103Block64 (.cons rankEightThirdlatecomponent_103Block63 (.nil)))
      19 389 0x20302030600020306002387a49f70bc86aa01d2b298820180acd9ce09f598a91793cdcd7989dfa52784a0f10188fab2c901d6af94d401b8ccacb52dd3bbc3018fc9cd9b58f0cea301bae6dffb3dc48ee7019fbaa0bf2fedef8914c1afcd7da2d19406eb8fef15018dca08fe6c0006028a0106000303060007eab4ff16d9d1db02ce91d51e91a0890a85e0830536e70985030200892300054601073c010c93d5c10b87dbbd0af0b1e70ac1debb0aaab4e50501a4b60fd403021c0006160118d1a4c357d781ba020dc38229b8030300891200050101081401ef0201030010230101c90202e824190d3d391814042c03020c0502001400050401030307000203030304000203070004e7b0bccf16d9d1db08b8b8bea10590be9fc502e892ea8b08e1c6a19706b99aebdd0728c705d40302008937d1d996f5bb56b59b8dd2b72ba38cbcbef512c5f387d1e95cbbc3cfc2a70697a6ad9ba3508cf6f58be1070fe703c4030200890303050000000bbcac9b01029bf40efb03030089030304018300200101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block66 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨59,1,false⟩],61,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_103Block65 (.nil))
      15 269 0x609010a028f01020301b2f30401000014e798f7010194871b9d030300891700063401469fe1a14ec4cbe42fc790b537ebfaf81a96eecc50dabac13385ae953baa98d80809c5f72f94030200892a000601c1010303000002030fc504010a000c220105f3022f0d6d12263318074601970c010c0505ef02030017000704010700030303030407000504010203070004bb8cf49506c4a687f903bc98a1bb01beaefc8706cfd5f6a93fbaa9ad05d0e1a3cf0729e206b80302008900004ffcb6c2e4992ffbb19ffaad1ffaeecec5b71ad49296a1b30ad3cfc4ecbd45aefdd29c9135aebb80e79b0714bc0482030200890303050000000e88b3e50102efd71184030300890303047b00180101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block67 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨17,4,true⟩,⟨23,1,false⟩],53,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_103Block66 (.cons rankEightThirdlatecomponent_103Block54 (.cons rankEightThirdlatecomponent_103Block59 (.cons rankEightThirdlatecomponent_103Block58 (.nil)))))
      21 263 0xa97dec503b2ca9706f3a4bc0deba3d2040d9c02c101b617000601820104010005040103030503000501dc0106000203060001d39fefbb2cf893b43dcfbb8601c389f89601d3e19fe801a4a29ad301b4f9c2a56286acb872ddd48a01a4e3cb800184b7dcb601b6bdd3ac01c794fafe47e3d0e158baf8b374a1e5910184f98ce3018ac0efa901b6ff83d901bcc6e69f01cd9e8df1150188f808eb03020089030306000303067900051c010303000014a7060005080114a60402000006000501010301000a33010ac502000003030ac4040200000203030304000303041600061e01b50207145338161a301108050200000010000d160102030203050002030509000c0101000100
      (by decide) ⟨26, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block68 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨79,1,false⟩],89,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 539 0x30303030400070f01062f01008003030505000531016302010300054301053f01030302000603e2010603e00101970201000003030800062501770201030005010105040103030803000612010300810303080000000303070c0006180104008103000801010c03b50101a8a0c0a1011ee604f70303008972c4a3ad69d8ebb95881fbd14f96c3dd22fdac991a91f4a508bb84bd01b8cfe0ad3cefd1d5348499e122ada9f919c1f28501a6a8eea5019dbdb6b1018be6c6c90182fb8ed57ec5b2db75d9fae764838aff5b97d38b2efebbc7269383d314bc93eb0bd0dbf748f0e1834085a98f2eaeb9a725c381b301b2a9fdd301a9bec5df0197e7d5f7018efc9e830196c7d1b7018ddc99c37c85a9db7399f1e74780daa33e95a2af2cbeb2c723d2fad360f2ffdf5887c7eb46b0d8833dc5a08f11ac88cb08c0d0d701afe9f4d301a6febcdf01a2c8e0e50199dda8f1018886b9897f9b81955381e9d14a96b1dd38bfc1f52fd48a816cf48f8d6488d79952b1e7b149c6afbd1dad97f914c1e08502eaf09d01b2ffcc8d01aec9f09301a5deb89f019487c8b7018b9c90c35f82f8ff5697c18b44c0d1a33bd599af379fbdb52eb485c11cdd95d913f1dde50fbc81eb06d0c9f7029aedfd4f5cb308c403020089000005a3b0c5010295990ee502f4000631010cfb949081010187d30aac03030089030305000303050000001487e2c305d5fcc308dbe9bd0306bfcb19ce030300892f000b0101000100
      (by decide) ⟨44, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block69 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨73,1,false⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 247 0xb3701b502070f0e01ae290d018504060606010c050200000303010400810000000079020122000929010510010731019d0100063101071701070101070401070100050801062d0100800200077b01b30100061701061b01018702010000010400817902010000030311000652010701000501810101c6a0ffb70121aa0590030300894dc881bd018afab0c101a9d3c8830363ff08f0210006100105daf1f30102abfd0fb10a0006470111a696e897010192e60ae1030300890303050003030500000001abe1f8b8c8c70dfba1f4cfd3018febb4cfa9a103139203f10303008901bcbfe18d010783f81ad2030300894500150101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block70 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨47,1,false⟩],75,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_103Block68 (.nil))
      16 171 0x30303030400061201019902010400067e0100800303050500070101050401030307000005000869018fabd29708b189c9fb02e5d8c3a90301f8f40d9314000c200104a5c8bff301ebc3d29f4ec19bb50301c6cf0ca20303008903030600030306006283e1014ba007da030300890682dcdb0101e1e10dac3600062a010303030306050007230101030081030306000df4c3cf77a8ab0c85f2f90342f207bd030300891c001d0101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block71 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨61,1,false⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 220 0x3030303040002d90800112a01b10100172a018d0201000400081a01065c019b020100040007040107010005240106018e0102d3020b521f420220080b1a343f2010210b03010112050218000a0e0101d30201000003030800070f010a4f0107010008790101b38e9f028cd3e307d986b10327f105ce030300894dd488c5018affc5e901a9d5a4bb0377d509db280006100105e9b1f70102e6ff10ea0a000635010303030305000303050000000b9ac78113b7a7c10da6f7e70308b4fd1d930303008901a09b8dff0101c1c2bd018be7030300893300130101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_103Block72 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨61,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_103Block71 (.nil))
      12 73 0x524010542010ca10403000f22010399020100000600050101030400000002a702010000030303030500030305140005090101c102010400130e0105040103030803000e0101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block73 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨61,1,false⟩],63,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_103Block72 (.nil))
      15 198 0x3030303070500064e01056d0109a10403000701bf01080185010297020d4234634508400d23010a0e00066501050d010501000a018a01097d015502010004000504010303070300055c01063f0105c102293e081d0d45111a06010a0505bd020300001500050101030400000003a70217100574073317277f0f01010c05021700103c0101f10201880c0a22140b035b080502001000070601000003030800010700810a00081e015f020100000303030305000303050e0005080151020103000b0101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block74 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩],83,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 239 0x30303a9020106000f3201c501000e320102bb022e7106042f1010186d180c0606010e12000856010801d70101a90201000500070401070100051001070189019f020100000500091001ed02010300061e0106200101c30233163b6705226359020808010c050212000835010303070300087f016ad29d01299e05da030300895ceab9f301abf6f08b76fd81a5037bdc09f01e0006420103030200061a0104fbd59b93b5c701038a01c70c000638010600020006340103f1c49ecab10117d804a9030300890190aeaccf0108d9be1dd203030089000038d9dfb70104a0f214de030300890303053100100101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block75 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_103Block74 (.nil))
      12 132 0x30356a3040005080156a2040300052001063601048f0205181721170804046a0610100804040110050200001800050101030600000002e1020100000303008003030600030305001700050801d7020100000000010600810b00090c01081e01051a010105008104000d01010708010800000000050005040103030703000a0101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block76 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩],73,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_103Block75 (.nil))
      13 106 0x3030400052801064e01f904010300063201063c0104a702010000030300800a000c4b0102950200054a01053b010303080300080801050c0103030400030306070005190108000106008106000c0101050c01030306000303050000000000550201000000001300
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block77 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩],61,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_103Block76 (.nil))
      16 145 0x6100107400109018101088704010005000518010106008104000560018f01000812010401000512010000018702010600085501030306000400082a016d020103000619010701000747011aa302000508011aa204020000030308000a230102c9020006220100000000010500810800091f010303030305050005110159020100040005040103030703000a0101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block78 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨47,1,false⟩],91,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      21 601 0x5859eceb312b6a999b503a4d1c5f107f2dae6a90ddaf9c7c906928ddde702d0f3cce31081fe97e570a6c4a10ea1b18fa30a44e907af3600084e0115a3fbe4ff03edeab6c12590fee1e11eecc59af1408fd9c6912ed9c897d30aa49788fb3cfdbce2d93cbab7fce51a919a85dd2b84a6cea708db88d79f19ce959fe90d3e9f078903020089020306000ae2a4a5a301eba1ecbf08afffe48d03cbb6e1e10a9094d9af019992a0cb07ddf098990724ee05c6030200892ad3b3d49eeb0b97ddd6f5a72bf9dc8495c52ec6ace482f94fa8ab91a3972fecd593f9d350ced3c199f107128403f101a9000b02d401efd2e309d8acbd059fc68501edc69d0dbef9d1039db9bf05fda0830be5f9dd07ad93a50d95ecff0a0282830ed72d000a01bb0102c3b1aeb56be5e4e723f7a1cd07afbcaeb70434b406d71700066201060008dce8e6c903c6ef8e9d06e4d1c1c702f4a2f7c3069285aaed7c8bd2c10499ee85eb0720fd05b2030200891ab28398d7e112d79adedbd5428fe29ef9af2affa8f1858b5ab7f0b1a2e552dd87f7a6d91bc9d7fd8cf307109103e35c000a01990107bfa7e10b9cb6df02ccbaef0dffdd8b05afe19b098cf0990fb1b0a10384a5b30abec3af0e9bd2ad0a01e6ef0ea303023000052601067901d4afe901058b8919b50303008900000fb5e6c90101c6930e82030300891d000847012f85fb88a2f32cbfe38fb6cf66f58a8490bd5fa2c299cbd122a783ac85bf1fe0ebb3999b5a9692a7f389070bf903bf030200893300061601060e0103030400000006000501010305020005130103030600030300000000010400810e00270101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block79 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨47,1,false⟩],195,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      24 241 0x3030600030305dae0810df7a9a91cd9f5df3a9f8ecb4981db810501ad8910f22000064c010ac78b87d904c384dedd18ed8bcbb301c181ca9f15eb88b6f5054a960b871e0005019b01040081030006600116e9ffe752eab3bf248293ff1bce91954282adeb05019ab910b31a0006240139f8b8faf518eabcfde913a892fea708a3beffa302e194ffe10542980ade030200892200100c010201000745010000020006390106350104cdb08703b7ebb9039ef5ac02fdd7f002ed899202e4e1e302d4938502cbebd60878910fac030200890103008100000303310008040103030403000b0f01010400810400210101000100
      (by decide) ⟨97, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_103Block80 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨47,1,false⟩],151,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_103Block79 (.nil))
      18 650 0xea2cba30dbbdbcf2787d8e126e5b3c50cf79197052be507aa19000d018201a1e6bad545abf4c902b9ad92af77ee91e7178ed1c302ebefafcd028b8fefa901dae08f97080183b00cd8030200895ee1858d3ebfefc660a2f1e34081dc9c35a1aaaf40c2ab8e35e1f9a115c0e3da080797d021ca54000802a1010ecad099348c96fd16d8a4c311aedcff29b987f50528c8079819000d5f01f4a99edf0389d0d7a451b8b4f501ccc0efa5028a858cbd02a8e79b8902e6abb8a103858dc6ed0879da0cb92b000927010503c9010f8cb6d72698f0930584929d31df8cf110caaefb0526910786030200891d0006520100000195b1b79101b7fdb2c131e5e7db0aeace8101c9a3b09902a8bfe1a5438be5b301a2a896bf0872b50c9b0302008922f1bbd80dfa97f00206a0f420a93e0007018e0105060106000303000557016be7e396018386d7ea23f7f6b2018ed692942fc7b0dc0564c90b1a000501b00156d2bb8c16bfe9c75d83bac91cf0e98448adadc71f8193c34abdd8860aab86c10805c0831fb026000a0186010601000731010f81debe1b98c4dd35b88c85035a8b0bcc030200890e9bf48853c1d4bc0204f6d01ed6030325000651010203030304000c80a9f11cc6b6b504808dfb76dfbca75e9993ed0554be0ba4030200891a82a2b55991d5940ab48de249c3c0c15ec8d1b644a9b9d059aecac53799eddd0804cfb51dee49000801800103030de4b89f27aaa7b61ecbc9aa0d8e8d9204afaf860501bf9111931c00065c0101d3dcb38802f6c4f99446c9bbd803ed858ba303c7f99c9a01bd89cde70197fddede02fde1be880851f50b9d0302008938fff5fd4f928bee3ddb9be853edb1d93ae7b3e734ffe3e51bf9e5f3328bfbe40804bdb41dda030200895a00210101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block81 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨47,1,false⟩],111,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_103Block80 (.nil))
      15 392 0xc01bc01189db0ea41fcd4d60889e5ce56eca6cc1cf9b7c405018ac00ed61a000662010529010702f50123c7f0db288090a70beda5c92a9ca08d0e89b5af052dd507fe03020089031e0009690172e7c9d101ecba8cb526a2c39b65db8ae302a9a3ade701e79bc089638be4cd2183f6ef080192ec0deb2900062c014b90e3ec4ccde6e158b5fe8959f380fe39fba7b85eaa89dd3eb2b0973fefb38c080a9eb624cf26000f01b0010560014ed0bba96288abb53fe0f3cd6be4a3bb49bcebd3050191ed0dd01a00062c0150a1d79e1783d1d433c7f2e75bcdfce448c3faf61197fbcd5fb289a6269483dc0809bee3248726000a560103030603000750010601000501830131b69b9f10bcdeb505bef4e7030196b00d9d030200892dc6a5e730ffe0874ccbb2875084eca730e1a59a5ab19b873b8dd3fa3ec78e9a08089cd3238003023e00063e0103030203030304000000338bb59a03cdfddf3bd9a1c52befb9dc63faddc205018ab60ce30302008917e6bcb61cfd81d70207c98021e7030300893a00190101000100
      (by decide) ⟨55, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block82 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨47,1,false⟩],81,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_103Block78 (.cons rankEightThirdlatecomponent_103Block81 (.nil)))
      19 468 0x6dadcd8e90db4f0f28d0a000a0383010bde93d6cd0523c704fc0a00082501108ec3c1b96d8ef1ad0cb7bc9cfb0eb4a5dedf04e6e1f4f5051caf04d11d00072c010701860106bdf78fa91a919a85dd0294d2afe308db88d79f0bfea3eafd0514df048b1e000a02b201057b01064e01d1faea048aa3da02bdbadd02f5e3cd049ede9d0501c8a00faf030400893291aaff48de8a923afbe49c51c8c3af189fae86348ad1a15c85cbbf11ae9b8b080af9e128d5030245000874010303030306001f90c8e90882e1dd0ab098a30f8b85af11b8bbf50529fa08d01f000601b101030304030005460101b19682e723d9e3d63b87abcd0295f7ead369e2bbbb13d7e3ef01819083b22b85abe6080180900ef803020089000058e1c5a34ab5bbc4020b9ef927c30303008941001101010b01ae011daed88b9329f8829aa914fdb6ac8125ddd7ec9110e38bfde91dacb68cff0cc9f2cedb19939cddf129f4ffc7b90498d0efc908b189c9fb10e1fafedf14fab3d9910d6ad608ce46000c520124908bbf931cbfb1978d0d9dfcc7813285e8a78522e4b3d6f91b93d9aef322ab96b49b1adabc8c9533ec80a5950bb987bc892c9ba5fd8f03e8ad948324cacbd5890d558f0884030200890303060003030651000a0101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block83 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨47,1,false⟩],69,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_103Block82 (.nil))
      18 553 0x5ed2bbbc01cdd0e7bc62b1e9be69f0c5c201d6ff9ac138d7d0e301a5e6a5e201ada581e6428683e801b184afe801c7c0c3f45e919cf701cb9ff1f601d09f84ce658086d001d2decdfa67bfcffc01d3feb2d001d6bdfbfc6acf8bd301d7dde0d21501b1dd0a8866000601930106000303060500081b018221f5e5d934bdc8c00206ade130a60303008913000501010f028d0170e68fed06ebb7de9105f3dfa6e325ccdacf0797f6e0a105a8c5f1c504b0edba97072be806cb0302008905edb9a1d4a523d4ddf288a932c8b09aa2ab01f9e8b5f1b710edbade8bb92ed4dfaebfbd3dc8b1d6d9bf0715b804ce59000c0294010afc99d90499dbaf06def8c70afec89b0dc3e5b306e1a7890eb0fed107cec0a70a93ddbf03b19f950a0381d811b82e000b0294010b3d01000026ad82b12dd8eecd0ce4abbb69b8a6d30197e2a49f48c3e3c176ede18d27cfa0af080192c711c6290006019b010a01d3010813010aa502000002030aa40402000c0005040103030700000003030409000504010203070018efc79b0190979738facdd535b6cc8929c6f4870393f9ef11e7c4833afeb0ad05f7ec812f8ed8ab0a308706ab0302008947bcf9b195e33a8fe9e4d2ff0e928297d7cd30d992ffc3a104dbabb2c7ef41fcdbb3b98b15fef3e6bdd90717c204b76400063a01050100053a010e80c88b03d6e9950f97df810ae1f2d90698ced90bf989cf0ea7b7bb03fdd8c50fbeceb10594efbb0a02e4b210e20302008903030435001c0101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block84 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨47,1,false⟩],53,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_103Block77 (.cons rankEightThirdlatecomponent_103Block73 (.cons rankEightThirdlatecomponent_103Block70 (.cons rankEightThirdlatecomponent_103Block69 (.nil)))))
      26 166 0x3030af9ad950115cac023d70c000e2b0108210106c2ebe9b906d4a8eaed06dd87abc70309dc911ad103030089190006040106000200065c0103a502422b020e0183018f111e01010a0502000003031600062e0102b10200061401050801a3020100000000028b0900060a01000001d7020106000c300101c50201000003030303008003030303041100080f01080001060081060006010105040103030503001f0101000100
      (by decide) ⟨26, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block85 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨47,1,false⟩],49,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_103Block84 (.cons rankEightThirdlatecomponent_103Block83 (.nil)))
      13 143 0x8fdccb401038ad20dbe0a00062401060003030005018401030302000a54010adda4870102eff613b30a000754010c6401820592ee9eb901db9cadcd03a395a8d7068ba7a493018bdcb89d049bceaeb105e3c7a9bb0726bf079b030200890303030305320005160104a89b9d0102ef88138a0303008903030411000710010203020306000203060900100101000100
      (by decide) ⟨24, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block86 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨79,1,false⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 352 0x50601050e010400000001d506000927010616010303080004000806010105008104000602b801018702000613010303070003030707000502a3016d020100000303049ca88b02efdfa705f68cad0364ff08f6180006100104c580e10102aefd0fbb0a000601b50111fdc69519e8b38929be8cf131a8f9e558bf9aa960aa879d03d5fd850bc0e9f90fb6a0b317a18da726f6e78f2ee1d48355f7f4c75de2e1bb018ed7a308f9c4970aa7d4ef1292c1e321e89bcb29d388bf50e9a98358d495f768a9efdf03eaf8d307e0af8d0fcb9c811fa0f5e9278be2dd4ea283a1568cf09565e2c9fd01a3d2f1059989ab0d83f69f1cd9d08724c4bcfb28b9f3b530a4e0a9349a96e327368206c3030200893397caa1011292ee2ae701af00063d010303000000000bf6aedb0afb93ff0abdc6d103078cf91ae3030300894ab9bffb0103e69713cb030300891e90d8bba90101a3a9e40180b7030300893b000b0101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block87 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨43,1,false⟩],81,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 788 0x88b808bab08de8086a70987c083e5030290880de015000c20017fd7e4ab04fbebcb8301d3f999810301d98d0ce914000803e8010603e40140cbc287011bb504d30303008905eb96d3ab3b8498889f269e8da5a71beb87f3eb27b7f3e2ef1d84eeb1b3089ee3cebb3db7e583af2b85a79bc720d2a1ea8b0bec97879301b991d5d70d85fdc4db02d2f8939f2db8f496d72385eee59b3dd2afbfd5339faa8e991eb99faba1148699f9e51fd385e8e915a080b7ad39f5d4b535d2f789a923a0b9a1c118edb3f0850487a98d8d39a0aac28105a18fcad53aba90ffc925d4869cd11ba180eb952e88d3cbc923d5ce9a8d0eefc3b79504bcbe85d91089a9f4dd05d6a4c3a130bca0c6d926899b959d13d6ddadb509a3d7fbf93489d3ffb129d6cecdf535a3babcf92af0b58bbd168aaaa8c50bd7a4f78926a3e5d1c31bf0e0a087078ad5bd8f3ca3d6f28308a4bbfad73dbdbdafcb28d7b2ccd31ea4ad9b970bf1efb3af01beea81f32ca4e685ab21f1e0d3ef2dbeccc2f3238bc791b70ea5bcaebf03f2b6fd831ebef7d7bd148bf2a6813ef1eea9b934bee8f7fd3fce80d135d8cfb5c520f2c4d2cd16bfbfa191318bfffbcb26d8faca8f11f2efe79707bfeab5db228cab909517d9a5ded932a5e6b9934f52a008870302039d000602a501059382cf0101f6e10dfa0a00065801030303030600000003030a000802870108c9caeaf701dda293ff058f86c2f903019ee00ba61500051d01030600030306000493aee304a5ceaf0d95aaa503498f07e80303008903d3c0990101dbad0dc526000601bb013d81d5cd0185d9daa1018aa0a1c9468ee49d0b8ab5c153e2ba9558a981bd1497c49138c3c6bb01819bcb8f0185e292b741d0d58b06cca6af4fa4ab8353eaf2ab0fd9b4ff2fc7a897789faceb7ce5f49338d4b6e7018ab9ca8b46a88cdf4aeed48706dd96db2b89998573e19dd978a7e5813496a7d50185fbbaf941e9fdcd46b0c4f5029f87c926cb89f36fa38ec773e9d5ef2fd898c354849aed0ff2ddc1349edfeb27278e05db030200891597c8d30104b0c915d20303008901b9000a16010103008103030600010400810c001d0101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_103Block88 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨73,1,false⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 416 0x3a9020104000522019702010000000002eb02010b00051401052d010901010943010291021601bf08055f2c0602181c1c0602010e050200000303190006400101b70201040008029d012770018418401401e0332d3c0c050c0f0006270100010005080106008100000000019d0201000003030303070003030716000802a101030304c8dcbd0593928101dbdbab036da509a4130006100108a4f0b70102c7f1108a0a000601b50142b1d1e361e0e38f3ca599a75bd4aad3308ca8af4fbbb9db29ffeff349af819f26f9d3d546a8e58120ed9b99409cacc514d4aaa13483bbcd0ec7f1e52df7839154a3c3f90fb8e8e54e978bbd09acb0a941fe9ac561adabf13bf1e2895ba0f3b538ebc5eb589ad79732df8daf528e9edb26c69cb745f5ade320b9e3fb3fe8f5a71db3c7dd3ce2d98917a78fa136d6a0cd14a0f38333d084af119ad6e5273aba06e5030200892bfbc1b70113d1e42cc401af00063d010303000000000d97ddc114a3e8810dcb8da70307d7d31bee030300891cf990ed01048e9214b0030300890b80c4d3ef0101b0e0890185ce030300893b000b0101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block89 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      17 175 0x30311df040005080111de040204000621010400000005e30250017f020a393c103f0d130c04010e0505dd02031b000764010a1f019f020a111d5f211629010916180503010e05049d02150009120104830200083101093c01bd0210100416352206361101280602010e0503bb0203000003030000000002bd02010023000535010513010600810004000e1a01010500810000000001bb02010c000a13010303080003030303080900110101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block90 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨73,1,false⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_103Block88 (.nil))
      20 111 0x30300800400076f01a10100074f01f10100060c01053b01950100084f01082701145501052e01030300000400081801050801b7020100000000029b0900070c0100000001e10201000003030080000e00050401030308000105008108000c010105040103030703000a0101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block91 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨43,1,false⟩],75,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_103Block87 (.cons rankEightThirdlatecomponent_103Block86 (.nil)))
      20 105 0x30303030400050801a30100064501028d02000b4e01d70201000400052301080003030800010700810a000b0101053e01073a01071101eb02010300050101090c01b70100061701000000000105008108000814017b020100040005040103030703000e0101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block92 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨61,1,false⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 677 0x30348ab040108000804d10108760107d1040300050e0106320102e102010000060005010103080003030800010600810b000a04ee01028902010400054001030700030307000000000a000603fe0104af8d99058894cd01d886ef030182e50a11000704b50111809fd0bb010388b111cc0b000503ea01030402000503cf010386d581d709d6a0c0d30badb6a0ab06b580c18704eaf6a1930bbac1e08f01c9d6a1c70899a1e0c30bc187c08106c8d1e0dd089fe7c0b503a7b1e19101dda7c19d08acf380990a8488dff1058bd380cd05a5ea80952db4a0f10284ca80c908d495bfc5078a8b9fd10291d5c0ad03e8eba0850ab8b6df8102989ba09f08e7e6df9b0abefcbef305c6c6dfcf03fcbcbfdb0acc87fed75b9cc08f07aae7ff8b0ad2cddec905da97ffa507b1addefd02b8f7ffd905e0dddf9768a7fff304908ddfb12745fa07b701c500060280010303189bdc9bc90107eae21c900d0006029f010fcebb99dd01e6fce1f7f10198f8f9819902f0a79fdfad03abcdf4d09101869be4fba53897fc84cd028fc6a2e2e17ced9af8ab02d49bc1d6bf028697d8dfe703ddc5ffbdfb1c8c9dfbdf01f3bac4d9f301a5b6dbe39b02fce582c1af02d7aadab5c731f8cae0db03e0d5989d8301bba388c89701f6c9ddb8fb03cdf884978f02fff49ba0b75ac28bcbcb03c4c9ba9495019f97aabfa95193c1c8d102a8c1e8a6e502e3e8bd97c93eb6adc2dd03ed92faff8501c7e0ebaa993587e3bfe3028cb68a9df701beb2a1a79f0395e0c885b3028387c09afd03dab5e6f99102c7dcdf8edb2717c0a630dc030201e9000653010303000000002facccdfdaa7011bb004d20303008903e694a3a105d3a59f8506c9eddcf7030999941ebd2a0006210170c4a6d90104f5d216a5030300892dbe80fbb30101d3c2da019294030300891f000b0101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block93 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨61,1,false⟩,⟨79,1,false⟩],87,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 109 0x608010842010fa50401040006280105240180010008340105b1020207330192100804018a260937050c05021400061201051801ef0201000400072e01030302000b3801cf02010000620b2b2c146c6a2309070a1000060c0109080103030803001401010002b3020100000700
      (by decide) ⟨43, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block94 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨61,1,false⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_103Block92 (.nil))
      19 140 0x30007300187040103000620010c5301028d02000c5f01062d01065b0108f504010400062d0104af0202a72c32210a22082701b5020e0b0c0504ad02030000030300801d000901010301000901010b430101dd020104000623010a2b010303010400810000000063020100000107008100140005040103030700010500810303070b000a0101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block95 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨61,1,false⟩,⟨73,1,false⟩],75,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 127 0x200091d0180010008460112b1020005080112b0040200000600050101072b0104cb0200064401000003fb0400053a01e902430910301e12063d594e0c010c0503e7020314000c3b0103bf020100050007250101070200061f0173020100000303030308000b0005080104008103030800010500810b00120101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_103Block96 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨61,1,false⟩],73,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_103Block95 (.cons rankEightThirdlatecomponent_103Block94 (.cons rankEightThirdlatecomponent_103Block93 (.nil))))
      16 104 0x6140118019a5448071001b0150180190a000000001200094801030304000303080700060c010401000a0c01010500810400050101092c01670100062c015a0b1001c57e6a142a1e120c070c0e00060101050401030308000400080b015702010300070101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block97 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨59,1,false⟩],83,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 235 0x5019c010a3501067001bb01000e350106a3024224191a2c2b542f2c080e0d0c05069d020315000a3901060100064f01fb0100062501070100053d01030310b3040005080110b204020000060008140103b5020008160100800303030307000800053601b70100061401064d01070100057d0101c702010000030304e2afaf059e90fb01dfb0a9030184cd0aaa1a00061201000002e5efbd010395d811f20c000635010aeaffda9501019e930b950b00083401063001030306f4bd8f9779cbf5b30581a5a4b10309c1881efe0303008900002b9e8d9f0103dab913ac030300890303062d00100101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block98 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨59,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 103 0x61b010a570108d1020300056701d0040203000640010538019b021e1a16233f10116c3c4602010c050211000e4e0102f1020b01490339543c0602010a05020011000c0c0109130103030403000601010a0b010801000701010504010303060300070101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block99 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨59,1,false⟩,⟨73,1,false⟩],75,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 108 0x6450103030000000005c7023038580404040946121e2a3b08020201100505c502031f000e660104d102000b37010d4401010700810400072901060081000005000e11017b020103000501010b11010800010400810600080101050401030306000000000065020100000d00
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block100 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨59,1,false⟩],63,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_103Block99 (.cons rankEightThirdlatecomponent_103Block98 (.cons rankEightThirdlatecomponent_103Block97 (.nil))))
      20 121 0x30302000a55010a38010967018304020005330103030603000748010185023001e01e203f01844950040e06010c05020000030300801a000830016b02010300092c01070801040100070f010104008104000601010813010b1801050e0106000000010400810000000b000504010303070300180101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block101 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨43,1,false⟩],61,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_103Block91 (.cons rankEightThirdlatecomponent_103Block90 (.cons rankEightThirdlatecomponent_103Block89 (.cons rankEightThirdlatecomponent_103Block96 (.nil)))))
      16 158 0x303020007700109740108530104db0230300f061b16181206615e2f02010e0504d9020b01ab020a57231215033018010c05040000000001052c00051701040100081701076101010700810000010500810a00081401650201000400050401030307000005000930010820014399eacd0682cc93a90280eedbe3030acfef1bec03030089030306000303061f000601010504010303080300160101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block102 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨43,1,false⟩],109,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      19 538 0x9cdaf98d506ffc49ab915d8d4d1fb0def93d7a71cc8a48ee91094ae96a119fab990cd1eedbecde308d3bddaef0dc6c398850a248605d2370006720101c6d0a0c301bfa29adf01bbcb97ed01a5c186c101a1ea83cf019abbfdeb0196e4faf90706bd931b872900080396010698a4a50101fcac0ef60a000b01d00191c88b8106addf979502b8a9ec8f0185edaeab0897b9e5c52ccf8fb907be9bc6d3071ef805c5260006400102a001b0008206000602900102f1d9cd0eb6c88705abf1a30d89bc9f03fee5bb0fc3d3f504ade9b50ff2d7ef06e8818b02a2d5d90a01d8ca0ed42e000a01a9011a87d7edef1aab8dcffb07edd1a98108d7f2cfa51bb8e4d8ab0f9bceb4b31bdc9abab721fcc0bdb9099ede93bd0fbf8496bf0a1ad8059c03020089069be5db0104e5ed198845000626010bd2a7a70101bae90de903030c00054a0106790183bfb70104b98618d60900067f0107f29aaf08d1e4810a90f7a505fff7d907bf8afd089ed4cf0cdc8ebb0dbbd88d0efaebb10fdab5830a01ad980dce2e000627010400000003f2bddda3ad01a694c9e18f02bda7b68ed504f5cea2b6e7041bb305ba0302008903030600030303032d0008060106000000030304a0c2f10103c5f5179103031200071f01ddd4edabd916b88cc3bdf319d69f8aeed10312dd04e51600081f010cfab7c4a8ab04a8e7ec8db90af2d69bbbb30311ac04d90302008900000000010400810000010600812900210101000100
      (by decide) ⟨54, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block103 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨43,1,false⟩],229,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      37 493 0x30306000303030700050180010be2b490910b8a8195d508cef2d7fb03d8d5dcc7019dc79eed0512e106880302008954ba90e808b395863cca8ae543d3e6dc16c6ccf4050183a710853c0006340104d9c3f0ec03b2e7bda2039782dfab02f1fcb7b702dfb9a3bd02d697d9c002c3d4c5c602bab2fbc9080389f71be52e000502d801050a01061f010303020304c0fcc005a5be8405d7dee60366860efb030300890203030304000199e1f3cd01d8fcf58101e3c1b59f01f1c7b5c701f8cab5db01fc8bf5e502838ef5f90286d0b683085fe50ee74c000533010304d7ad0dd59d871feeb49d0353980e9b03020089209c9dc152fbabf54ba4b88b3bf6d0b7349fdccd0551cc0e9003020089029bfbdcdf4ff8bb8702a1c3efbd0294d5e7997c8ae6d101c1f9a2e329aea29b6f9cdead0850870e8a03020089398dd9bf18bcdd9b33f6ed9908949f8923ceaf87054bd90dfe030200894ae3d0a502a8fbb1e918f6c5b701b1a9b6b762febba301d6adb1ad018882b69901fbb1aca308479a0dd80302008901cbe1adfb2ab085e30295d8a5d14382add57781a2b502aeaacdc327d5e0e701deff8bf50843f60dc80302008914aaf1e7e10c858be3850ec4cfcccb13c3d79fd716839b899d0509af0586048d0302008901fb00220101161e0103030303010100810800150101000100
      (by decide) ⟨114, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_103Block104 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨43,1,false⟩],175,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_103Block103 (.nil))
      18 699 0x502a7010704aa012adce9e10e9ef8cb318fc7ff0362bc0c8f03020089269585ba22dcb8bf0205b1a52089030325000c04c50127e5a4dd01868aead17abf8bdf63a7cdfb57dbef89055cac0be60302008913b1dcdd3fbfa2891b9b8ecd47a8d3f935cbe5f0098984ef58d0a6ad23b9dc92080586b71f9c440008019e010b81cbe7e10b95dba2850b9988c18b0b9fe2ff970ba3909e9d051dec06e3030200893593d1f421f5f1ad45dadde63fa692f9158cdbd30501d0f511f73c00065a0102acdbe4f2028ee3dcf0649ecca601cbf9ffac01ffe7d8ef21b4eee255a2c8a502e7c38bf50859c40bde03020089458baed84dba8bc22f8be2cb37babfb519e8d99650c6d5f332f4efd43ba3ccbe0804f2df1f8754000c02d50106000d8a9c970583facbd307e5ad88dd01d6d3c3f104b88680fb051b8306d603020089319f9c9909cf9e9910b589b31e80dfe724e6cb810501bd9611d43d0006028c0101b2f0c2b903bab1a3f93bd096930392d1959702be90f5ef13f087b103bfb1a5dd019590b79f0851890bc70302008955889fd52283a6a20204b7c21ecb3d00087d010698e6abfb0696efe5c70696c6d9e90695f4c2ad0695cbb6cf05188e06bd0302008920c2ddc70101a8e811932c000649014edbaa8f99018cabeba3bd1a9eb8dab301b984f9c2e301ab948bedcf46f7c6f9d93986d9a4c5018fb2b0c3a70848ac0b9d03020089449ed08f429ad9bc0203fab81dda03034500064c01020100054c010e9cf7b3fd17c282b0ff1aceb0dad503439f0af50302008922f6ec9754bdf5e65be684c22c88feca5d8286fc5fba8bf02f8f84db60d68eaa0803d6df1cf23e000856010303030304000694bb81c10c98f1d6bd2ed285bbdb30d3c2adaf109bebb9e50541be0ae9030200891bf19ea047b6a3bf1ece8f9b4a9394ba389e91820a9a858959c9919823ea86f00803cab41cd1030200895200210101000100
      (by decide) ⟨87, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block105 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨43,1,false⟩],137,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_103Block104 (.nil))
      17 633 0x604d7010303020303030607000501c5011fb2edc11bc499e11a9fa8c10374890dea1100062c013aeafe8f23babfb32afee8e113ceaa852c9fc4fe2ee0fdb847b298b13081d9d50808fec924cc2600085401087601059e98c34bb1dcbb2cb4eda86ebbbeb74fbecfa4050197a70dae0302008929ea8ff53481bbcc249889bd2eafb59431e1eeb14cf5b89950a7f1b65abf9d8d0808a39223ac4400080189010494c5a6c706eb8c9cc304aaecf3ed0896afd7c105d690aeeb0525e107d41e000e019101298dfae501b8b1cfa5018fb4e8ab02dc99b39b3dbb9ab702b39ccca114beb3bd028a9fe5a708018fcc0da203020089418eb2845d99bcb51a85e0e83690eb991f88bee7298dfae51285ceb32e90d8e40807ed96238e03020089000000000185be86ad639de2f95dc387db55f4e3b3528dd19f509a88954cb2f6814abfacf70825eb07c10183000e018f0145c18da60284f6c4d21795d9e26ed399b502e4d1a0a80295b0fcd876f0b5b827d091e8080185830d8103020089138df695a6930898a0add9bf0d9ff583f3b502ddb5b9f39507e58a908d8b0528be079750000c01930114d9a4c375f6859739e58fe91cc0cca95a99b0857985e1f31e88bad73cf4ecc50826bb07af25000e01b20102c9a2c0db01c98c84cd01f9dab4f702bac2f5af02daf795cb02eb91a5d9038bc5c5f5039bdfd683087d870ce3030200890daac899f8e108e38fa0ce9d0bcaf3bae683119abbef95cf1482a089adb505268707850302008958000852010303030306002d9fa38d13b1fce10f8ab6af06bba9cb0293e3990524d207941f000c25010e9fc8b47095938f04dfedbc56f180e87ff9cabe056df70cb303020089030303030422001e0101000100
      (by decide) ⟨68, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block106 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨43,1,false⟩],85,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_103Block105 (.nil))
      21 639 0x29b1b09bef1a87d7fdc134d1ca9ba1319dd386a52fc3d7bbe711c5ee898b0febf2becd2c8fe0a6eb081f8104ec2d0008260104818380ab15bcc5868310d9e0afad079497828102b1b2abab05198904b91e000835013bd7ac8fad0495ceb3c545ecd99c9b07c7b2e2bf33ac8fa8a3499ebdcb952a8beaaea73ffe98d1990816d604a2030200890303060057f1ced141a9fed55debc8bb23859093368696d73fc6d9f952c7e0bd5c88a3df080199a818c55b0006290104ebfe9df0e502f2a785bc9905b6e3e7dcf704e3c6dfcbb301cbecf599910549ce10882300062c012096baa124c2849b479ed3eb4bca9de52cccdbf658ccfbd339cfb9e43dfb83de0808c8bc2ac126000e02d7010601000701f501059d8e8321e9d49a1f9cb4871a81f3e117b4d3ce0501b7c717ee1a000801a10101fccc84d401e4f8dacb5499ac9c01ace7e7e34ca89e991c88b9b401d596bec501a4f6d9e00801a3c10fcf0302008933e2dfa34f89fc9f0208f8cd29a903033f001001e2011e90d7fc8311d8ada99b1598af8dbd1c98b2d6811fd8b4baa3055b810fab1e00062c0150fdde9b31d28fc25ae1c8cf3bb5f9f610c685963ed79db213e7a8d255dfe9c008099a8d28cb26000a2c0102030bcf08ac008206a7d2d927bacc9d24b485f31ea6f99f1ba0b2f50501ede8168d030224000b019901820d88bd9fdd02d6a3b3f1128194ad9f07dbf6b7fb02c9a7bda9056ae50ebc1f00082e0158f48efb129083cc23c885fe3e888a9626bc86b12ca4879714d883b22f9887ca0809ab9026a403022800083f0103030303040000001ca7f5992ca8cdc109b7fcb334a8f9d511b8a8c7056fc30e9f03020089000024b2aef80ec7acb00209c4eb25d9030300893900270101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block107 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨43,1,false⟩],73,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_103Block102 (.cons rankEightThirdlatecomponent_103Block106 (.nil)))
      17 749 0x33a8e09529d6c5b12888ebcb3cf1ea8724edb7ff3ba490a1239fde9939d6b6bb080283a332c0260006690102bbc4f7e906f191c8fd098bf7f1c76996fda30383fda5ed0d93c7fec507b9c9f7810faeaea78f09d4b09fcb11c994cfd90a26df06f236000701a201b6a8d8cf01e8c598db6cd9ffa10283afbfc50187c4a68b01b9e0e6973df5ccdd0706fb8a218726000a01a10109d7b1d10102f8e6129e0a000701a1010b04e00143deaece4280ffa202049dc530c503031000086d010db7e4c49f03d881a7eb0ab9ce98d104bda1c1b50b9eeeb29b0cc080c9a301bf8b95e713a1cdba8908a0d886cd02e09dacef0a2af306d037000601a40101e8c9d5c90183f5e89d51cbf1c74dc39cc31b99a5ed01e0b8abc101ae8eb4eb0707daea1fe3030200892a000617010c808783010385c611c40a0007039e010903bf01030307f00598008208000603ab010ce685b9bf20fcc0f2c51b9c97d7fd1ba6ee909115c6c4f5c929dd80aecf18bc84def72cd2c097fd19b8c4d7b126f296fdb52dcf8090b70cfbb2a9e713d89bbce90d74cc098046000c520111a89c8aef11ccaab3dd1294c785b916d6ac9399179ec8e4f517c2d78de3199bad82f719bfbbabe519efceb7cd1a87d7fdc11a93dce0bb1aabe6a6af1ab7eb89a90d5d8508b2460008028901030306000ee2a693db119bbda0a90193f584e113acf099dd03a5a7fe9505debf8ae314b5c9d6b701f4eaaea106e798c7bd09a0afd48b0a4b9d07da3b00084e0143cf90afa305e6c5fda112b49fa9d53392b384d93fe08cb18d01f7c1ff8b27e0ce84a72e87badac10986a6f2d13ad59486f50fad93c8eb40fc80dd8f15d4809f850d448407b303020089020306004bdeaba70fcfa3f31dc8dce9199fb98d2798f2835790e6ab438be3ef0d88a68151859ce51b81def70a28a505e67b000643016eb3ebb301079ed41bea030300890000000002e6edb701029a830fad030300890303040000007e81a5d503fbe088eb01a9a082f938b5abd30439a406fe0302008903030644001e0101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block108 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨43,1,false⟩],53,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_103Block101 (.cons rankEightThirdlatecomponent_103Block100 (.nil)))
      18 135 0x303018959008218eca4f10117cbbd25a7030300891500077701052e01065b0101c9020100000600083a01255c64018c02220e56710190117403020e1100092701080101072901bf01000629010080030303030407000830010303080300060a010600810004000612018f02010004000504010303060300050901018902010400090101000100
      (by decide) ⟨26, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block109 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩],83,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 176 0x72401b901000e2401018b0200102301040001a10400060f0100800200060197017d0201000400070401070100072901019502010400061b0108010005150106190101060081040009670103030200065501070000006f0201000005b795ab059daad701df8e9d036acb09950303008901fdec80990297829d9d02a3cdabdf0323e7b53c9103030089000003036e690082049ce995d8d50111c2f92a88030300890303060003030656000e0101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block110 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩],79,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_103Block109 (.nil))
      15 211 0x3030400060c0101e302010400070b01084201040100061e01cb0100061e0100800200062c0108000104008100000009000612019f0201000005000c6901019502010000000008000517010307020005550109f1020005080109f004020000030303cdfccb02ce95e705eaf3ed035fe40bc9190008120107b8ced10102c7cf14850a00083a0104b0d2f5cd0101c6990e820b0008390108350103030197d28fa305c4d4ccdf0498ccedc5030b87d622dc03030089000000002bc0e8a70105ebd318a4030300890303063000120101000100
      (by decide) ⟨39, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block111 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩],61,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_103Block110 (.nil))
      18 170 0x618010e018a01069102000614010c01a80102c502000612010a310102ab020008500109018401c30252120701be3a042210081602010c05020013000504010303070004000525010002a702762c1b182804042a0183511c4c02010e0502000001050081029f1e0008140103030303040500062001ff0100060a01008001d30400061601080100080101061201bd0201000400050401030306030005090101af020104000f0101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_103Block112 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨43,1,false⟩],49,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_103Block108 (.cons rankEightThirdlatecomponent_103Block107 (.nil)))
      13 259 0x10dbed9d118e919d05da85df0db899b30403afad0e8c16000b01ee0107660108ee04e3008206000801de0104cfcbcf0102b0c214a4030300890e00064c01083a010f9907ab00820303018c85fc9301b9bfe6ef01d09cdc9d2ed7a9b145b49edf72ee89bb0189cafee907058bb82495030200893200060f010303030304000303040900077c01020302030600020306006cbdb7830190a0d29c0bf8ced1239cd0ea77a2a09c0189b79380058f8fb51cb391ce70b8e18001949bfc9901daafe725bdcb8079c39ab2018985f19804ddedcd0190e79ccb0cbf998028c188e630a2b4994ca4a3ff01a0a9f3b11501c2a20ac303020089030306000303067500140101000100
      (by decide) ⟨24, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block113 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨17,4,true⟩,⟨23,1,false⟩],45,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_103Block85 (.cons rankEightThirdlatecomponent_103Block67 (.cons rankEightThirdlatecomponent_103Block46 (.cons rankEightThirdlatecomponent_103Block45 (.cons rankEightThirdlatecomponent_103Block44 (.nil))))))
      21 121 0x1c09284b1c4ccd701604c460303008901fd98dde1bd015cc506d202dd03030089210006040104010007040105000303040007410105100106120101c5020100000303030300800303050f000527010181021803300a58180c3801823c04030c0502000001070081001a000504010303070300180101000100
      (by decide) ⟨22, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block114 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨41,2,true⟩],53,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      25 413 0x18eadfc87028da9989701bafe9491031ffdd12bb8030300893fcfe5a544f6f9dd01d9b39687031be4e129952c00053001eeb7918f12ee8fa301c8daf2c90318bc892812000502e9016ca19edd01d585eb810289b89193031582f826d11400057b01eddae3f5018fc4e6ed01f2a2bab70313a5e225c30303008902879486bb0297b78597029fc8c4c50311abd425810303008931000d0b0107110107000200050101030702000648010303010700810600054a0185020100006483eedd019aceed61ced1830301b2a00bee17000547018da9e9edc30281beb0e9a301b1dcded7f5030496e214c517001601ba0101a9d6d5ef029983e39f01bef1d7e90304c1d014851500053001b8b9f7a501f5d9c7e90294a9b08b0303eea113ad030300894983f3fd019ca4c19d348c95df0303b3c412c42b00053101b6dffc8d01a1d2d1e901978bfcd703039a9412950303008914d29cd701afbfb3a301fcf5fec90303839411fe0303008901ba90d0c7268de6bf6df583c90302eded11d3030300897996d4ad5dcc978501e1cfcabf0302dab611be030300895e002f0101000100
      (by decide) ⟨26, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block115 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨41,1,false⟩],43,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_103Block114 (.nil))
      41 939 0x581efaf97ef0103e20196630303008932e3f4c51bf9fbb64087add3299db4c42dd3f29e0531bdf2309c0304008900004fef87a975c6e8f50188b2d9db0324889d2e90030345000603de013eb6bbe93bddd8d72995c28326bcdef113f4c89d2590ada80604c8e710b50303008938e4eb8305c885c7258bff8d46ced0a81d9ea0e70fcebc9e2f92b5e407e0ddf827a4d7be3cfc9b890fdbbccc25b3809744f6f9dd12af86e831f380ae1dc5a1f13d899bb747cac3f909ecb5fb14addebd33f1d8831503fc8d0fc70302008920e3948f36f2a0bb0d8e8886239d94b21cd690af0503bfb80fa60304008937f4c68d27d188c62edb95fe1eb7d8b725c1e5ef3ae08e97060380b50ecd0303008914beeaad1a97fb9034b1e3de2ba3adb945bd9687118abbca2ba4a4982295edf33cafd6c14288e7a426ddc4b52cb6d59846d0bde640c6eef811ecaebf3dc287c10ee7c78817c5bfa214c0d7eb1d9ed08537b8b8d31502e0e90e97030200892af3a5bc13bd8b9623fcbae1168ee5ab26ce94f628cadcbe398a8c892b9cb6d33bdbe69e24a5cbf843d0f4dd2c9adab73cda8a8202ee8b8413adbacf2eecb4cc3fabe49744ebc9b027f5c9f12db5af8a3df4ded51502bd8c0dfe0302008930efc4fe1ef5c8d818f7c9f631fbfced2bfdfe8b25c097f21fc2999038c6cc8732c8cda520ced0ff22e7c0dd10edc4b70aefc5d51bc7e7cf15c9e8ed23f3f8cc1df5f9ea03cfecc70bfbfdc43aca99a834cc9ac6150296f10db903d6000902a8018203030abe07a700820303030311e4a5f3911ce3cc93f905f6e1fbdb18e9e096e713bbcef8f701fcf5fec91a9e85b7c508dfacbd970837a706e63a000601a70118b49d86a001c19fb4b20891b4ace006c3d1879d15b1de9dbc0d93e5ffcb1c81f395ea13e3faf7f90831be06ce0302008904f3d2efa2028cfef8ea059efca98d59d4fdce03ebd2adf1052abc06be0302008914a7aa8ec918a9e3fecd1f899bdcc303cea6ebcb088df6d4ef0aaddec9c10eedaeb2e5118d96a7b70824d1068f0302008901fee3e7cf02d2aad2810982a0d281099e8dcae7038a84c3cd0521fb068303020089030302e2bb968904dc9b998703bcb7bbef031db705ed030200890293c9b78301c400057401029ea3ffe902a1abcbbd02a2efb1a7051b8b05d303ab16000875012471010a9d84aced01938acdbb05e3c3f8ef08d0cbb4eb01eeeeab9304978b80ed06d6a0cdfd08febda3d704bda9f2c7029ce099ff06e5c6c8a104c4fcefd9098de39dfb0d01f7c60d8f04e8030200894d00230101050401030305000400
      (by decide) ⟨21, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block116 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨37,1,false⟩],101,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 1170 0x596edb2ad0bf9dba98508c399c9fb0301b8c00c9715000c04920107d6f58d08a982a108d288eb0354fc08b6110005049201b7c7870101fef60ecc09000603d1014f81b2ad2d80908175e78da953e5eafd36c981a114c7def55daedc9d3badb9f170e1c9db4ee0a7af0adde2d775c682ab58a998cf36a7f6a37f8ef3cb5d8dd19f27b8b6b705b7948b4e9e91b32c9cef870f8085ab79e8a4ff35e5e0a713e4bdfb4998cde52797abb96ffea8e14dfd86b530e09cd90edefaad57c5f7d535c4d5a96af8e59348f7c2e704f4fe8f6fdd9de318a7ebcd0183908ba12bdad98b2734e906d20302008911a6b3dd01058bbc17ab03030089028adf89db8101def4d982e501879ff7d2ad5bb5c6fa9102b7d282bec5028be7d1e6a901b492f0b5f10188a8bfddd502ce8bbef0a702a2a18e988b01caccace7d3019ee1fc8fb702fafeb7d3eb02cf9486fbcf01f7bfa5cb9701cbd4f4f2fb1db3fa9db303a8f9f8c2d702d1a597929f02a5bae6ba834aa6f380f71ebcc2a8db02fe988ff5e302d2addf9dc760e0afb2d934f5fedabd0394d1cca7c502e8e79bcfa9018dd3a8969d61e8f7be810a94968dc90395da94b2ed01a48ce4c7ff78a2b3efe320cdd2bfab03ac93d0e4cf01bac6a0f9e1018edbf0a1c502d4beefb497270fa2b528b5039a000605ac010802ac0113edd1b9149ba2ed14b28bc70305fce319a4120006270115e3b283e30103dbb3130a000502a8010805850152bfa4e901019bab0bc00a00050284010306000303060012a2ebdf02c1b9eb0d9ff889034c84081700050e010586f7a50101e48c0e980a000601bc012cafffe70bfbb0a3608bcadb3fd6fb9732c9a7831294d7bf66a4f1f745f0a2b3018092d7b15fde87ed1ef4e8e50193b9d2e10186abfecd65f7af89258e908104d9c0bd0192decd8572a9fdc131c0deb9118c8ef503febae178c3a4dd37da85d517a5b69151c7eb8f31939bcb0185a3b68364eee6bf57e192ab37acc2e7018bbcdd9f6b888ddb10b189990184f5f395448cd48d23d884c95dfab9c73dc5ea8377e89f81272fa106ba0302008912eab0a5010dd4e327a501b600062b01030302000c02fc0102f2d4af0141a00885030300890380e0d10101c3e20df7030300891b000602d70103030603000502ca010f86c99b12d4f7cf049cc0b707eaeeeb049dc2ef07ebf1a30f88ce8b12d6fcbf04a0ca9707eef8cb0f8bd5b312da83e70f8cd7eb12db869f04a2cf8707f0fdbb14c2ded502bbf98909d8d5f10da784a509d9d8a90da886dd14c4e3c502bdfdf909dcdfd10dab8e8514c7eaed02c185a114c8eda502c287d909dee4c10dad92f509e5f5c90db4a3fd14d180e502ca9b9914d2839d02cb9dd109e7fab90db6a8ed14d58ac502cea4f909eb81e10db9b09509ec84990dbab2cd14d78fb502d0a9e90fa28b8312f0b9b704b8829f0886b0d304b984d70887b38b0fa48ff312f2bea704bc8bff088abab30fa7979b12f5c5cf0fa899d312f6c88704be90ef088cbfa314dea0bd02d7baf109f497d90dc2c68d09f59a910dc3c8c514e0a5ad02d9bfe10faba0fb12f9cfaf04c19897088fc6cb14e1a7e502dac2990faca3b34f38a507cb0302008902c500060a01010400810400190101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block117 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨79,1,false⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 455 0x3030303040007cf080005080107ce040200000303080006320102e102010000060005010103080003030800010600810b000a0397010289020100000303030307000303070000000013000602b5017a82a5039590b1018785bb0375af09cf100007300197b29f0102e08e10d5090006200101a480c30148fa07cb03030089030304bafceca5010783ec1ad21a0006028f0102f283a2bde902b8f0bc8eed01c6caefb0f5018db88981f902a78ab894cd01edf7d1e5d17bd28587d942bf9ed8dd0281ce82ffff01c8bb9cd1835695cff38b1d82e9c48f01b6d598d6e37dc2b2a7e70b9ce5c9ef0389baae98b320e3c484ab039f818cd2ef02acdbbff4f701f3c8d9c5fb038d9b88d8cf02d488a2a9d301e1e2d5cbdb01a8cfef9cdf02e7ded3c48102aecbed958501bca6a0b78d018393ba8891029ce5e99ae501e3d382ebe971adb68df1389acfdef501f7a9b4869701be96cdd79b4bf180f9a312de9acaa701d1ecfef1c90198da98c2cd02d7e8fce9ef27158bc52e930302008901e90006060100000000030375f5f7c50290f2e98902deb1a1eb0308a0ac1cef1a00062101478e9bdb010590d216e1030300891ee5edfba70101bde7f5018aba030300891f000b0101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block118 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨79,1,false⟩],83,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_103Block117 (.nil))
      14 90 0x51a010885020300053a0184040203000e44010e4001028d02000b4001050801008000000000030308f104010c0006140104ad02010000060007010103010007010107140101dd02010005000504010303070300060101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block119 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨37,1,false⟩],69,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_103Block116 (.cons rankEightThirdlatecomponent_103Block118 (.nil)))
      18 233 0x6d1fbd7e701f0d1e3f702f0d88ff9030cacb11e8215000d69019a9fb0c7010ae5b71d990a000e73010a2401630201000400050e0100010005040103030700010400810303070b000b01ac0101d5fdbef904d5c3c0d101c796c09b0302bc970e14000d210102f0a38b8d05e2f9c9ad01f6a8c38f0301fca70de90303008919000604010600030301b89ffb03afe69f018ff7b5035fcb08d7150006100104a8dff101029ee30f850a0006250103030200063101030304e9c6d1e303e7838fdf03a5e1aedd0306dca91a870303008900007dced6e90101cbff0cd7030300890303062e00200101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_103Block120 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨61,1,false⟩],85,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 142 0x30302000628010401000552010400010400810600080c0101890201000006000e0f010801000c7401092101051b01010600810000018302010a000750010303030307000303070000000280a2a902e5b7ad039881ef036ef609ad0303008901bd96a88d01bfaaf9a13fe3d38b0320889438f435000610011eaff1eb0113f79d2cef030300890e000d0101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block121 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨61,1,false⟩],83,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 815 0x30301b7f107000c1e010a05ed01060483010985040100050005040106150151d9020005080151d80402000003030303070b000503c701048d02092b031c4160130d10040c010c05048b02030000030378aacb8d01debcedb14a94a4bb0321f206a90303008910f7edf291359fe79ae51083ce8cdd34abc7b5b10e9b8ec1f532c387eac90da6eedcc131cee8859508e1cfe1bd2d89c98a9107edaffc892c95a9a4dd0684f0b1a12aace9d9f50590d0cbed29b8c9f4c12091c3d0ff0dc3b789fb1f9da3ebcb0ccf97a4c71db4e4a0e30ae6d7d9df1cc0c4bbaf09f2b7f4ab17fba5c0ab05ad98f9a7178785daf704b8f993f3159ec6908f02d0b9c98b14aaa6aadb01dc99e3d707cee99f832bf6e2c7d706dac9b9cf2b82c2e2a304f289eee7299a8397bb03fdea89b328a5e3b28736aed0fe8723e0c4b78335bab198d322eca4d1cf33d1f1cdeb2183e586e732ddd1e8b7208fc5a1b316e8befdf1049ab2b6ed15f49f98bd03a692d1b9148bdfcdd501bdd386d11397bfe8a149b3a19d0ed2a0ed9d32fa9a95f10dde8187e93285fab0bd0bf5c1bd81309dbae5d50b81a1d7cd2fa99b80a1268294dcdf13b48895db258df4f7ab12bfe8b0a723a5b5acc310d7a8e5bf22b195c78f0fe389808b06bc82dcc92ae3fc859d05c7e2f79529efdc9fe920c8d5fca70dfac9b5a304d3c391e14f65d60af903be000601e2010512018ee3850102d09812fc09000a01e0010aa4ead8b70bc2c9a49302b6859dab03d3e3e98709e8bce3d30b869bafaf01f9d7a8c70397b5f4a309caa5e9a10ae884b4fd01dbc0ae9502f99ef9f1098df7f4bd0aabd6c099019f92b9b102bcf1858d08959c8af509b2fad6d126b6cfe901c4959bc507d8ee969108f6cce1ed0bb289f9a50187e7a6e107bad79bdf08d8b5e7bb0b93f2fef369d0acaf06fea9a6fb089c87f2d70ad7c58a8f2da2b7cb06e092acc907fdf0f8a50ab9ae8fdd0f8bbd9906c1fbb29707dfd9fdf302cac8d4d12748ec08d1030201c6000612012af6e0950115dcb134c20a0008410103030200063b010aaea8870aa5b5db0aa0fcc5030ad88620ed0303008946cdd8b90106d2b419f30303008919c3eac5bd0101f5e999019dc8030300893500110101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block122 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨61,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_103Block121 (.cons rankEightThirdlatecomponent_103Block120 (.nil)))
      14 106 0x20005010103040200051e01072201bb020103000c3d0104000000010600810009000a4701a502010300081d0101070081040014010105040103030803000501010b2c0103030200091f0101040081040006120179020100040005040103030703000a0101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block123 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨59,1,false⟩],83,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 165 0x52101063f01008002000601a801018102000b190105400104000105008100007502010b0005160105120101060081018d020108000819010701000509010107008104000d640103030303060003030700000069020d33033f1b50231101010a05020000030335bf8cfb0172d709c1280006180156c99cfb6ece82c77ad0b5ad032193a339ee03030089000022b2f593010cf69424900303008903030629000e0101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block124 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨59,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 93 0x30303030600071601d102010300093301052d010400000001c20f01cf283d5e7a1f4f660f010c130008270106008103000801010d080103030803000601010612018f020100040005040103030600000000000189020100000e00
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block125 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨59,1,false⟩],69,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_103Block124 (.cons rankEightThirdlatecomponent_103Block123 (.nil)))
      21 223 0x65001040001ff0400061201008002000801840101af02010005000b1201060183010400030307050006100105350118cf0401000500050401030307000400063c01030307030005420105e1020d262205200c045e320907010c0505dd02030000030304efedf905e1e89d069ae5af0361b00b912a00085501030305b502a600820800081b010bcaa9ef9b0101a4a30c850b001046012ad3f8c90125be05be0900052d01e7d58d9903afadf2ad03939aa4f7030aeafb21b4030300890000000011eaa6ee94d10104a7b114ed030300890303060003030633001e0101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block126 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨37,1,false⟩],61,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_103Block119 (.cons rankEightThirdlatecomponent_103Block122 (.nil)))
      16 109 0x303020009670106530107330101e10201ea0182070b1b01ef080a1c1b0a0502000001b50248484678063b13019024045c06040101011005022c000801010d2401070100070e010604010401000504010303070000000007000710010303030306000303060900060101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block127 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨37,1,false⟩],151,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      20 553 0x1785d3b9e6b717b2c2c99cbd0fd3e9c8dbff0315e205951700066d010189eb9eff1690d6cb01ddc6cff10183da949549eceffb01d7b5c587019dc8a0ed0703f4d218e3270008018d010c89b5eedd12e0a7f4a30d81fda78f05a7c5eeaf12d5a9f9bb06a08da6e108919c97c50ee88e9d8b0989e3cff70fe0d5d5bd0a0198af0dd538000a018d010e93b19bd8e51586beeee597078294faa1dd03149505881700066c0125c3a6bd01d581c3e101ac8f83d301b883a0bf018f90e0b13dabe09514b9a0870703cfe418a626000802d70113d2b7f6bf09c9b3bde909a3f6bfe506f88ecfc506d2d1d1c110b6998c930fc5e2928705bcddd9b10597a0dbad0efae895ff0a018d930db438000a6d01129a96a5d89b0ec5e2c1e7e904eccbc0cda30312fa04fc0302008905b3feb90103b48217ec25000601bf0112e4a993f903d08ddfe70ec1e994a3139b9ffec309bff2a4cf0ef8dffeed06b3dfffc10beccdd9df02919fffeb07ca8dda890a0184d90d94030200893c00076701b4c3e2aef59d768aebe4e4a302eaac85ab85af71c680fae6cf02e5e79ac187db27aea3f6f6e102cbc8ad9cb8c50d8fb6d2a7cb0281b0d098c8d702fbc19cfbd99d0a119c04e9030200890303064d0005100101c101ba008203030609000508010303040300074101030305e6ef9f0102d7a816d103030e0008290108310108f99edcfcf11784e6f7c0db11dabba9b6b9030dc904c903020089000000000303062200070601010400810400230101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_103Block128 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨37,1,false⟩],105,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_103Block127 (.nil))
      18 584 0x5a390d4c30984c4ea890381c1ce8304d2a096a50442c907c31900063e0106000b99e180ab0cceb4a7b71b91c095e503ddf5d5b912a181c3e7638bba8f13d5d4eaf30fa697a8bd06c79ca3d10297dee19b0a22c7068a38000701f501ee93fded01d4b3c1d146f1d4e301faf3bdcf6db1d0e153d194c501c7b2c59707069ae61d950302008929000603d20105baa0bb0102a5a2108b03030c0008740105afb9e59f05fed3c0ab06a6a0adf10893edbf9508bbbaacdb098ad487e709b2a0f5ad0722ee05fc2800064201078c0285040005029701050381010bcec8b70fbb8ff5078a858504aa95b50c83a4b10fefebef06e6e58b0ad3acc902a2a1d9068ee9970a01fbda0fe62e000a01a30119d59a9c811ad0ac9bb51b8df59b8f1dffab99ab1ebcf4998509d6ddddfd1fb88698b90a94a6ddd71ff5cf98930ad1efddb10a1f8205d1370006620101b288c0d701b4a2eec334deb6d93badc09d01bd8ca5f301bfa6d3df3fe29bf50705c9b21b8203020089000000000ea18ba50b8ccfb704e3d7db02bae7bf0c9c89cf0987cde1069780b90382c4cb0ce3e6db09cfaaed0a01d98f0ef45c000a720106c9f5f29508bc8688f903f1cda39b09c7fde7c704fdc581e906efd598cd02a59cb2ef071ce005c62800074001f701e10082050006580102d3cefd0df9deeb04b1caef08a3acab0ee5b29b0a81a89d0dbda08108d996830f9b9bf30ab791f50a01c9a20ed6030200893200063201020100051801030305e0d3c10104bd8819e90303008900001200080a01050101030600000003030303040a001e0101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block129 : (⟨[⟨3,4,true⟩,⟨7,2,false⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨37,1,false⟩],251,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      39 459 0x3036ea7bbef01ccc4c8f86e9498fa018dc8c7fd2f9897ff050399dd1d811e000501d701a4b3ed8d0186e9e5a90181f2e4837884e1b7738de091050387b91cd70302008920000502ee01d3c1e9ca2beaf4c904cbd1abd87ec5b5a301fbec80b8059eabecb253f9aae803f6b996e20802e3e51bf90302008958bd9efa6ad6b68c01bdf694a073e381d501c782dfe90502dc9f1bdf4a00053001d7e586e10399f6c1f9019da1d7cb04a3b7e6b902faff9fc502a6e2fc8b7eaab5972a8e91dd0802cdfe1bd32b000601e7013ed3e9ab0102a2871ac603030089019e90b4d501dbf4bab9018dbad19301fae6bdab01acacd48505029cbf1ab02d00053101f7b590ab03c2c5eca404eab0a2ff26a5d4fa019697a48c01ce908bd502be81dae702f5fac2b00802978e1aa50302008901fb8dfcb50286d7d08553d9fee7028cbcb9ed59bee8cf050287f71a900302008905a299a5cd058d99e5a701e0dde1ef03f7b0cedd01d9ddf78d4af4cba504ff9a8fe303f0b0e3fb0801f8a219c803020089738ef5d702a8c89ab904e79ec4cb03cfa2dfb50383a4ecea068df989c705c1fb96fc01eba987d40801ece919ab0302008901b30007010103020302030500141801010400810400370101000100
      (by decide) ⟨125, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block130 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨37,1,false⟩],235,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_103Block129 (.nil))
      35 483 0x301000501b20130bceccbb303b3d0aabf1094a4999129d5cbf6b536b69fe5870544d70baf03020089548eb2902e89f6b321d2c7a05cf29b8a509bb1eb4c88f7ba3fb28e9b19add2be0803e0e71e8b4800082a010203079d06c3008252afeeb63199d68f3bf1a9ff51a0d1df5bf8a5cf050191d211a6220006320100003ee68c8e01cbf6928c14f7aeda038cbdacd70292be958b01d5bec9a55bbfb1d91ebfe5f30803c9e81d2b000766010301000d660103030203020308e6068b008234b2a6ab16ba90b711bbb7b907be85bd02bfacbf0576cc10912500062d01082f0108f806830082318dc8df66cbebb136b6a29b48a0ade1188ae4cb056faa0ffb030200890000020327000606010601cd012f858e8901ecc5ff8963eaa5c501a9ff90db4eecd58321a3b79701c2cade85019581c099085d840f960302008922aec7e14bcceea727eeabfd35cde3bf11efa1950557fd0f8a030200891c86daa77eb5c1a701bba6ab8501b3c086f12a91eb8d01f0b0f0cf6782d4eb22abc6f90852e00ee10302008901d6e2bcf301d0c0f2c501fce0c8c52880c29745c0a69754a0989771dffc970180bfee97084ef80ed0030200890aa3f4c5af0d82c8f7cb03b6d1c1e504abc2fd990eecabeeb3050af105b904a803020089020303030401cc00420101000100
      (by decide) ⟨117, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block131 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨37,1,false⟩],181,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_103Block130 (.nil))
      18 600 0x603f00102f0dced2daae9b525a69dda0371a00d8803020089278c8ff0238c89bb020698e222c923000601f6010a03ee013ffabbf31bb4be9f4bf7beb10991bfb539d4bfc7056ba90cdc030200894ddfcb8a4f86a4fd59bbf4955ae2ce885b9a96d95ed6dbe15f8ea4b260b4fea50805efa121d443000e01ff0126cb9d9b31faf7a226edeafe10d3d2b605c6c6920501859d13aa1a00085d0101c9ea8ddb56bfe1a7038eb0a38702bdc8a2aa1ceacb8d0184e5b6ad02d4db8ced03bcd5f88d0868870cd30302008948b3e5b73d8be69543effbcc38c7fcaa559c81e116cffec433a483fb27fc84d90805d8b121bd55000d02ec01077401179b9fc3010185d713840a000901c901f5f8ef8702b2c6c19b7cd2faad34e485e10290edaaa502fef1fcc75af9e3b701c8feb5d9085e9c0cbb030200890bc7c5d93ed6858a52b9c1f624a3f1e035a8dc9b5caba0ac0c8bfba03f9abad1080593c620fc03020089570009028101823483fba116a6a2c52de092bd07b7b6971ef1a68f05018cd612be03021d000745019ab9e7d97986bedd03c7fcb69f02e7e6cdb528acea9f0197fee7b502f7a2e1e103e6f4def708548a0c8d030200890af8f4e3529a87fa0204ccc820823c000831010201000531011ec49ff325be8ac127e6d8db034e930be2030200894be5b2ad58d7eaa30204a38a1f92030325000a540104000184e6eca101a88c9bcd2ca2a48b01b9def3a33df4fbe1054c8d0bd50302008947ec9895368ae9e809a486c758e6e7e11283cdf823c2dcda3e83d2b82ca2a48b080494df1eef030200890000004f0007060103030303060500200101000100
      (by decide) ⟨90, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block132 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨37,1,false⟩],129,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_103Block131 (.nil))
      20 597 0x20319e917ba0082020312c70fad00823bf1d3aa51eb96983eef8dfa54e8d0e85c9191e235b189eb3cd9cae552d38dd30804fed728d136000f04b501073e0102031dee0eed00822fabf0894690b9c639ece6a050d1afdd589dc89c33dafccd3ba7958c528bdec90805c58327b92e0006610108039501040028d78a9723dc9db60dc7d8dd619efee04b8aba870569e40eb30302008948a6c5d21cf5e8d40205e4bf268d2d000a6801238db19f03b284ccbb02d1cad7f50190d6eee9309cfaa30553b315ed1c00076a01eba4c193028aefe4c701fae6ffe563d5e4d901dad5b6a153ccfff701caccd1bf43c49b950868b10ea7030200895bfae9f6389ee0d70205dad825ed3b000a01f40104f5ebabad06d2d1d1c104a4d8c8bf07c184e4cb05938bdbc9055fa515b71e00065a0102f7f9ace701a18fb7e37da8b9cd02db9e9ae735dabda102b7b79cd111f3bf8b0293d09ebb086e850e830302008915bbe4ec2dfd95bc2fbffbae4881abfe2fe0b78130a1aea71880b9aa30c1e9fa080682a3258f54000a01cc01708e86cb1d9afe9351a98d8d3ef38b9d35d88aa573819a9769e6999f23a288b50868d71584250006019d0101b2b4f7b10280b3808701c7b5f1e90287b3a8ef55bbd5ad01ceb69ad11cbec78f0195b98cb3086ceb0de22b00054201b186b80f8cb2d50205f9f124b703030f000d5a0105540104000cc5cdd75a9ccecf35d6bf800181888f8b5cc1ffbc056cb00d1b00052a0156b2fed129dceffc49bcb8f01ce6aa9b4ee1daae59ac9daa2a83bdf65ed1bee80805f6d623ae030200892a00060b0103030303060500240101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block133 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨37,1,false⟩],81,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_103Block128 (.cons rankEightThirdlatecomponent_103Block132 (.nil)))
      19 581 0x90a010a37010528010cd3fea3dd1c80f9ddc111b29c99c323d7b7bab31988d9f6b505029bf52dea1f000743010949010303060000000190c3e9ef018eb39fa501ebf582b701aceea7bd018daafa80028ab08acf01eaecdd924ea49f86080392d32cc633000803e701030302000603f5010606010518018244ded7992ef9f2e50204f4b529a30303008913000701011903cd0104f3dce69118cebeb59f11f6e1c6e70ac69adffb03eebdf1c317c99fc0d103c288f5a9179ceac4b703b3a1f6cb10c58dd5ff178e83c5d9249fefa58d2ae8e594e70d0187c009da47000c52012fa98a91d507c8baa6b721fed0bb9321c1968ac306fbd1a9d31496dcb4812ebdc3fcc906dcf491ab18abd89f9321938aa68725c6e3a9c12eae95b0b532e1eeb3ef0d6c90098646000601d40106000303060007c4ccb68106fdd4889b05efe3accf11fad484d310ece3a98710a5eafba10cfc98e8bd0cb5a0bad70ba7afdf8b0ae0b7b1a50a57b608a73d000852010203060015c198e3f93fe8b6e8830c9884dfdf07f1becee718b0c3cedf42d7e1d2e93085b9cab5169da0c6a30ac291c3bf26dca5c69b34e9afc7c90cf48cc2891b8196c3b70d4f8907fd03020089020306000db0ddd8a90fa2bea9fd109baed2e715f0d0c7e316e9c0f0cd06d4fad28518dba1c2a107cdeafaef19d491eb8b08c6dba3d90a21cf06a00302008903031ddccdef01bba7b8bb0189bb9f815fd5a3e52de98aab01cbb3f4f70199c7dbbd070685ae1e800302008901b9000617010b8aaaf10102c7e110c6030300890303041100180101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block134 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨37,1,false⟩],53,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_103Block133 (.nil))
      18 351 0x303060500070e01091c010501e501329726fd0082020338ab10b500820e000a02bb01020302000801bf01098fcab903f5c6e80297c5cd01ccd58ef201caf78dd75fb2c2cd5dd4c1b24fe4b7da4e86b6bf48ecb2ee1f9c95e61a82929518a490fa019fa2c1e8019dc4c0cd0ab487a208d686870198aabcfc03bc82b6019390b9ab0191b2b8901501e1e20bac61000601c20106000303060049a3d9f3129ef29719a69c9205c6869d0ccdb098458ddde14c9587dc38b4f1e73fbc9be208b7b48619b1d7f42ec7d5e535ceffe021eee9eb28f693e63e8c91d71001c5ac0b8403020089020306000203060000000303030371d481c701c08dc0b301e7aa9fe901d1b3beed01f8d09ea345e6bfcf6d839f850704c8ca22a103020089018800063b0105cfbdd10daeceaf0ce2d5ff088392ff07b79acf0f96abad0db2c29d0587b98f04bbc0df0c9ad1bd0a02a39e12f30302008903030435001c0101000100
      (by decide) ⟨26, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block135 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨47,1,false⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 247 0x30304cdbbef0101a6c115ce0c00062c010a01ba010601000736010491b0edc501e2f0aef94bd08fd30307dee325b714000601d10100007debd2e9010580c81a970c000d01cf010f2b01029b02151301a547351436180c0606010c050213000c1c010626010601920101e50201000500070401070100060601092901040100051f01070100056c010297022d71182c040e01bf0f040c04010c0502000003030303060003030700000001b90201000004cedf8b03f4e3d703c7e5fd03018ffb0ad40303008901da93e1f738deeef368d684910329ced540ea0303008900002780affb0114aed52dad030300890303066700120101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_103Block136 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨47,1,false⟩],49,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_103Block135 (.nil))
      17 87 0x61001091c01051a0108480105a102010005000b1201062c01040100050401030307000000060005010103008003030303040800051401068f020100000303030306000303060f0005090102c502010400130101000100
      (by decide) ⟨24, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block137 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨43,1,false⟩],83,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 246 0x6019501077301ed021b1b2a270106055d480c060402010e0504eb0201b606141c4919024d0f061e0606010e0504e902052a000a2a0106300103030200062f01039b02303d260d2e322d18170a030d0c050200001400083601070101030080030304060007018f0104d9020a27141b15042c01951f1927010c0504d70203000003030303070003030700000002a10201000004f1c5af0190a4eb02d0fbd903019dad0b92030300893afa868b3e82bdd701c098a89d032dbe9643e35300061e0122ba9df701549508930303008902d891acfd011ca39835b818000613010d93dca891010896968502c5870303008911000f0101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block138 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨43,1,false⟩],45,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_103Block137 (.nil))
      16 363 0x7370105010107190180010006170111d7020005080111d604020000030308000a0293010cc10401040006140107ed040104000801010801ed0106e3040100003798bbefd30138e216cb10000601fa01030303030ccab7b8b50dd5e1eca90fecb6d49110f7e1888504d8b2a1c905e3dcd5bd07fab1bda50985dbf1995fafd69301eada8a870481aef1ef058cd9a5e30ac5ada9a70bd0d7dd9b0de7acc5830ef2d6f8f70cb9a5e5cf0dc4d099c30fdba581ab10e6cfb59f04c7a0cee305d2cb82d707e99feabf08f4ca9eb34e9e83ad01d9c8b7a103f09d9f8904fbc7d2fd0ab49bd6c10bbfc68ab50dd69af29d0ee1c5a69106bb998b8b07c6c3beff09dd98a6e70ae8c2dadb02c296bfd503cdc0f3c90cff97c2c32706f0ad3ec70302008901cf00080801064401030301b4b9af91039aefee8d0188facfaf0305c3d02790170008230154f683bf0104fdf81eed0303008925acc6f9db0101b8b3d801bbd6030300891f00150101000100
      (by decide) ⟨22, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block139 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨37,1,false⟩],39,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_103Block138 (.cons rankEightThirdlatecomponent_103Block136 (.cons rankEightThirdlatecomponent_103Block134 (.cons rankEightThirdlatecomponent_103Block126 (.cons rankEightThirdlatecomponent_103Block125 (.nil))))))
      20 174 0x8a8b2d7b4fad30104e401a20c0006190126b2ecdb018db8d0b32f92f0910320c8a433fe0303008900001900057001076c01019f6000823599afb3011bb590289b0303008913000a5301051601050c01000005810400063701008003030303040700053501049f0221112827150b08047a1a3017090c02031005049d02031900062001051201a9020100040005040103030603000514010293020100000303030307000303070f001a0101000100
      (by decide) ⟨19, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block140 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,6,true⟩,⟨23,1,false⟩],53,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 219 0x601e201158889d51780b2d117fcc78f0302b4e30cdb0303008903030303060021f8d2d32abfee8f2ee3bbed0301f3be0be4030300892382f6d123fcd4810bfef1ab0301daea0bcf0303008906fcf79317fa8b8b07fe83d90301c0bb0b95030300895e001401880119ecd6a51288bc9d26d180c7030280cb0bf7030300890795ccb5118698b115febeaf0301ebc00bcb030300891585d2c71dfde98f09ffa3850301d3d30bb6030300892682e1c902a8e98521b18fbf0301ba930afe030300895800121c0103030303050003030500010300810e000f0101000100
      (by decide) ⟨26, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block141 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨17,6,true⟩,⟨23,1,false⟩,⟨47,1,false⟩],49,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      19 754 0x8989af30aad85c606ffc69a04ce9ce801a0ddbc018eb9db09fea38607ccf9d4049fbaa806b4a4fb0bbdd1bc01b593b80aa4fce345f0dd09b5da8807f3d3b104c694850bcac4db06dafed801c286d70ab1f0821548af05e30302008909d1b9e40ac5bd980aec93d401849edd01aaf59907ebbdca089294860ac7c7e60aee9ea20be2a1d606e5949f07d997d307ffee8f09ce90cf09f4e78b0ab5a1ef0adbf8ab0ae8eabf0bcffbdf0bdcedf30c83c4af153ef005bc030200890aa9a8ab03e48ac805d6e3c408cf82cd0ac1dbc905e3d0eb07d6a9e70acec8f023f99505fc848902c7b8cd089fc3c10a929cbd0c8d86c301e2b6e86d92ef02dfebeb07bac1dc08b7f6df75a3f902e7fcf51537af05b10302008907f88aed71d3a202cecea60498fdef05f5f8f302f1d6dc04ced1e0069981a907f5fcad6fc4e205ced3bd0ae5c4c92596f601ac8bfc0389878001efc6bf03ccc1c3089ff88c08e3b2cf0199c0c102f6bbc5152fc9059103020089030303aee3deef0199808dbf31f5cbf201829b81b01b90bfe301c9e9cfc602d986ebf243a39ac203c383cff703a0d5ba8801ad9ffec7018af1e8d802dbf98eaa0d279f04f50302008901c5b8e39921aab6ef01c2a2b9b30ea4bc8b01af9cbecf0b8e92a504e1bed902c9e7edc7029286a69701cb94f36df7f9ed02c6d1c3e103b2fea8db0d22c104dd030200892ad8fbef59c5e19155b4e69d34ad8efd309c94895f88f9ab52d688cf1fd8a8b91bc7adc54ab492e70a1ed104ce02b30302008904ad001601cb012094bea122dfce910bcac4db0303facf0fa40303008902adf5af07ffee8f23a3bbed0303b8960ebd0303008927fca3ad0a929cbd13d7eab3030383cf0e9f030300891587cecf24fd90fb2cf7f2910302cd830dcb030300892acdf5af199fee8f2983bbed0302b1d30d990303008926e1b4d11ecba0bd1ac096b3030292d90d820303008923e8cc9724a89d9f0c8db4b50301f1cd0cc2030300890b95b3e520debca92bc380cb0347be07860303008903030100008101b500230101000100
      (by decide) ⟨24, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block142 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨17,6,true⟩,⟨23,1,false⟩,⟨43,1,false⟩],49,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      23 919 0x3a1d4f306bdbab90bd0bf9803f3c2b40986c7930aa8cbbf039ea7c707ded3ba54afc203f095880593f08a08afd5d001a5b1d804a5cefa09b8d3d905e5ddcb0af8e2aa3790c801f79f9903d2f68e08e5faed154f8d06845700055b0191dc9237a6f503cdcdb304c5aff507dbd6b308ed9dc70c83c4855dfdf003f4a4ae0199ef91048196d701a6e1ba04bd87f8058cf4a408a39ae205b4eaba08cb90f805c8e5c505f0dbdb02eeb0a80684d6e61544dd05dc030200890384c69e0b9f97a509f3cfb50bb4b98c0a88f19c2bfd860b9ddded419eed0bb2ffd407b0a8840bf2e58907f08db906c4c5c907c58c830699c4930885afa006d9e7b00296ecc302d78fe00ab1bdca0985f5da153cc305d001b10005028001ecf8910c87f6fd0bb1e9840680f9bc05aaebc32884fa0bef9fd806beb09005e8a29703e5f8ac0c8dfb820a8bd19709b5c39e01e0c0d1018ab2d80484d3d603aec5dd0ba5b1c401ac9bf209a387d908ccf9e015348005af030200895ba7cf05efb9f103c1dd8a098ec88006e0eb9907add9bb04fffcd40acce7ca089f8ae30195f4ae05df8cb90af39edb08c5c1f40899d0fb05ebf49401f584930be4d0830b8086b604dbb9ce03f6f08101c9939a152fdc059b0302008931f8fbbb688cbcdd01d4b3bfa101adf2919b029a9993df02d0acd58101d0e4fbba0286f8bcdc02cf92beb402f39fbfa00385a5ffd603a9b380c203bbb9c0f80d2af2059201fb00056a01d7e7ddc503e08bca9b1ea9ed9702d9c1deb70380f4dccb01a083ee8902969ce8c535abfa8301f2d4ecc35cdef89711e3fe8102e582e4ed029a87ead70d25dc04f9030200890de8a8dff508a9a9ba990a9af09d970dfdfde3930fefc4c691050b9402e401db0302008901acf893cf118dcbd101c2cd96ed01938bdf855080fcd501a8e0e2a301d48ae8df38a0a0e15d87998501e9dfebfd01b5e6fed34df5a3ff19fcb6d50d21be04e902bc0302008901af001a01df0127d9edfd25fdabdd0cd4b99f0304a9df0ffc0303008926fdc6e310dab0cf05c8e5c50303e18f0f922800052c019ff7d506c4c5c90296ecc30303a7d60ef2030300892aade0d72e8dbda32ffdabc90302ec800e9a030300890fede1c714e2eacb179daf8d0302ce8a0de6030300892ef5b0ed0690e6b922d3e3fb0302aca00dce030300891ad1accf04b6d7a711e3fe810302888a0d8a0303008901fbefed23e4a4951c9decfb034e9107af7e0006100104e8b4fdcb013af506e80303008903030100008114002b0101000100
      (by decide) ⟨24, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block143 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨17,6,true⟩,⟨23,1,false⟩,⟨43,1,false⟩],45,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_103Block142 (.nil))
      20 129 0x20308d506b300820800052e010b14010508018b01000a360108220102c50201000500060601050801070100121601af0201000000000303030300800303061000053a010195020100001180d1ed0ea3a88525afa4bf030193fa09e5030300890aaaeafc9f029fb4a5db05ec82b0e90303bbf010fb030300893500210101000100
      (by decide) ⟨22, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_103Block144 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨17,6,true⟩,⟨23,1,false⟩,⟨37,1,false⟩],45,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      29 652 0x30db84c929ebc7d90df997f30304ff8512a5030316000b02e3018202030ad4069400820303000003c8fdb501a1f59b0a9382d907ebfabf04bfdfa606d8b6b2063cb705e5030300890294f4920c85deb6079597af04e8d8fc0c95bacc09e18e8e0637bb05cf0303008944b7fb07c9f6c109f6b683049fe0e506cca0a705b39a8f07dfd9d1028984b304b5c3f50bbb82bb06d4abb801bcc1a703e980e9048eaaf206baeab40aafd4a23eeb8d01a380a307c4a9d308a8bee90ad4feab1531ec05c501a600056b01b8da89f302e7d195cd01dcaad1e9549fe9f903b28e81ad77f0b1ef01bf91c1db02ee88cdb56e92d79501e2e289d1029d89e2ef0391d995ab03cc80eec90d2beb05aa030200890e9bdfc1c30ca8c3acf704decac0c1048dc18efd0b86b0c9ef050cfc038001e60302008901a1a98bf927db81d329899ad333fae2d335a8fbd301b0a59ef901b4afe9f93ae1dfd3018d99aa973c8ff8d313cb9ff101b78c9bf9018ec7c3970d26f5059902cc0302008901af001a02a2011ea3a1c31af9e1b719a581b1030583c5119c0303008905d1fba517b0e8a507e5cdb70304af9210a9030300890f8a82a31bb6c6db099297c90303ecb01086030300892ecac1c105feb6dd22cdd4870303a7830fa8030300890add8faaa8acab0105bb01e26400066801060021afd3a31ca3d29719ddd1d10302dcf80e130005400126f1c7a917d3dab128bfb5a30302b2f30e8d0303008928d099df18b38fff28df9cbd035ae707f9030300892cbdebe51a86d7dd29a5df87034dd907d60303008904b8a6d9a50144bb07ac4a00061a011de7f3faa31de7d3bfef09f7f195a5033cee07910303008903031ca681c1f9249382ebdd2889c3c0cf0336ba06f703030089010000813600370101000100
      (by decide) ⟨22, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block145 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨17,6,false⟩,⟨23,1,false⟩],33,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_103Block143 (.cons rankEightThirdlatecomponent_103Block141 (.cons rankEightThirdlatecomponent_103Block140 (.cons rankEightThirdlatecomponent_103Block144 (.nil)))))
      24 504 0x53ebed8e870103f90193604b0303008957babc02859adf06e5f6840893d6a75788f502dbf28d061beb03872b00065101060000000ec8a28d2997a7b51e8498db0305818a138f16000e03ae01768bf68a8a019bdfbceda339c8e28ade5f9ca8edf701a1d4a0d6bf1fdee2f9fd0615f502eb01b2030300892b000604010500030303030500029b96fe0c90fdc40baebce9059ab79104b7f6b605d1ed8804efacad0af8cfac0a968ed107eeccc001cfe48f0bc5cad50ae389fa02cbf8cd01e9b7f204cf84a203ecc3c70bdf9eb801c581b609b7dca708d59bcc152c8e04e703020089020351d4ae870122e404ba029c72000601fd01064d0101d890e8eb22c1c18732afdec801b1a1cad001c18fe8910bc0c0ad3b8b98f00280c8de95018ce3a2e80290b6fbd602d2a0e88d5ae7d3f2019cd1c0a90d21d204b00299030245000601ae010203030302d1deb89d0393f5c8f453e7898f01eddfd1d902f28df38703b4a583de02fcf386d503bf8a97ac0380bfb7ef7efbd7c703c2d6c8c601c192e89e40b0f88a0d169c03e502894900054901daf7cce7638c819902c5dea0ad01b69daced0398efcc81218480b301dfe682d702d18f92a101a28dbfc94accd69d0293b6cf9301bbf5e5e70384dfdedd0d129d03c702820302008903030ce6aaccc1010eec03ad01fe01c0030300895c002b010100030303000500
      (by decide) ⟨16, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block146 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨17,4,false⟩,⟨23,1,false⟩],33,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_103Block145 (.cons rankEightThirdlatecomponent_103Block139 (.cons rankEightThirdlatecomponent_103Block115 (.cons rankEightThirdlatecomponent_103Block113 (.cons rankEightThirdlatecomponent_103Block112 (.cons rankEightThirdlatecomponent_103Block111 (.nil)))))))
      21 81 0x400050e01050101052d01000303040400050401060c0107010103070200051d010adb02000508010ada0402000003030080030307000303061100061e018b0201030019010100030303000500
      (by decide) ⟨16, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block147 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨31,1,false⟩],133,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      17 183 0x32f0f3cf0158d809e8090006130106000ec6befac10101a1f40ddd0d0006220104000200051e010b019901079bedfb010195850da10a000620010303060300051d0112bdbe8d07f5e3e102d1f6cb03018db90d950303008916000a300118aa9c8d1288d9b10ef7f883032bd607ba0303008908f6db9fe7010183840cf520000621010303020008350108d6bbe91bc1b7cd0995e7ef037b980cd603030089150008100103030603000908010104008104001b0101000100
      (by decide) ⟨66, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block148 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨31,1,false⟩],105,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_103Block147 (.nil))
      13 1291 0x1d7d38ae70101b9b40cc80b000804c901030306000db39fb508b3c7d10f9ba7ab035adf08f915000503c301d085c70102909f0fc009000603cd01729ac9cf24b5b7ab1de4cca364f8f3bf09f28b8b5186b2a74ab5c79f0191c9eebb209ac8c967aeefe560de84dd12f8f2b94cebc3c50193ffeae1018daeffd93fc9edb51193fffd58a8a79951d7bc9103f2a9ed3de4faf90184f9a2957ea8b78d30c3a4e9548db8b706a8a6930194d0f4cb46ebe2a70180deb3b332f9a18f2ca8b68773bcdda3028db7b149a1decd42d0f3c50189e59ae118b5f4ef5fca9c8b018394afd92743aa07da030200890ee2e7ad0105b7df18e40303008959f9a1aa9174a98da1f501a988e591bd01c3b8d189a102c7a7ece09502e1d7d8d7f924b788ffc13ee6f4f7a54bfeeaf39766aed6eafb019b8eaedac301b5be9ad2a702b9adb6a99b02d3dda2a0ff16bcd2c8c730ecbec0ab3089fe85a34ab9e9fd877f99c1eccf0199c9ade4b3029db8c9bba702b7e8b5b38b02ecc88da2d314f7d1d2b7228fc7cea93cbfb3c68d719f8bb5d5018bcef7adb9028fbe9384ad02a9edfefc9102decdd6ebd906fd9b9bbd14959197af2ec4fd8f9363a4d4fedb7dd4c0f6bf018aecb6f2b101a59ca2ea9501b2b498e6872710a79f2af6030200890000039d000805c50147f8b88387011aac04e90303008902c5b499e52deaf99901e9dea7b30306b0df1aed22000621016c808fa10104ddfc17900a000541018eebe6bf010192e19f0180e30c000a05a2017bdaf5014df108e50303008906b6d28b0101e9d40f9c160006310170ce92f591012fc706ef0a000a3101030303dca4989103e4ffbff501a1d595a70305bcfe1aaf17000602e8013a8f86b301018ed60bf20a000704f2010504be0103fea9b909d98bb5158ecfad05949da90c84f39511dfd59107c085890d9ae78506bcf2cd0c97d4c901f884c107d2e6bd0ec3bca9149e9ea509fece9d0fd9b09907dc97970db6f9930397a98b08f28b870fe2e0f315bdc2ef0b9df2e710f8d4e30a9ae0ab0ff5c2a705d5f29f0bb0d49b12a1aa8702a6f8830ddcbbfb13b79df70f97f2d314f2d4cf0ad384c710ade6c301c9a8af07a48aab12d9cea302df9c9f11d6bbe701dc89e30d91cddb12ecafd70487f1c309e2d3bf159897b7059de5b312f5e0b102fbaead0eb0f2a5148bd4a105a7968d0b81f88962a88106bd89fd15b4a9c505b9f7c110efbbb97589b507e5dfa10dc0c19d03a0f19508fbd3917eba8f06d99c8b128ee0830294adff098583eb0edfe5e704c095df0a9af7db029dded907f8c0d513ae84cd03b3d2c9118bcdc701919bc30ee996c14f439708a503020089059dee950101c9c70eae02cc000601bd0118d59cdd4d9ae5f108fcd8993dc2a1ad0196f4ef911e9198a501879caacd0eb8d3e128dbb8ab5da181bf1982f3e74dc8bcfb01a6fb8adf2e97b3f30197a2c69b1ebeefaf48e7efc77dadb8db398fab836dd4f49719dea1fb4ea3eb8f0a85ddb73ecba6cb58ee8b95018db3d4a94995c6d17ddb8fe529e4bdc95eaa86dd1a8bf9854ed1c29968f4a6e3019db9eff7599be29f018de1abb301a8848ffd2fa0b99149c39ddb2731ec0792030200891a8bf985010c89a227e201b700062c010303000000000acfcfe7139798ff0d9c9dd10304dcd518f003030089569f90930103c0d015b626000a4d016d83bf013ea408950800051f01f79ac90101baec0e920900062d01149afddb93a90120e705f60303008903030600000008c9fddf09c3c8930a80adad0304b0c418bf030300892b00150101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block149 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨31,1,false⟩],83,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_103Block148 (.nil))
      13 562 0x89ef5e5cf0695a9aca30590c38fcd0302f9b010991500082101051d018be886db05eee0a2f301faa08bd10302ad920f8d14000c01c90102c0a5dfb7088995f58f01b6dceeb906ffcd84910a9ddafce909c1ffdc950994928beb06e9afeeeb06bbc29ec10293ebb4eb0490e081c10b5ade09be030200890303040002a8a8ab0102909a10b74e000850015df6d101519408800800085f0100000180fca2af01218f058e0c000502d101b7cebaa101e39698c50480d28697030882ea1cbb14000613010191eacbd30101b8c19b0188c10d000a02de0109a0f781eb05f4fa88ab0b86f4a6810301dc9b0da70303008903030600030306000bb7f1ff09f7939b0996e3e9036084099a0303008907f3f1cd0102a08d0ff94000080294015ba7abe520a7ad993790f2810188fab5b57bcdc0b940cdc1ed57b786d51cb7888945abe9e30aabeb972195afff72fef3b365d1feb72ad1ffeb41bbc4d306bbc68719b4e5df6b9ea993018287edfb4787efaf39dafab3018bc4bde715c4c0cf67ae848303b9a3dd55a2e7916c8cabf9318cadad23dfb8b175c8fbe5018cb2c0cd51b2c2817aa7a3db3fa7a58f5690e9f71b90ebab4485cd850985ceb931fab093274b9f07f703020089159e92cd01129cd92c9401b30006380103030000000002ae80c4e90fa38f82ed058bdaabcf031db804fb0303008902dedcfed70196a7ed93328da4b1030790e51bcf32000621014ac38f8b0105a59e17e5030300890bd384d7b50101a482a20184bc030300891f00150101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block150 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨79,1,false⟩],83,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 190 0x30303030400071001c302010300071c01063c0191020103000c2301000001a904000506019502010000010700810900060101050401061a010105020007090101060081040005740103030303070003030700000073024b2b0c080d303310120608010c05020000068b8cf302cdf39f6fa6b5037a8109e7030300893c86c18d57d1c2e165b783cb031dc6b236d04500061301030318d2898ae90115f6a52f870d000613010caeabefb70105a7d3860286800303008911000f0101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block151 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨73,1,false⟩],83,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 205 0x1f50200052701cd0100112701052e01072a0100000200062e0101af0200061601080100070101072a01950201000005000839010105008101cb0201000003030c00060601010700810400067f0101a90247019224367d1f350802030a0502000003030303070003030700000001810201000005ec959503bcb8e905d5f1e3030184850a9a0303008901c9c0faeb0194a1b6f779d1d4fd031ffda338ea4f00061301030314b3feecaf0117dcf930f90d0006130106aa968fb10105dfc1aa0290c70303008911000f0101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_103Block152 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 90 0x3030600081a0103030403000c3201fb0100083201040000000400093801070100060a010634010e37010293020100000303030308000303080f0005120108150101e102010000010600810303080d00150101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block153 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨31,1,false⟩],75,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_103Block149 (.cons rankEightThirdlatecomponent_103Block150 (.nil)))
      15 447 0x60c0103030700000006000601e6010fb5040100000ca0c6f705a09eb301e08a910356e60ac10303008906a5f4d5010284b4129a25000801b70139bd9fed03ba8dc103ddcce93a849ebd04c88ae13aeedcb53b929bdd058f89b120a2b29b56c983ef56ecc39720e9b0eb57d7818f21d3eee321f7ae8b589dffdf5a96baf72493a8cb24b6e7f35addb9c725a1a5eb5bc7f7bf5bebb6e725e8a4bb40fbcda50af8baf90b9bfaa141c2cbf50c86b89942ad89ed42d0c9950ccdb6e927e0dfd35e87b1a75eaaf0cf28a7dea343bb878d0db7f4e128cb9dcb2746ba09870302008917a6a1950111888832b601af0008420103030200063c010acc91ab1395d9d30d9bdded0309ece61fc5120005018501a3c488830107a7b71b0900055d0116fbc282bd0101e2c6ac0197a20303008911001201a20102e4d5e28bfd02829ebcc6d101d182e9e3fb0308ec901c17000d6d01069692d506c1ebc906d7d883030787b61a951200084f0101d6cfbd06c2e5910296a1db0363af08ed0303008901bbb1bce350a7becf1ae2bfc5031888c031a6030300892c0006260129b2d6baad11deee998105f4fa88ab030594d1178703030089030306000303062000160101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block154 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 238 0x24d9fab5016fd4158909000632011b8ecdfad90152ae0d940a00073401083601defec5f31283fa9f03baf6d1b50305fccd24bf13000601c3010000768e81cb0103a7af16e40c000d01c101122d01f1020198026e1849021f0e2f3d0c010c050212000e1e01040100051e0106018001029b0201000500070401070100091e0100800303040500051001070100055c0102e90201000003030303060003030700000001db0201000001bfa3e702c9caa3038eddc10301a3af0bad0303008978e6b2d971d685dd6e8def9f0327c8c73f9b0303008900000d8ce9e1010fb6a927bc030300890303065700120101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block155 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩],61,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_103Block154 (.nil))
      16 144 0x521010827018001000837010bff02000508010bfe04020005000504010303070300095201083c0108a10403000f580106af025d011e203442011f02090a0506ab027105070435351a100c050a0506a902052200060d010501010304000004000622010311c7040400050e0103030200051201fb0201000400050401030306030005090103bb020104000f0101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block156 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨31,1,false⟩],225,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      28 416 0x16b79ae10eac80f50aa6b3ff32adcdeb2ea880f5269ce78922979a93070290c1168a22000601980109019601050192013ab38fc70101f5f815c2030300890303100006780101aed299c301c9eef9877189e9a501c2e087f169faf88f01c0b0b7bf018597d7d367cba7dd2cb2c7f10ee697fb0a01ea9715b6030200891d98ce80f915dfc1d9b706eda98ab309a8f7caf318ea83ea8711b0f7c2c5038dd2c3d11a87eb8aa70b95d2bba303dcc693e10a47a20be903020089030304007600063c010303030304000600062c011fbcc4d507c0a2b920e0bfdb23a8b5e73cc8d38924ccb0ed3decce8f0701c89e14c1030200890104008100000303062f00057f017e98a2c914bca5e5559fd6ff0301b5ff13fe03030089000022e3a3e3038dcd971b868dcd0bcbe1a123c4a1d703eecb8b1be78bc10701b29113ec3a00063b012fcfd0a96fe484fd018fee9fa75ffee3b3018088fddd01aaebf69501c09db2b101caf690bf01e0a7ccdb01eb80aae90a01aaeb13e33500061c010203060019d18dcf14fabed513b2f9d7030194af12fe030200890000010300812000330101000100
      (by decide) ⟨112, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block157 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨31,1,false⟩],165,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_103Block156 (.nil))
      20 600 0x2eab8cbffa4af0ec3bc9af2d13cdbe5d49f953b9d8cddfbb569b5b697a7f90180c1caf3fe9b028b8ac7a083e702a296dbfcda8902d0af85b686cd02e7bb9a92dcef0a14c605a2030200894b0008200102d201f500820600061a01073201091001030302000a08010603f101030305cfaad7010380a41889030300890000030314000702cd01f2b9c9a4cb50e8c38c99118cd5f9cdb303109904ff1500066a01018095aff30cf1e7cf01abf3cbbd2adcbad101c9de9ebf56bad69b1ce8f2890702f4ca17f9030200890000000006f8e3928917cd878aef0896d8d18b06d18cefa30fca99cb9707ef82aea50aaaedaca902cfd68fb70bc8e2ebab03edcbceb90a71b20d9a64000a01c3012ff6f9a9a79702c4999593d7e902e8f6abe6818d018af8bff693ad01afd5d6c8bcd103c3f7f2b2eda32ea895a7b18f02c2cab191e1e102e7a7c7e48b8577e2c2cc83d70a0ceb04bb03024a000601fb010aa1acb515a3ceb91ae4dfbb3bebc5c741acd6c948d8eda14caef8cd4e99fea351f089cf53db8fa50a02d1af17ca030200890ffec5b5bf12cbb0cfc117e58783c50f92c9c2a514ac9ff6a916f98b90ab0db695fbd710838195d9159cd7c9dd17e9c2e3df0a66d60d8169000a760101b1fad5d14ebfedf576bd86ef01b2f782fb27bf82a520fef0ad77b9b49948fc89a7019fb6cd9370f9a2a10a02ad8816f3030200890ef1e1f68318d69ee0ed11cea5cfd10eb0c293d107a8c982b5118d85ed9f16c68da0bb05d9d7a4b519a2d0fa8908b69afe830a5bd00cd10302008903030400000018a3abcb010297ec16a303030089030306018700240101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block158 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨31,1,false⟩],129,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_103Block157 (.nil))
      17 468 0x5018b018802c400820303060009000501b3019ef69f0cc09c890af8cdf10ec5f69d0cfea8850495b4830fc8e3a706dfefa50598a18d0cb9c6f70a01c9f410842d000c03b0010ca0b794ad048ae7dc8f0da296abbd0ab081aa9b04268106b61900060198010600030306d3a39b0103aab51c9b0e000844010a0c01050101030602000501a70107dad2890101bfd00f8403030c000b5c01a90594008206c981ff0103bccf1b89030311000678010595f2fecf08eaadbbd11093a2b5d511b69dfd9505d3849ef909a7bedbfb0c968ef1e70feac9aee90487afd0cd07dbea8dcf0a01b5ee0ef738000d7a01e304e1008203035fbaca8f399f919b0192bb98e11fe8ee857984f5cb52e9bcd701ac85c49d0703ca821ac62b000a7b01088a98c0c506a6f8a7f302e0b7f6cf0e85ccd2ff0abf8ca1db08dbec898911f4f6e8c51091d6cff30ccb969ecf0ae7f685fd0a01a8bc0ed238000a790103030cf204b8008203034880eab10185c79da53880d2df1880a3bb01a38da0f508808be901938d89a30703c7811a870302008933000643010de3e78dd307d3a2b2cd0fffa28af12afb93d108d6faebf502c6b690ef06fdac8bab6ce7b0a50998e788c90388a2adc30a019eb10eb0030200890303043d001a0101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block159 : (⟨[⟨3,4,true⟩,⟨7,2,false⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨31,1,false⟩],283,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      45 380 0x3bdeb87c904dec4a5f504f9a8c0a701b8a9a5db05aef0f58b01d38dc08d05c9d58fbd01edf1dabf08038ed01e9a2e000601ee010bdbaec54efff9eb3ff0dde30302da991d800302008944bf968f01dbc3ed9716eab28501a1f6b9a901e7bcbcfb0502d3c71ce80302008904c4c5adc61390d08001c1c1e4c205b5fda3fd049ea48dc640c0cc9605ccd5a28801eef1e0d80802cd911cdc0302008901b194a4c5028de183ac01effbabad01b4affbaf0196caa3b00502bb821cc503020089059bcceec5029e8ed3f9069594b7cb02c6d196fb5fafc6d306bdd6facd04d6b5aaa503e2e4c2910802a8a91bf70302008906df90f7cb03edc3cbea029fdafd9902addca38405e5b08bfc5ff3d4b30497c7bdab05f3b1b1e708029ad41bd70302008901ec00070101030203020400090a011008010303020005330182020302030ac190caf4ff0dd2e5f696db08eb87c0c1d50f9bd0cbe7c90ab3f29692c30518a3099506cd030200892e0017010121260103030303040500200101000100
      (by decide) ⟨141, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_103Block160 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨31,1,false⟩],181,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_103Block159 (.nil))
      34 361 0x5018e01820100060401096f0185decfbf07ace5a39b06d48bb59505a2d7d98904c9fdeb8305688024821d0006250106d2c9e28305b4cdd8ef0899848e8104e5cfd4a507ca8689b705018ee622fd1f0006690109d9faaf0101acfa22830a000610010fb880a70101b3fe21dd03030089000f000706010303030306000000080008630101eaeabb92049f95a7a9029ce4f88d02e1a7accb0383c8c6ea5ef6fdaf01819897ce03c88afba80801cbe520dd2d000801ae010df8d1a1d50191eaf7c90ff79dc0c70bd4fbb2c309c3eaabc1050cff05f904ca030200890203030304290005018101030301bcbce89d50e39ab101d1cd82891af6b3bb019be09b930503e9831fd90302008915e7ea9f49dbbfc352aee38963d5aa956ca8cddb0503d39b1faa030200890303030302bdfc8db101edf8e2fe04a9e3d4940303a8d41ec4030300891bfcf2dc50dfb5b609a9d0f46b90d6e323daf2a105039fd31ea8030200897c00410101000100
      (by decide) ⟨90, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block161 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨31,1,false⟩],81,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_103Block158 (.cons rankEightThirdlatecomponent_103Block160 (.nil)))
      23 581 0x506018201000604c001020319eb08c90082030306000c879ad7cf1f9f80add110d2f0e48905e9aa82e12c98f5aee50ab5808f9b13ccaca88f26e491fe911d86dcf7e1189882b4c9309ec2cde32bafe88acb0ebacdae990d01818709f15300080293010303060011e3fcada705d0c8d5c902a3d7daf111b0bceef90e83cbf4a101f0989cc30ce3bbe19f508889c1129d8dc3cd0689d9ebef0a68ac09893a000c520143b69ea5cf17b6f1d0d103c7cfaef130fbe2b9c51d8cc097e5359ccacb833dde9aedff11deee998131f4a6dda941ff82ffbd05f4fa88ab15ffd6aabf1e8584bbc90d5eb008db03020089020306000203060057bb9c833287afcf4baeb6850301f4a420e364000701e90183e0b0ff089094d8e103a0d8a8c503bde4a6850bd6ccf5c902dadc9dcb0194cc8cd705a180b4b931c4849d04bdf8abff0a01af91128a36000c01960101dbee92ed49a4dbcf07bbf6978d09e291aaf7044fba089c1800067201060025d6d7bf0eedc88331fefaa14acfbfe510d4fe8b20bdc58b56f7e2c743cef7a91cfda0ed09d4b5cf0a02a8851fee300006019a0107b5d8bda531d8cddb12bb89af0c81b181b70be293bd8b04de93cdc10480bb80bd0ae59dabdb0ac5ffe7af03c1fff7e50a01bbba11ca030238000a26010bbb83d10102c7a81fa50303008900000497fcd50101c1d611a11a000c4c01030308ce06920082030338cbf8cd60adaaf1749e848312eed2ef26dfac814ec0dea562b1b7b707038cf91dc203020089300006170104dec59b0101cba310a4030300890303041100260101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block162 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨31,1,false⟩],49,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_103Block155 (.cons rankEightThirdlatecomponent_103Block153 (.cons rankEightThirdlatecomponent_103Block152 (.cons rankEightThirdlatecomponent_103Block151 (.cons rankEightThirdlatecomponent_103Block161 (.nil))))))
      24 429 0x19cbd870103c4f86782030300890e000a12010401000b01010602cd01018e69008212eabcd10120dca82bf80f000e1c015f4f00825ce6adb90115e0a026960e000e2b01092101e486e7d903c6dbd4b503b8868ae3030edea220e60303008918000604010600030370fdcbf130b5e9d51091f8c70340880af715000801ce01249ee9d1830101ee8112f80b000501df01030402000501be0115d8c48b10fdd6d707c7fbef02ed8ebb4fc0d7f74ae5eac341b08fdb3cd5a2a7089af5ad03c087f95ea499d159c9ac9d428389993da89be533f2c0fd2f97d3c951b9c4b14cded6fd43a8fc953ece8ee12787ebdd22acfea918f7a3c1149cb68d43fbf5d33fa1889f35ebadb73190c08319ca9cff14efafcb0bb9d4e306dee7af36bea6f531e3b9c128added923d2f1a553b2b0eb4ed7c3b71a9d96bd27448309b503020089299ee0a30110bce934ba01af00083d0103030200065a010781b9978704d990adbb09badfb59903238005f20303008903caf9c7f904bb98d3fd04f3a899ff0308bd8c20e72d00082301168dd4e50107e0d41ca1030300892489c7b2bb0101f0b4b5019dae030300891f00250101000100
      (by decide) ⟨24, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block163 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨31,1,false⟩],39,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_103Block162 (.nil))
      17 326 0x30301d301b0008238a9dff33ea5b4a8258eaec92b8a82fe3cfd809d054b82ff38e6030424001202c0010bdaded1f9010ee8d601cd840303008910000a01a50101b3bfddd701ccccc7934499c2b1030182ef0da614000834016adde19b01a9c5d2e701c8f9cbcd036dc50ba50303008947b39abc8933f0b890cd2a8f86faef0324e6b64a862c000a470101ded59f015cb809dd0900052201eda5a7b5011f87853fe40a000825010589dcb8c101178bfe3693030300890196c7f8bdeb0107e183b302e3900303008921000701010b220166ba20d0008221f5f3f30101eecc1ccd030300891400076101070a0103030700040006360117cd040100000303379e859f01019e8f0cdc1200081a013bb9c9ed57b0c6c165ac84eb0327c08946e90303008900000000030329cb8cafd90118a79731c603030089030306000303063200180101000100
      (by decide) ⟨19, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block164 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨17,6,true⟩,⟨23,1,false⟩,⟨31,1,false⟩],45,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      38 549 0x1980a7df18d8bfc318c4cbb503048eeb13fd14000d03f40182020305f005e80082090005048f0105c9fdf4dd05000503c30105f7e2999f0a90e6c2b5050fbd03a301f40302008901e08d9cb301dcfc9e9901d6daa1e501a4cabec5019ea8c291019b97c3f70188b1cedb0185a0d0c1018189fdc97efed48d7df8ffaf7bedd5f37ae881950d2eb905d702e003025b000e02f6011fb3b1851bb7c3c119b9ccdf0306808c12e80303008908a7d6ab0ac6a9fb2490a59103059bae11ea0303008926c1a1e525bbf8e50cbed2f70304cbd611c4030300892cc6daff1a8abe9f29a7819d0303f8f410de03030089069bdb8b2ccbe9af0eeecde50303cfb410a00303008921c2c28123aa98f10be3b2fb0303a0bd108403030089209b95af30dfb49f20c6f2a90302eea60fb4019600052a0185a3e103effd8501a5a9d7036cb008d70303008907aac7b31f8c8def2afcf18d035cde08b103030089099ff2e711f8a8eb16a4c3ed0351dc08833a00061a011d95f895f10cc0a19bd50495b5dec70348d207e51400064d0108819388fb15b9b2faef079390fea503418007c91400053301d2bbedb30137e407b80303008904a0e0f5c924e1e6f48d1cc7d8c5af03308f0782030300896395b391012cce06f403030089030305afe1c2b50126d406da0303008902b696dfb709e3829df307aae3d1d10323ca06bd03d358000a4301223d010193eff2e504eeb5abd906dbd888930302c5920f8405a2030300891b00210101000100
      (by decide) ⟨22, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block165 (hcut04 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨31,1,false⟩],33,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩],33,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons hcut04 (.cons rankEightThirdlatecomponent_103Block163 (.cons rankEightThirdlatecomponent_103Block164 (.nil))))
      13 209 0xef8a7ced9b90105bd01a9660c0006180122b3dab51cdc9eb119f0c0af0302b3d316c2120008490107c2e4ad07c8989a02fdefb70383a3a40ad6a3980994d1c606219d03ab1d0005018401030602000821018230f8cfcf0da28cffab04b684aab90303b7e814f11500177201076a0138ab079f008201d298e1870197fdf5837af0bf8103148d8a4fe9030300891e000646010cb3b38b9b0112b2e144e10b0008250105a88392a10112e3823ef80303008903e0f6cae3c50105b6cfd702feeb0303008921000f0101090401030303000400
      (by decide) ⟨16, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_103Block166 (hcut01 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩],31,3⟩ : Box).ClosedBelow (10 ^ 21)) (hcut02 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨37,1,false⟩],39,3⟩ : Box).ClosedBelow (10 ^ 21)) (hcut03 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨17,2,true⟩,⟨23,1,false⟩],43,4⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨31,1,false⟩],33,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨17,1,false⟩,⟨23,1,false⟩],29,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons hcut01 (.cons (rankEightThirdlatecomponent_103Block165 hcut04) (.cons rankEightThirdlatecomponent_103Block146 (.cons hcut02 (.cons hcut03 (.cons rankEightThirdlatecomponent_103Block36 (.cons rankEightThirdlatecomponent_103Block31 (.cons rankEightThirdlatecomponent_103Block30 (.nil)))))))))
      25 299 0x2fbe1c4c4b8a1b701523e370c00052701baa8f1d20397e390a5019abaa19201f7f4bfe503a2cbef8152d1bff70608c0f713ff0303008902a8cbc59b019cc7c0e12186f8ce02bd8392c301c1c2cab001f78190a60606f3bc13900303008901c2c5ff8a01f29efef374e79fb10381a9feae0283f29eec72f69fbe039dbedeab0282819ef90184c9bfb701b4a2bfa00189ea9fb901b9c39fa23c8bbfe001ef8da9de71d5ca9c02c8ce9edd01cb96bf9b019e0005280101faefbf8401d187c9ee53cfeaac1564c506e702d60302008908e9c686a303e48bde8f01a1aeca850305bfe41281058f0303008934000d4001050a01040100091a010080020008080103030700030306070009160107b5040104000f0101050401030305030008010105040103030300000000000800
      (by decide) ⟨14, rfl⟩ (by decide +kernel)
end

theorem rankEightThirdlatecomponent_103_closed (hcut01 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩],31,3⟩ : Box).ClosedBelow (10 ^ 21)) (hcut02 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨37,1,false⟩],39,3⟩ : Box).ClosedBelow (10 ^ 21)) (hcut03 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨17,2,true⟩,⟨23,1,false⟩],43,4⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨31,1,false⟩],33,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨17,1,false⟩,⟨23,1,false⟩],29,4⟩ : Box).ClosedBelow (10 ^ 21) :=
  (rankEightThirdlatecomponent_103Block166 hcut01 hcut02 hcut03 hcut04)

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1.H1 := by
  change (rawFangClosedBelow [(3, 3, false), (7, 1, false), (17, 1, false), (23, 1, false), (29, 1, false)] 31 3 (10 ^ 21) ∧
    rawFangClosedBelow [(3, 3, false), (7, 1, false), (17, 2, true), (23, 1, false), (37, 1, false)] 39 3 (10 ^ 21) ∧
    rawFangClosedBelow [(3, 3, false), (7, 1, false), (17, 2, true), (23, 1, false)] 43 4 (10 ^ 21) ∧
    rawFangClosedBelow [(3, 3, false), (7, 1, false), (17, 2, true), (23, 1, false), (31, 1, false)] 33 3 (10 ^ 21)) → rawFangClosedBelow [(3, 3, false), (7, 1, false), (17, 1, false), (23, 1, false)] 29 4 (10 ^ 21)
  intro hcuts
  rcases hcuts with ⟨hraw01, hraw02, hraw03, hraw04⟩
  have hcut01 := box_closedBelow_iff_raw.mpr hraw01
  have hcut02 := box_closedBelow_iff_raw.mpr hraw02
  have hcut03 := box_closedBelow_iff_raw.mpr hraw03
  have hcut04 := box_closedBelow_iff_raw.mpr hraw04
  exact box_closedBelow_iff_raw.mp (rankEightThirdlatecomponent_103_closed hcut01 hcut02 hcut03 hcut04)
