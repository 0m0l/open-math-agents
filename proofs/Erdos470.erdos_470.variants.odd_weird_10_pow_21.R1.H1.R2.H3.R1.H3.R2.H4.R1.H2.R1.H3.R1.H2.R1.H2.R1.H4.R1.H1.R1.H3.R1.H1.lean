import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
  private theorem rankEightThirdlatecomponent_99Block0 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨47,1,false⟩],99,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 489 0x303766e008242baa1a70143cc07b00f000603c40133a7c5d7ef188289f5a714f998f89b2d95e3ddd70bdec680f723fb90e6b320f29fe9a705cce486df23d0d3e38f08ab9880c705a2a783bb1dbef1e8f72fc9dad49b14a49ef1d3119badf4c729b7f8da83028497c4dd1aa0e2aa991797f1ad8d2fb4bc92c90dfd9eb5e92699e99ba52390f89e9907ebbcbbd125efac98810ac9f0b5b907c0ffb8ad1fddca9de931e8b3898d16c2f7a6c513ba86a9b92bd6d18ef506c1c8aec11ede9393fd1bd5a296f12fe6b4a912bacf9fcd2ad79a858927cea987fd0ca8eda5b52aacdd81e50f87a19f9d0bfeb0a291249afb87cd02e3ddaaed1b80a890a917f7b7939d309481f8d908e0a0e3b320fcebc8ef1df3facbe302cebee99b14d9a7d4bf2cf5f2b9fb29ed81bcef0ec7c5daa72ccbb5b6d711a5f9d48f0e9d88d78326b9d3bcbf0582b5dfdf1d9f80c59b1a968fc88f32b2daadcb0afef998a5239bc3fde12092d380d504ed979e8d16f88089b12f94caeeed2c8bd9f1e110e69e8f991cf4c3c1f701cf87dfaf32889daaa716e2e1c7df22f186fabd07cbcb97f513d9f0cad34f01cae40ce303020089039400070101070401060003030400061c014fc5ecab77d98ab727f383bd0301898e0ada03030089000000000303030304000000010700812600110101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block1 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨83,2,true⟩],85,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      18 233 0x3030303008000000183020100000e000626017d0100086a010401000534015d02010004000704010701000b43010c5a030f0f4a012401ae4d180c15331e07101200050a01070100070f01030308000106008108000c5901019d020006100100800200060187010189020100000303030305000303070000006f020c3431233602460a02010a056d02030000010300810303080049797b071b0a0c01a5021008480c010e3d000f470102afe6e50297c3a1028bb1bf0302b29c0fc50303008901b6d8d8e3010796d51af60303008900000d9993d70103c1c712ea0303008903030538000e0101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block2 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨47,1,false⟩],85,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_99Block0 (.nil))
      17 692 0x30302000a42010c201622024d664b24018c010147250e00001200073a010104008104000539018b02083c6f080a101908046847030c05018902030000030300801a000603e9017b02010000030307000604ea01070000006502010000000001ead49b01baac8303ceb3d90358e3081b000503d80120a8f2d4e319d282e1c30ca4a2fb8305cdb387e30ca295df9705cba5ebf720a4d89d8b19cde8a9eb0c9bee8bd305c4fe98b3209eb0c9c719c7c0d6a7209ca3addb19c5b3babb0c97d3d3fb05c0e3e0db1698f4f2f50fc284ffd50294a5999523c4c7bdc9029297fda923c2baa1dd1694dabb9d0fbdeac7fd028bf0a9e523bc92ce99168eb2e7d90fb7c2f4b9168ca5cbed0fb5b5d8cd0287d5f28d23b7f896c101f8f9af9923a99bd3cd15fbbbed8d0fa4cbf9ed15f9aed1a10fa2bede8101f4def7c123a5819bf515f386fddd0f9c978abd01eeb7a3fd239ed9c8b101ecaa8891239cccacc515eeecc6850f97fcd2e51ff08de4ff19999df1df0bebbe8b9f0594ce97ff0be9b0efb30592c0fc931febf3ada7199583ba870be3899bef058c99a8cf1fe5cbd9e3198edbe6c31fe3bebdf7198ccecad70bdeeee4970587fef0f715e09083910f89a08ff101dbc0a9b1238be2cde501d9b38dc52389d5b1f915dbf5cbb90f8585d8991fdd96eab31986a6f7930bd8c790d30581d79db315d9e8afcd0f82f8bcad1fdb89cec74f028aa90ebf03020089000001affed5fb01069efc1903a10007620124ed91df010386fe11c80a00062201050100060101075c010601000501800157c69f0133b406af08000a5c011ac3f3ed01019a9e0b840a00051c01084e0105280105c28be70103cedc138d030300890000079fbced0101e09a0da6030300891e00053001051e016e6900820ff09de5010aec96218c030300890303041500050c010000030303030600030305000303060f000e0101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block3 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨79,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      17 131 0x303030304000662010106008104000701010a3e01c10100063e01062a0101b30200061101b2040200000105008101b70b00063501b601000c3501070100050101051d01a9040100000303008003030303040e000519010000019304000508010192040300051401030307000303050003030700000075020000030374040200001900
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block4 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨79,1,false⟩],99,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 646 0x3030200072001b102040428401f01013e091532191718301601021205021700050c0103008101a1020107000502b0019a0182008203030000000a000904ce015dfea7a3019683eb8f659d81850301bdb10c9c1300063301000007b4f1ded0b10110e903d203030f000701e6010501e8012fb4bda92aa1c2ad0e8b968f0304b893159612000602830101cca0c2e5029fc9969903c69abd810499c390b50186f2d9b901da9baced0380ecd3d503d495a789649be4e301b7c4b89702de95deff03b1beb2b31eedfbb77296ceeb0298e7f5d302ec90c98705c7ae80df069ad6d493018e8ca2fb01e1b4f6af05828097b305d5a8eae748deb9cf019c878d8304dfa9a2dd05b2d1f6912687c4f979b098ad0499fbb9b104eda48ce50693f5b3cd3482af8103f7a4c4db04cacd988f05f19ebef711abbaab03d4cdd08504a7f6a3b901b7fce1932732bd06a70302008901c4000702b001050291010194780082050005029f010701fe0114d4babe80810111df03de03030089030304fbc2ffd9012283ed3ad00303008900000eec8db7cd229db5e8a1498086c9c9028da5febd08dfe6f6811c918fa6d542f3e087fd56a588b8d105d9d3d59b198afc85ef3fedcce797539ef597eb59f1b68faf12fed5c4a339e1a6a5cb4d92ced69f4dd8e98c9706e688c18b2dc8d9a2b340fa81d38747ccc2cacb59e1ffbf27bcb2e0e73aeddb91bb44c6afa9e557f7d7dab924b69fc08137e7c7f0d53eba88e89951ebb198ed1ea9f8feb531dba1af893bb3f5c7b34ee59df8871ba3e5ddcf2ed58e8ea338ade2a6cd4bdf8ad7a155b7deefcb27668bc865c50302008901ee00050e01050401030305000000030300006b020100000303071200050e010106008103030303040900080101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block5 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨79,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 191 0x70101030400000001db02010900083301053701cd010006019701076401ad02010000000006473d71554e01341201910a00000000170005690101050081000000070005720101a1020703030216242401be121325111e0b01011015000618010000018b021d065f2a18310e2f24262c010c050214000c35010183020100000107008175020100000a0e203901131901e11a5236010c000000030308000000650201002a000504010303050000000000610201000c00050401030307000400
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block6 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨79,1,false⟩,⟨83,1,false⟩],85,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      19 345 0x30302000a1701028b0200050801028a04020000060005010103040200066001f7010005080101f60403000502b3010701c501c902025a111e1f5e06553c0802030c0501c7020506185a13461f521b030109330b0101100501c502050000030306fd02f3039501b70c09f703c903b1083d0005010109019c01c302067a074a011058043014012006010e0501c1024d039403fb130cb33b4903fb080501bf02052700052f01b902250e16143348072a186b0a0c02010b01100501b502301f242824011235150d024701071d011005042a000541019f02072b020a0946482256190a05019d10000e530101930201000500050a01040100050601000003030800010400810000000d000533010181022a1c06182647300a564206010c050200006f0235410d4e2918243f27070a056d020300260005040103030500000000006902181d300c20112a1421190a0502001800050401030307000400
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block7 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨73,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 735 0x303030301d70201200f190101860e0f33010b2418400702100502000003036908d904a57b03f405e9098004b705050a000000023017200e362f710218370908010e4200073d0101030081000001c10203aa6e02f102dd04fb0a8b0502a01f720a0501bf02031f000502c301b8018c008202eebdb7013d8707ab0303008912000701010502a2012cfeb3e5018d8d94992f84b1b30301ccf90cdb1300063301000005dfa6a29da701129a03e503030f000701ee010501f00115a785a71db6e8db09e7cdc90304e6ed168312000602af0101c4ad9dd305bea6a7ff01c6d286d705c0cb918301cb9bd8df05c594e38b01cdc0c1e305c7b9cc8f01ced2f6a505c8cc80d101d0f7dfa905caf0e9d501d5c1b1b105cfbabbdd01d7e69ab505d1dfa4e101e39ea7c905dd97b1f501e5c390cd05dfbc9af901ea8ce2d505e485ed8101ecb1cbd905e6aad68501edc4809b05e7bd8ac701efe8e99f05e9e1f3cb01f4b2bba705eeabc5d301f6d7a4ab05f0d0aed701f7e9d8ed05f1e2e39901fa8ec1f105f487cc9d01fba0f6b305f59a80df01fcb3aaf52736d006c80302008903030303040000000000030301af0180008203036a66008202918fa7ddbd010eb4c726930303008901f40006028e0104010007028a010cb886d4d2d701139a03f20303008902ceaec70140c907910303008904fadff5ff0124e9ef3cfe03030089000056c7c1b08b23e79e87d718cae0b2cf408ec685fb5199b0af971eb98d86e3139ccfb1db3ae0b5858721b0a3b0ed48f48984993dd7cbaf910af7a886dd1c8292aff943c5f883a538a9baae9d05c99785e911a5f0ae9138e9d681bd2dcd98acb55590fdffe10bf7dfad9d33bbc580c9289f87abc14fe2ecfeed36b2dbaad303d2b8829f52da83a8f71ff9e080c33184caa9df58c8affd8b4dabf2a8831acbceffcf019bbdabb528dfa2fee11dc2e5a9d94586cafd852bd6b9a8eb539a9efc9739ea8da7fd276ebdcd69d103020089000003030001ff000504010303050000000600
      (by decide) ⟨50, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_99Block8 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨73,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 242 0x30301f7020405350c75060a0801182806013058070101120502001b000601bf0104d66b059f1c3804940ba8058804e422030c000014000501a501000100084a010801bc01f1040100000303070006530101db0200063a01da0100063a01175624151b1742061878023c0a018e010210120007060100000200053c01060100053c01061b01e10100061b01e00100095301055701051d01cd0100061d01cc0100061d01008003030800010500810000000001bb1000061b01ba0402000400072101040100051901000001ad020500051a01ac0402000003030303070003030500030307000000000003030183040100001f00
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block9 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨73,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      17 218 0x30302000916010818019901000a18010303040000000600063a010283040300064401800100074e01d10201000001cb024a02e304b6069403ae0703f701e801c8010a0501c702031f00080601030302000b5b01bf0100060a01000001a304000e6a01019902312d0a230333300626020a050197021731093d200f04192a0e060501010e0504230006300102cb60591d672b5801a918010a0d00060101052b0101850212023e2f25171848482c1c010c05020000030308000000710201001e0005040103030500000000006b0201000c00050401030307000400
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block10 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨73,1,false⟩,⟨83,1,false⟩],85,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      17 233 0x30302000c190102ef020300051801ee0402030006180107019c0107140102c90200071401800100065a01051301fd040200054601051d01f5010005080101f40402000006000501010300000300097c01e3020619234b031a030c0c31092d7b030e0501df020300000303000001bd0201002100050401065f0101ad02010000000041590f16472402292f25352a42121201101900050801080100051f01030303030400000067021c01940c0c255345033d2f1e040102101a00060c010500810000000600051201019502010000010700810303050000000000750201001600050401030307000400
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block11 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,true⟩,⟨47,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩],189,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      17 161 0x3030080000001ff020100000c000501ac0107550102900c098e049d3a029230010c00087a01066a013102a802c304e701ee04c21801c868040201f218170101101800150101052f01930100064d0103034a653303360d684b183a1e0e06010e11000f2301028b0200050801028a040200050005040103030803000d0101051101fd040100000303000001cf0b0005080101ce0402000500050401030305000400
      (by decide) ⟨94, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block12 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩],125,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 190 0x6d23455512018c13104d18072202010e00000001d227202803725e35070d23020c00000003403f3d120f505661012e00066c0100000003000864010500810300071f01ad0100063101ac04020000000600070a010b4901a30100061f010400030303030400000001a1020000030301a004020000018502011b00063a013e3902134a6c012213370a000000030308000106008103030819000601010001830205044349063e011618070b070c057f02030016000504010303050000000600
      (by decide) ⟨62, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block13 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨73,1,false⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_99Block10 (.cons rankEightThirdlatecomponent_99Block9 (.cons rankEightThirdlatecomponent_99Block7 (.cons rankEightThirdlatecomponent_99Block8 (.nil)))))
      20 147 0x1050081000000070008190104010003000501850107000200064f01070100075901750100060f0108450177020100040005350173021c0f4e080a187d162d3010090c0571020513206e091803162f0b252838010e0504000003030080030305002d000628010701000b2a0103036f6a008209c7828a9e9d0103ebd313d9030300890303040003030303041f00160101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block14 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨47,1,false⟩],75,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_99Block2 (.cons rankEightThirdlatecomponent_99Block1 (.cons rankEightThirdlatecomponent_99Block6 (.cons rankEightThirdlatecomponent_99Block5 (.cons rankEightThirdlatecomponent_99Block4 (.cons rankEightThirdlatecomponent_99Block3 (.nil)))))))
      22 108 0x61a01080100061e01226b460e0a02012f010a0a000969010500030304050005040103030800244a01a43804327e5920050a0000002a244a106f1a0c492322261f650d0e2200093601040100090d010106008104001901010b140103030303060003030609000a0101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block15 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨71,2,true⟩],85,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 747 0x30303030080000001b502247a420f6536012a410e260101010e0501b3020300002100076b01a7025b101328151c1f06222524250c05020000019102011700063a01730206134b2c0222060c1203221d0105244026040102140502001a00070401070100082001051801084901063d0101e7040300051001008002000704cd01bf0100104d01018f020e0815081e24251e352c04010c05018b02030000000003031b00062c014101a0141a1267350f276a02010c0e000d04b5017d020100000303030305000303070e0005049a0167021b3b0a330313111223250c010c05650203000016fafeefdfc90102fb01c303030089129edfff01018bbf0abe2e000603a401058784f5c714d2f2d0cf59ebbaa710a5d995af11c7e9ea8307cba69eef0d9ad0aee3039e8ce3cf118182acdf0784bee1cb0cd3e8f1bf02d7a5a6ab03f9b5faff13c5a3d6871994cde5fb0f988a9ae70a99e8b59d1da4ea8905eccef9fd15b8bcd58516dacda9d90cde89dec512adb3eeb908b0f0a3a51693e5ecb50c97a2a1a111e6ccb19507ea88e681098c99bad518d88795dd04deffffb514aaeddabd14bfafb4c90ac2ebe9b5109295f9a90695d2ae9507b7e382e91783d0ddf1038ac9c7c912d6b7a2d106f0fbc5c516bce9a0cd02c3e28aa5128fcfe5ad13b1e0ba8109b59ceeed0f84c6fee1058883b3cd09e1ce830fd5cfa98b15a4f9b8ff0ba8b5edeb0ccac6c2bf02ce82f7ab089dad879f17e99ae2a70c83df859b02879bba8707d6c5c9fb17a2b3a58318c4c3f9d70ec880aec31497aabeb70a9ae6f3a3059cc58dd914e8b2e8e16fabd2b910bb99adc111ddaa829507e0e6b7810db090c6f503b3ccfbe117fddcbcb30e8198f19f13d0c3819309d3ffb5ff04d5ddd0b514a1cbabbd0fa3a9c5f34f03a2bd12950302008900000183c6e8fb0109e7b81fbc039e00063f010fced2bf0104e6ae168203030089030305000000019e91d49d01df83fbed4aabfecf031db6a936c1030300890be384cbd30105a4e1b60285b8030300893d000d0101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_99Block16 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨71,2,true⟩,⟨79,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      19 254 0x608010303020005019e01050101050801f3010008018a01050100085601d70401000002d80c7003c302bf7102e503ed0e010a1500062201020808101410240f14011335480c7b080112120006010109630102c7020300051201c60402030007120107220102a90200060e01071401e9040103000e7301030301d3040500092801093801bc01840a01240d018f01b43c061e010e000000001700064901bf02010000030303030400000001b102041c231a2e482f38110b3d0116020e0501ad02030000018f020604033901a8643a2004010a05018b0203003b0005040103030500000000000187020b391821023123182c050a0501830203000000001f00
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block17 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨71,2,true⟩,⟨73,1,false⟩],75,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      18 255 0x501c9010519010801c10108810203000501c4018004020300054b0180010006690105080191040103000523010418243b1d1325101f192e1926160d1000001200096b01048502000649018404020300091001eb01000a1001055701ab0100060e0100000200051701b3040103000c7101028f0200050801028e0200062a010400230112130c3803240d02c7381808050e000000001600064901ef020200051201ee0402000003030303040a00053201030301d70401000003030800000001a70201dd281b2d0c3b0425245f47020c0501a302030025000504010303050000000000019b02023c17180c0c0b24010513440201010110050197020300002300
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block18 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨47,1,false⟩],73,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_99Block14 (.cons rankEightThirdlatecomponent_99Block13 (.cons rankEightThirdlatecomponent_99Block12 (.cons rankEightThirdlatecomponent_99Block11 (.nil)))))
      18 149 0x30302000653010000000004a3060005080104a204020000060006250103c902010000060008340103b90200060801b80402000005000501010300800300074901d50100061b01d401000d1b01062e0185010005080103840403000515010080030303030400030305000000029f1000051a01029e0200081901030301bd0401000000007d02000003037c04021300090101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block19 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨61,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 233 0x525010a5a013e0616537e316b24243b0d180c00052001a701000620010567019f026e5820122c0e0c0d01a7160e600c010e05019d02031700051b01c0ed8b01618409a0080010700106018e0101ad0203000518010701000514010801000a5601a5040100040007018301065e0107000199020500053b01980402000002c7d5a5049e87d102f08ed3030281ac0f890303008902a3d9ae9b012e9f8148a4030300892a000d0101000303018e7600823df0cb83e90104ccaf15c51300061b01040100051b010400000033c094a9d4d10144f907b0030300891300060601030305000303050000000a00
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block20 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨61,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 158 0xc4f01062f010519018301000a3101040100051b0104ab020005080104aa04020400107c01050801bd0100086401062101040100051901000002bd040005080102bc040204000b5b010c4101c90401000047054522332712440401840c010c13000710010800010600810007000a3201b701000c1601070100081c01a9040100000303030307000303050003030712000601010003030181040100000900
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block21 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨61,1,false⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_99Block20 (.cons rankEightThirdlatecomponent_99Block19 (.nil)))
      17 345 0x50101030700030303f70700060801f60402030006029d01050297018d04010000030301eaabfb014989088410000522010b02af010fe6e2d106e2f3b502a0fbe70301f5a20df412000630010000399a8b0115e5049203030c000701c4010501c60121dcb3cb2590a0b726ea96ed0305dfe7188c03030089000006ebe2c703a3c9c306b1f6fb02e9ddf705be9fe301f686df0584b49701bc9b9309f6ee9106aed58d09bd82c505f4e9c108c9abad058192a9088fbfe104c7a6dd05eea5e502a68ce105b4ba9901eca19504c0e38178c9fd0486f7b53edeb108f9b1af05b198ab08bfc5e304f7acdf07cbeecb0483d5c7079282ff03c9e9fb01e5ddb908bca3f501abf1ed0882b8a9069eabe702d692e37286a12741af0797030201b800063101040100053501030303037f7000820800081f01040100071b014dc1dfa38ffb0116fd04a10303008903030303050003030518000a0101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block22 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨61,1,false⟩],85,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_99Block21 (.nil))
      15 161 0x60101056f010501810106bf020005080106be020006150106190103d90200060801d8040203000e510101ff0212104e382303151b14020a0501fb1100062201040003030400053401e302264d442455142501b7022a24190c0501df02031500060e010400000001cd02010000030303030500030305130005240101970201992e1f0a0307262f302b06010c050195020300170005040103030700000000000800
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block23 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨61,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 141 0x74501072c0109a7020005340109a60404d7020100030304d304040e000663010000000004000d6201051c01f90401bf0205000511010626010000000002bf0600062801be0402000400051301080000000400093101040100051d010400000002970600050801029604020000030300800a0006060103030500030305070006010100030301b9040100000900
      (by decide) ⟨40, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_99Block24 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨61,1,false⟩,⟨73,1,false⟩],79,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 136 0x67d01000006d702010007000d790104e9020300054701e80402b7020100030302b40404000003031100093701eb0100063701ea04020300080101050801d7040100040005120105370193020100000303040800051d010400000003870600050801038604020000030300800a0006060103030500030305070006010100030301e5040100000900
      (by decide) ⟨39, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block25 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨61,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_99Block22 (.cons rankEightThirdlatecomponent_99Block23 (.nil)))
      16 176 0x102f01330c2601d9144801d46d0c070a000000542601c201940194771b101b000b12010504010303080300060101075a01054e0105500114ad0200063a01061901068302000508010682040204000e3b0102c3020300050c01c204020300050c0100030302950500061601008003030303040700051601030301f704010000030303030500030305110005200101ab020d3623190b0342190c1b0b0d0c050200130005040103030703000a0101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block26 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨61,1,false⟩,⟨71,1,false⟩],73,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 156 0x537010515010945010601af010e2e0105019b01bb0100061801087a01040000000400050801f70401000005000d680105190102870401000000005173593a25018705470f160a001500050e0105240101050081000500050401030308002337656b240c1301956c01a2160a14030e15000a010105170161010006170100800303030305000303050000000000530201001400050401030307000400
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block27 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨61,1,false⟩],63,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_99Block26 (.cons rankEightThirdlatecomponent_99Block25 (.cons rankEightThirdlatecomponent_99Block24 (.nil))))
      17 161 0x30302d5040006019501050197010a4e01070100054a01070003030700016e064821712913011b050301130005260135391c3201c60195252e0b0805020c0000002b6701bd312b01fc01652208120c06010e23000b5801030302000a1001010600810400061b0103030803000934015d01000507015c04020000030308000000530201000010000606010303050003030507000508014f020103000b0101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block28 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 141 0xe2f01537126018d256b0547301004010c0e000e4201bf0100061a010080030307000600053a01082801ad04010300052001a50186008262c9d70167dc09c8030300891100090101061001be01830300071001061401b80182008203030303040a0005200100000303019177008206a9bd88950114ed892df20303008903030500030306000303050000002600
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block29 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 150 0x30302000c160105cd04010400062d010512010701a401069b0200066f010801900104cd020005080104cc0200103801000002ff040005080102fe02000d5601083901e30100063901e20100063901008002000a37010400010600810600073501cb04010300071901071d0101bb020300051c01ba04020000030303030600030305000303071200060101000303018b040100000900
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block30 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩],85,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_99Block29 (.cons rankEightThirdlatecomponent_99Block28 (.nil)))
      13 256 0x30303030bef06000508010bee02000625010527010501a20104fb04010400066501000002f90400061701f804020004000b01ea0102a9020005080102a8040204000770010d6a0101e7021d5a323d680b3d0a080105010c0501e50201bd0c1c1e27184013060c04030c0501e302050000030300802d000c01940101a30201000500050401030307000eb4daafef810104a601eb030300891300082401061c01062c01030305d401b10082030301b8018700820303030304000000048080b50104de8215ef22000715010535016bcf9aad0126d705c3030300890d000a1c0105c0dda70106f9d81abf03030089030305000303060003030519000e0101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block31 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 242 0x300075d011ad10200052d011ad0040dad05000514010da80404040006460131cd0418ed050005460118e60403000000001009000601be0110f2020007018c010005d7030005080105d602001301ad01084601db0401ef020100030301ed040300000f0007590138019c01015d0d090f080402147a01906b210202011416000712010401000d0101051901af040103000c190100000381040005080103800200061d01008003030303040700052801000002c9040005080102c80200061501080100062101f30100062101f2040200040009080103030600030305000000000001cf020000030301ce040200001900
      (by decide) ⟨40, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_99Block32 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩],79,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_99Block30 (.cons rankEightThirdlatecomponent_99Block31 (.nil)))
      15 166 0x3000d180101040200051801076a010a019c01020500810400050101070e01063c010501000746010ab10200084601000004a1040005080104a00402000006000a370103870200060801860402000400090601030304000303060700073e01029d040300051601008003030600030305090005260101bd020104000c200101050081010400810009000504010303080000000007000504010303070300080101000100
      (by decide) ⟨39, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block33 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩,⟨73,1,false⟩],83,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 176 0x503b014304310c03187e020b000525010180161471180613220c020a00000e00075401753c6b6903053334125703010c0d0009280103030603000b6a01461c044720641f0111474818080202011011000528010303040300051401010600810303050700083c010a010107260161040200052e010080030300803101a601147212124a4f511b361d6a1a0210000000001c00050401030308000000590201000a00090801030306000303050000000a00
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block34 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩,⟨71,1,false⟩],73,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 183 0x70101030502000601010601be0100000003000801a5010744010fcf040100050005060104000303040006340105b7020300053101b6040200076a010c720102b5020005550102b404020005000708010601000527010303050300050401030308003f08120c102d3c534836434d12010e000000010700811a00070101052b016702610f140d014648083d3318010c05020000030300801700080801030306000303050000000000570201001000050401030307000400
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block35 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩],63,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_99Block34 (.cons rankEightThirdlatecomponent_99Block32 (.cons rankEightThirdlatecomponent_99Block33 (.nil))))
      18 190 0x57501051501083a015f0201000005000606010303070003030707000701a00116a3020005080116a20200137d0107330107a10403d3020100030303d004030e00061301000006870400064c0186040203000b1601074c0104fb04010400051d018003030303040600052401000003f1040005080103f00200061101000002c3020500051e01c20402000400090801030306000303050700072201030302850401000000005302370719091604102c01010a054f02031b000d0101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block36 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨47,1,false⟩],61,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_99Block27 (.cons rankEightThirdlatecomponent_99Block18 (.cons rankEightThirdlatecomponent_99Block16 (.cons rankEightThirdlatecomponent_99Block15 (.cons rankEightThirdlatecomponent_99Block17 (.nil))))))
      23 173 0x3ffcb2ffd928e4c1cd914bfde282a3035cbd079403030089180006060108019a014bd282e5a152f9d5ac811bd39cb9ab0347a906b0030300890303060068016a48356c2c080c0f0b020c002a000537010d580103030080000001d3020100000c0006290101c102534a3b481d014f0412070a0501bf020300000303040001a31b00061101008003030505000511017f020100040005040103030703000c010105040103030603000a0101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block37 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨47,1,false⟩],115,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 321 0x2a6dfaaddbd0290a192a0bf5ae0b0e0950315b904d7160006550101da01a3008222a499eb0bb6ddf941beb7d3030196920cb218000601830100006881cecd859b01aea5ff8997398dc0efcb9546ae94cc97891384c0a5998717ba86eedd834f99a1df9f81070dab03d831000601b501086801019a018d008217c7e9ef0103edaa16bc030300892894a581d303cef4f0af43f98395dd7bc2bfbdf116d381879f0197a79dd1fb32b7df9ba9071afda73bb90302008942000573010767010203018d018700820800051001095b01000100060601075b01065d011381b5aadfe524ee8cd4fea92de4b8aa8dcb2bc4bd98f0b734bae8edffd90ec1bf88a5bd17b7eaddb4df0718b7058e030200893300061401050100052001030305000303040700070401060100050601040003030303060700070b01010300810400170101000100
      (by decide) ⟨57, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block38 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨47,1,false⟩],103,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_99Block37 (.nil))
      12 638 0x18ad5f3cb058cd286a704b681a3a52e9cd1990586e9c6f702ae9ecfff03d9c880f301d7cdecfd0382f79df10180fd89fb0a20b005993600065b0111abe8ed20e8c89128c6f7e356fd95cf5edbc5a117eae7b96e98a4c51fc9978b75f6d49727a7c6dd0a01e2d30de12e000803b60104c1fdd363dcaf01acb1dd04e0b1f139bb9f01cae5fb0293bba9071491048d1f000601bc01096701ae01a3008212a2f9a70105e8db18f90303008954e6c7fbcb2fe1e68b871d9fb592e553aadc9d9940e8aba4f71be3c9b4b309a198bc910728dd8342813c000602c4010c01dc010299019b04000c01dc010801a401020302000801ce010602fd01060001dca3acc13584c1bd02ccedb4df04ae81c59b6ef9e6f505d6ab9be5059ecbcdb90297a3bdbf01dfc3ef9304af8cb0e10a1cfc05873700064f0159f591811490f0a531d3b0b70301cae60db0030314000601bb0124f8d2d0d7d91fbc8dbffeed1cddeaf7d2b70ca89bc5c7f309c9f8fd9bbd048db3ecc2d101af91a4969b07128203fe0302008933000530010501ef0101fd019c008228ecb0f30124b8c040950303008903030517000701cf01020301da0195008203030303040d000b01c70101d786d0cd01dcb2a4d101df888ed301ef8b8adf01f1e0f4e101f78cc8e501f9e2b2e70718ee04fb280006480114c2a5e544c2a4f716ebb6fd0301ae870d920302008900000000038bb5cdd501e18a95d903b9d4a4fb049691d3c701939c8ca904c4b0aaed01c1bae3cf0748b208bc4200083901000004cee8a286ad17f98c91cab10ce9f2d0a4e31da087ace1cf1290edebbc8125bb91db80851aabf899dab70723b605f6030200893500080c010000030303030600030305000303040f000e0101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block39 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨47,1,false⟩],313,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      23 76 0x30302030400050a010546010303050300051801020303030500010400810a00100a0103030400000006000c0401000003030007040102030600010100810000010300810e00290101000100
      (by decide) ⟨156, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_99Block40 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨47,1,false⟩],259,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_99Block39 (.nil))
      20 256 0x80295011201940109eba0f006f0b6c307eb98ac04f0adff05eb8fe808dbb5a3066b8c0f870303008903030600038fcbe501fa96de03b48aa9029ed5a20386aaa002aaea8e0392bf8c01fd8a8508679e0ef94a0007630105360104000200095f018ab9e7a702c1e2adbb02a38b92bd01e5dcdcc101c785c1c30552810db51d00095f01077901065d0115ab838358d898bf2685f4d91dc8889547dcbfb7055dfe0eb50302008902030600030302032500072801b4eea4c102a3fecaa501b9b383db02dbc6dd9701f0fb96cd054cfe0da3030200892100062201010400810303040000000103008102030600020302150005060103030303050500240101000100
      (by decide) ⟨129, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block41 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨47,1,false⟩],241,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_99Block40 (.nil))
      10 121 0x64a010201000764011494e2fb0191daecff71aa9bf130c8f9d51098a8c70569c30eb103020089030305002200123c01020302900285008203030a00092c01051a010103008100000303060002030303050f0007080100000303030305000303040b00080101050801030306000104008108000f0101000100
      (by decide) ⟨120, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block42 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨47,1,false⟩],223,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_99Block41 (.nil))
      14 73 0x52a01090801080a01020100092e010928012a46010e0e010514010401000504010303060002030303050900060801070c010500030304000000080005010103060200180101000100
      (by decide) ⟨111, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block43 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨47,1,false⟩],199,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_99Block42 (.nil))
      10 343 0xa01e20108038601508cbddd22a9f5f11ad9bf9f0bb8d1fb03e89ba9050198830fea1a000e7e0103c1cba0cd0da983e904b8afa2c703a6f998fb02de9e9495052ea208dd1d000e7b0101a0f59edafd35d1dfc8ff06c8ad8492d10313ea05db03020089020301e101d900822200085b0148b9c2a30191a384d34dba93c565dda9d521f4b8c70503c88b1bb51b000e660108d8a19f08c48af702f2e0b519a3f49513d2c9d305018ae70f901a000b6a010501b6010801830102030200062c01019d8f8fa96baea9fd0191e282b301dec9b39f0284fd8bd5050187d50faf1e000e780102f5d6f78503bdaaa8bb04b896d0930194b8e2e9028fa58ac10529a508bd1e00084c010623010a9ab5ffa48711838edeceb905d6afca9a930311d905c6170006270103030400000067f9c5f32cc6b09f018da192990eece5b56fc7c7af050397801ad003020089030305000303052c000e0101000100
      (by decide) ⟨99, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block44 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨47,1,false⟩],183,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_99Block43 (.nil))
      11 387 0xa08010f2201050a0102030303060500050c0106038201050100050e010c01d50108018901020303030505000501c30119d7be83019dc2868f08c7ea8101dfb7aa954abd8e870501a7f210891c000e7f0103acd0e8b960dae9be04a4ea87b901eb9b95bd4eb3dcbf05338c08ef03021e000c6d010dc9d39d9fc904c39bdf8ac307deefb3dfd80315f305e703020089020301f901dc00820303250006420156a6cddd52d6c3d90187b094e750eebed70185c88fe50503f7d81beb03021e000818010500000009b2b5b0010199a60fae030300890303050003030419000501a1011fbcedcd06fbaac90abef9ef11c698bb1589e7e10526ec07e20302008960959fd31ff2908e3c9591d968b19bab0ad0dada148785f322e5deb94f81e88b08028ff814c74300064c0104c9b6e79d04d0bb8fb50588ddd0f5058fe1f98d01c5beafe738b9daad02a18dd38c05a4eef1d501dacba8af02a891fba401e1cfd0c702af96a3bc0497ea9c9b0d06afea23ce03020089004b0005040103030603000a0101000100
      (by decide) ⟨91, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block45 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨47,1,false⟩],165,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_99Block44 (.nil))
      13 235 0x2e695fd0acb94e177b1ff0ebdd49304e9f1b1053e970995030200891b92f0a238c6debe39d79dbb0986a5b612ecf4ea139d89e91d83d99d3ab7c7b90803b3a518a04200064a01458fb9f502ead9accf01e2b890f0178593a7029ec7b4a601c987be8d03d0c9df8c0396e5fb9201adababee028596e1c303d2f59ec839e3e3fa02c1a684f90d0a99f12a8103020089004900125601064e010c2801051c010b3e01c001ff0082030306000900072401051c01030304000005000d3c010303060300051001050100051e01070c010b1e01020302000a0801060c010303030304000303060900120101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block46 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨157,1,false⟩],159,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      8 132 0x63a0102030200082a01059280ef5bd8f09347a8d79d1ec8a5b10a988cbb0501c0d911e903021c000b570113550109e5959b879b0db59d98fbfb09c694e5d0e2031ed306b703020089020302dc01f4008203032500082a0123ecf9e10105ecac1eef030300890303051100050c0100000303030304000303050003030400000000001400
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block47 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨47,1,false⟩],153,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_99Block46 (.cons rankEightThirdlatecomponent_99Block45 (.nil)))
      12 176 0x63c0102030200082c0127eed2994f81b6bd019de49dd362cae8cf01b1adcfe50501caf511be1c000b660105018e010633010a7c010fc7e28ae2e50fdce3b481b30ac1ad949baf031ecb06a803020089020302db01f0008203032500065101309d83c3019ddeb1e71089d6c134ca90cd46eaadd30505bfc41ea51b000a28010500000015b48ecd0d8efbbf19c4a7fb16e2cca107cbc48b0501d68f10db030200890303050003030429000c0101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_99Block48 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨47,1,false⟩],141,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_99Block47 (.nil))
      11 186 0x2030200082e010a7101072801050c01020100050a01000100080c010b01b201060100084d010b3b0102030200082b0172c2dded14b182e16991a1af49e0d8ab019ec0f6f90501bdc912961b000d670113650103d4f8b6aef9019ca8928fd30a96a1caed99031ee706c803020089020302da01f9008203032500083a011bd9e89322dbe2b373ebf2f976979bd927b2b3f30506a7e81fbd030200890303052100050c010000030303030400030305000303040f000a0101000100
      (by decide) ⟨70, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block49 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨47,1,false⟩],129,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_99Block48 (.nil))
      13 93 0x3030000030306000a2e011032010a580106b902d00082030306000a00052e01092c01070e010b3e010820010303060300052001050100050a011628010203030304000c0e01050100090e0103030303040003030609000e0101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block50 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨47,1,false⟩],111,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_99Block49 (.nil))
      12 184 0x201000710010a2e01073201072001051e01051401020306dc03a800820303060b000d46010601000f01af0108670178c1c6b51bbdd3a92895ece741c69fe34e9eb9a10501abc613e81a001d6901065701fdb09fcbf909c6c7a2e5d30397c2b6a1f1031cd0079403020089020302c00290008203032400083c015ff2c3b33ff8d2d31ffbc1917ff696b95ff984f705079d8f22a9030200891e00061201050100051201030303030400030305000303040d000c0101000100
      (by decide) ⟨55, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block51 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨47,1,false⟩],103,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_99Block50 (.nil))
      13 284 0x4cb7909d20e0e2b147a5b5ff0af5cbbb31ba9f890564b916801b000c01bf0101cce3f1f901b583ef9501b18999af01a993ede301a59997fd054b930c911e001201bf0110f007ad04000c01bf015bec9ef75586d49b01899cdac551d3eeed0185e9f5970506abf6268e1c001f01be010701aa01075f0105040103030600020329911ec800822ab8fbd750bfa9db6f88b48d1aeab8c939b3c2fb057db415b12500072a01062e01a3e8e6aa02c2ae9db601d4aeaf8302d1d0f8fc01e3d18ac9054ff60be60302008921000c4f010203149305f1008203030a00083d014597d2f534bfb4dd0181d5ebef7c8de1e729afa0cd0506c0d72586030200891f00061201050100051201030303030400030305000303040d000e0101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block52 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨47,1,false⟩],83,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_99Block38 (.nil))
      12 418 0x303000000000600050296010503ac0105bf0401000500070401070002000e01930104e9c4f90cb6d6d90682d4c308b4f3d70280f1c10df0da8509ce83a107bcd7ef039a818b0188d5d90a01a8dd0bc42e000502990183b0c7eb51d5ed87018abd98850198d6b8b92e94b2d7019fe388d335a182f1071ea8f137ab250006029c0101d1bde3b70101d49e9b0192b40d0006490100010017018101040100050401020307000fd5b38b0a88aba312fef299030192e00ae10303008901a191a2a9011aafa133cd03030089000063ebc1894c99cfc31cf5ecb760a8ef9331858c8719b39ac102c9998cd902b1c79b930282a3b88701ead1c6c10a0883a01cbc03025f0005019801080101070401060002000501010305000303040600097e0103030ba1c9b112c485851695a2ef0de7c7e711b8e5d10c9e88dd18dba1a50fefa6c71cacbf8f13c0c4b10a6fde09bd0302008901a8c4eddb01d78991d701eeaba3d50188cf9fa9019ff1b1a701ceb5d5a301e5d7e7a1071489fc2dbc0302008900004de381d901068e95198b030300890303040000750005040102030603000e0101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block53 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨79,1,false⟩],83,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 345 0x10280137ad041bdb02010002031bd604030e000c1e010601dc010401000702a901088f0401000500070401070003030005000802a301050401020307000397d2d5a301ab8597ff02bd87b48d0187f0f1e10299f38def02acb08c972da5d0cb03beb2a8a501bfa7ecd93fe2cef30a20fc05f83900066d011588edb55ae8c9f94eecac9b0782f9e758def4890aa991e140e6b8cd5c858c8334ea9aef5088eea50a01e6e60fdb0302008932000601ad0142dfdef9b98b0edcf0fdcec716969cdf85a542eea3a7cdd907b289caacb716a4e18d99f31dde8ceed0d107168f04d703020089033400056701064901038901cc00820cb9b4df0107cafb1cbe0303008946eac084c342babe90df0192efa3c4ed0185df9de9c130fab6c1cf2ccab4cdeb7cff9a81f907358cdd4bb0030200890000004600071a01050100051a010203049201c800820203030304000303050003030415000e0101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block54 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨47,1,false⟩],81,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_99Block52 (.cons rankEightThirdlatecomponent_99Block51 (.nil)))
      17 291 0x3030000000006000852012085a5cd6ae8e78574959f9c43b787e54ce3bffc68e8e8c10604bfca1ff9030300890dc7eb989b01e0fe84e5021fbd8754c3030334000776011901880101c792fd8702c8cdbeb703bce3fec56dc4bfbd01e1daffcb0502b5d01de51e0008360105c99592f310b7c4babe138a91c4ea08f0b5bfea05bd96e8ea14b3b88a80118099b38006e6bdae800820c4cb4eea2e00110189010516010500030304000303060900077301050a010304020007610103d9ccf6b7039bc59b8b039199a19902fcc1adb502f295b3c30502dfc41aa01f0008360116e1a1f8db17869b86b719ade3f49719d2dd81f307d7b3d7bd1ac1c8ab8708c69f80d108eb988ead081ede8a45bb0302008932000501010504010303060300120101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block55 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨73,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 353 0x3000920010702c20107180136a316f4008206000b02cc010701c30107000303000003030409000504010203070003d68f85e55ccb8be10194a8cd8b03e2d9d58731b899d97bdfc69101a0f39cad01b3bd87bb01d8d0ddd701eb9ac8e50a1f9106973800066d013aa8ef831eb5f39f10bcb5ad13b8a58105bee78f2cd5abf740a0ceab1edbee8532a790b910e2b0930a01d9f910ac0302008932000601c30129b1cda5f5bd20fba9c4f4a13bd9dfe6999322b6f4c395bf3d95aae4bab134df8783b99511caad8193870714b304ef030200893300067d01065f0102e701d400821cb9a8931c938baf1bfffcfd1b8da6d11afa989f1ad3fbbb1ac0ed890706f5a51dd1030200893ac6aeeec57596fba9c93ff2bb998b4acad3ee9715a693ddd94ff6e098dd1ad2a0889f0730b5844eb4030200890000005c00071a01050100051a010203048001e000820303030304000303050003030415000e0101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_99Block56 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨47,1,false⟩],63,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_99Block55 (.cons rankEightThirdlatecomponent_99Block54 (.cons rankEightThirdlatecomponent_99Block53 (.nil))))
      17 316 0x18a8acdddbf01b3f3e9fcc14cb1be80ed01b886d4c48550c4a8c8b17aadc4e7b301ba9089e7e728e4c1cd917cb6fa8b9501a6a096aa970a0d9b02da030200890203020306000247000501bd01060e010701a1010801b1010504010203070007bdddd705ac98970be1bdc50301b7b10dbe0303008937fdd7f32ba0aeaf60e29abd3aca9df1708c89ff63aee0bb218fcae90720f9e940d803020089000000001ec1f4fcd7ef1ee485f4acb91fa8a7e3d5cd23cab6de9eed248ed8cdc88124b0e9c59ccb25fdcf939887269fe08aecd126e481fa95e5278692f1eaaf0a22ab059a03020089018900135f010504010303060000000007000b430112b2bedc8f4fa2fea8eb27b998d2c53bded8c1b913f4f2eb930502dee82bc2030200892300061201050100051201030303030400030305000303040d00180101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block57 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨47,1,false⟩],53,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_99Block56 (.nil))
      15 372 0x6f48bab8b0280f6e3c803b8a78ac405da8485ed0791b4ace903fdf0c0cb05b5a0e7c707d6fde2f0098eae89ec049b99c2a901e78af7ed068d9bece107c4cc93dd0985dfbba301a3eaa5e84d83d2cf0284b3f9cb05c9fb9adc06aac4eebf56e6d399028e96fa951528cd04a96c00065701060002030009029e010718010714010801e4010801fe0106010006019b01bb88d50bb28bb91ce4f2db1bb8c6e72cebae891ae2b0ed2c95988f075b970bad030200892400061c010601000b01b9011aa602eb008203030609001401b5010601a501077901030320adb3f733e1eca319958bf90ae4bbfd38e5d4d345ddfa9b03cc93ff2b9199f131cdacd510c4b9c70a019bda11f10302008934000668011dcf93f28fc92eadff97a19d1ce6a1f391c71b94bdf595c309cce0d185ed1aabcbf697c108e3eed287eb070f9c05aa0302008903033500082a01030302b001e8008203030a000614010501000514010203030303030400030305000303040f000e0101000100
      (by decide) ⟨26, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block58 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,2,false⟩,⟨43,1,false⟩,⟨103,1,false⟩],105,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 803 0x303018d0204ab2501e703aa058503941c02c96302a478190c05020000030303e4a0810133d906e0030300892c000a01b70102f1a0e33aa79acf568297c50301a3e70bd912000a05e40121dfa3a904f9ffcd17eba48f0303ebb514a21200080199012fba8ba10116e504ae09000505a501890201000005000604f901070003be0daa4d078203863710020800000003fd02817f01d314019902c00e2201d7791c140804040280403804020101011800000002e607981605c401d40298504801d9018903fe010c4a00051901080100070b010183020104000701010704c9010513016491af8b0111af9d2ca60a000832010603df010494a5fea6f30144b107c7030300890bf2a1b5a10ef3f7f4c532df94dc97033783d84cdd24000803fd0117bacbb5128cd9890fb5dff30301cd930d8c030300890eebe9fd9d05d8aeea890aa291f4e1018ed6e1cd018ee1e3e90eec8081d513b5e38cad0aa2a7f99913b68493810aa2c8ffed0eecac8ac505d8f0f7b105d8fbf9cd13b69a97b9018fa3f1910eecc28efd15db919df30cc7d68adf1191b995b707fdfe82a307fe8984bf15dba7a2ab03b4b0fc831191cf99ef03b4d282d71191f0a0c315dbd3ab9b0cc89898870cc8a39aa303b4e8878f07fecb91e715dbe9afd30cc986ae9f03b5cb9b8b07ffaea5e315dcccc3cf15dcd7c5eb0cc99cb2d71192ffbdaf07ffc4aa9b1193a0c48307ffe5b0ef0cc9c8bbc703b68da8b303b698aacf1193b6c8bb15dd99d3930cc9debfff13b8adcef50aa4f2bbe10eeed5c6b905db9ab3a505dba5b5c113b8c3d3ad0191cdad850eeeebcaf10191eeb3d90eef8cd1c513b8efdc9d0aa5b4c9890aa5bfcba5019284b89105dbe7c2e913b985e0d503b6fbbecb119499dcb715ddfce78f0ccac1d3fb0ccaccd69703b791c3830880f4cddb15de92ebc705dc88c9bd13b9a6e7a90192b0c1810eefcedeed15de9dede30ccae2dacf13b9b1e9c54f01a58b880184f40302008903ad00050101002888e6e6990177ea0a810303008903030400030304af97d1fb010bc2a1238d200006230103fa90aaaf0104e7bb16d7030300890192e7b49ba90103efa19a01e69903030089000000000303040000002b00
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block59 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨103,1,false⟩],105,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_99Block58 (.nil))
      14 103 0x3030200055001054a01080000007102010700050101073f010c84e59099011db7c7388f0b0008200102808d9d016dde09c90303008903bedd96cb0158a6d56199030300891c00060a01080e010303030307000303070900070b010107008104000d0101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block60 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨97,1,false⟩],99,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 344 0x2fefb8f013db606fb090008019001030313b0bbf50101b8a20c870c000801a6010502a101f5c9aee104e9f8d39116ada0d3ff14a1cff8af119096eef70ec1d1fcb320c7ee94951fc285e6ad0aeda4dc871db6b58add09e7bcae9f0b04a8e814f103023e000533010501850148c0d8b1011b9d04d10303008904cbf5c2eabd0104ff01fe180005530197a8dc8d0114d19d2dd3030300890e000601a10149c4c3874fe7878352f8a9810351d80883030300890898b298a7013df3d94f892000082b0109c8efa50c92e8b90db7e5830301f5880df31200053801e09ac5b50101b9db8d0188fa030300891000066801269f83cdcf010186e70aa803030089030304000fafbcdd010cfab924961d00050f01a3ded2ff0105df98188a0303008901bbe0b88ddf0104ad91a801ed9b0303008900210005060104000000040005010103060003030600000001040081010700811100090101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block61 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨89,2,true⟩,⟨97,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 179 0x30301c90206670f1a1719011701b40704010c0501c70202fd01af09ec02d21703bc691b080501c502052a0006640102c902046201d75c1151161a420212010e110006060106300109390101bf0200064001008000000806221301860901ac353e24600605020e1500091601080100053701010600810400060101061f010400000001a30201080006130107000303070000007d0900061701030303030400030308000a000609017102010300050101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block62 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨83,2,true⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 579 0x3031810205628030d0101481e2a430202011013000501010604890101f1040104000646010d293d020a441b560196322468060e0005018701064f010106008104000a7a0101e10204051367761f393e110304010c0501df020315000603bf0103030400000001bb024660020f0b13482e02182119020b01011005021c000e4901018b0201a9022e0232132b280b02240606010e05021500061601043c4b0415332418019c1e074724010e00000013000a0392017b01000613010303070003030707000502fa01650201000003032bc2c88d01acd2968139c687ab0302ceda10a01a000611010182c7d8a70107ec8f1c920b000602c6010aa6d2c50101b3830bf10303008907c4a3bdbd0114868b2cff0303008908ebb7c7dde13085fed6f7851ecab09a88cd45e4f7a9a1f14a88a1bedea511b28bf2d6c95fe79a918991279184c581b50ae5f9defdc73280c0ee96eb20c4f2b1a8b347dfb9c0c1d74c82e3d5fe8b13acce89f6af01f0ffcd87f7298bc6dca19b0edafe8dbd9335f5c59cd6b724b9f6dfe7ff4bd4bdef81a34ff7e884bdd717a1d2b8b5fb05e683fbc7c32d80cb8ae0e710d5c0a4dcf937f087b3f69d26b4b8f787e54dcf8086a18951f2aa9bddbd199c94cfd5e107e0c692e7a92efb8da280cd12d082bbfcdf39eac9cb968328aefb8ea7cb4fc9c29dc0ef339eb7b7bd815ab8fec6d6a53e8df3e0d2b7273c92a14df80302028f0006330103030000000002aded8e8d02d58d8c8d71d9d9af0317c4ae30e0030300891ac6f0978f01049da4af01e9e8030300892f00090101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block63 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨43,1,false⟩],85,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_99Block60 (.cons rankEightThirdlatecomponent_99Block59 (.cons rankEightThirdlatecomponent_99Block61 (.nil))))
      18 930 0x4db9fedbf89e70107f502b90c000602fb0101cdffbedb01b3ffaacf7fff82b765feeeab01b2b1959f0198b1819364b0d8fb4ab0c4ef7b94c2a76194ae9b2d9486831393f1f75fc698eb45c684df11c5dcc701c5f8d3eb01b8f8c9e5019ef8b5d96af88dc150f7f9b5019daaa0a90183aa8c9d4fa9e48535a9cff9668dcdb14c8db9a5188d918d01ccc088b14abfa3f530bf8fe901caf1f38101b0f1def5018eeadff974eacbed40eaa3d526ea8fc9739cb6bd599ca2b1259bfa990b9be68d3bffe3c521ffcfb901bcb2b2d101a2b29ec520b1ba8906b1a5fd01a0e489950186e3f58979e3eb835fe3d6f72be3aedf11e39ad35e95c1c74495adbb109585a301c4c7fcc726f8eecf0cf8dac301a7abbddb018daba9cf0baac59301bfddbcb7018bdd949f71dd809364dcf68d4adce28116dcb9e901cb8fb18d498eccd12f8eb8c501c9c19bdd02b40005750101a2c0fdcb0188c0e9bf54c0c1a73ac0ad9b2dc0a39513c08f8906c085834f02a38c0f9324000804830101997900822693d7ef8f0106e9a61aa0100008048b0100001fe7ff9d01019bda0b8a03030089058ef5e5ff0134a7a448d703031d000603c80105220199c2bcbd01afc187d13ac0ad9b0314bbf22dbb1300063701000002000e03a80105ab88a501b6b6ad02be9bcb0301ddd20dad0303008901f5a1d0a7010598f8179003030089000028b1a4b32782bdff24a4f19722f68ae31c8c8adf1adda4ab17ffd7c316d0f18f2e8aafc52cdbc99129fdfca928cf95f521e595f120b6afbd1dd8e2d51ca9fca1099ae2c907ebfc95058eafad03dfc8f92d97ac952be8c5e1298af8f927dc92c50ef3eddb0dc587a70ae7babf09b8d48b02ced487019fedd32ee4848b2db59dd714ccf8ed139e92b910c0c5d10f91df9d26cb9dd3259cb79f0cb492b52776c709e20302008905d381f8f10d8deae9d50bb7eebc9d02a7899e8106b5f9b3f50df0e2a4d90c9ae5f7a1038a80d98506e7b591b70ea29e829b0ccca1d4e303bbbcb6c707caacccbb0f8595bd9f0daf998fe7049eb3f1cb09909bc2c310cb84b3a70ef58885ef05e4a2e7d309f392fdc762addfab0fd7ffc0f306c79aa2d70aa4cedb890193e9bced1089bb9eb506f8d680990b87c6968d01f6e0f7f120e4cab907dbcdbb9d0bb981f3cf02a89cd5b352a0a7fb088d8998df0beabdd19102d9d8b2f506b78ceba72727e9f140860302008900000303039a00050101091e015cc7aeb5010d8fc525e8030300890e000604010401000504010303060001030081010700810c00210101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_99Block64 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,2,false⟩,⟨43,2,false⟩,⟨79,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 95 0x3030185026110150f391e0101bb01d3030a0501830203000003037d1c000e4b0101870201000500053201030301914601cf2e230d174715260e010c0012000e230103030181040100000303030304000303070079020115000d0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block65 : (⟨[⟨3,7,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,true⟩,⟨43,1,true⟩,⟨79,1,true⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 144 0x1af0201fc04bb04de02db2902840201da481602010c0501ad02031b000a5e0112062e3212091d093027030303010e0000001200073801a70100063801083601010600810303080700052e0101990203010c022d041408051b10310c0502000003030303080000000195020100210005040103030703000e010100548ad5e1eb010dd499ad03a4990303008900001400
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block66 : (⟨[⟨3,6,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,true⟩,⟨43,2,false⟩,⟨79,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      17 176 0x303049688ef0141ef079a030300890f0008200101b70201a902c106e71102bc01e1482c04010a0501b50203180008240106240d0406221f3818242a1d6c010e00001100072a0101a7020100000303030307006d05f303a906fd5003c730038c0703ce0a00001f00050401030308000400052b0189020103001301010003a5e7e4c10128d3f8408a0c0008210101e0f3ed0101c5cf0cbe0303008901c390cdc30179fbe86efe03030089000000002100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block67 : (⟨[⟨3,6,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,2,false⟩,⟨43,1,true⟩,⟨79,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      21 366 0x30321e580a70ebdc9a304e9ede1037b9309ed13000602b9010303028102490c281401018e051441361c0f05190e0502001800057d0106370c760c05081d4404591702010e00000008fa01ad038005c90b1c01d830018402847f020c26000536010501c4018c018106bc02f90b9701d8018d311a010a000000038a01b001d127048801ca0670301002fc040280285702102c00050194010508010600810000000001ef0900065e01065c0107000107008101d502060a0d0e031012091b18027017040401100501d30203000001cb02313205ce0bf34003884001d20189260a3400051801a9021002ec03b42a4008827e2005807808010c0502000001a31900080c0103030199020100000303040b000701010c0e01030302000b0101001a91b2e88903d3f8cccd12e9c1ceef034c818d57cf160008350109cc87d5149a878919c186e30302f1ba1189030300891085aa8e9b09b1ead1e70eeec0fccd0301e483a70197e103030089000000003500
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block68 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,true⟩,⟨43,1,false⟩,⟨79,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_99Block66 (.cons rankEightThirdlatecomponent_99Block65 (.nil)))
      18 141 0x7140103080200054f0101ab02000a240103f701f17a08010981354e4803b10a0f000a22019d02010000030303030700271a2d1b0604410f592004010c1800055601080000000183020108000e010106380102cd8895a5011690c32fa30b0008230146b7c5ef0142b1c951f10303008927f9dba5c10128fccc8705d7e7030300891f0005010100030300000500
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block69 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨79,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_99Block64 (.nil))
      11 168 0x60b017d0201030008600175020103000c4701010700817f02010700097e0105380179040100000303008003030303040e0009630173024917072a2f140b7208057102030f000d010105180103030700382a192d019901d136040a0a1e010c0000000303080000006b02011f000643016d0207450b540d0f3a23243c0704010f00122101690207142e1d6c2540074905031902010e05020014000504010303070300080101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block70 : (⟨[⟨3,6,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,2,false⟩,⟨43,1,false⟩,⟨79,1,false⟩,⟨97,1,false⟩],205,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 182 0x53001061801bd01000901ae010e6e01a1040100000500050101030080030303030408000854019704010000050105063f026c0c0c0b19243018301701011200001a00056c011924186a07060c1a3b0a6b1b0c00000f00075c010303000003030407000f01010928018f040100000c061e112532267f5b7b29290a130e1400050e01070001060400081c010303028504010000030303030800030308000107008116000b01010001fb020000030301fa040200000e00
      (by decide) ⟨102, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block71 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨79,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_99Block70 (.nil))
      15 215 0x303000004001101ab01040100077b01000001cd020500051801cc04020000030307000901980108018201950401000044201c0705101f1d018b260a1100075b010122080a113a0c1f2801c80f0c000510011d71150225012518465807020c0000007419205414110b090f3c04090c1d00050a01080100050101063401040100050401030308002d0c0218184718300443311008010e13000a0101051601030301830401000003030303070003030700000000006b0204281b040f0e031c2f020a056702070911020e16193f1d050a0565020500003700
      (by decide) ⟨49, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_99Block72 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨79,1,false⟩,⟨89,2,true⟩],119,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 236 0x53301060c482d260d3d230e175a28600c0d1010000508010c1b0102fb020300051a01fa040200000500051e01080101081601d30402000601b4018003030303040600075901028304010005000555010c23373c06293a20192e19540135362412011213000e5101ed02423c470f2c1924131001121201170706100501e902061e425f0d26141b106709030c05042600050101070a01080401030308000107008100000a000d2301e1022a0f2d1709032b06170d2d0c02010e0501df02031600080101050c01d30201000003030000000001b102061e293c1009052a0105121817020e0501ad020300002400
      (by decide) ⟨59, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block73 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨79,1,false⟩,⟨83,2,true⟩],207,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 199 0x501010300800000000004a5090005080104a402000a3401110e283b2e02233d02881601020c0e0014018f01d70100060801d601000815010400000002c9020700051601c80100060196010303010500810600095f01a50100065f011a3a01eb02b602ee02a0029c0301010a100007010106440102160117120f022b633f0a0000001a14080110270f2103121c1b23071d2448011221000a01010d1c0103030293040100070005040103030803000c01010001ff030005080101fe040200000303000000000c00
      (by decide) ⟨103, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block74 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨79,1,false⟩],85,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_99Block71 (.cons rankEightThirdlatecomponent_99Block69 (.cons rankEightThirdlatecomponent_99Block68 (.cons rankEightThirdlatecomponent_99Block67 (.cons rankEightThirdlatecomponent_99Block72 (.nil))))))
      20 293 0x1b1020104000801e201a5020c5f0233013a27336c0805020c0501a30213000516017b2209381233401e386f18010c0d000501d40105080107008103000501ab0197024a7117036114030357070a0501950203000032247c352401b41f030f05362214010e000000707f01ce22360136260b0202020c35001101c60177020100040007040107000303040008150102930200050801029204030005300106018a0101ef0201010204100315180810302f100504020204102f010e0a170612191710030501200502002700055c010c5d01018ac5e59b7d9cfee729deffcd0301e2a10dae1300081c0103031cd9d1d113ced4f528d685a70305a6e31792030300891800061e0102f4a2ebc10101a5c30bb6030300890303040003030303041800100101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block75 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨79,1,false⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_99Block74 (.cons rankEightThirdlatecomponent_99Block73 (.nil)))
      15 145 0x1cf02010400055101850201000001cf0700060185010400000001bf0201000006281a30018a3b256b0220261d3d10020110000000120d018c621903440a019104150d2d000628010001000622010a3a01ad020100001e34211f1f3c1556120909010c000014000b0a01060601030308000303080700060101071401018302010005000504010303070300060101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block76 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,2,false⟩,⟨43,2,false⟩,⟨73,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 320 0x30303030700019b022201b65a010c13594813162e1524010e050197022801a301053e13090f018e475b120c05042e000517018f02692f0316210192028e120805018b0203120005019f0188dccb0150f908ba08000901f8010818018d155655230c0c019d3629244428250e0011000701af019d02010004000578012403251d2e3f164901bf01850c0d00051001044a04636b4c61442404040b0005790129019d4724070846550a3c51040c0e000508010801000727010303040028300d531a0183580a3a6c2401412a1e071016000d01010548019504010000018f02010000030304000303070017210c274718780e3a2437111e070e00000068041912180624367809019f010c000000010700813a00061701018b0200000303018a040200000187020111000614015ee296df012e9582489c030300890e000d0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block77 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,true⟩,⟨43,1,false⟩,⟨73,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 170 0x60b017901000a018f01190401a21a5d151201b6390636010e000e6c010b3a017b01000c3a017702153f0801170c040804011a1118074002100571020317000c3c010a75017502010000050008250132122225232b5804480912130c0d00051d0108000000710201000003030b00071801093a01060401008003030700030307006f02650e24240804093020010a056d02040f1910341b2803010301010c056b02052b00090101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block78 : (⟨[⟨3,7,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,true⟩,⟨43,1,true⟩,⟨73,2,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 147 0x74501e2038704d4059f04a903e50d0602a01c74010c0000003606291f2f131a1d3108262f0c070e00000003032a000f6e01d1020103000a42010800010700810600055601bd02010300082a01019902040b212e50153c0804010a05019702019103191460231515040e2c050c0504002300070601030303030705001a01010001ecc7baf50119f5a333940303008900001200
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block79 : (⟨[⟨3,7,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,true⟩,⟨43,1,true⟩,⟨73,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_99Block78 (.nil))
      17 208 0x1d7020e07a22f03d60304bb6001be0e480c0d0c0501d3020300001b00093401c90203068b3d02c13102ee100709010a0501c70202020408101b15020d01101001181e09100504000003032b0008460101b70214082f050c142b060a0a02050c0501b50201041f410c1805121c050a0504000001af0204a805b001cf029504461801a01803890a0501ad02033c00052201071e01030308000303080700062a01930201000001910201000a00050401030307030016010100018c98e89cdd010ee3f1ad03b59003030089000000001700
      (by decide) ⟨50, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_99Block80 : (⟨[⟨3,6,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,true⟩,⟨43,2,false⟩,⟨73,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      18 225 0x3030bf7b9df014d9207e6030300890f000c019a01080003030800010600810a000601910101e10207df02a002930d01dd131801ab01890401bf015f020e0501df02031e00093e01c902029d02b00386019443490490180288280401c4144404020102120501c70202020410180804110d050d170d471927080112050435000822010107008101a1020a0e18050e1d170216014d12180c0b02100502001b00070601030303030705001a01010006c8b2bf97012bffd442d40c0008220103f79afd0101e7b80dc1030300890180a1e985010183fefd73ba03030089000000002200
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block81 : (⟨[⟨3,8,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,2,false⟩,⟨43,1,true⟩,⟨73,1,true⟩],103,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      17 308 0x303151b08f4018805806103af02c04003810a000000360507184f286119500803040c23000510010800000001070600067201057901bd040200050a01000002a5020106000801a30107000a0a5461192438020148120402010e00000001010204083018065909520a011210300803050114000000142b25032e02484514100a2558040201010112000000420009120100008100000106008109000801860102910200050801029004020400074001ff0201fb6601ff04b9010380038001d16f300380080401dc28700c020102140501fb0203000001cd02010000002d00060c01030301b5020100000303040001c9eac101e1f9e501ee81b70322bd06aa0303008921c2d9d9c37788d9ce8f58c6b5dfe50367b70afc35000e22010a18014abdd6c50118c0f134cf030300890e00090101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block82 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,2,false⟩,⟨43,1,false⟩,⟨73,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_99Block81 (.nil))
      13 343 0x61801070002000b1201fd040100000500050101030402000601a001bd01000601a00101a0c9bf0148f908830900082201087d012c87eead4fe5dc811accc9ab0301f4ed0df312000a028f0125dcbba724bbb6db0c93e7c90305dec8188912000872011ca3acc101308906940303008937ebe4972480ced344abc0f10301909d0ad51f00064b010a02010b0c0b1947300c252f30262e020902121300070a010000000004000601ac0102dd0401000003030700000001bd90a58f0ecbe4a3ab15938ea2b90352a0e05b92210008350104dc9cd51a94c8e908dc98a30303b0d812bd1200053001e5b38dcd0fca9b97e10598deb2cb0301f6e2a1019def030300891a000501010007f582a9c70101b3900bf10303008903030400030307d9c19fd501119bd829d921000622010397fcaacf010a928820800303008974f49ff5870105e4a6e50291b803030089000000000303040000002a00
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block83 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨73,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_99Block77 (.cons rankEightThirdlatecomponent_99Block76 (.nil)))
      14 199 0x303030304000600051b018f02187819133058123d0f0a0a05018b0203000014000633010185022d013b113d062e02051330190c0501830203000001d3879b0193bad702bb96fd030197aa0bc703030089030303030732000801010a360191020100040009490126124c0d4e2a3922042b170402010e0000000b31202006293808403f01010c1f00093301018b0203000532018a0402000005000604010080030304050005040103030700537d277e3b155f03080d000d13010303018104010600110101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block84 : (⟨[⟨3,6,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,2,false⟩,⟨43,1,false⟩,⟨73,1,false⟩,⟨97,1,false⟩],259,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 161 0x3030200074f01d5040100000500065101054901082d019b01000608019a0402000005000501010300800c180a3b2201661a030406030c10000b7b01061a010508018704010000030307000e5301053001f90100061501f80100061501063a0102e90200061b01e80100061b0103030700010600810000000002df020f00052201de04020004000908010303008003030407000a010100030302d1040100000900
      (by decide) ⟨129, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block85 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨73,1,false⟩,⟨97,1,false⟩],119,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_99Block84 (.nil))
      13 132 0x303030304000815010c630105720106360102ab0200065b01aa04020000019c272b324614242d3c1101010c1300072b010801e33747041b1c0d105c24010c0e000b01010523018f04010300080c01080100080101000303040000000283090005080102820403000511010303070003030700000001b1020000030301b0040200001700
      (by decide) ⟨59, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block86 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨73,1,false⟩],99,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_99Block83 (.cons rankEightThirdlatecomponent_99Block82 (.cons rankEightThirdlatecomponent_99Block80 (.cons rankEightThirdlatecomponent_99Block79 (.nil)))))
      20 188 0x1cd020104000578010574011f05015e1e312a3647060c010c0000002c018223174a6502040b020a1c0009730101c10201100547780102100518030d08010e0501bf1500063201053001af02041f0b1f1127080b3d490a0501ad0203000001a9021f2b1c08595d3d10122006010c0501a70203000003030700018f0205082412082c1a022d0d3a010e0b0e0502000003030303074a000f010108210151c8f39497012cabd48805f59003030089110006080103030200070101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block87 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨73,1,false⟩,⟨89,2,true⟩],135,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 195 0x62701064001059304010400056001800100051b01eb0100061b01ea0100091b01800100080181010489020300051001880100061b01082e010400000002e10600061501e0010006150103030200051b01b90100061b01b80100061b01073301063f01a50100063f01a404020300051e01051a01420629182202011120170c17246b0101101100050801030308030010010100028d0300050801028c0402000003030000000001d70206180d220c0842091f09150b0d0c0c01100501d3020300002700
      (by decide) ⟨67, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_99Block88 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨73,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_99Block87 (.nil))
      13 186 0x8018c010b0c019e212401018f50019f314d1f21020101101400087401c7021620540124793b1b0c431a0d0c0501c50202796b3326080501a73920110224010e0504000001a3162524044559122707102b1e0a0e0000390006450121303601b37c38210331170c060c060110000000181266573a0e291804186c0606010e00000003030429000c3001b30201000400070a010606010303080003030800010500810303080f000e01010001870201000600050401030307000400
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block89 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨73,1,false⟩,⟨83,2,true⟩],153,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 146 0x535018001000623010b9d04010000000009e70a0005080109e604020400066e010a4801078b02000848010638010400000003f10600060801f0040200000500050101031c122b1e3b30220e01904f3f0101010e1100090101091201a301000612010a3401038f0200071201800100091201ff0100081201091001d704010000030307000501010003030285040100000900
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block90 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨73,1,false⟩,⟨83,1,false⟩],85,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_99Block89 (.nil))
      13 130 0x86a010100000303040600062701ed020000030301ec04020000000025460a494814018b190180010a1b000c3501d302010300072b01a51813162c0d1624341202010c0d00061801050081030308060010010100019902050723092620054204030a05019702180c2a060204170194080408010c0504002400050401030307000400
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block91 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,2,false⟩,⟨43,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩],163,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 128 0x95201074e01067001010700810400106a010289020005080102880402000500052101010600810400055101f30100065101f20402000400053001030304030005040103030800590a19220c093f192e2326010c11000517010d221503693820510e4818010c000000030312000f01010001e9020000030301e8040200000e00
      (by decide) ⟨81, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block92 : (⟨[⟨3,6,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,true⟩,⟨43,1,true⟩,⟨73,1,false⟩,⟨79,1,false⟩],409,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 223 0x3033003e16002cc01c002e31d02a0029e01c248190c1600052c010103090414340502180c0804012f18060c2a0c0114000000102b242d030c04560c0717211f010e270006010110490199040100000e2808082d5e5b080627241209030601101600064c010c6001fd0401000002c001c8098a55048904fe0611000f3f0104910401000001070081000003f70e00065701f60402030008200108000306453c0f0106140c010a0d000701010d1001e904010300060101070e01d10100050e010300000300050d01b90401000003b5020000030303b404021000070101000100
      (by decide) ⟨204, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block93 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,2,false⟩,⟨43,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩],297,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 207 0x30343f5040005210143f40421fd05000501990121fa040400000600050101030080000031af070005080131ae040204000501820105460120fd040100001e8908000515011e8802000c4601178b0200050801178a040300052901065a0101fd18090724350205114a01925c02010e0012000540010510010deb02000517010dea040204000b0101000c930300052d010c920406930500052d010689040400000303000005a5020100000303040003030303040000000583020000030305820402cb020100030302c1040400003300
      (by decide) ⟨148, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block94 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩],163,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_99Block93 (.cons rankEightThirdlatecomponent_99Block92 (.nil)))
      19 163 0x30302000601810108260105a3020300052601a201000601950128090b072e0a4013290d730202010e0f000f40010593040100007f1c0208014501160d0c180d170f1501101700052401080005021e580626090601196a3808010e11000501010f2001e9040100000500050101030800010700810700060101081f010487040104000515019901000508010398040200000303080005010100030302a9040100000900
      (by decide) ⟨81, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block95 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_99Block94 (.cons rankEightThirdlatecomponent_99Block91 (.nil)))
      15 163 0x132f4843360d3a18070203010c0d00096a010864010106008103030807000e018101b304010000090275023c1823030a01171000054b012808180b180a421104171816020d00051201250c15041d350c0d160d0c0903010e0f000a01010f1d011b3354010b01ad5d2124181e010c0e000e3a010c010109200101a30401000001040081018b45730b01851c10155a130a17000601010504010303080300060101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_99Block96 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨43,1,false⟩],75,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_99Block75 (.cons rankEightThirdlatecomponent_99Block63 (.cons rankEightThirdlatecomponent_99Block62 (.nil))))
      24 231 0x2899b9ac2c897010bb402e80303008903030080000001e702070d4e55214812253227360e03016c120c040102140501e5027f18130b3c266b0194070401af1b09010e0501e30205000003034c0007019301a401d102a3018d02ff03992301038c24120c04029f0843360c04010101161e000b0101051901c1024819030c7b3e5a25080501bf0203000003030000000001a302010000018d0202cb126c0c08681b28018d335a1812010e05020000072e1347790305744401840f100c4400051b01080100071f0171020100040005040103030700000000070005040103030603000a0101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block97 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨71,2,true⟩,⟨97,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 191 0x30303030400050f01f90100060f01f804020300051d01e10100061d01e004020300053701054301040100082701a3020200053201a2040200053b0100800200050101030800010700810700080101054501054901030302af040106000e570101c5020000030301c40402000001b5022504631921321e07018f24510d020b0101100501b3250006220104000303080000070005220101a502243101831e1e0d7a16080501a30203000003030303070003030700000000007f020100002700
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block98 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨71,2,true⟩,⟨89,1,false⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      18 157 0x3030080000003bb0800060801ba0402000005000701010301000601010b0e01df04010300086c01030302bd040500057501052601f7020000030301f6040200000a032701d001a9082501bc33126e0211020e1e00084301c70202a6190322018f0454031110020c06010e0501c5020300000303081d00051201552d500e01c301018e1322150a0d001201010001930201000600050401030307000400
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block99 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨71,2,true⟩,⟨83,1,false⟩],85,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      18 200 0x3030080000005b7080005080105b60403000633010303ba0b9d06b05f06c70b0d02a648490a11000b600104870200063b018604020300051101ed0100061101ec04020300074001ad010005080103ac02000613010000000002b5060005080102b4040300057001040001e03e25597f018f1c081530271e06010e1300080101051a0101ef040100006c15511b35082f1b1b0b2c501b010e000017000d040103030803001001010001a7024008420d150112160a5e482301010e0502001600050401030307000400
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block100 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨71,2,true⟩,⟨79,1,false⟩],181,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 213 0x19001c9040b053b4e6b5e5401020c0f00073601040100084401b90100064401b80402000005000801b101710220190184126c072120452712110101101200050c0103030003000a0192010b4f01028d0200000303028c04020000576e290d2202150267072f092d36062a04010101140000006a580d1b02d80604022a070a0000003a2a02176011012a018010303030010e00000000480007390101c7020e3e3d2447205f0f0120020101010e0501c5020122091c2c4f0804018b4a0a0501c1020500000303030308000303083200060101000100
      (by decide) ⟨90, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block101 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨71,2,true⟩,⟨79,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_99Block100 (.nil))
      18 216 0x30100051f01749304082418100b2c1859103d402002010e05010003033a8904031b000615010400000007fb060005080107fa0200064901084701051501e5010006470103030200050f01b90100060f01b80100060f0105a9020005110105a80402040006150104fd020300051201fc0402030007120107490104950401000003030000000002e7020000030302e604020000000001b50202122c1817213125120302030c0501b302030000022a0759231f4415122201b66903010e00000000460005040103030800010600810303080b000a0101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block102 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨71,2,true⟩,⟨73,1,false⟩],221,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 122 0x30304000400050801cb0100086c01040100054a014c4f540c1d07121c0e072918183a0e1403021213000b01010a340102f104010000645e0d093624146a363612240103200c03020101140000001e00081e01010600810400082d01030301fb0401000700110a010606010303080003030807000e0101000100
      (by decide) ⟨110, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block103 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨71,2,true⟩,⟨73,1,false⟩],79,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 72 0x23366c016b0a10201238543636010e13000d3d01018e0b3a0b01903f01c74e01ec010a0000000013000d0c01000000030005040103030800010600810800110101000100
      (by decide) ⟨39, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_99Block104 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨71,2,true⟩],73,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_99Block101 (.cons rankEightThirdlatecomponent_99Block99 (.cons rankEightThirdlatecomponent_99Block98 (.cons rankEightThirdlatecomponent_99Block97 (.cons rankEightThirdlatecomponent_99Block103 (.cons rankEightThirdlatecomponent_99Block102 (.nil)))))))
      25 542 0x3030303112435011405242813220a050c130009049d0113e5020300050c01e404020300090c01cd01000a0c01138704010400080e0111cd0401000006000834010ea9040300053b01062401099902000508010998040204000802f90104b7020000030304b6040200000d000602e20101dd0401000000004f0201000003035189a58522dfb4b90bcabc930303c9b41220000702ef010193b4d48f010adc9c20f30b0006300115afaafd0101f4d40df20303008905bfc6c587010990f71eaf030300890197ad8ea5d695011bb2e634cd2a000602ae012de9eaa2e8993394f6bed59d3deb8ef6afa543969b929ca917c6d0d4b0bd1cf1dcf09dc127c7f5a7f7c92cf381c3e4cd0cb583ed94cf11e0908981d31cb6a8c0dbdb21e1b4dcc8df3cb8f1e7e9f341e3fe83d6f706938ef2a3ff0bbe9b8e91830ff2becafabb159dcae6e7bf1ff3e39ec1c7259eefbaaecb3ff6acc5cfdf45a1b8e1bce309d0c9d089eb0efbd5ebf6ef34e4dfdeb3f13a8febfaa0f544e684b1fafd03ea8984db811ec1c68ffc9523ecd2abe9992ec2eae3c3a133edf6ffb0a513aff9a8e0a718db85c4cdab23b19dfca7b328dcaa9894b7089eacc1c4b90dc9b8ddb1bd33b2c2cfeebf275298b35b8e030201f200064b0103030000000076eac8a332f6e88f10fcf885035fde08d803030089368991ce9d4cc5c4c98119c1ec98ab032094d638ff3000061301118ab585b70105e3dbcc0291aa030300891100190101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block105 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,true⟩,⟨43,1,true⟩,⟨61,2,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 173 0x1ad02000c01ae012e5f014a260a1524013d0a0a19020e0000002a3923120b0707210611092443052302100000006b032d1b052b25011b041c050c33000c4c01a30203060106120407131e235f310c010e0502000003031700085001010122012720511b3f0627010c00000060532a061850230530304602120501011021000b2e01019702043111060c0601901818010a0501950203000001910201001b0005040103030703000e0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block106 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,true⟩,⟨43,2,false⟩,⟨61,1,true⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 204 0x1b5022f1719180201ac0618010506010c0501b30203160009018d010c01b0010a3d01ab0401000003030700086901240e211713351b304524390306070e000000120e321a16190c01a60d0123020c000000002400096501019d04010000133216321d182d09240536433636361e17021219000743010197020b23550a51632e1a071b02010c0502001300050401030307000560462d21113601d80135190a13010e0000000b013624018f05070186396e0a2400060101050401030308000000018302010a00130101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block107 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,2,false⟩,⟨43,1,true⟩,⟨61,1,true⟩],105,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 183 0x303008004000b01a1010c019d01060401030800030d28411101803b5f0c0184061000052801332124080a114e01c92d2718091b0a0e100007150107332f792d0907010d01fc09070c0e000d550101c5020005380101c40402000001bb02010000019f0210041412090135018a40010a05019d020300000199027d38086a06100118170f01010c050200000303008003030400030307410009010108190158f9d5df810112c7c89a04868e030300891100070101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block108 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,2,false⟩,⟨43,2,false⟩,⟨61,1,true⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      17 236 0x3030400028b0214020861183101b30d3b15030802030e0502870203000003030721000504010303080300050101094b01f70100054b01e90216114501cb3278540728250a0501e5024a46461c0c19061801c01d070246180b02100504000003030400030307000303010700813600061201063f01030301db040100000106008101d1020100000801ff0666120631253214472501a80604010101120000002a1001b801bb2d01a001a32201020a39000a3001ad0100060c010800000001a702010000030303030700019b020114000801010c1b0101d0a4ffcb01379fb94f81030300890f000b0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block109 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,2,false⟩,⟨43,1,true⟩,⟨61,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_99Block107 (.nil))
      11 237 0x303040001f90201080005019b01057a0103030003000a1f01066c01051801e804020000030307000674010b01c101cf0401000001cfd6d302bd83bf02f3d9f50301d8dd0dea0303008969f3b9d50126f8e542ab030300890000002c000a790183032146371233343b7e13120c0d000578010800000001e90201db111d594d01092d01a0030a0501e50203001a00050401030307001e01e013131f7210460f170a0101010e000000601c2b3e0a1208763a0e710d11020e26000718012a0e0a5618061b390c09574818481801101100090d0101030081000000000800080e01030301db04010600070101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block110 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,true⟩,⟨43,1,false⟩,⟨61,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_99Block105 (.cons rankEightThirdlatecomponent_99Block106 (.nil)))
      13 233 0x62e011528019d5c122d3701b8061b03010c0000110005040103030803000a01ca01b304010300085d0158086a0903561563096508016a0d000512014203094e36350f124839346b030d0005130145191a22060537051979018e2e02010e00000003140009390101a302270307480c1d13390e632d2301250e050200001600067101018702067923052d38080c32093c0d0c050183020315001401010e540105360112387a0a1c011a180800050e01152f0c240c0e332f20010a0b000801010618019d01000a18010a1a01030301910401000008000604010080030307000303070900120101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block111 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,true⟩,⟨43,1,true⟩,⟨61,2,false⟩],105,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      23 237 0x303020008430110360a08110e1701280c594924250e0f000701ed0102d10200052d0102d00402000002b702070c022c1450082b01c4020b080c0502b31a00073001052c0101eb020300055301ea0402000001e10206371d1e231839210123160608460102100501df0203000020001006010303030307000c075228082c100234741c11000c5f0105200101b5040100001b361f160123122e2c241113071d100110020101141b000a3701ad020702080c0b030a0c0a25011a0a300d22180c0b02140501a7020300001306161a361143063c261b0c05020e00000003030800000001a702013a00270101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_99Block112 : (⟨[⟨3,8,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,true⟩,⟨43,1,true⟩,⟨61,1,true⟩],109,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      20 218 0x1000601bd0105018801080003030805000b01c80102e10200060d01e00402000002c5070005080102c4040300075201056c01f302020c251b030801100e01102e02010e0501f102130602e15b019003940c02d0300807020c0501ef02052b00065501000001e90206df02d7183801bc06cf3d2218010a050200001800140a01060401070003030303070001bb02010000028e5004b34001981e310f29080a0000000303082200050c01000001b3020100000107008101ad0201100010220103d4bb81d5a30103ffc8ba02948a030300891200150101000100
      (by decide) ⟨54, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block113 : (⟨[⟨3,8,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,true⟩,⟨43,1,true⟩,⟨61,2,false⟩],105,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      24 188 0x830011102130d0b232727125a244823020e0f00086b0107008100000000070005080185040103000a2901080100050186010283020314170157080101040c0b3625140401100502810203001a00120601074f0103da078e02d40187078a029c018e03b70800120006160101060081000001c50201000001bd0201000003030800000001b50204d202f6019f3102fa04c002a001c048190a05020000030303030736001321015598b1df0108b1b923ac030300890e00190101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block114 : (⟨[⟨3,7,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,true⟩,⟨43,1,true⟩,⟨61,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_99Block112 (.cons rankEightThirdlatecomponent_99Block113 (.nil)))
      13 219 0x501e9010501e3010f0208020a180a06201d1101010c0c182720140202011617000901010d4001e90401030006300122e9969d01258ee83d9c0a000601bf01018903be018201c64201e14b0a0201c02c350c1300143001ef040100000500086f012c270601210f08163707031807120e0f00070c010d3d01c30401000001970609021c1512341d251f1416070e15000522010800101d011f221c0d051c050a0d000628010700810300080101050801b1040100000303030307000303070e000801010001cedea28be90111d887d303de9803030089000000001700
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block115 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,true⟩,⟨43,2,false⟩,⟨61,1,true⟩],105,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      21 165 0x30302000c44010d1b080347140d191a085f6d060501011011000d019d0102f10200060d01f00402000002d3070005080102d204020400082501070100054201000001fb0400065001fa040200054801000001ef0201000008001006010303030307001b192401812603452301250a1200050c0108000107008100000800050d01bf0401000001b70700060d01b60402000001af020000030301ae04021000270101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block116 : (⟨[⟨3,8,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,true⟩,⟨43,2,false⟩,⟨61,1,true⟩],109,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      22 178 0x303213f121101231e01052b2f0a052711132401121500071c01180a0e081e0a10160208012650190e0f000506010612010801000d0101050801b1040103000a25010800030304000c6a010297020005080102960402000500120601063901062901d10201000400092f0101c702052d0b20022f2f01220d30010c0501c5020300160005100101bd020100000303030307000107008110001221011399ffcee9010bf2e62a8d030300890f00150101000100
      (by decide) ⟨54, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block117 : (⟨[⟨3,6,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,true⟩,⟨43,2,false⟩,⟨61,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_99Block115 (.cons rankEightThirdlatecomponent_99Block116 (.nil)))
      14 162 0x3030cccffd7016ebd09ab030300890f00083d010501010309101701011d050c1f113b3c19010e1000077f010a0101052e01b30100063c01b2040203000562010307020009630106aee580bb0134d3c348f603030089000000000495e6850102cbb9109603030089048f2300050801048e0402000500070401070003032f31421b212801290a0310101c050e1300050a01080e01030303c904010600090101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block118 : (⟨[⟨3,8,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,2,false⟩,⟨43,1,true⟩,⟨61,1,true⟩],111,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      25 184 0x30300800303040006930a0005080106920200062101000000000400051101bf040200081901950202000544019404020000030302d909000634010400020006320102a302010000028f02039102d701940205aa5601c101a619028040410c05028d0203000001ff020100002a0005010103040003030bc2c7cbd10121fb06f70f000a3201142c010cc1dcf29739ffcbb5b313aac3e791037be40c800303008918001301010038b7caf1011da9fd39c80303008900001100
      (by decide) ⟨55, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block119 : (⟨[⟨3,8,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,2,false⟩,⟨43,1,true⟩,⟨61,1,true⟩],103,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_99Block118 (.nil))
      20 231 0x303140300062801149c02000a01970112cb0401000011af0800060f01ae0100060f01119d0200050f01119c0200060f0110e7020005130110e602000a01b8010fd502000508010fd4020006110100000a9104000508010a90040300053401040003030700030301c108142c1046150d1010410706114001101a00093d010a4b0108c5020300050c01c40402000400071e01089d0401000002b802867703e702a501ff19038a02010a1700051701030303030bf203c364028f0793029908010812000f0101091301ef0100061301ee01000a130107cd020000030307cc04020b00090101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_99Block120 : (⟨[⟨3,6,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,2,false⟩,⟨43,1,true⟩,⟨61,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_99Block119 (.nil))
      12 729 0x30321a9040005080121a80200060197010601e6010a9d0200063d0101d4b0e5013dc507af03030b000e05c30128a399cf05988beb1df381f90301cec70ce203030089160006790124f904010400064c0100001398e39ad325bbb093ff1a90f98ad50362b7fe63da030319000604f60107adeead17a2aaf11192a5eb0304ebd5168e030300890303008000000cd31e000508010cd204020005000b490103030400019353070304101e62302b0a00000013000a3e0109b9020008300108d1020000030308d00404ad020d0005140100800303040500070401070003030400050e01e1040103000803ee01030305b90401000013f6d8d1098184fccd0d89a7a9e508a4bbb3810bd09496cd06eba89fe90af3cacd81068eded69d07a4dadd8502bfeee6a106c89193b901e3a59cd5058efe80a12a9289bd04b2b4b6d50d9fc2dad10aed8cdf9f0688a0e8bb0a90c395d305abd79eef08d7b082bb03f2c48bd707fae6b8ef0395fac28b04abf6c8f30d9984ecef03cfacffa70cbcbba3a3029699ec8f0b83a8908b01b9d0a2c30aa6dec6bf04fbc4b6fb16d8c097049efaedaf0d8c8991ab02e5e7da970bd2f5fe9302899e90cb0af6acb4c70c8ca8bbaf07a7bcc4cb0bafdef1e306caf2faff09f6cbdecb0591dfe7e7099a8294ff04b5969e9b0282e0a2e90aefeec6e501a696d99d0a93a4fd990dbefde0e508da91ea810ce2b4979907fdc8a0b50993c4a79d04aed8b0b908b6faddd103d28ee6ed06fde7cab90298fbd3d506a19e80ed01bcb28a890cdbf6a9b707f78ab2d30bffacdfeb079ac0e9870ac699ccd305e1add5ef09e9d083870584e48ca302d2ae90f10bbfbcb4ed01f5e4c7a50ae2f2eba108b0bcefef03cbd0f98b01999afdd94f0bbcf92481030200897eabf5e7a706d0cea4bfb70499db9dd3b901b6b395eaa905d781c0cdf1029aefb6eabd3ce6b1f8e307c0dce4c5bb05e2d3dfd3e104ddb4dcdcab04b0ffdbdf990b0287f9e601acda0302008903e6000f0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block121 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨61,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_99Block117 (.cons rankEightThirdlatecomponent_99Block114 (.cons rankEightThirdlatecomponent_99Block111 (.cons rankEightThirdlatecomponent_99Block120 (.nil)))))
      14 293 0x303030304000601c2010fd102000508010fd002000601af0102dba3bb0157a608e3030300890d000a01d90133cca0f93891a2fd3ab3e3ff03029faa0f9a12000c01e80117d3f48b1b92b9bf098693950306ef881aab12000a01ca0118a6e1c09b0101d6ae0d800303008903030400030351ede8810114cd9a2dce1f0006220130efad87010ec38126a60303008902909784a7eb0106f5f7ee02ab90030300892000060181010400000003cf0600065301ce0402000400050401030307001e061e3216232327010e5b19110c0c0501011200000001070081000003030800061c07035d012327240923550c230101103500070101072801990200000303039804020a000617016387c0ebbb01358896fb06bca0030300891100050101000303000000000700
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block122 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨61,1,false⟩,⟨97,1,false⟩],173,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 133 0x56d010b390102a3020300053c01a20402000001ef062e080401944007135101011300073a0107360105670100010600810500104901028d040100002615184f7811141a021401040c000000160006060103030800030308006c1129261f1a01cc4818010a140016010100030301fb04010000030300800303030307000303070000001900
      (by decide) ⟨86, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block123 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨61,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_99Block122 (.nil))
      13 180 0xa35010aa3bf0407380d0406194f1a360107090c05010003030591df0403001c000930010664010a2a011991040cc905000561010cc804030400052001800303040400075901008002000a2c010b99040100000303000008910c00050d0108900402000006fd0800061901fc0402000005000839010400000006b1020000030306b004039902010003030398040400001b000501010307000303070600070c0102c90401040005010100030301ad040100000900
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block124 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨61,1,false⟩,⟨89,2,true⟩],211,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 121 0x506010501820104007f019d0d293d356507050501020c10000511016318018d0a763178010e010a0c000a0101094c0102d5040104000908010f420101ed021960410c153b0b07112f301602010e0501e9020300000000040a3e37230191040d32170a270007100103030303080003030809000a0101000100
      (by decide) ⟨105, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block125 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨61,1,false⟩],89,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_99Block123 (.cons rankEightThirdlatecomponent_99Block121 (.cons rankEightThirdlatecomponent_99Block110 (.cons rankEightThirdlatecomponent_99Block109 (.cons rankEightThirdlatecomponent_99Block108 (.cons rankEightThirdlatecomponent_99Block124 (.nil)))))))
      24 184 0x82201070194012aab02000508012aaa040200000600060101064301050f01bb0100060f01ba0100060f010c9f0200051d010c9e040204000823010bcf040104000615010a8d02000508010a8c040204000a12010520019f0401000400053a0100000200052c01f504010000000001d30201000c000704010701000914010400000003030289040100000303030307000303000001e9180005080101e80402000003030588bdaf0173f60a8e0303008915001b0101000100
      (by decide) ⟨44, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block126 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨61,1,false⟩],83,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_99Block125 (.nil))
      18 159 0x30302001367011ea902000508011ea804020400066401000006d5040005080106d40200086201040003031f60580809071009018f1848190c12000957010f0296020d3001c12f2a420606010c0f00051801040100130101051901d90100064901000002a7040005080102a60402000003030800090e01072001080003030303080700120101051401030301ff040100070005040103030700000000000800
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block127 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨61,1,false⟩,⟨79,1,false⟩],85,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 231 0x3000b4c010af90405bd0500057f0105bc040304000628010104008107bb060005130107ba02000a4b0106f9020005080106f804020400060197010080030304050007018701051101cf04010300063d01059d0200050d01059c0402000004fb0800061501fa040203000a01850104dd0200051b0104dc0402b3020100030302ae04040e00063a0102f70200060d01f60402000002e90700063b01e8040203000b4f01d5040100001469133d0218026c42070a1000050601061d010a1f0102b9020300052201b80402030005010105040103030803000e010100030302a1040100000900
      (by decide) ⟨42, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_99Block128 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨61,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_99Block127 (.nil))
      15 260 0x71901170b780101e61822580103040c000755010d01ef0101db24351d13285d5746030a00000052694602120c2b0620212a1e24480f161000000001b1250e3b10060c4c01ab3b11020c00000002160a092f78600d53421e010c42000a69012e13010101c90c7e0603028553580a0e1000080101077e010303040300097801452601870184051912251801894e3601a0030e000000267b5c02e3394d5d04160130070c00000067263e6a5331019f01d30c020a3400090d01010700810400070101092f016502000003036404020900061d010d190d1107380d3b0d010a000000000f00050401030308030008010100550223060329032001201f010a0553020300001400
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block129 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,2,false⟩,⟨43,1,false⟩,⟨61,1,false⟩,⟨73,1,false⟩],411,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 167 0x4000624010c4d014eb10427040006019e012798040300000600050101030080030006240115bf020005080115be040300055c0103033f3254251d2666521e0101010c0f000c010105170111d1040100000d250d2430381801e01010000514010303040016018101c522454f01050b010a11000501010a15010e9d02000515010e9c04020400090101000cb902000003030cb804069d0201000303069c040400001800
      (by decide) ⟨205, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block130 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨61,1,false⟩,⟨73,1,false⟩],93,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 125 0x173f0e28123a630c4c0e020602010e0000003b0e690c1009018d06200a1d000611012166010e181b0f01bf0a0402010c0000003205104a49081469019b190a1d000c01010f43017102000003037004020900081e01081c014218715313063e46305a2d0a0c0d0006010105040103030800010700810800110101000100
      (by decide) ⟨46, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block131 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨61,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_99Block128 (.cons rankEightThirdlatecomponent_99Block126 (.nil)))
      16 122 0x3030080000000004d1f2701650d52120940018f1400052b0101d57c0d150207090273029724010c0f000b34015f336b2d09160e01f8266e35020c0000000012000504010303080002561502ae01da0f256c1001930a12000f2f0161020103000c120101070081040005010105040103030703000e0101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block132 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨61,1,false⟩,⟨71,2,true⟩],73,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 214 0x601010501970196c902000532010196c8044bab02010003034ba4040400000303060941082c0b244149063030240d0e220009210105ef0200050d0105ee0402000004f3020900051201f204020300050101095801049904010000029f0b086a4a0a181c4e0311000658012c2401ad0f01903607019b01a22745370c11000f500179020100000000019013391f0429091301830c1f7a09010e1800072901081b0132019310701e0e1501180d0a0c00050e0103030303080003030809000e01010063024a09160e050846180f1f02010c050200001400
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block133 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨61,1,false⟩],69,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_99Block131 (.cons rankEightThirdlatecomponent_99Block130 (.cons rankEightThirdlatecomponent_99Block129 (.cons rankEightThirdlatecomponent_99Block132 (.nil)))))
      16 208 0x559019b0100061f01008002000871010107008104000a01a601630201000400090401030307030005480101050081000004e10800060d01e00402000004c50700061101c40100086901048d0200054b01048c04020000571b431635011b0e040915572412019f04101800092101052601f70401000031105b680d0867018918040a1100074701080100062401cd0100060d01cc0402000003bd0700061701bc04020300060101071b019b0200000303039a0401d3020100030301cd04041400060b0103035d04010500070101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block134 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨43,1,false⟩],63,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_99Block96 (.cons rankEightThirdlatecomponent_99Block95 (.cons rankEightThirdlatecomponent_99Block90 (.cons rankEightThirdlatecomponent_99Block88 (.cons rankEightThirdlatecomponent_99Block86 (.cons rankEightThirdlatecomponent_99Block85 (.cons rankEightThirdlatecomponent_99Block104 (.nil))))))))
      25 208 0x238d84a7c544c2b0eac9559d878c8b03658a07be14000a26010820011beaf292dd6093aaf0d547ada589cb034dfb06d50303008918000a04010600030308000106080006640101a5020300056901a40402000001e5010604481863492d1744050c0000000b0a01a80b010f5520013c170604030e26000510014d1f49074155330206010a0b00072b01040100051a010e1c324a01910a6c74342401020c0000000107008115000e2d0103030197040100000303030307000303071100050e0177020000030376040209001d0101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block135 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,2,false⟩,⟨43,1,true⟩,⟨59,2,false⟩],103,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      18 195 0x60401080100074d010107008104000c01a4010303028b0401060005180180030306040005270103030700030301070081000003030e0009018201eb010005080101ea040200000303040900065501dd0201000001b70229054a5a0733373c184816030c0501b50203000001af026672220c0c1962280519471403020e0501ad02030000030303030700751f3101b824741f1016431c74120a0207104d00081801a3020103000a01010a19010188b4b7850129d0bc44cb030300890f00090101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_99Block136 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨59,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_99Block135 (.nil))
      13 194 0x63701066d010a01fc5924242743274c1f02226c250e10000508010654010b1a01b704010300063a010701000534010a2801028b0401000003034681c0bfbf017bf50aba1200077f010a0101050a0108420103030000000002a1020a01cb481212032424211f150f05244812020c04011405029b020300000303070000001aa3c4b3010598f316f33600062b01030304000000000003a598d0dbe1f70127b105c9030300890aebf786ff0108af9be302c8f603030089030306000303060000003300
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block137 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨59,1,false⟩],99,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_99Block136 (.nil))
      14 432 0xb0e010566010a62010507019b0100050801279a04020000030302ee01ca008240b1e50141e407cf030300891a0006029e0120daeedf0e82afbb04d68fe90301d0b50d9903030089160005028501f0ddcafb8901189204b40a0006028d01040002000a01e60117b88fed168ec9d107afc39b030596b216ee0303008902bc8ba89d04a4c5b1b103c29ebf9977bdc3ed019ba9e8d10383e3f1e502a1bcffcd0489f788e14af988eb02b3b391ff01d18c9fe703b9c6a8fb03ddb2cddf0192d1d2b330aae09b0298e4e9af019befcec70384a9d7db02a282e5c3048abceed704aea993bb01e3c8988f0181a1a5f702e9dbaf8b03ddf8b3d5019397b8a930f0c6910299aacfa502bd96f48904a5d0fd9d03c3aa8b8578c98fd901ece694a303d5a09db702f2f9ab9f2898aff3019cb5b4bd0384efbdd103f98cc29b2749f007d103020089030303030401e100076501030303e001bc008203cfcbb0a7010fc39727cc030300891700064001040100073c012582b083cffd010d90039b0303008909dbcdb50102e2a610dc0303008903a1e380e70177838b6dd203030089000003030031000504010303060300060101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block138 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨59,1,false⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_99Block137 (.nil))
      15 178 0x200065c01000013d7040005080113d60200065a010601000756010601000758010bbf0405e3050005270105df040304001201810103930200065401920401d3020100030301c9040400000303000002ff1500063101fe04020300051601062d01083301d9010006330104000000010600810000000002bf020f00051801be040203000718010d1c0102a30401000003030303070003030600030307001400060c01030301bf04010600050101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block139 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨59,1,false⟩],83,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 175 0x30302000c018001019f0c1427120801270196672801010e000012000752012b13283a396f7201cc02010a0c00050101054401093101081d7913641d1301f44f5801b6370c0f000801010965016502010000000007000c4c0159020100040005040103030600000057020109000a3e01010400810801d1452603018f0312742801010c000000010700811a000613010105008100050005040103030803000801010504010303070300060101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block140 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨59,1,false⟩,⟨79,1,false⟩],89,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 216 0x3000701c9012edb02000523012eda0417b7050005770117ad04040005000556010852010dbd02000508010dbc040300060701bb01000508010aba0200066e0108700109bb04010400053f010007cf0209071d0703018f164c01a40804050c051400051301040003030303040700053f010787020005290107860403c9050005510103c304040400061f01030300000400050d01db0100051f01950100050801039404020000030300800a00091601fb0401000400050401030306030006010100030302d70401ad020100030301ab040300001300
      (by decide) ⟨44, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block141 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨59,1,false⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_99Block139 (.cons rankEightThirdlatecomponent_99Block138 (.nil)))
      18 224 0x701c1010901bf0116db04010005000744010cbd02000508010cbc0200061f01060401008002000801900104ff020005080104fe0200084401051901c3010010018d0102a9020005080102a8040204000501970107019301064d011f9f02000508011f9e0402040006250106db0200060801da0402030009460107240105b30200060c01051801db01000718018003030303040000000900060e0103a30200060e0100000000030301ff0401000b00050401030306030005230101ef020330031f3b03720307040d010c0501e9020300160005040103030703000a0101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block142 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨59,1,false⟩,⟨73,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 190 0x2e011c145c126804086e69610c010e0f00093d01040000004718024f03971a01a20a08010a11000b3101071b01e0513f0d3b600209010c0005018d010106008103030807000e65010601010b4d01770401000400092a01010700810000010400810a00050101065e0128019d0a604e150d0102020a00000e0005200100007d4538171476096137010a0d00092201030303030800030308004b0201b1767d01b2656f2a0702010c1900120101006502010005000504010303060000000600
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block143 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨59,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_99Block141 (.cons rankEightThirdlatecomponent_99Block140 (.nil)))
      14 185 0x6018d0108018f011e0b3718090c300c0404047107184801100000000f0e0a2e131d182c040190300c0c010e240007360103030403000533011d161e0c326c1a09206a4e018e02010e0000001510013b06137301d947180c010c000023000734010107008104000701010743016b01000531016a0402000001060081000a00082301030308000303080700051d015b0204204c1a033f211812070a0502001000050401030306000400060b0103035904010500050101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_99Block144 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨59,1,false⟩,⟨71,1,false⟩],73,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 214 0x3030400030308000a01cb01010100051101074101000007c90205000501ca01c8040203000e01a10105f9020000030305f804020b000546011d05123f2e551601d86606010c0d00050101087101080100054c01737a7f7a02019d0405018401a614010c000000010700811700050101092f01018102285d07117545020208057f020300002025092c36363c018a134d1b040c20000f0c010303080000000007000511016b0201000400050401030306000000000069022101311524241818090e01010c05670203001c00050401030307000400
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block145 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,2,false⟩,⟨43,1,false⟩,⟨59,1,false⟩,⟨61,1,false⟩],133,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 175 0x3d55486a01332f35029b1b18019c060f000641010a01a201cb0401000001c5020109000e01840101c10200065a01c004020000304f2e125a0328405b47371002010e14000527016a141b018801a13a5701a1482202010c0000007c264f6e3436021c2101cd01d10a0c2200073001060100060a010700810300061a0101b9020300052901b80402000400050401030308000000060009100104000303030304070006010100030301af040100000900
      (by decide) ⟨66, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block146 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨59,1,false⟩],63,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_99Block144 (.cons rankEightThirdlatecomponent_99Block143 (.cons rankEightThirdlatecomponent_99Block142 (.nil))))
      19 151 0x57101000100064501730201030005440105120107000303070006000a2e0103030403000922015ff1042fff05000556012ff8040300000303008003030303000f00093401079d0401000005bf080005110105be0200083e0104ef020300051601ee040200040005040103030603000724010303049104028d020100030302880403000000006302000003036204021d000b0101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block147 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,2,true⟩,⟨43,1,false⟩,⟨53,2,true⟩],73,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 192 0x6570101d63501531f29126301e16030070c0f0009390101b3020300054601b204020000770c060302201d34091124740a10010210000000541e0c011a09612f49290c0303010e28000d10010801000a0101051e0101a30200060c010000030332c30401000900050401030307000000030303030a0006300106c5020000030306c4040200003aabc68301139eca2c8a0303008959a8aea5c50139dbdf4cac2600081f010a1b010bac91c5af0101d2d9dc01849f030300891100090101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block148 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨43,1,false⟩],55,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_99Block134 (.cons rankEightThirdlatecomponent_99Block133 (.cons rankEightThirdlatecomponent_99Block146 (.cons rankEightThirdlatecomponent_99Block145 (.nil)))))
      17 143 0x6018701010400810400053e01010100054f010a0a0105018c0108010005630118083a0c0759400636018a01843006010e11000f5d01018b0206341622080402463e0604010c0501890203001600050401030306030009260101850401040008170107e302010000030300800a00050c010b13010801000501010b18010606010303070003030707000a0101000100
      (by decide) ⟨27, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block149 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨43,1,false⟩],141,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 582 0x303030304000295e1d70123b606bb0303008909859e8509e696f70a86bf9d0306aee51f802500064d011e8df5db2ed28dd71d92acd51b9b9ac909dbb9c714de9eef1a9fd1c3039ebded08dff0c125a2b6eb0a01f7fd118d030200891ac9aaa5a313badaa3e1118b94f8cb032cc7c95283030200894b00080281010303060003030607000701f30101938f8ce576ddb4e90fc3feeb6cb08af70596d4f968f6a7d1019ae690fd01dcf1d333ccdaff4cc4cfd50a7df00cb62f0006650110fad59706bbfcc30b81e7d912dabbdd03d5f7f310a196bb0ce1ce9f019cd2d111a7b9b505e2bde70a21cf06b52d000501f201a2d2cdc90a92e89ac30bb89a89c1036ebb0bd1030200890194e1f7b2cf7be999fad529a388d3c7030685a31ee62d00084f0119fab2a10383aad52b8bc0ef19ea848b0eaec0a521b6f79d2afb92d915fbb3b71fbfcef30abfefd10a01ebac10fe0302008908f9d3e1f902fdf1a0d30bcc9cccf1032aa4f851bd47001001d9016088e0ef748d85fb21ccf4815dd9e3a50b99d1ab569e82b31f9df6b703ddf0b90185e2adbd6aa2a7bf0a74ce0c972e000665010ba8a78508f19fe911ecafcb0ac799f713c2a9d90b8ec2d1118ba2bd1489d2b305d98bbf08d7bbb50a1f9206a603020089068bdff99b0ab3f1f6c903bbfba7c30366aa0bb503020089418893a89d01aa93eae0ff38dbf8f5d50305ccac1e995f0008360112b39aa3049cc9bf30d4fb8d069188e132c9baaf17f9919724b2e9cb10ede8e51da7c19909e2c0b30a01da8210d40302008932000a0c0103030200150101000100
      (by decide) ⟨70, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block150 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨43,1,false⟩],129,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_99Block149 (.nil))
      12 337 0x303030310a0f9df438cc0f5359aa1e70301a6a40dab1600087d01029cbb81012cb406f2030300890995f4fad4e10a9bf5e7ceeb06fea481f3c90307e602f1030200892800060187012eb8a3fd23df89e11eb2bcd331eac7ff2cbdfaf125ad948921e4e0d52080c6fb1cb893c71ad3f9ed0a02b6f0129e0302008905bb88f2f50cb5f9e8a70491fdf88d0337ee9957bd47000a01b4017bf6eeef0187c999bb018db2aee101b0a9aec501b692c3eb01c1e4eeb701c7ce83dd0709e7b024d3280006450106000200084301071401050c0100000203040006040104000200076601055c0104005ed9dd01fbb69f53e7b50326bd06d8030200891500054301053b0107c8e2c78b02c2f697d96bd287f303028db111da1400061b0116a7a6d8fd1cd1cff6ff1492e6e9d50330b3fb54f60302008919000619010303030306000600060a010104008103030607000c0101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block151 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨43,1,false⟩],115,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_99Block150 (.nil))
      10 602 0x6b9b80eb0cc0c5a753b1b9c523deaaf96acf9f970bf4e3d352e5d7f10719d0058f2100064d0109be83e340ebc4a153a5af8b0301b3b00dc612000850010fe3fcef06dceafb0ab8ca8110a0b4a503bdc3ab02f8a7b30af581b706d486b90ed0e0bd0aafe5bf0a2ff407802d000603f60107f794d6970684cdacdd08e5fc849f0308cdf121ca1500084e011c82da892afa98dd32b5f8872bd8da833394b9ad1ae1d1e50ec89e81229db18f1683fdab29d990b90a02cfad12c30302008904d0efeba101c5cff98b41effdd9033ca19a58ec46000c410101d6f8e101549909a4030300891fbffac79d0ca0c1d28102d0e597b30abffe97df70a1dd912f9eacc7f525ced08da70704cdb018c73500063501063301048fdfb2cb018ad3be87049fdbc3e504bfd3e69907d4dbebf704cfcff7b307e4d7fd9107209dd540fd290008320103030586898ea10be8c9b9d503f6bffcef01d7adda8b10abf7c2a547e4c8d90f9caeb0f30701c7c60ea52a00084701459ae8cb011ca4be3cef0303008913e7b1d9b6df0eaf84d1c6ab2fc4bb8e9106cd90c8bcf50f94a3d784db09dbf6cf94a712a389dddc8d0701c5ffb301a1863f000a65014ac2d7e77cc6d6d30195c8d68902abd4d2cd02c4d6d28302f6dad0ef038fdcd0a5070af4f025e70302008902a1dbd5ff9902868889ecad2a8fbbe2f702f3b2a7aab30197b9d9a0fd7be68d8e9102bc8b8f84db070ae9fbea03aa8c0302008900600007410101bfe79b04a6bbe502e4b0f904f2c29903b0b7ad06978bf701d0ebb304b7bffd02f5b59105dc89db0a66880a9c030200890303030304000303043a00060101000100
      (by decide) ⟨57, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_99Block152 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨17,2,true⟩,⟨23,1,true⟩,⟨43,1,true⟩,⟨109,1,false⟩],111,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 336 0x30302000676010501ac01cf04010000030313a6b6cbf90df7d9b38d16c3d4b99706b7bceed30f83b7f4dd09d4dadbf112a0d5e1fb07028ef310d330001001c101132a251802da1b0199493e2001310c0f00084401083a01ef010005080103ee040200050005040103030700019c380d4508301b2401c61e18010c0000005f190601d46036080220010a2200070901030302000a5b0102c7020000030302c6040200005a9cf3e90120faae41da030300890b9394fc80850de780a4d9890f90f5f985cb03dbdca9aad70585d1fdd79907d9bda6b09d0983b2fadcdf0701e6d8c601adeb0302008951000d010100719eddcf6fddd2db02bd8bf5a102b8c8d4c569d9a78b68989c9702b5c6bedd071196b32c860302008902aba9e08ca302c0caf997bf019a8ae8ad8d01d9eeb3cee133aea2e4af48cfbbefcb0284b0e5e599070ed089c203cbf803020089000000006200
      (by decide) ⟨55, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block153 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨109,1,false⟩],111,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_99Block152 (.nil))
      16 439 0x1a491a8d1019aefd09501969ee3f77ab9dac375e8eea56cc795e967f6a9cb0722ce05c324000603a0015cf6c3ff11918dcb2bd382f149f5a1d564b796fb31f3c88318d1e0c74cb5bda93393d5ed66f7b2cf0a01f2a50ed02e000c0194010ae0a5f50a9ae0f909f7febb08a7afc70884cd8902f9d1c107bf888d02d6ef83079ca5cf02b48cc50a40db07c70302008907b7a0baed08a7b2cb8f05d7cfb4e5030bd0ad249f030200894a000644010b8bafd7d526fbf1899908cffab5fb03d98ff2c711d1b0cba906d9cccf81019ddad0ed14d1eda7e30f95fba9cf22ca8e80c50a51b2c05ff338000a750105010103070003031f01f81a02e35b26010d23010a12000761010b55018b0200000303038a0402000001c7c6fb01628c0a820303008912e29884cf1ecda4c49b08aac2d5e12bebe894c515c986a68b21b492e5d70b91b0f79d0705aeda1ac103024400081f0108190103030796f1f4cb012bc4d74691030300891100070101002784bea2f106c4daefcf44d7d88cff39a5b1e8af77b8af85df56f8cbd2bd138cbba2e571df9bf3b730dfd58cf3109ff1d9d10a0189ee0b84030200893d00060601030304000303040000000a00
      (by decide) ⟨55, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block154 : (⟨[⟨3,3,true⟩,⟨7,4,false⟩,⟨17,2,true⟩,⟨23,1,true⟩,⟨43,1,true⟩,⟨103,1,false⟩],105,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      17 269 0x81201056f01e1040103000a5301054901990401000003030c85d487b10b8c96c5a515f2e1b6df1386a8f0bb07a6a0bcf506ace2fae91193adeca30702afb111cf30000e01ea010a2201074101056801090e01c3040100040009500106a1040100000600050f01b5040100000000059f0900050801059e040200050005040103030700162c1e018979141f1f3c010c542f130601100000001f1401c501eb0902071a082400050101051b01030800030305000e5e01038b0200000303038a040200004c86c0830122f08c43cb030300891084b688acb70cfdbf8db3e302a5a9e4f3b90bb9f8ca91bd61e3a1d19310849ffce0bf05ac8ad4a0950701f490d401b2ea030200895000130101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block155 : (⟨[⟨3,3,true⟩,⟨7,4,false⟩,⟨17,2,true⟩,⟨23,1,true⟩,⟨43,2,false⟩,⟨103,1,true⟩],111,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      30 226 0x303030307000303021303621801907801b6380198102e02010e0000000d1046019102de01be10602e0a06030c2d000810010301000e01830103f30200060801f2040203000a580102b90201ec45421b2d1b2d780a0e3048100402010101120502b7020c722c430184332501821818187814050e0504000002a33200062a01028f0201cf7701d11c0901896e061c010a05028d0203000018000901010301d902010000030309002201010c390111fdadb0a50baf80e6a90887eac1ab29c3e3e9b7269ccdc4b91fcea0fabd1ca78ad5bf0705d6db1ba2030200892d000b0101000100
      (by decide) ⟨55, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block156 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨103,1,false⟩],105,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_99Block154 (.cons rankEightThirdlatecomponent_99Block155 (.nil)))
      12 521 0x1aad2efa301adeaa5bf01afb680cd01b8fca3a101bac7feaf01bddfb4cb01bfab8fd90720cb05d728000603e101139a8bf534b992b94588d5db2efffda73fcfc0c955e49aa160eec78d66b3ddc371be8aaf7783a0e50a01e4910f850302008932000801aa010d88a2c705d5efb308d68ea90da4d6ed02f284e30badfeab08f2c2cf7baca10bf2e1c503fbcb970a3cf707e32c000502f5019dead9af06cbc687e507dae4c1f7030af9b625a514000a570120888f9723e9d1d30bf8c5f1036b8509dc030300891f98b9f8a70fdbcdc1931cf4d7edc918ad93d88d25c69e84c3299880e58b1689b1cdaf0cc28a81c123a2bbf9e519db94adf70a5691b362d44d000c01c201050101030702000501f9010080000000000aed02000003030aec040211000601010532010301c68cba8307c2d6d09f02f2ccfbad05cbcdfe817bc4a98f06f88ebfab02a884eab90730d3ff48932900086501038f9effd7039195a883039290bc990397f3b59d0398eec9b3039ae4f1df039be085f50714a8842ecf0302008901ad8fa5ff816ea0effab501f6a5d9b88f39dab7aaab01c1dfa0e8850182f0eae3b9028af5d4a1930710ac9bfc03d992030200896100070101002889c4fbef7af9f7dd8d22b5d597e15982d984b93eb6bf8d53aee9a0ab488789d88f1be4f8b5b942b399f481169188d1ab0a019a890bac030200893c00060601030304000303040000000a00
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block157 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨43,1,false⟩],91,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_99Block156 (.cons rankEightThirdlatecomponent_99Block153 (.cons rankEightThirdlatecomponent_99Block151 (.nil))))
      17 373 0x501010873010b5d0102bec8d518bbba8905a4e4df0af19cf315efd5cd06ade8c10dd7b8fd11aca19b18d5f1d71caad9f50a7a9009f40302008936d0c88d0115f9852fc53b00071201feb3f8db010199cfa47de40303008900100005040102010007160102010005028501070281010701fd0103033e9ee3ad33cb82cf4eefeec50301cff90eae14000801970101d3a2c13ff7d502afc88f03e893ab65988504c4b8f901c1bdd30737c507b61f00051b01c59fdfd6e903ecc1eddfd303f9cd9d8da1030ba603ac030200891a0006018901030303b801cf008201b6f1cce704cef6c7d3069af985893cfb99cd0288fdd78305a182d1ef06ed858fa5070384e313d13000061b010796bffacf0cff8c95c50ef7a5c9970345edee5e98030200891900064f010287d184a717b4c5d301cd8691c957f0ac8d028dc1f8831da5b9af01d2f785a5070e9c832abf030200890303062d0005140100000203018601810082030303030400030306000303041700160101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block158 : (⟨[⟨3,4,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨43,1,false⟩],259,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      20 340 0x3030ff8a6f501f7ad991c96b2c70c89ccc3048399c10556af0dbc1b000672010fd3f3b7a3059bfbe7e121e7aed3eb0304dccf23d20302008919000801c9010601000501be0121aefecb02f69bb3d2048ffa8ef006e4e6c3f704a9c9f3b507f8cab18005bdade0be04dce9bcbf02a1ccebfd08929a95c504f6b9a18460c4a3ff08abe9fa8a0d02df981ba2030200890303060001034f000801b10117b0b48f57b39a8f07e5bc85529a9ce1419fa48902ccbed75dfc988b1fa9b2d9084ec00d900302008901b9e4a2d5a1029189b3dec501aee396b3cb028db3daa8d302bcdbfca39701ab8dbcfdd901dab5def89d48e79fd2df0804a5c522dd5e00073d01070a010303040300053001030329a382a901f0b9a50de180e367b0aedb25c28fdf04cb80a131b2d79d10bbc7df0849d80cfe03020089000000002f000812010303060003030600080801010400810400250101000100
      (by decide) ⟨129, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block159 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨43,1,false⟩],403,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      29 185 0x378095e957f096ab40888efd031bdd09c30302008937b4a39f409fa3952ca6d7b703539910c02600062101010400810400061d0145abbccd178ebeef2bbf93e1031a9809b211000621010000030306000203000046999bf16283ecdb6ba7b2a90349a80ff61b00081d01000003030f93e1cb0586cb994faf8cfb0343d60fce150008190161ebd1c96fa8b183258dbb810341f80fc103020089000003031900070c010100810000030303030400010300810f00350101000100
      (by decide) ⟨201, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_99Block160 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨43,1,false⟩],351,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_99Block159 (.nil))
      21 150 0xd5e010704010203060010cebcf725e1f1d54d85b5f70320df09f20302008902030303041e0005290106e2f9cd04a6c9e102a0fdef07fafdcb05f5b1d90523ee0aad030200891d000601010d4c010f40011298e8dd27e8ddeb2f83afc5031ded09d5030200890eecabf31b95a5e109878ccb0359c810e003020089000001040081000000000303030304000303063d00260101000100
      (by decide) ⟨175, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block161 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨43,1,false⟩],319,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_99Block160 (.nil))
      11 266 0xccea5df20ae8ced0ae4d9cf032acd0acb11000e018901509f0102c6d41da90303008929c8c1979711e89bf7d33ec6afecdd05f889a7f132d69d9cfb05018bff13990302008910b397d6a152bad9cdc522e6bc908b1bbe9def9743ea9d8bdd0507d3fd32e54e000677011601850149d7ffed51f2a2b71ba68bbd0328d20abf0302008902031700096801e3ffef07ebcfeb0494f28505c28cd901ebaef3052cc10afe030200890fb0b8a0e912a0bdf4ad059092e0a3068ae9fc8f1495ecac850502b7cc1d880302008900001588eddf0107a6e532ab030300894f00060601000100090c010626010301000b0c010203030304000303060900070e010104008103030407000c0101000100
      (by decide) ⟨159, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block162 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨43,1,false⟩],285,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_99Block161 (.nil))
      14 311 0x7ab2b68f01facf89e528e692850182f8d9ad01b081fd8101c6c6ceeb01f3cff2bf028a94c4a908578c0eba2b000658010600020304000601f001369e86e994b1179f959ae4953ae2adeb9dbb07dfdcb3cc872ba2f58485ad050aea05920302008927001001d70118e3d6c522f1ea9b0bd0ce89032ff30af203020089020317000801a20107a69eb707e08ef30590cb9d07fd879105adc3bb0534bb0bb30302008914f0a1f2810cc7c5d8a50fb1b6d7ab158598d5b717ef89d4bd0502ef9e1e943c0006480140c1c7c7e539a0c7e3b943c7bbadb7138aeda1931db1e0eb9105019db113df0302008923ab91808302c9a7e0ef0be3db80811e98c1bea527b2f4ddb70508cddb349e0302008900004800060601000100080c0106180105060104000303030306000000030306000303041100140101000100
      (by decide) ⟨142, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block163 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨43,1,false⟩],265,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_99Block162 (.nil))
      15 498 0x7d5a8b79905aff29cad07b6efc8830bc4ea9faf0dcbe7cb850510dc05f90302008971f3bb8401a096f9cc7eaefbae01acd2b9f635b2a8c46dbafc9f01c09ce49c24bea9b50875880fdf4a000702e301030602000721010203060015e1ea9136b49d931291b4b10333eb0bc915000801f20109019401a089970142f00c8e030300891490b9df95129c86f7890e95e8f9870689acfd8302838eff810503d49020872b000648011fe8c5ffa930caf189ed0acdc1ffe338fc86cf8f12fed7c5850501c8d0141e000501ba0150cc8dc3bf15fc81d99b3899b8df9524d48a918946f1c19783050afcb237c31f0012028201090280010901f40104c1a6b5af9117a5e2e49ff5128f93f8d1db07e1f6a1b5a702cba7b5e78d050ed605d903020089030306002b000623010601000701c10128aad6df3dcee3a514c4f6b70332de0bba1100064c01020303030405000501900105a3f8ad06b8f18101e1a88f0783adab02abe4b9053ee30bfe0302008907cdc78abb06c3adf1870a949180e911b5d7a0ad1586bab08f0503b7b81fdb3c00064801038581f3c736ede790c30181d5fbed12a4cd85c11af688caab0501bcaa14e10302008951ffb5cdb109ffd7f5951baabcc4bb3e8085e3874faaeab2ad050aa6a836f70302008900004800060601000000000303030304000303040d00120101000100
      (by decide) ⟨132, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block164 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨241,1,false⟩],243,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 426 0x3f7fbf115eb80af1be6d79903309b0cb41100067201020303030405000701b70102dbd8ef05cf88eb0587f9e503f9dbd903b2ccd30556860cfe030200890df59e8ac305fbb1bbaf11d0b4dbc101febb93e50dd3beb3f70501c8e513eb030200895fc3fc97c9019a8fc6aa8d77efd392c333afece3af118ff9cbe50504daaf22af60000a4b0124ccb3928d3cbfe2a10c99bbdbaf23d3b3cdcb2fb0afc6d905028294161d000502810114aad6c0db2eb6fac2a7248ea6b3c90fbcfe968d0594aa87af050e8f8d3bc31f00066f01060601000000000400050101030400030304060005590139f9b1d341a093935297e2c90abafc8d15e086b11bb2cbc326d7d5e72caa9af90865820e890302008970cbf9e55ce58fd925c3fdf743e2bbdf52f1dad30cc1a9fd1bd0c8f1719098bb0805c390259e4f00086f01030301dfacdc9908b3c0f29d4ab9c9b326c2eb82df1ed9e3d9f50502fa9d1b9d20000647010395fa97e3429a8fef0187a8dda10291c5f88502d6d4c5b70502cbf519c1030200891d8f86d5f51ffc99bcc93797e1d48721b2e2eff338ceab87b1051293b543bf0302008945000b0101000100
      (by decide) ⟨121, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block165 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨43,1,false⟩],229,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_99Block164 (.cons rankEightThirdlatecomponent_99Block158 (.cons rankEightThirdlatecomponent_99Block163 (.nil))))
      17 323 0x130e010604010901e60105badbb1e108f7f9bec509c293ebab0ad6c8c4f70ba0e2f1dd0517e906d91e000b78010801c601056c0105a8e08d0fd1f68101e2f5af059ba7ab16c2d9f9056a8b0e91190006470103f8eda1bb01a8a4b5e940c9c1c9e30305e6d025b20302008919000601890105e7e2a695937796ecfccf01f7f68cdcb103f9b4cc9bf504fa93ebfbd70547bb0bcc22000a01ba0109500109420106cab8b9f10cada79ce50b8bdcca9b08c8c7a58707a6fcd2bd0512f0069d0302008902030303042700051201060100052401040002030400066c0102010005160103030403000d60010303030306000498cfa6a103f4ec92d201d6d2f5da01b2efe28b04aeb9b3e104f1acd8fa07ecf6aad047c6a79e03c38ff8f407c9939781039face5a507a5b083b2018ab9ccb70d038cba1cc5030200890303065300160101000100
      (by decide) ⟨114, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block166 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨211,1,false⟩],213,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 431 0x26f5be8f30f7999522a58acf033edf0d10000502dd0102030303040500080391018895910150ad0df10303008905f4c9b7c10ca4dbf7e507d4bbdfeb0fbce597f70aecc4fffd0501bbc0159a0302008928a3abd6c301f3cfb4f7af01bdbde287c1519abca7e51b88e9b7f70504b2c124dd50000a4c010cb4b1feef1ffc98a28b0491bbaaa529e08bb3d90df5aebbf30502918d181e00056d011a92b5d3c924acc3e28d08dbbcc6c329b9cae9af0de8c3cde5050ef7db3fcf1f000675010808010801de010901e401055b0150edf8a13aa0fef55283d7fb3ad2f4932efac29f52b5cd9946dd9ba517c9deb7080181ef0f850302008952e6afb766a582930183c28ffd0ecea295228cabb12bebafff3fa9b99b4988bde908078d8a27e503020089550006750116ab8de70103e6a01d8d03030c00054c010302d0beeda104e8a5808504a8e2ce8b03a9ddea9702ea9bb89d0503aada1ba1200006250128afb68bc72ec4f98d932499978a9d0fc1d384b10595f181bb0517aafc489103020089000002eda9a28d0101a3ace801beed030300890037000516010303029c01f9008203030303040003030400000000001600
      (by decide) ⟨106, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block167 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨199,1,false⟩],201,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 449 0x299a82db2fd496e90ff1b2a3033c940dd40302008902030303041a000803a90183c5e5014f830ea50303008907f3b5d4d505d7f5a6c902d191f1c70cd0df97c309c9fbe2c10501b8b215eb0302008901e5e988fdff01889ca883db01fcd58194d501ddbbb696c949e99287c30504a99725e952000a4c0105320105b0c6efa712ecf4e5c901e5c2a58d0fa1f09baf05028be918e10302008957eeb099fd25d3f08b9157faa399ff0cc6d083db3eed8392c9050ed2e541c13d000641010808010801f4010901fa010601e6010306a9039c008211de8ce58515f986faa707a8acfe8d030191c30fbe1c00082f010193a9aa836bd6a4af6588b8e15ca0d3f957ece1c555d2e8ab519ef5f74f84fcdd0807fadb28fd0302290006018e01088d97d905bfcffd0c92f8b30ba3e0bf03e1a095054deb0ba9030200890c92f8b30104a0f21dfc2700065f01020304abeec0f503f9b8c0e904d8fa96a701a8bdc0a30287ff95e10503de961c892100062501298bd090a307eed7849f0dd99adae119aea287e51f98e5dea7051a939b4aa303020089000008c19797910101b786bd01c4c303030089003700051601030302cf0283008203030303040003030400000000001600
      (by decide) ⟨100, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_99Block168 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨43,1,false⟩],195,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_99Block167 (.cons rankEightThirdlatecomponent_99Block166 (.cons rankEightThirdlatecomponent_99Block165 (.nil))))
      15 418 0x7bf492d76af8cca95396d7e733bee78f23d2eee31bdcf2cd0bf0faa103fafe8b082abb0890030200892f8aa184169f88dd28c3f8d30fd8e0ac4fdf93d931d6b0ce059dcae458f1cbd40802a99e15bf4f00074c01efa2f1f2029680d8d804e4d5d597038bb3bbfd04a9a59ef60dbfd59c01abb1b89503b2c4b2b404d0b695ad058586e18002f793fc9303abe4c7e604c9d6aadf0d06fbdc259d45000663010303060300056f01020303030405000608010b4f01020304f5b1bd09f9f3bf03a8d1950378db0ed0030200892ef1eeeb40d0e6b777c5fab924f294f149c0a29d5be7a8f30180b5b69f0192dcbcf50806cd8026db3f0005018f01084401090e01053001072e01040008b0a5dad90700057d0109deb6c0d3049697adff01b287e4d5051be50786140013730105670113f5f59d0175c60ec0030300894f83848701919ab8e34ea6ac8d29869ba564ae93810182828eef21ba86ab3f8e82990806b6ee26af03020089000000000edbb29cbb06a795c3871880c48891028d8796ad13e6b5dbb70553af0c9b030200890303060000000303030306000303046e00160101000100
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block169 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨43,1,false⟩],193,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_99Block168 (.nil))
      13 548 0x5bae9e922dceccb1c83c8ed033abf0def11000602ed0103030403000701aa0101d3e7a3014ddc0ec20303008903d1f9ebd301c7d8e4ff0bd099bbf142c8a1d50acb88f8c70501b5ae1696030200896f8aa0baf901ec9ec2e6fd7d8789f3d301a6e395acff37cbdcb9d50504a08a26b350000a4c0118909eb3bd10b7fdbbb10885b4e6bf21f7b6c1fb19c4eded89050287c719920302008927c3a0b0eb10f8a094f70d96b5baf905d2e086fd01f0f5acff050eb4f642c242000e02e101000002000601da0104d102e004000b02d9010502c50129bcb6bf3cfccc8b278386a122fac7f546dcd6f10d81828b30e3918742d498c50801a0dc0fdd2600057101aacaedd301cbbfe0b3ff019ea3aec4f101b0ddb6ebc943eacae6d50183c184fcbb16ce98f7c756a4d38dad0830f508d60302008907b099d0b522c3b8cc872bc9edcacd0308e58429ce49000a01c3010b93e3a70cd1a3c30cf0ee9d0db083d10dcfceab0555fb0bc00302008902031999e1f3c904d582f18d16dbfbe7c30fefdc91af21f6d587e50504d9e11eb73e00087b0102032788bcb302eaabbfdf01d6cfb4f1048bfd81b502f8a0f6c7050490891cc1200006250105a0c0b6e50bffd4d18901e095bcf731bda6a7e3279de793d1051cf0c44bb61f00062e01030307e5dfcee3c3019dcdeabcaf02cccac4f6c105aac3f9eae506d9c0d4a4f70501ca93e201c7c703020089002d0007180103030392028800820303030304000303041100060101000100
      (by decide) ⟨96, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block170 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨43,1,false⟩],175,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_99Block169 (.nil))
      12 219 0xe91e2c309d3e0f3039bf5d10333d008c5030200891500071e01051a010201000c7c010c5e0105700107db89f709a9ceb506be95830301a080109e0302008974aaac8174d4b7c526e3b9ab018ee291b326f1bd9740f1939974f0bf9d018ef0959f0808e0832afb3e000f73010b0e01060100095d01040100065701054c010201000855010541010ea7a8e90101a2b30fe7030300894ce3edab79fd8ab74dc6cf997a9e80b10190c9d8fd4de7c59364939ddf21b189f50808f0e829ea030200890000003c0009080100000303030306000303040b000e0101000100
      (by decide) ⟨87, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block171 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨163,1,false⟩],165,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 438 0x68ef2c51dedc5e709f9eccd037bb01a921100063401030303f5bbe1013fff0fe5030300890be5dafaf308e9f5c99f08aacfabd107ac82f0b506ecdcd2e70503bffe29e52e00084901189af8ca9f08cc8dfb0888fdc3b51889e0aea9208a91e3e30501dea41bad0302008956e09cccd931e090addd3aa0938cf34ba098cb9f53e09baab5050c93ff48b1030243000c02a7010801b80104b302ff04000b029f01070289010203068703c7008212d2f890f920c1c0f8a30aeb95d2e103018ec5111c0009790101998ae6a70184b4d0c3019af8f7cd5189abc52c91c5c167cdd2cf42d5eccb7e91f9d90808c0f22da329000a480105b9d0d505d3f7e901e8c5c705e18bb301f5d9910568fe0cc2030200890203128080fbe317a3b2a7cf068080a9a107e190e2c51ae5d39a970505def3218e03024000086501020303c8e2e4f1039ef081950198a0f6fb018aa5ab870382f8e9ad0505b0921f8221000625010b9f90f7d735c5ffe5c303dfdafd9d28cbafd2f13b8199fddb0525d1825289030200892300051901baa6bfdd01029aae8501d99303030089000000130005160103030cbc02ae008203030303040003030400000000001600
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block172 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨157,1,false⟩],159,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 404 0x1bc3acbf016c9f1ad109000601e70103030295f29f013af2108c030300890bc39fb2cd08c9bdc2a1088ac2c4ef078cccca8b06cdd1ccd905039c9e2aca2e00084a010a9582c5e113a0b9f0e51ac7f5d18b06b5bdfaf70ddcf9db9d0501cfd31bf00302008931938ad1e708bf80bae34b86c1accd209589dca10adcadf48b050badca49e0030244000c0288010801970104ab038704000b0280010701ea013bd389f33cdfd0af28b4858521e7cd813da5f3cd0dbc81d728faa8a336d9bbc9080197b911b8030200890193a3e2f112cae1956e8ea0c70308a48f2e913d000a019f0106c5f7c7016cff0ce003030089030309c3e5b0dd098abb9ff10eeb9bff9f1aacddbdfb208dbe9da90505fafd21de03023000086701020302eb8e8a8f03b58ae5ab03c1b4f4c503da8992f903e6b3a29305059dc71fcd21000827013fb0df8d9924f4aaf68d2beefa8ae339e498b48f40dee7c8e50524cef353d0030200892300051901abb7bae3010291bfde01dda10303008900000013000516010303168f02b9008203030303040003030400000000001600
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block173 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨151,1,false⟩],153,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 449 0x8c893c11cd1b7cb16b7eb890358aa1b941100072601032cab929699509bb3809d2bac91d8b337a6f1fbdf12b7d0d3f50528b410b41f0006250103a782ffaf03958a86cb018d80ffe5099baca2990793a39bb30502ee962bb51f00084a0119b09ec8cb068cceead71ee0ace2990d9780f39d04b2aafbdf0501bd881cb6030200894f89dee48d21f1f1e1e15583b2ddaf0ba5fba0cb3eb7bc9c99050aabba4b9a030244000c029301000002000601a3010488038e04000b028b010701f5011d9087a52eaa9699319998d70dc485df36f79dd310b3889d39e6a09113a28adb080195aa11e303020089018ab4c7b33ba8e7df628c97f161ebada913e2f7f50188ceddbb3ac6a88713c28dad080895a62f85030254000801950109e0a4e50166cb0d800303008915d1b1df19bbe8bb1a8dc6f51bb183e91c82e2a30505ce8d22b32700082801020313c5ad8502daecadb902c2b5ebd70291c8e89301f992a6b10505a2fa209d20000827013edea6ebe311928ebddf42b29786811cba89f0a509be83a5b70524f4db55a30302008923000519019bb197e101028abff801e1ce030300890000001300051601030316b902c6008203030303040003030400000000001600
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block174 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨43,1,false⟩],151,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_99Block173 (.cons rankEightThirdlatecomponent_99Block172 (.cons rankEightThirdlatecomponent_99Block171 (.cons rankEightThirdlatecomponent_99Block170 (.nil)))))
      17 322 0x489f495910495bd91c5058ff1a2bb01b1e9db9702ac9dec8d0526a609ca1e00065e011fddabf92bf487a40203dbe519ad030310000601c0013fff8d881acc95e301e0b1cbde01bafed4b901aec3828203b7adbff403aaf1edbd4ae5eeca3eaa9c930385bef69818f7a4ee02e08bfef302d3d0acbc0d0b93af2bf6420005760107040106000200063b0138a5a3f902e4c2c0ad0295a5c0a376ebc08f27cec0850526ff09a01b00097001050c010a0192010501010304000182dc9ae921e0d4cd5fc489837df8ceeb3f9af1cf1fec83817cfea6855dcfb7b70808d4e12bf9030200892e00065c0105eec8a1bf0eb592ddf701fa988b950aae80c4b90ec7f4e18b0501b7d210831f00082c01000004fd93c686ab18a7dddf810698e882d5b704ccc48ac8a90acd84afbedf0537f208eb03020089030306000303042f00160101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block175 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨43,1,false⟩],133,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_99Block174 (.nil))
      14 203 0x5240105019d010801e601020326921ca600820800105b010a6b0105a3c0e1010184e812c4030300895389d5df5091edfb4fd39cd50182fab0ad4ed5fa890182bbdf874e97a8e30181fd8de10807a1da3184030200893b000879010d0e010d6f01040003030400085f01020100085f010743010dd0de830bb4a8a704c5ca810aa68db903b7af93050191f911f30302008903034cda8fa1e139d1b591eb33a3ecb7990307fdd12fad030200890000003c000d0e01060100050e0103030303060003030409000e0101000100
      (by decide) ⟨66, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_99Block176 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨127,1,false⟩],129,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 250 0x6e0c7d6c708e4a980c305d7f39ced09e699d5c106d9e3f1eb0552972fac20000679011493f7f5c10103fcb45280030300890f000608010864010901c5010754011ba58cdd19f99cf119dcca9f08e6968719a3a4fb08c9c3b51986d2a908acf0e30875d213b103020089020321fd06cb00824defc1a18b19fac0b5d908d3c091f30306b7bf33a5030248000c5b010000030305a8f4ebf702a3e8f7b301e2fca3fd61a2fd9120b6a9db05059ddb25c2030200892500082e010294f4f9af0121d2895cfd0b0008150107ace5e9c90101fd9cd801f681030300890012000718010303158f039a00820303030304000303041100060101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block177 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨43,1,false⟩],111,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_99Block176 (.cons rankEightThirdlatecomponent_99Block175 (.nil)))
      15 326 0x3030405001301ab0106670104d1f2c88f06888fb99b06a6bef6dd06e39df1e10781cdafa30501fafc181e00083a010601cb01b7d7d5b001bed686e61dd689d7bc18dd8888f2178a87c48409f2839d94089f82d8a603a68189dc080187c50dc42d001401f7010901930101f0e1acc327c4a9ff01a1d8d8c505218f0c9b130007018a01070e010c01bd01030309bec8b110a897dd0394edbb0b93d1a70f93839d057d87138b03020089018a8ff0c751bbb0a30195fad0ad55b4a5c501838990a10199f3c5cf2bd8b08b42c2e5b90806ebb332c0030200894d00066b0106be9af1eb02e3e6f9f70294dea5f976ccfdfd27c4a9ff0502818a15941d000a3d01060100053d010b8edc9ea410b7eebfce0dc589c19112ee9be2bb14d1a1edc922e9d2c6b924ccd8d1c729f5eaf2f108758c0bd603020089030306000303043800120101000100
      (by decide) ⟨55, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block178 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨43,1,false⟩],105,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_99Block177 (.nil))
      13 193 0x91c0105040103030603000506010610010901b60107420102032cf113bd008230d18ddda927fdaf87ad109b84c9e349e9b6dfab66d0cfea8f32878ca1e14eeea5acc51aa4e1e4970803c6dd37af030200893a00085e010f949fd90103f4fb28bf0a000a1501019496d2b5011aa6ce64ae030300890f0006350104c6e0baf4af01f9e0999fcb078cd6ea8ee553a088b59905e696d9a4b30501d19f880289c50302008929000a1b01030312bd04ae008203030303040003030411000c0101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block179 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨43,1,false⟩],85,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_99Block178 (.nil))
      17 451 0x303738dd7b701a7a387b36b95cbcd01c1addfb10185a0a3cb0501a0f52fca1f0006740175bea3fa0180c9bda24baff7f956bb91a15a9499d90fa2bc9312fbc4cb77dcdd997bb5e5d11e86ddf30186c0fef92991f79b2ceaffd30d0394c91f93030200890bfbf3cae30cc9c1fbfb11b6b585bb128483b6d3129df2f1db13eceeca9b1486de85a314d4acb6bb0816908252b56e0012019f010901a3010d018d01080193014a91b0d508ae97c31dd3e0a20192b0a2b57cb9efaf44acfdc62eb6cac00183c6b2a46dcfff9e01a3938cd32bece68c61aff3c14bb9c0bb0d03b0bd1bb90302008909e0f8c1e701f182fffa149486c4cf0ca49182e209d494c2930fdfeb83da0d8feec38b059ff9819e0817d3b048cf0302710007019d0105040103030603000554010e019b0110948eee9305b1afcfb101e5e59abb0302848538fa030200891900056a0198a1e98f06f88ebfab0d899ed78502a884eab908b99582930503a8dc29d40302008922000641015585ae93028c8490bf01f4bf9db101c5b5b79501adf0c4870515f1f3679f030220000615010795eff0b10101b28cae029195030300891100081901030310cd058f00820303030304000303041100140101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block180 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨79,1,false⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 643 0x6550106b1b048af008207000c059c0102030700030303034fcbd2fd1a94c0e15d918fd31ac3f0ff5dc0bff139f189892889add51f95bffb0dade4c704b9f6ed0a01c5e3119636000c01f10102d5ed9f079eaceb04af83d107e1b0b504f2879b07f7dca309bac6e70588b38906cb9dcd029989ef0a38ae08f02d00060493010673012be5f2d110a8a0c51caba4bf30f9e29b09b98c952ad3da8d21bf9489039384872dc298830f9688810a7b8f0cd6030200890fe18a87ff36000502fe010ca0ebb0f105a0ae82d519c793fafb1f9481868301e08fabc713a0bedea91686f5a3ed07acfcb6cf0a4bfedc70d32e0006430108410101bedab10177800be20303008909decafead59fc97d110d7f1faa31ecabff28f05c7fba8e125c3e6ee850cc1a2a4d70706c1831f9135000c340103a9a18cbb05b7afe9b750f5d7f5018de0aee90294e7dda704a2f6baa305a9fde8e10731c5f752b128000b7c01030ea3eef9c10c958996f50b8dd6a5cf04e1a4fdeb03d9f28cc501cb8ca9f943d9b8d30703ed9116fc290008480136d992bb012bbdaf4d960303008907e0e9c9a18f0585a3c78c9b0addcac9c9e102caf8c38b8508a39fc5c8cb05c7d9c3b3d70ba080c5f19d0702b0adce01cc9940000a65010384fb94c775cbaab3038a9185a90394bce6ed028ce4f1e30399d2d7cf0291fae2c5071c9a853ce403020089018980cdd7e928af96f5bd01f9d8fdc4a701d9b79b9da301a98ebfec8d48bd8989e11894add8cb0711b489c0049ca0030200895f000a53010dcfdbf7e759bee4b1c5728ab1a18d38c29095e5518ddd85ad1deaa1bb9767cd8889ef34a9ccbfd94cf599afa119d1dde58b0a01d4e80cfa030200890303040002030303040003030449000a0101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block181 : (⟨[⟨3,3,true⟩,⟨7,5,false⟩,⟨17,2,true⟩,⟨23,1,true⟩,⟨43,1,true⟩,⟨73,1,true⟩],213,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      32 138 0x193001c90202000512010700010600810600050801bd0401000400180601083001ca31210141252466240e76190c00000003030800000002e702020b5f51105501aa0908010a0502270008310102df023b0201ab6233130810401c04010c0502dd02515c26291050212f0828201008090e0502db020500002b00060801050101030702003c0101000100
      (by decide) ⟨106, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block182 : (⟨[⟨3,3,true⟩,⟨7,5,false⟩,⟨17,2,true⟩,⟨23,1,true⟩,⟨43,1,true⟩,⟨73,1,true⟩],159,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_99Block181 (.nil))
      22 202 0x30303030400080e011dd9040104000a5d011cf30401000014c3080005080114c202000811010da102000508010da004020000060014060107000303030364200308019808435d1008381020010e1600090101070a01b504010300066b01068304010000030307007e01a557217101b03e091725060402010e1b00061201e73c30018f300e1c2f1f190a0c00092d0108390105d9020000030305d8040200002c08074e01d1028209030e501a190c1c00050901010600810400060c01030304db04010600230101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block183 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨17,2,true⟩,⟨23,1,true⟩,⟨43,1,false⟩,⟨73,1,false⟩],147,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_99Block182 (.nil))
      28 351 0x80101080e010ba90200060e01060c01099f040104000501db0100030306f504010000090009010103010024010106330121a4ee81cb15aaca9ec722a8ecf7e524b0eae4990bb8a4a7f725b4e9dab30cbca39e91070688b720b229000c350103d0eab98d03d9808db10182b7ebc3019af8e8af03f9d6dec10481ecb2e501aba490f7072d88b955da290006350106330115f180add101f7e3e5c50ec1e8e6bf16aa8cfd9b0cadbed9950efaf5b68904fea792830703e5b418ee2900085c0103030080000001d19d020000030301d19c0468d5020100030368ce04041d00063b0105a0e8c396990c9a8af48fad02d1eff999f70ab8eaf8d3b370cffdddfd07e9f2aed7910ba6c3c793db07029fb4fa01d4b631000a47013799fc95011d858e41e30303008950a9cac7af01dabda8c7bb01a8b2cfb7c16a9bc8f7e53890efe7eb01c2a4cde7f7019099f4d7fd0710c7f5b404b282030200894100050101000100
      (by decide) ⟨73, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_99Block184 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨43,1,false⟩],75,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_99Block180 (.cons rankEightThirdlatecomponent_99Block157 (.cons rankEightThirdlatecomponent_99Block179 (.nil))))
      16 349 0x3030000000004d1faeef5099c94ee860998a4b6940de2beb5a50997d1d7c10996ac9a9b04cbbfbcb70995d9bbc808138c9858af0302008938000f02b8011101c10107d2ebd911edcbc90ce0b0bb02c6a3f311ee9ef104a09e8507d3e8d513c8998302c6cdc70ebafdf50a0192d60c88030200895e9cd4cf68bafedb6dca93e1018ca592850191b4a78b019bd2d19701a0e1e69d071aadbd39ed03025a000701a5019b8fa1ad02f1f1e893019bc4d1fb02fc96d3af01a5e9bd9701fccc83fd0381a988fd5499abff0281deb9cb02d8c180b10a0a8b811ff50302008903030400000040000b7501077101000003030405000504010203070011e298fd159bcf850b9b9f9f15c7c1b70bc791d115d6929d0f80c7d90bd5e2b7058097f301d5b2d10a018faf0ba0030200897384a5d50119e1ba35fa400008150102b8d8c0ef0101c9e0d4018edf03030089110007010105040103030603000e0101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block185 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨17,2,true⟩,⟨23,1,true⟩,⟨43,1,true⟩,⟨61,2,false⟩],369,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      36 111 0x6130106a7020005080106a602000929010c2301df01000a230105bb020300051001ba04020004000b160105990200101601051901f104010300071901081301d10100061301d00100081301070004c7040005080104c6040200000303030304af0484008203031200450101000100
      (by decide) ⟨184, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block186 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨17,2,true⟩,⟨23,1,true⟩,⟨43,1,true⟩,⟨61,2,false⟩],269,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_99Block185 (.nil))
      31 108 0x506011116011cdf02000c160100800200062d0116b9040104000a5101062501592a27672d01990248382020010c0e0009520103030bb304010600082401098d0200050801098c0200061101000008c9040005080108c80402000500190601030303030705003a0101000100
      (by decide) ⟨134, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block187 : (⟨[⟨3,3,true⟩,⟨7,5,false⟩,⟨17,2,true⟩,⟨23,1,true⟩,⟨43,1,true⟩,⟨61,1,true⟩],279,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      22 179 0x825010080000027d3060005410127d202000a4101269d02000c410108390153029a0330141001b0105c0202010c0f000956010ecf020300050c01ce040203000846010eb50401000500050601070003030400082a010af7020300052901f60402000003032013275a1901843b71144c10050c15000507010c3a0103030a950401000008f099c51890a2c93fd9d28b2dc79797159df0d924bdf9dd0c94d39f070396c221990302008903033000230101000100
      (by decide) ⟨139, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block188 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨61,1,false⟩],63,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_99Block186 (.cons rankEightThirdlatecomponent_99Block187 (.nil)))
      20 493 0x3e9e848f5b98f98330b3e6e114dfac855cbfb39b06f58ed74ed595ed0771c113c623000603e60103031893089f008202add9c8dd02b6f1fdff67d0d4d50304ceb630ba1c000c01830146e807c70082038f89a18509909dbe8918ce9ab2cb11d6f1bdd7089a88e6990c9aebcef10e9b9d839d02de82f7b304deb4abdf129bffebf50a2690f70180993f000638010a028b01179bdbd1df1d98d4e9ab33caccd112aab693b515a8f2df9b1ba5ebf6e71ea4a8c2cd07048bcd23b828000c330101c7f9b6d902c0f691ed5afcdbb703c5f2ecf301dff9b6bd02d8f691d172fcdb9b071fde975de127000c01a20102c8ebbfd909daabbded01ffe1eab76dcebff30fd9d891bd24c4ead10f90cebc9b070382dd1de0030200892b00097101076b0103030080000040d7020000030340d604021100084e013cff0401000006000a66010a84a7e1e7b5048cb2e2cdf906cbc6b8fc9b0ad0a0939be7029997bdd4890797beeab0cd09d6d2c0deef0701c8dfc501e8b003023400072601056a01070100091b010185f699ba89010be1ffe404e6e90303008900000015000750010dbcd5adf541efe592c72bc3c0d7f77786a58adf60da80d08f15faccb0ed5288a384f107a8eee5cf708f8eaef325afda8fd10a01b8ac0edf030200893c00060601030304000303040700060101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block189 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨43,1,false⟩],61,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_99Block188 (.cons rankEightThirdlatecomponent_99Block184 (.cons rankEightThirdlatecomponent_99Block183 (.nil))))
      18 646 0x285f5d7fcbf08b1f183d31083b7b0cd4d8fea989d54e1b0c59702d9f6ddeafd02f0ebb0f1eb73a7c9f8ff02a3fbd4f6c17af990a5f926b7edfdd503808ebdcbdf02abcd9ba3bb0d0eb802ea4c000503930103020306000203060006b9ba8bd8b327f6919ea9ad19e7b0c5a38122bdc1baacd114aee0e1a6a50da7b0b4e38f0bbf95e8e49b04b7e5bca1851eed8ca2aee917e5dbf5ebd30a0b9102c24a0006340104c5e9dddf0aebf4b7f301c1f8c9f504d2bac88f0dfef9e4fd0af0fb95d304d4fdf6ff01c6ffa7d50804c09867a72e000801d8010da2d6dd02b7c5810bfe8caf09b4f7d303ffaee501e1a8b10890ada50ba7efdf02dae4b705f2a6f10a019c960e8d030200892fabf5d5011c87fd43d03c000802b5012390ee810c96809b01fad6d8e301a7dfb09779e9d4cb62eee6e501f5c4889501dec99aaf01b0d3bee30199d8d0fd0a0afb8c25a703020089380009180105040103030603000601010a02b2010502a2012ae8d3fb54cfadf73e98a9b50ea2f1a94ec0cfe713dafe8f21d2c6e353f8dccd0b9bc2a13dc1d88b0a01b48b11ef2e000a5101030302e881c904c1eadd05aedfa77880c301e4f58d02f690c503bedea103e3858f04abd2eb04cff9d90a30fb099e0302008902b0c382e104dbc9928b01c998b0d90308e68f2ca50302490008500104f5d885a3e11a9986fc9556fbaebdaf03c3c99bc4cb0480abc385e504f9f092889905b6d2b9c9b30772900ddb030200891cf09bf0ef10d0e9fa8b19b3da80d903418b927598030300894a000c540150f6db88f90882b2cbb774bee9d89b5ea0c6a38f4bcab9abff02d690eebd49e6ae8d817285cfbf6daebcdca324ba949ee10a01d5b30dbd030200893b00060601030304000303040700120101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block190 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨43,1,false⟩],53,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_99Block148 (.cons rankEightThirdlatecomponent_99Block147 (.nil)))
      24 220 0x128a88fe951ce2d9c099228f81e19b0302b6d30bfb15000613010600048aafc0ba870147dc05df030300890303041400051d01053b01f90100061b01f80402030009019e01054101000002d30400060d01d20402000002b70700061301b604020300084101029f0200050801029e04020000030308000961010919011201da019c0547060a6b01a26b37010c10000750010801000f3e0101b502019208391205070303019321244823020e0501b30201a408164c6a011e10231c0a050400270005040103030703000e01010704010401000504010303060000000600
      (by decide) ⟨26, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block191 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,2,false⟩,⟨43,1,false⟩,⟨47,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 296 0x51001054901018d04010005000501870107002501d3156d011f156b5c47220212010e000000166b2d3f1808041d73420624018d03180a010212000000231768018f103801cf01ba14020a3a001101970146150c01b62004311b141a5e6c0d00080197010107008104000c01aa0104d8df9dc0c7013a9d06e30b000d01b20109490101890201000500096c014301ea12133c08702e2920060c000524012433305f0c080d019f0a0e480c0b020e00000024019123705722341c0a016c010c2100054601080100073701018302030301b60418031e0d2c363c0804010e057f0203000003030080030306000303042400050401030307007b0201070007010105250103037f70008201e4ca9adac7ed0113c7fd2cb90303008903030400030303030400000000002500
      (by decide) ⟨50, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_99Block192 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩],99,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_99Block191 (.nil))
      13 148 0x1cd4a997c3d50102a5b80f9b0303008903030600750201000019000853010199095222641b2e76244e0976361c0e10000542010a5401710240080c0181035e070d1b1c1e020803010110056d0201233115392f04031257175104010e0504000003032c000814010a23010080020006040107000303030308000303080000006b0201110007010105040103030600000000000800
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block193 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 182 0x303030300800303060900050101096801353e51544901ef1a01e73f050a0d00105a01a9025621122739060d652f1603018a05020e0501a702031700062c01040000003029531947192f6c2003010f000714010701a92801b703313703524d03010c0f000508010926010a20019b0100063e010080000000000303080003030303080f0008010100018102482e1e2909018b023314020a057f0203001500050401030306000000790201000a00050401030307000400
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block194 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨83,1,false⟩],85,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 216 0x30303030080060007018b010601da01050101030400000001c5027a0b018f310e150b1970430191250c0501c1024c2402170c55730e1c20010d0c050400002c00080193010801000949010a185b69374856018223020a0c00052a0163018e016b1e01b73d020c01840c1210030e0000004a018a2d018a287e651e3601871b010c00000028000548010610010700810004000c2a01b30100062a01008003030303080047011a3122242701ac01a43004030c17000a010100018f020100060005040103030600000001870201000b00050401030307000400
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block195 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,3,false⟩,⟨43,1,true⟩,⟨47,2,false⟩],127,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      30 208 0x1b02a050193335a2c1c600c0c010e000e6f0107a104010005000d180105f902000618010b6901063d01bb040100000500055b01c1020200051201c0040200000303010500810b00072201af04010000052b018e2401b4342b0a4b0a01020c140005080104000200060a010385040100000600054501e50401000400070801070002000a0a010808010303008003030400028b0202ba211001b8051b162f3d03385408050e0502870203000003030281023a1637105c040418454a5d1404010e0502000001ef02013f00390101000100
      (by decide) ⟨63, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block196 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 279 0x30302000c5601054a010701ad0119b59bbd1bc0f0b11cc6daeb033aee09100005160118b188e73adedbe34bf5c5a10301b0cb10c81200087b010597d39bf1dd0110ac04f80b0006018801030304030007660117ff02fc008205b0a3f1eb07ecbba9cb0c979ae3e50ed3b29bc509d5a9c9bd08b4b0fca910bca0bbb7098280b1cf1189eff0dd0bbe97e9af09cfcfe6f50b04a7fb1cd90302450006150102cceee4870101dfe1d701c4e00d00085d0106590103d50293008202959ecc96bf0110cad531da0303008916000647010401000943012abbc2c6a6ed0119f605890303008909cce8ed0102faba14fe0303008901a9d0f3af017f91e30189d1030300892d00060601000000030005040103030600000000000800
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block197 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩],83,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_99Block196 (.cons rankEightThirdlatecomponent_99Block195 (.nil)))
      16 201 0x100051201084a010701000701c10107010005440107ef020000030307ee0426270c050502091b0410100804050e050100030303f704040000030301e8edbf0101addf0d90030300893400060e010c3a01030348870401060008700159b5d9bd0141ccdf568c0a0006510100001fd4c0cf010693ed19d40c00061b01030304030007430130fefcfdefa70161e808e4030300890f000526019e949ef50127a0f33efb0303008913998c90a7010d9886d1039cf40303008900200005040103030603000e0101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block198 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,2,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨79,1,false⟩],143,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 181 0x372a0201dd15310606377e5913236c240c060112000000093f4525018201b00b726c2301010c2600053d01052d01882b592a01c31501832c3501c612010c0000000b3d1001861c32019401e70316020804010e002600073101060100062701051501ef040100040009410101d90200061701d80402000001030081000a00062c01d50100062c01d404020300060f01080100070101050e01030304000303030304000000000001c3020000030301c2040200001b00
      (by decide) ⟨71, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block199 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_99Block197 (.cons rankEightThirdlatecomponent_99Block194 (.cons rankEightThirdlatecomponent_99Block193 (.cons rankEightThirdlatecomponent_99Block192 (.nil)))))
      19 133 0x23024d5801c0191a50014824010d000613010225411f4c0b640188270223020c0e0006100106008103000d3501910100063501900100065001030306030005040103030800240a43041804152c3312420d0c11000d330101870200050801018604030005140103030700030306000303070000006d02000003036c040217000f0101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_99Block200 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨73,1,false⟩],75,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 226 0x303530c08047f3701ac4d01840d0a000013000b018c0102bd020300051401bc010006019f0105018601085d0195040103000753019d040100001601bd05665a1d090b52013e1c12010e00160006400101814a410606062604105672018a120f020210000000511c087b7866387a70110a21000701010e1b01028f04010005000504010303080300090101052b01040003030303040700064001f30100062701f20100062701051601010100061d01050f01c904010300051901b70100061901b60402000400050401030306000000000001a9020000030301a8040200001500
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block201 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩],73,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_99Block200 (.cons rankEightThirdlatecomponent_99Block199 (.cons rankEightThirdlatecomponent_99Block198 (.nil))))
      19 107 0x1000951010104008104000901010854010830014c141a0d142523241b0923190c010e0f000514015101a407190c0190183635250c070c00000000130005040103030803000801010a16019904010004000504010303060300070d010303018f04010600070101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block202 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨61,1,false⟩],63,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 194 0x81b01086f010fb302000508010fb20200061701087c01089d020300053f019c0402030006018801063f010a9102000508010a90040300055f0122020199313f160a01ed0803087e02010e1100060101091601089502000a160106010009460107c5040300050e0100800303000005cd020100000303040f0005210104010005200105a5020005340105a40402db020100030302d20404000f00050f010000020005120106060103030600030306000000000002b1020000030302b0040200001900
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block203 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩],61,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_99Block202 (.cons rankEightThirdlatecomponent_99Block201 (.nil)))
      17 144 0x112401df0100072401050c010701000b1a01008002000b6d0101000200077e0108230102cb020300050a01ca04020300071801c101000a1801030304000400081e0102990200061e01008003030400070c01e304010300063401030301cb04010007000504010303060300051f0101bb02211d131c20106602080501b5020300120005040103030703000a0101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block204 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩],49,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_99Block203 (.nil))
      19 247 0x2000501dc01fdbf0382b300820303040a000601010710010fcb0201000500070e010712010968010c5a0113ab0200055c0113aa0401dd0c264d245f01a90108050100030309d50404170006200125e10412f10500053f0112f0040304000b1601070185010ffb0401040008290103030400030307070005370108b1020005390108b004049d050005660104980404000003030080030300801e01f54602360c3c08521f1a0f019020260310210007320105a10200050f0105a004020400052301f1010005080103f00402000500090801030307000303060700071701030302ed0401bf020100030301b6040310000d0101000100
      (by decide) ⟨24, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block205 (hcut01 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨17,2,true⟩,⟨23,1,false⟩],49,4⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨17,2,true⟩,⟨23,1,false⟩],45,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons hcut01 (.cons rankEightThirdlatecomponent_99Block57 (.cons rankEightThirdlatecomponent_99Block36 (.cons rankEightThirdlatecomponent_99Block35 (.nil)))))
      20 227 0x1decb8fecd07c4cc93dd0ee3a0d79303029c9b0b140005190106250101b25e00820dd1d7d50105e2c512b9030300890303041600051e0107019701090193010d019f0109610106d50403af020100030303aa0403000001cf31485704040c5e0101392e04010e0000002f520d143f2d3f26564103250c3000052c01080000000191246801af01cd0180541402010a1300070b01010600810400070101081e018b0100081e01060601030304000303060700051e01030301830401000003030080030303030500030306000303051900050e016b02000003036a04020900110101000100
      (by decide) ⟨22, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_99Block206 (hcut01 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨17,2,true⟩,⟨23,1,false⟩],49,4⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨17,2,true⟩,⟨23,1,false⟩],43,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons (rankEightThirdlatecomponent_99Block205 hcut01) (.cons rankEightThirdlatecomponent_99Block204 (.cons rankEightThirdlatecomponent_99Block190 (.cons rankEightThirdlatecomponent_99Block189 (.nil)))))
      20 250 0x387afd686048f9ec0f501b48ca5dd07a6eb81c204cbd8e6aa02809290b808bea5b1d70597ded18502bcccb5ed03c4bba0dc02ea8cbb9d03f1fba68c0196e98af40896b4dc9f05bba2c1870789c7e6d904aeb5cbc106c391abf605b6a4b6b007cb8096e504efedfbcd152cb004c20302008903030675000701890102010007018901040100086d010512010b6d01071e0136e30ab40082030306f705d4008203031000085b010633010790e986ff1883a48ecb129befe5f10bf0d9cad50689a5a1fb16fbe0a9c71194ac80ed0715c9e951b10302008900000030000718010601000a180182030303030400030306000303040e00160101000100
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
end

theorem rankEightThirdlatecomponent_99_closed (hcut01 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨17,2,true⟩,⟨23,1,false⟩],49,4⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨17,2,true⟩,⟨23,1,false⟩],43,4⟩ : Box).ClosedBelow (10 ^ 21) :=
  (rankEightThirdlatecomponent_99Block206 hcut01)

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1.H1 := by
  change (rawFangClosedBelow [(3, 3, false), (7, 1, false), (17, 2, true), (23, 1, false)] 49 4 (10 ^ 21)) → rawFangClosedBelow [(3, 3, false), (7, 1, false), (17, 2, true), (23, 1, false)] 43 4 (10 ^ 21)
  intro hcuts
  have hcut01 := box_closedBelow_iff_raw.mpr hcuts
  exact box_closedBelow_iff_raw.mp (rankEightThirdlatecomponent_99_closed hcut01)
