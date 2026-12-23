import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
  private theorem fangEightIntervalAt1861component_01Block0 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1861,1,true⟩],1903,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      12 2003 0xfd502000f8b7085098601e5c2f09ca2a4a968aa84bbb2bf873eccb5f0b7f2d120e4fddfbbe0cf0ef3dc88be898108f8d0ebbeebe702fdc5cebfcecd01ece6a4d79bbb01e78b93be9cbd01e6aeb0c3fddf4ef7b6f2b3e94d83dbea89bf2fae87ab85bf15c3bdc28e910fe4d7e3d7950796bf9684db04a78ca6e99d02a0d5d7b18301839ba7dc8d4edd97eabb1a9f87f8e919ce84ccbf0ff2bafd9905a693d4b305a483b3f10396f2998501b8f9dceb0187d0ddd73dd39ef924fedfaf13b08db108e7a8ff05a4b29901e1bbb301e0e0f1018890a12db08b2cf9f91b9ced0cb0830989cf04908102bce701a5f965e32d2bcf0f8b01f3001c028c01d40100050ec101d30100050cb50187098668b7eeedfbdcf13ed4dc8ee3eaf720e9aa93f7abe90ef5d8fdb69fc708f9e8cba0c69102fdf8998aecdb01ed85d783fddd3400070cbc010806990181f2abff9f4d8df6fc81f92fb4ab80e5f915c6aae98bb70fe6e3d5ccd30797b8f8aebd04a7d5aecf8b02a0fbf9f8d50183acdaab9b4ee7cfe6dd1aa2c5a29f19d1b796f90ff4c8d8ef4900050cba010606990197a891e301b9929fad0187e2dba13ddbb58f2583d38913b2d69708e8beb905a58bef01e1d9a526000b0699012cf9f90300190699011c028201d20100050897010f9d709709863f978e81c3ada7218c8db7d485b90f85c0a4f7d3f70983a6c9ae98e103818cede4ddcb01ef80e9ea8fed3000070cb101070695014fd5cdf8dacf4ddfd08bc5c92fe6c8aee9c915dd95a0f5e70ff7c2e4f8c3079f878afccd04ac9decfdfb02a3ae8eb5e50184b7efa48b4fbb8fc8ed1abeafedcf19eccbeac91085b6b69f4a00050caf01060695019ad7d7d301bad6b3bd0188f2c7f13e9ce6bf25aaf0d913c79cc708f1ea8905aad99f01e3c8b526000b0695012cf9f9030012069501060282019d01001c028201c10100050282010f9f709909863f9fb49fefa5cd2190b9ec8fd0d30f87bd99efeabd0984bea98ff38b0381bfb8affbd901efa09c96f28f01e9bdc1d8ba8901e8dfe3df91a34fe089b2a6854de9eb9dbe832fecec84ca8315e082c7f38d0ff9ced6ee8107a080eda6af04ace6f4e3e902a3d4b0fdb70184c9a1f3994fc5c7c58f1ac1ed978519effeb5831087c491f505ad96dba705ab83d1ed039b8dd0b101baeef5ff018984c5bb3ea4fcd525afe4b313c9e5ad08f2ffc305abb2f501e3e6a701e38aed0189c4dd2dec9f2cf9f91bc0f912def90995d30495bd02c08b01a7d565e32b2bcf0f9f0ef901e2001d029501100698018d7099098669b5d2ffcc96f33fa09899addac52190ee99bcc1db0f87d4fff8ccb50984cccce1fad30381c499cba8f101efa396a3c4b7360008069c01e6ccf5d3bfd94fe187b6c1bd0c0006069c012fedb7d3f48b15e0a4f7cc850ff9e7f1a6d907a08ca7eed704acede4dc8102a3d7fdf39f0184caf3b4b14fc6c59fb71ac2978abd340010069c01a4dd83d7040028069c01e0fed7030023069c011c01fe01bf010100000faf070005028401a9098621b3fbaea3c2cb0f97cfaca7b5c5098e9680fe86c30384dcd5d4d7c101f1a0d7c6fee726000706950108028401b5c7ecffcd050007069501a091c1b2fb15f7aaef9795108adb95e6a907a7e3cfdd8704b1bbe384d102a68d838ecf0185d7affb81509ae9c9e71adea398cd33000f0695010502840128069501e2ed8703000a06950115028401060695011a028401ae01000b069501ad010005049801ab098621b8b29f81d7cd0f99d182baf9a3098fb0cea3af950385909a8be58701f1c0d5c38b9101ebd780b7aad701e8c19ecfcfa950c09cc183db4ec7d5bd8e9d30a6c4a7829d15fa9f868cd3108cec8d80df07a8dfd7aef104b2869ae8f702a6b481ede90185e98cbdc750a5bad8911ae1e8f2db1a8f97b79d109af2abeb05b3d0e3f905aaaa8287039efda2af01bcd09ba1018aa9e0e53ef0898b25dcebed13e1b2b308fddcdd05b1eaeb01e5f8f901e2ed8701b30008049101b68d0200140491012a0100050491018d0ef3030018029a01ac01000a04910109048901b902000f8d709f098669e08da08aa6f93fb9d4e08697af219e9a8dded5b10f8ddda993e0ff09889eb2a5ba990382dfbbb793b301f083c4d4d2c501e9c0b2d5d8a101e7a9e4f485eb508196f1c6974deae69cc88b3080dac490c115e9869efbef10809e96daeb07a3828aa9a504aece8698e302a4cdba8cfd018580a685f34fe6ca83c51accee819719f0a7a78b1087ddc2ad05ad9f968f05a6edc8a5039b92da8901baf19da70189869e833ea5df8d25b09fbb13ca84a508f38dcb05abbbad01e3e98f01e1d9a50188a2a72db68d2db08b1ba0bb0cb1d5098ae90490c702bd9101a68f65e32c2bcf0f8d01ea001c01f701b8010200000fa902000f9d70af09860f9dde8c83c8af0991ebd48291e90385f99c80dba301f281ec84a5d501ebb7e59bd4f101e99ef0a2d0db50d5f9ac8cc74ebda1dec6fb30b3c8e7a191168095bac99f109198a2b5db07aadcbe98b504b39df28ed302a783bbe38d01868d9b95e350bb90a6d51ae985b7c71a8bdcd5fb1098dfc6bd05b2f597bf05acbce7b5039ec6a7d901bcb79dd7018a97b7f33ee7df9d25d7ecab13dee3b508fcc4bb05b18fbd01e5dabf01e3c8b50189b2d72de69d2db08b1bbdab0cbee50994b90494f702bfe101a7bf65e3292bcf0f9d0f8b0ef90ec50983038101e701a5694d372321150f0b07050301150fa80101f9000920010fa7021b03010101174c1910101c040715040501021205021800130101000100
      (by decide) ⟨951, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1861component_01Block1 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1861,1,true⟩,⟨1889,1,true⟩],1903,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      14 3491 0xef96fdb098601e0c3effbeaf5bb6687ca95b0ccd53d9e92f39d94b32089d991d8b5ad0eca9cf0e2afc308dfde90bb82f502f59fb093d6a701e7d383ab8bf101e49bc2b8ac9501e287e5d3f7f74d9bd6b983fb4c899692e4872eaa9aa29bfd1587c68fc6f30fb8de8bb3ff0782c28597d1049b8e838e97029ab281d0c90180ae80dee74d8280b8f119d68092fb19a5a5cf870fd996b191059ddce5db0597b3d2d90391eaf09d01b6d3bed30185f8fadf3cf194f124c3f2f71391a3e908d9a7c7059bfe9101ded4db01dcc7d90186edeb2cf9f92ce7f31afcaf0ca1a108fee5048b8b02b9ed01a4b301e900050291010ef902001b02910110830200060291018b6fed098601e2d2a681e8db916782bfe9c6ef9f3de7f38c90f5f920b0aa80a19fa70edbe4c5f7eba908eaa2dd94d9ff02f8e0f4b1c8d501e9ea82e283f301e6aeb0c3fddf4500070ac6014df8d6a0d6d14ce4e5c1a9f52ee280c6e79715a0f4ceddb90fcbaaecf7dd078afc9a9f9304a097a9aca5029d868fc7fb0181c8ccf2954ddee1aaf319f4f5e3d119c3e0caf50fec8a9bd305a483b3f14f00060ac60195ceebf701b8afbcd901879aa3fd3dbabef324eff2c513a8a9db08e3e4b505a2a2d301e0e0f126000c0ac601e7f30200190ac6011c029101ef0100060291018d6fef098601e2f0ac82bde6b76790948190ba993df08c80d6d68f20b4cfb79b8ed10edddea4dde3df08ebb8c99ed5b902f992eddfc79301ea8982d9f4e501e6ccf5d3bfd94500080ac9018380f3a6f74ceefcc6bff32ee89a91fde115a3ddab8acf0fcdb3b0d4cb078bf4b983c504a0dfbbe8c3029dabf4d59d0181d9e3c9d34de988c5e519f8adc1f719c791e6f30fee978b8505a4dd83d74e00060ac9019684cf8101b8c7f5af0187ac9aab3dc2d1e524f4e4a313aaf1bd08e4f9b305a2fc8501e0fed726000c0ac901e7f30200190ac9011c028901ed01010300050ac9016fff098667fdb5bddd91e93eb1d3a584d7bf20d6faeeea89a10eedac9b8da78f08f4e7a9eeb18902fca2b8cfbb8301ec818298fbf501e8c19ecfcfa93c00080ac901d5d688a9a74dc0b4efefe32f99e6ebb2b115baa38df3ff0fddf7cebbbb0793b6afa6d504a5a0cfcab3029fda9dbfad0182e39985c34ebbc29cf51a93ebb4a719e29bc6e30ffefe869505aaaa82874e00060ac90199b2e7d101ba8bbadf0188bbcd9b3e83e8f5259bf29313bfafcd08eea1a305a8c79501e2ed8726000c0ac901e7f30200190ac9011c028901db0100080ac901810986688b89d5a6dce33eb9ec99cab7d520dba0a5e3f8cb0eefa5f9f39fc508f5fd95f8acc302fcd4b1fdb9c101eca08290ece701e8dfe3df91a33b00080ac901e080daf9cd4dcacbf585e12fa080b6c8fb15bd8beaa1950fe0809298a90794aece8b8704a5e8e286d102a08082cccf0182f4afdd814ec5e9b7e71a97a392cd19e5cce2e110818af5c705ab83d1ed4e00060ac90199e8cadb01baa3f3b50188cdc3c93e8bfbe725a0e3f113c1f7af08efb6a105a9a0c701e38aed26000c0ac901e7f30200190ac9011c01fb01d901000608c001b570970986218abc82a0c1990f84e18cd4cc970982edbae5fac10380f9e8f7a8eb01eef581b7c6cd01ebafdc89e6e101e993acadd7fb4fd1d5e7ecef4ebac9adf7cb2fe499f1c1a915dc8be292870ff6ddfb95e3079ed9a0dbad04ac82ad9d9b02a39fdadec50184b1a99fab4fb798dfcd1abd889fef1a8aea96cb109898beed05b2ddbfcf05ac9afc95039eb88cc9018f00070d8d0192d9c33ee5cbcd25d6c6fb13de8ce508fc9d8b05b0f7ed01e5d2cf01e3bd95018b8b9f2eaeb52ce7f31be8d312def909a2f1049bbf02c3d901a9c765e32a2bcf0fb50ef344001a02a801c30100060f8f011308eb01e902000f8b6ff3098601e3adc99ebe829367abfeb0e280fd3e80e5b6ee80cb20bdaf84adb7950ee1db99a0a4db08ede9f5c6c99d02f9f8d1eceddf01eac898b1cdf901e78b93be9cbd01e49887d5a1c54e988890c4d34d83dbea89bf2ef4eba3c2e515a9bcb3878b0fd1ceb6c0f7078de9bbd7d904a1f2bdb4cf029df8f5c0910181fce3fa9f4dfe88e2f919ffadcbd319ce84ccbf0ff2bafd9905a693d4b3059dd2d2ab0396f2998501b8f9dceb0187d0ddd73dd39ef924fedfaf13b08db108e7a8ff05a4b29901e1bbb301ded1ab018890a12db08b2cf9f91b9ced0cb0830989cf04908102bce701a5f901eb00060294018b01001c029401e8010200000fe702000f8d6ff5098601e3cbdbac84f8c567b9d888b0e5ab3e8981d1ea89cd20c1d698c9ecd30ee3d5dcd08ebd08ef809dfcef8b02faaadfa9cfd901eae7a4e7be8f01e7a9e4f485eb4f000706cf014ea2b6f7ea854d8df6fc81f92efb87aea68315aca6a0d78d0fd3d7e4e281078ee28af2af04a2baecf7e9029e9ee9e9b701828e81c7994e88b4918f1a82e6db8519d1b796f90ff4c8d8ef05a6edc8a54f000606cf0197a891e301b9929fad0187e2dba13ddbb58f2583d38913b2d69708e8beb905a58bef01e1d9a526000b06cf012cf9f903001406cf012d2bcf0f8d05001c028901e601000806cf0185098668a7a5c5a7889b3ecae3a9cad1dd20e48fbaad98c30ef3a9f7cedccd08f8b2e1af9dfb02fdbbcb8fdfa901ece08896bfbf01e99ef0a2d0db3b000706c8014ef5adb295954ddfd08bc5c92face884bff315c2f58dd79d0fe4a2d6ead10796a784c7df04a6fde991b902a0ce8cb3e7018397eeaee94edb8f82bf1a9eafd69519eccbeac91085b6b69f05acbce7b54f000606c8019ad7d7d301bad6b3bd0188f2c7f13e9ce6bf25aaf0d913c79cc708f1ea8905aad99f01e3c8b526000b06c8012cf9f903001206c801060289019d01001c028901d501000706c8010502bd01b4ff9cf5ecc93ed2ffc4c6dadf20e8b6cec9ce810ef5a4bafec6af08f9c989e5c3e902fdedd8ccc1a301ecff94ccafd501e9bdc1d8ba8937000706c1014effdc99bac74de9eb9dbe832fb3848fa39115c5defba79f0fe6ac858bdb07979fd3e2b504a7c698d4d302a0f480dd8d0183a98bfbe34ee5bab0d51aa1e8e5c719effeb5831087c491f505ad96dba74f000606c1019b8dd0b101baeef5ff018984c5bb3ea4fcd525afe4b313c9e5ad08f2ffc305abb2f501e3e6a726000b06c1012cf9f903001206c1010602bd019f0ef903001a02bd01d3010100000fbd020102050b0005030101010220560d1f56040422314f0216050fbb020314000701010c069901d302000f8d7087098668b6a49e91e6e13ed3e2c5a4a48720e8eabcd686d90ef5bc84a78ed708f9d79c97bc8102fdf2b487e9ab01ed828b909a8d01e9c0b2d5d8a101e4b6a7f1eda34f80d985b3af4deae69cc88b2fb3cf839ee915c68181bcc70fe6c5818aa30797ab80beed04a7cd80a5db02a0f7c9a6850183aadbbfeb4ee6b6f38d1aa292a6af19f0a7a78b1087ddc2ad05ad9f968f059eabb5ed039b92da8901baf19da70189869e833ea5df8d25b09fbb13ca84a508f38dcb05abbbad01e3e98f01deeeed0188a2a72db68d2db08b1ba0bb0cb1d5098ae90490c702bd9101a68f65e32c2bcf0f8d01ea001c028201d20102030006048c019709863f9693b79cc0b7218bcd9cf6c6a90f85a38d92fd8709839587f1e4d103818782d0cc9b01eefd9a8f8a9d01ebb7e59bd4f1340008048c01d4b3afd8df4ebda1dec6fb2fe5ebcfe8b915dceb8d80f70ff7a3eff893079ef984aafd04ac95b5e6cb02a3a9d991950184b5eeaadb4fb9f5b39d1abdfcbbdf1a8bdcd5fb1098dfc6bd05b2f597bf4e0007048c01c6a7d903000702820197b7f33ee7df9d25d7ecab13dee3b508fcc4bb05b18fbd01e5dabf1b000c048c01b08b020019048c011c028201c1010007048c0106028a01b9c5bbc3fd218ff9c8facea30f879ffea0baed0984ace5ad89db0381b9ccb9d8c901ef9ccbfef89f01ebd6dbc4b4bb2f0008048c01deeed4fdb54ec7c996e6e92fec8f99b1d315dfd8aeb9bd0ff9afdde5f1079ff2e4e8bf04acdebcbed902a3cffb8ec70184c7a0d8894fc4ad9b9f1ac1b9deb51a8f93abe9109aefe6ff05b3cff7d54e0006048c019efce1b3040008028a01cb913eefff9f25dce5f913e1afa708fddba905b1e9ff01e5f8d51a000c048c01b08b02001a048c018b01001b028a010d048c010f9d709909863f9ec3b8debec1218ffee0e2a0df0f87a2abfe8ef10984ae9ab288f70381ba88e682fd01ef9cf1b8f68b01ebd780b7aad701e6a8a9d6cb934fdefb92fcd94ec7d5bd8e9d2fec96d897cf15dfdbe2a2810ff9b29db2c5079ff3f68bab04acdf93d3cd02a3d0a8e2d30184c7b5b8bd4fc4b9d58b1ac1bdf1d91a8f97b79d109af2abeb05b3d0e3f905a3f1d1fd039efda2af01970007028201a9e0e53ef0898b25dcebed13e1b2b308fddcdd05b1eaeb01e5f8f901e0dafd0189b2d72de69d2db68d1bbdab0cbee50994b90494f702bfe101a7bf3b00060282019d01001c028201bf0100050282010f9f709b09863fa6ead3e4faab2194abd6c795b50f899fbecef2bb0985c68bfc91bd0381ecd9a9b0bf01efbca7bdb99901ebf5faececdd01e6c6c9f396f14fe9b7e9e8b34ed1fea4a49f2ff2bb8ca58515e2c9b490eb0ffbbeaee1d707a0ede6daf904ada8a483af02a3f6cfe9b10184d8ea8cff4fcef2ee991ac4fbcfb31a92cec79f109d82f0b905b4abd09305a4cab5bf039fb3e3a50294cb97d9018abbf6b73ef8aa9925e1e68f13e3fed108fef3df05b2c5b901e6979301e0f8bf0189c4dd2dec9f2db68d1bc0f912def90995d30495bd02c08b01a7d565e32b2bcf0f9f0f8d0ee10ec50983038101e701a5694d372321150f0b07050301150fbd010101ff00150101000100
      (by decide) ⟨951, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1861component_01Block2 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1861,1,true⟩],1891,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1861component_01Block0 (.nil))
      14 2823 0xef96fe7098601e1fab997b1cbff66dac8c4e7ffd13dcff8a9a4e69720a3e3ccbdf8c90ed68aaeb3b6e708e6eccf85a0f102f7ceefd78afb01e98fb1b7d9bd01e49bc2b8ac9501e3bfce96f08b4ddabb92c8bf4c899692e4872ecff0a4ded91598d5f9b6d70fc5a5b6f4f307889cd3929d049ec4b1f1ab029c97d0feb5018196b0b9bb4dc0d0a2bd19eaf08bbf19a5a5cf870fd996b191059ddce5db059bcf8a850391eaf09d01b6d3bed30185f8fadf3cf194f124c3f2f71391a3e908d9a7c7059bfe9101ded4db01ddfb850186edeb2cf9f92ce7f31afcaf0ca1a108fee5048b8b02b9ed01a4b301e900050291010ef902001c029101f5010103000608ca01f9098601e48acb8f85bfdd67d6a292bcd7933e9a94bea4b4a520cad3efeebffb0ee7e0a79afa9508f1b9e4a9e2f302fb93a1b8cbd101eba893dccfd701e6aeb0c3fddf43000808ca01b886c9c59d4ce4e5c1a9f52f8883f8f6ab15b29988b5e50fd881a8a7b90790ddd891f704a3d1e88ae1029eedf3bcbf0182b1faa7914e9dfccad71a89feee9d19c3e0caf50fec8a9bd305a483b3f14e000608ca0195ceebf701b8afbcd901879aa3fd3dbabef324eff2c513a8a9db08e3e4b505a2a2d301e0e0f126000c08ca01e7f302001908ca011c029101e101000708ca016ffb098601e4a8e9c780cccb67e481b7c68bc53ea2b487dda0c320cefce5c99d9d0ee9dbd18a81d308f2d0ca9fcde502fbc5c3b599f701ebc7aceef9a101e6ccf5d3bfd944000808ca01c2b9cfd38b4ceefcc6bff32f8ea2c9b1ed15b5848a8b830fda8bc390cf0791d6d8d98104a49ab59be7029f93f7a6f90182c39efab74ea8ac96a11a8db9b28b19c791e6f30fee978b8505a4dd83d74e000608ca019684cf8101b8c7f5af0187ac9aab3dc2d1e524f4e4a313aaf1bd08e4f9b305a2fc8501e0fed726000c08ca01e7f302001908ca011c028c01df01000508ca01cf01000508ca018b098668d1fbe091aed53ee4b0d3a482b320f1c4939f87ad0ef9b6a082bdc308fc86f9cea4f502fed7d39a8ca701edc0f681c5f101e8c19ecfcfa93b000808ca0195d280c1fb4dc0b4efefe32fc097cd8dfd15cbdc97b4f30feadd99d9ff07999edd91d104a8df9ea49702a1c495fac90183cdc494e74efba8f2f11aa98dd0fb19e29bc6e30ffefe869505aaaa82874e000608ca0199b2e7d101ba8bbadf0188bbcd9b3e83e8f5259bf29313bfafcd08eea1a305a8c79501e2ed8726000c08ca01e7f302001908ca011c028c01ce010200000fcd02000f9f708d098668dfdb859ae3873eecd09cdceed120f5ed88f9e4cf0efbb1c9f1c58108fd9ddfc48fe702ff89f596dacd01ede08f93efbb01e8dfe3df91a347000808c001a08586cfe94dcacbf585e12fc6b69dc9bf15cec7998a910fece7b4c395079a97ddd8db04a9a7ebb59d02a1ea99e5830183dee8e88d4f85d8bebb1aacc894e919e5cce2e110818af5c705ab83d1ed4e000608c00199e8cadb01baa3f3b50188cdc3c93e8bfbe725a0e3f113c1f7af08efb6a105a9a0c701e38aed26000c08c001e7f302001408c0012c01000508c001f301001a02a101cc0100060cda011008bc018b6fff098601e4e6b8c7d698f7688082b7ecffd93eb39b87f4cccf20d7e3c18ca8910eeddbe3b4929f08f583eeec8af902fcabfaa483d301ec86f5f5aca501e78b93be9cbd01e5d1cdc9df814ed7d1fcb9b74d83dbea89bf2f9afdfdefa115bae7e7e18f0fdea9ffa58b0793cda2cb8504a5aeaead83029fe1b6e0dd0182e6bbe6934ebdbdbda51a94bf94b719ce84ccbf0ff2bafd9905a693d4b305a1f393af0396f2998501b8f9dceb0187d0ddd73dd39ef924fedfaf13b08db108e7a8ff05a4b29901e1bbb301e086af018890a12db08b2cf9f91b9ced0cb0830989cf04908102bce701a5f901e700060291018b01001c029101db010103000606ab0181098601e584e396aeca81688de7a1b88aaf3ebbbdfabb9fe920dc8e95bdc1b70eefd7f2beef9908f69b91bfa98f02fcdeb0bfe38501eca69bcfe8c301e7a9e4f485eb43000706a3014ee2899acdc14d8df6fc81f92fa19f8ffba715bdd3fbcfa90fe0b585a98d0794c6d3efe304a5f798dcd502a087c9f3cb0182f7e7b4c54ec7f19fc31a97fb8ac119d1b796f90ff4c8d8ef05a6edc8a54f000606a30197a891e301b9929fad0187e2dba13ddbb58f2583d38913b2d69708e8beb905a58bef01e1d9a526000b06a3012cf9f903001406a3012d2bcf0f8d05001c028c01d901000506a301c901000506a30191098668fc8dee90dfdf3efdd58ef0b9b920fee3b8c78be70effb8eb94d6e908ffd5a6d99abf02fff1e29dde9501eea0c9a3cab301e99ef0a2d0db3b0007069c014fb5c38bee914ddfd08bc5c92fd3a8a0dbd715d4b59ac0f90ff18db5c99d079c91de95d304aabdebd9e502a2b8e38abb018482c4a7d54f9b8fb1b31ab3dabb9119eccbeac91085b6b69f05acbce7b54f0006069c019ad7d7d301bad6b3bd0188f2c7f13e9ce6bf25aaf0d913c79cc708f1ea8905aad99f01e3c8b526000b069c012cf9f9030012069c01060497019d01001c028201c8010005069c010f9f709309863f85f881b78cd321838e8cf8a58d0f81b4fa9fb3e30980ecc9acb8d50380a498b9bdc701eebfeefe86d101e9bdc1d8ba8901e88285e5e8bd4fbffaaa829b4de9eb9dbe832fd9c9b2e7dd15d7a1aeaf930ff398bbcd9f079d8b8fbab104ab86d689b702a2def69da9018493eff6874fa5c393d11ab796b19b19effeb5831087c491f505ad96dba705a8f0c8b3039b8dd0b101baeef5ff018984c5bb3ea4fcd525afe4b313c9e5ad08f2ffc305abb2f501e3e6a701e2afb30189c4dd2dec9f2cf9f91bc0f912def90995d30495bd02c08b01a7d501d90006049a019f0ef903001d029501070101090493018d70930986698b98df8e86ed3f86dbd2d59ddb2183c2a59aae850f81ccd6ddb7eb0980fae79ebb8d0380a8f7dfbeaf01eec2e7f2b6a901e9c0b2d5d8a101e5f086b2f9c74fc0f7fbbce34deae69cc88b2fda94e3d7d515d7c3d09c9b0ff3b1cbf2c7079d96c5b48904ab8dc39f9f02a2e2c1d9c1018495c0e2ef4fa6c0bba91ab7c093e319f0a7a78b1087ddc2ad05ad9f968f05a2ccbf89039b92da8901baf19da70189869e833ea5df8d25b09fbb13ca84a508f38dcb05abbbad01e3e98f01e0a4890188a2a72db68d2db08b1ba0bb0cb1d5098ae90490c702bd9101a68f65e32c2bcf0f8d01e6001c028501c5010100000fb5070005028b01a309863fc9c2c1d5decb21a6c1a8bf99950f91c0cccba2db098ac0adf9fb9d0383c08fa8d3df01f0bfc389d7f901ebb7e59bd4f13400080284019596adf2d34ebda1dec6fb308cda9bc4e515eec0a3e58b10849e8996f707a4eae1a1d904afd9d3facf02a596caba910185a1c4e09f4ffac2ecf91ad3c0f9d31a8bdcd5fb1098dfc6bd05b2f597bf4e0007028401c6a7d903000702840197b7f33ee7df9d25d7ecab13dee3b508fcc4bb05b18fbd01e5dabf1b000c028401b08b0200140284012b0100050284018b01001a028401b401000a0284010fb302000f9d70a5098621aaf6b4f79ad30f93c1bafc80bd098bdabcfdcd8b0383f3beff99d901f0dfb495848f01ebd780b7aad701e7e3ccfccdf7509fe6dcac854ec7d5bd8e9d30938ab7b48315f1b3a4e98d1086ae92bc8107a5e6b6f8af04b0a3ede1e902a5bdb9bfb70185b39a919950858fd78f1ad7859d851a8f97b79d109af2abeb05b3d0e3f905a8979cd9039efda2af0296ac8b85018aa9e0e53ef0898b25dcebed13e1b2b308fddcdd05b1eaeb01e5f8f901e291d90189b2d72de69d2db68d1bbdab0cbee50994b90494f702bfe101a7bf65e32a2bcf0f9d0f8d0eed0ec50983038101e701a5694d372321150f0b07050301150fb2010201fc00170101000100
      (by decide) ⟨945, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1861component_01Block3 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1861,1,true⟩,⟨1879,1,true⟩],1909,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      12 2579 0xff502000f8b6fe9098601e293c1e6e9ef9566e5fb8098ecdb3dd6e3b3a8c19d20a7adfcb3d9830ed7dadbbab48d08e7e9d0bcd2bb02f7f8c5bef0e901e9a99fe3e9ff01e78b93be9cbd01e2fdb889c3d34de38acbf8d54d83dbea89bf2ed586adc8b3159b82f1e6dd0fc7828f9891078980fba29f049f80c9faf9029cb794baa70181a4dae0a94dc99cecff19eddef9d519ce84ccbf0ff2bafd9905a693d4b3059a8cf1bd0396f2998501b8f9dceb0187d0ddd73dd39ef924fedfaf13b08db108e7a8ff05a4b29901e1bbb301ddbabd018890a12db08b2cf9f91b9ced0cb0830989cf04908102bce701a5f901ec00060294018b01001c029401f4010005029401f301000508b701eb098601e2b1bfbe8cf4d366f3cbb3c086bd3ddefa85a6b78b20abd29b9490d50ed9d3f589939b08e8ff9385bedd02f8aab181ea9f01e9c89790c5b901e7a9e4f485eb43000708b7014dedb2b097934d8df6fc81f92edb9e9cf4a5159deaea9dcb0fc98a89d1b70789f8f8df99049fc8c8b98f029cdcef8bd10181b5ecd6df4dd3c19ab919f195de9319d1b796f90ff4c8d8ef05a6edc8a54f000608b70197a891e301b9929fad0187e2dba13ddbb58f2583d38913b2d69708e8beb905a58bef01e1d9a526000b08b7012cf9f903001908b7011c028c01f2010005028c01e102000f9d6ffb098667e0cecdf9d4cd3ea0af9595e5fb20cdf49197cde50ee99dc1ff8c8b08f2aba7cca0ed02fbb98d99b5cf01ebbfd1f6a18901e99ef0a2d0db41000708b4014ebff0d28b834ddfd08bc5c92f8cdd97d3b515b4aaadd4bb0fd9c9dd9be70791b8e4c6e904a488bcaabf029f8ac496a10182befc8a8f4ea5e486891a8ccc828319eccbeac91085b6b69f05acbce7b54f000608b4019ad7d7d3040006028c0188f2c7f13e9ce6bf25aaf0d913c79cc708f1ea8905aad99f01e3c8b51c000b08b4012cf9f903001908b4011c028c01e001020300070497019f6ffd098667ee9f81a0eeaf3ea8c5e793dbe920d298aff885b70eeb96dbcdeb9908f3c0ea958d8f02fbeaf8dcaf8501ebdec9a2fcc301e9bdc1d8ba893d000708b1014eca98b6a9c14de9eb9dbe832f92f586ffa715b792a68ba90fdbd1d7d58d0792b0e283e304a4d0bae8d5029fb09ee7cb0182d08e80c54eb088b3c31a9082e6c119effeb5831087c491f505ad96dba74f000608b1019b8dd0b1040007049f0184c5bb3ea4fcd525afe4b313c9e5ad08f2ffc305abb2f501e3e6a71b000b08b1012cf9f903001908b1010ef9020021049f01b5709309862181a7829ce9bd0f80cbf5b081b30980adc6b6b48503808f97bce6d701eeb2ea8eeac101ec8ec1a8c18301e7f5aea596ed4fbbce84f8eb4eda95e2eb812fd6fbcfe28d15d689d2e6e30ff2a99acbaf079cd8c6a2a104aae8aa94c702a2cf83e69901848cd397974fa198a7c11ab5ddb7eb1a95aae881109edb82a705b4f3d68d05a8cbac83039fdf80bb018f000704ad01caaae93efef0c725e5dd9113e6868f08ffebc105b38da701e6af8d01e2a383018b8b9f2eaeb52cf9f91be8d312f69309a2f1049bbf02c3d901a9c766e12a2bcf0fb50ef944001a02a401c701000906b6010c06af01df02000f8d6ffd098601e4c293dca19ed967efc392d4f6d73ea9a8a4e6948120d2cbfaf2bb9f0eebae94f9ecb108f3cef2fca7b702fbefd0fee2bd01ebe1bde982cb01e9c0b2d5d8a101e39bc3e6a3854ecb94cdd6994deae69cc88b2f93bfc89a8f15b7b49597c10fdbeac2de850792bc8787eb04a4d79deb8d029fb3e4fb930182d1dcb7fd4eb184a1cb1a90ac8b9919f0a7a78b1087ddc2ad05ad9f968f059ae598eb039b92da8901a9000602890189869e833ea5df8d25b09fbb13ca84a508f38dcb05abbbad01e3e98f01ddd7eb0188a2a72db68d2db08b1ba0bb0cb1d5098ae90490c702bd9101a68f66e12d2bcf0f8d43001c028901de0102030006049a018d098668ddc9d4d1e5873eebac9997bcd120f59793a4d6cf0efb8ac2f9b38108fd86a895d1e702ff828db1f0cd01eddba2d3c9bb01ebb7e59bd4f13b0008049a019eb69bede94ebda1dec6fb2fc5ba90dbbf15ce8ee4d8910fecbe85c995079a84f6f2db04a99cc7ab9d02a1e4a5af830183dc90fe8d4f848a98bb1aac83b2e91a8bdcd5fb1098dfc6bd05b2f597bf4e0007049a01c6a7d903000702890197b7f33ee7df9d25d7ecab13dee3b508fcc4bb05b18fbd01e5dabf1b000c049a01b08b020019049a011c028901cd0100050289010f9f020006029101aabcf1b2ed3ef3ccd7ddd1db20f9c0c6aafa850efd8688d9abeb08fe9d9ee8e78d02ffb4b4f8a2af01edfabfa0f2a901ebd6dbc4b4bb360008049d01a8eab5d0e34ec7c996e6e92fcbd9b9e3d515d0fa8ed09b0feec8bdf6c7079afe84f08904a9e59cc39f02a28aadb5c10183edb7c6ef4f8ebaf7a91aafbea7e31a8f93abe9109aefe6ff05b3cff7d54e0006049d019efce1b3040008029101cb913eefff9f25dce5f913e1afa708fddba905b1e9ff01e5f8d51a000c049d01b08b02001a049d018b01001f02910100010009049a019d708f098668ebbaf1e9e6f13ef3d6c4a5f0f720f9c5dad0e5e90efd88b4eac5c708fe9ed2f3909102ffb4f0fbdadb01edfae4c1bfdd01ebd780b7aad701e58ca1cc9e954fa8f6eb959f4ec7d5bd8e9d2fcbe0f3bff915d0fdc091b70feecafbead3079aff95b0bd04a9e5f39d8b02a28adaead50183edcc999b4f8ec7a8dd1aafc2b89f1a8f97b79d109af2abeb05b3d0e3f905a0a7d3db039efda2af019d0007028c01a9e0e53ef0898b25dcebed13e1b2b308fddcdd05b1eaeb01e5f8f901dfc2db0189b2d72de69d2db68d1bbdab0cbee50994b90494f702bfe101a7bf3b0006028c019d01001c028c01cb010100000fc907000502920191098668f99dc3c1babb3efbf88ef489bd20fdefd785f8e30eff849bf788ad08ffb5ddc7b89b02ffe79f97e88901ee9a85a0d4df01ebf5faececdd3b0007028b014fb3acb5c6f54ed1fea4a49f2fd28186c49315d3e99a9efd0ff0d5d7c1b1079bf8b3b4ff04aaaed2869902a2b0e7f7870183fef587c94f98f9b7df1ab2fde7f51a92cec79f109d82f0b905b4abd0934f0006028b019fb3e3a5040006028b018abbf6b73ef8aa9925e1e68f13e3fed108fef3df05b2c5b901e697931c000c028b01b68d020014028b012c010005028b018d01001a028b01c801000a028b010fb902000f9f70a109863fbed3c8a7c7cd21a0e8dcddeed30f8ef5b5e4ecbd0988f9d3bcc18b0382fdf19495d901f096b59ee88f01edeff5b0aeed01e5aaada8fdc75087bcb4f8854fa5a7908fcf3084bdecc88315eae1f7958d1081bfa4988107a3cba7dcaf04aef9fe9de902a4e4bc83b701858ae18d994fecedbb8f1acef9e9851aaea8a2cf10ae9bbc8905ba89948305a0fffb8903a2ebf2b502938fe29f018bced0e73fbb81e92689e7bf13f8f9a10988b78f05b8a18901e88b8301dfe0890189c4dd2dec9f2de69d1bc0f912def90995d30495bd02c08b01a7d566e12b2bcf0f9f0f9d0ed70ec50983038101e701a5694d372321150f0b07050301150fb80102028300110101000100
      (by decide) ⟨954, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1861component_01Block4 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1861,1,true⟩,⟨1879,1,true⟩],1891,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1861component_01Block3 (.nil))
      18 3584 0xef36fc5098602aed2ddebd88efd01ddf8b3e084f1b164f0f4cec884ff3cc3dfc8deb6991fdaabfbb7c7870eb4d9e6d3b7c908d2e98ab287df02f0f8ae90d7f501e4fd868096d301e2e4a3dba0b901e094abb0cafb4ca9d7aadcf14bcc8bf3e0932de5e7cceaf714e8badd8dd90fa1f7eef8fd06f893c9d9f30494f292cfc50297918fecdb7ef0c1b1b54c90a79dd319b08d89f11990fea7930fccc994e50599c386f70591e99995038fa89de101b5c0eacf01858db4cb3cc0a3c524a6c8c31381f59d08d2a9d30597e5e501dda1f701dada950186b7d92ce7f32cd5ed1af1c50c9cab08fb970489b902b8ef01a3f101f00006029b01f301001c029b019d01010000109702000ef96fcb098602afcccefbe6bed701ded1e4c9dc9cf36599c4feccea9d3cdc8fe5c7d9ab1fe78eaf8d96b50ebac0db9da1bb08d6a6e9f7fabd02f28cf8d2d3bf01e5d9a1c58e9901e3bfce96f08b5700080f8401c8b5ecafb34beac4dcfad92df8a0a7b68514f0ebe3afeb0fa88ae2bcd706faf9a18ff90496c8e0d6af029881c4f6b17fa3cdefff4caefbc39919baa996b3199b8defd90fd2ed9e8f059bcf8a854d00060f840190c9868301b689f78d0185c382813cd8d2af24b597e91389c9b708d5e7990599f18f01ddfb8526000c0f8401d5ed0200190f84011c0294019601020000108302000f8b6fdd098601e0ddf786e29fb96693b68edb99f73da5a0bc83c2e1208db5ca8e84bf0ecbf5b8fadf9108e0e088c9d2d702f5cad898c69d01e7edf493f4eb01e5d1cdc9df814f00080f8101a4d1b1a6f94cc5ef98caab2eafcab797af1589fef696a10fbac3bd87e50783aaa7b28b049bcccaeaed029ad2e493b30180bcf3abdd4d8af8b3eb19d8fdbbf919b9bcc9ab0fe5d9ba8d05a1f393af4e00060f810194abbee901b7e59cc70186e3eaa33da1deed24e185db13a0c68508e09feb05a0938d01e086af26000c0f8101d5ed02001a0f8101ed01001a0cf001820100061195018d6fdf098601e0fbdcd4d4d8cf66a0fbc9b291813dadb0c5d1a3e72091d6b0d59ef90ecded8abe82b708e1f4d38bcea102f5fc9bd99a8b01e88cd2d5c7ad01e5f086b2f9c74500080f8401aef0f1ed8f4cd08290fded2eb5ddaadb89158ce4cdcca70fbcc9e3c9830784a1c4c48d049c948fc2bb029af8a0c1a50180cdf7c0cb4d9594c0ad19dcb1c08f19bcecb6ed0fe7e5bd9b05a2ccbf894e00060f840194e18c9f01b7fdcbb10186f5d9b53da9eebb24e5f5bd13a38ce308e1b4ad05a0ec9b01e0a48926000c0f8401d5ed0200190f84011c029401ff0100050cf001ef02000f9d6fef098601e2ea89c3e8a1ff678da79ee9c9d13deeb192bfac9720b3dce58ef2c90eddaa96d89ce708eb99a79baaf102f988b7deb8fb01ea82c6e2dbbd01e7e3ccfccdf74900080f810180ecf69ebf4da199d499fd2ee6f4c6f8d915a39288fcd70fccfc97d2f3078bdbadd49d04a0d0b4ffab029da483b0b50181d698e7bb4de6f5a4bd19f7d1e1bf19d7eba2fd0ff8c5d68b05a8979cd94e00060f8101988df7cf01b9c0c281018884d2c53deaebab258cf3cd13b7c2d308ead8bd05a6b58b01e291d926000c0f8101d5ed0200190f81011c029401ee010005029401ed02000f9f6ff1098601e387ef91dadb95679aecd9c0c0db3df6c19c8d8d9d20b7fdcbd68d830edfa1e89bc08d08ecadf1dda6bb02f9b9fb9f8ce901eaa1a5a4adff01e88285e5e8bd4900080ef6018b8cb6e4d54dabaccccdbf2eed87babcb315a5f7e0b2dd0fcf82be9491078cd2cae69f04a197f9d6f9029dc9bfdea70181e79cfca94df191b0ff19fb85e5d519db9b90bf0ffad1d99905a8f0c8b34e00060ef60198c3c58501b9d8f0eb018896c1d73df2faf92591e3af13ba89b108ebecff05a78e9901e2afb326000c0ef601d5ed0200120ef601060ced019f01001c028501ec010005028501d50100050ef6018709863ecff285e4b8df20e6e6b3e5b0810ef4c5e8ffc4af08f990a5b2f5e902fddae1e6a7a301ecf3b4f6b9d501ead0f6eb8cbf3400070ef6014efbe6fce8c74e9afcf984952fb0d7b1a59115c4d6a2859f0fe5c7e5e1db0796f28bacb504a7aaed9ad302a0e5d7d78d0183a2cae1e34ee1c6bad51aa0c293c71a80a9c5951091d5fbb305b0c7a9914f00060ef6019d9198d70400060ae80189db889d3ecca6d325c7b0e513d693bb08f8ced505aee2b301e4f6911c000c0ef601d5ed0200190ef6011c01fe01d40100050ef601cf0100050ef6018d098620f3c8e7baffaf0efaacddc9aea108fcce84f8e8c702feefaca8a2ed01edcfd0bbb19b01ebaca1a6dc912d00080ef6019ac5bebb894eb9b5e29edb2fc3908bf09f1ff6819686b30febdad9a5b50799d7e2e2bb04a981bba1bd02a1d68ce0e30183d5d7a0ad4f809ae09b1aaadea0891a8ab98ddb1097fa84dd05b2d3ac9f4e00060ef6019eb280f90296ac8b85018a90d5d33ee4d5bd25d6808b13dde7d508fc8c9b05b0eddd01e5cf9f26000c0ef601d5ed02001a0ef601ed01001b0cf801210ef6010ef96fd1098602b0c7a2c9c7a6c901dfabddcfc5adad65c2b698c2b7c33cf4d3dbc1baf51ff3fb8baebdab0ec0aca889bee508d9e7b1d2bfa302f3a2bb9bbfe101e6b687cba0c701e49bc2b8ac9501e0eecec6e9914ce7ad998aed4c899692e4872e8ae7f5b9db14f9a3ccd4b50faea2d1e8c906fde199c6e70498a0dc90f10298f2d4eaaf7fd783d3a14ccde8cbc719c4cdc3ed19a5a5cf870fd996b191059ddce5db0593f28f9f0391eaf09d01b6d3bed30185f8fadf3cf194f124c3f2f71391a3e908d9a7c7059bfe9101ded4db01dbb29f0186edeb2cf9f92ce7f31afcaf0ca1a108fee5048b8b02b9ed01a4b365e32e2bcf0ef901f6001b029101108f02000606b6018b6fe3098601e1b8dcb6e687a766bcd8c7ba83a93dbe81f7d681ff209ab1e3a0eee10ed1e88a9ac9cf08e4a4ecc392c902f6e1ceebdbc301e8cbc9fbefb501e6aeb0c3fddf01e2fdb889c3d34dc3edfecfe74ce4e5c1a9f52ec2a8b2aff11592c0f3febf0fc0e2e68ffb078695d1aa95049da6cab2f3029bc4fca6ed0180f0e786834daa8ad0b519e3ae9ae719c3e0caf50fec8a9bd305a483b3f1059a8cf1bd0395ceebf701b8afbcd901879aa3fd3dbabef324eff2c513a8a9db08e3e4b505a2a2d301e0e0f101ddbabd018890a12db08b2ce7f31b9ced0cb0830989cf04908102bce701a5f901e700060294018b01001c029401fb01000506ae01f902000f8d6fe5098601e1d6ce89b0e6d166caa3beb98bdf3dc695a5bbedb9209ed4a5f4d7e70ed3e0bfe3cae908e5b9f388c6bf02f793a6adc29501e8eab4f386b301e6ccf5d3bfd901e39bc3e6a3854dce91d182914ceefcc6bff32ec8bde3e7d71595a7dbf4f90fc2e9f6cd9d07878d9ed1d3049deeabfde5029beac7e6bb018181f28bd54db4aaedb319e6e3cf9119c791e6f30fee978b8505a4dd83d7059ae598eb039684cf8101b8c7f5af0187ac9aab3dc2d1e524f4e4a313aaf1bd08e4f9b305a2fc8501e0fed701ddd7eb0188a2a72db68d2ce7f31ba0bb0cb1d5098ae90490c702bd9101a68f65e32d2bcf0f8d01f2001c029101f8010005089d010f9d6ff5098601e3c5db9e86e1a167b6faf6b1cf8f3e87b093eac98920c0e8bb93a0970ee3a3ecabd4b908eee2a7b3e5ef02faa0e2bbf7a501eae18cacbea301e8c19ecfcfa901e58ca1cc9e954ea0aee494e14dc0b4efefe32ef9e8efa68715abde9ba8c90fd3a2fab7ad078eca898dc304a2acb8d4f5029e97a3e3ab01828acab8e54e86acd5a31a828ef1e119e29bc6e30ffefe869505aaaa828705a0a7d3db0399b2e7d101a60007028901bbcd9b3e83e8f5259bf29313bfafcd08eea1a305a8c79501e2ed8701dfc2db0189b2d72de69d2ce7f31bbdab0cbee50994b90494f702bfe101a7bf66e12d2bcf0f9d42001c028901e701010000000f9f6ff7098667c4c5edb0d7c53e8fc3c1d0b4c320c58afde7899d0ee59ca1f4d5d308eff7adf999e502fad2b9fdddf701eafff7a3d5a101e8dfe3df91a301e5aaada8fdc74eaad2b6c78b4dcacbf585e12efffea0dded15aec5839f830fd5aa8af4cf078fc1d6b58104a2f49a9fe7029ebcefa2f901829bd5beb74e90ccf2a11a85c4a68b19e5cce2e110818af5c705ab83d1ed05a0fffb890399e8cadb01a4000602850188cdc3c93e8bfbe725a0e3f113c1f7af08efb6a105a9a0c701e38aed01dfe0890189c4dd2dec9f2ce7f31bc0f912def90995d30495bd02c08b01a7d566e12c2bcf0f9f43001c028501e5010100000fcf02000fb5708d09863ee998b9b0d2c120f486db818cdf0efac8ef97e2f108fcdef5f4d4f702fef4fcd1c6fd01edd38fc2d28b01ebafdc89e6e101e7f5aea596ed4f9bdac0f0d94ebac9adf7cb2fc3e9c0c3cf15cdaffab6810febf8c096c50799e5a8e7ab04a989cbd7cd02a1daadded30183d7cefcbd4f81afb18b1aab8fe5d91a8aea96cb109898beed05b2ddbfcf05a8cbac83039eb88cc902938fe29f018a92d9c33ee5cbcd25d6c6fb13de8ce508fc9d8b05b0f7ed01e5d2cf01e2a383018b8b9f2eaeb52ce7f31be8d312f69309a2f1049bbf02c3d901a9c766e12b2bcf0fb501e9001c01fe01ce010200000fc902000fbb709309862180eea2fcc7f10f80b28ff2e6bf09809e89c4f0d903808a8396faf301eeafd0a8978501ec8babb8accf01e8cfd1bbb5834fbac5b887d74ed98ebdb9c52fd6a9d4eb812082f3f4d3ed0ff28df1ceab079ccc90dde504aae0f0b8a302a2cb909dbd01848af08db34fa09088851ab5b082d71a94fdeac5109ebf8d8305b4eaaf8105aad4a28d039fd9b5e702979cc4db018ac8bccd3efe84a325e59c9513e5e48b08ffdc8505b3848301e6ac8101e2fb8d018bc1b12ec0bb2ce7f31bf3bd12f69309a6bf049d9102c4d701aa8966e12a2bcf0fbb0ef30ed70ec50983038101e701a5694d372321150f0b07050301150fc80102028100210101000100
      (by decide) ⟨945, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1861component_01Block5 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1861,1,true⟩,⟨1879,1,false⟩],1881,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1861component_01Block4 (.nil))
      22 2538 0xeed6fb3098602abe58abbacffef01dbeca1a2feeeeb63f783beb9d5a53bfacef2a2cce31fb484e0b6d8fd0ea3a588f5f9f308c8afebe0afc502edbacecae59701e2e8b3b1b08101e0d2a4a8b1c301dfba889aace54bcdbbe5e5ab4af0e1b890c12daebdbd89cd14cfa7caa7a30f8fbf94adef06efe2c3b7e1048feea8bb870294bff0cfd97dd79bf5d74bb4aaad811991b8e4ab18f2cfcdc10fb9dcf8e705939efdcd058fe0a38b038bc5e4fb01b3e5c5950183eccca93bf7978723fadad112eaf8cf08c7f1810591c3e701db96cd01da828b018681c72cd5ed2cb1e11ae6db0c97b508f7c90487e702b7f101a3af01f00006029b01ed01001c029b01b301000504b301ad02000ef36fb9098602acde998de8f7b101dcc589f0c4b5b5649fb384cdd2bb3c92ebb5fbb1bd1fc0dcebc0d0e30ea987a59db0ad08cbeae391d09b02eecea185f08901e3c484b58cdf01e1ad84fe94dd01e094abb0cafb4bec81bcaef54b8f81d4dc9f2dc0e7a49c9314d7d1edc6fd0f95cd8c89b106f2c5f9ecff0491c3c98e990295afcaef877e89ff8fc94bd2e5efdf199bcccff518fcd6ff9f0fbffbf8b90595a9a8930591e99995038ce5cba501b4ae96cb0184a1eeb73c8fb29924899e8f12f2c6d108cbabdf0593cdb901dbef9301dada950186b7d92ce7f32cb1e11af1c50c9cab08fb970489b902b8ef01a3f101f20006029801f301001c029801ac01000504ab010ef96fbf098602add7a7e0a4eef301dd9df2be89fbff64c7e2cae1cfd13cab87f9d496971fcdb4f6cac8c90eaee9c1c4e6e708cfa5dac2f0f102efe1f3c0fafb01e49fd5b8e9bd01e287e5d3f7f701e0eecec6e9914c8ac792f8bf4bada1f1a7fd2dd3918baed914dffc90e6d70f9bdb83e4f306f5a9b0a29d049398e9e1ab02969fa58eb57ebce2a9bb4bf1a1b2bd19a5e0bbbf1986deb0fd0fc69af88b0597b3d2d90593f28f9f038e85b1cf01b4f6e8810184d790c53ca7cdab2497e1cd12fa94d308cee6bd0595d78b01dcc7d901dbb29f0186edeb2cf9f92cb1e11afcaf0ca1a108fee5048b8b02b9ed01a4b365e32e2bcf0ef901f6001c029301a501010000109102000f8b6fd1098601dfa8aca6dacfdd65c0f19d9dc7933cf3ddc4dec4a51ff3bd97e8affb0ec09096bb8a9508d9d6c0d6d2f302f39ceaf29bd101e6b2c8c3ffd701e49887d5a1c501e2fdb889c3d34ce69896d59d4c8882c78b972e8a8ec0e6ab14f8fafac5e50fae84eaf7b906fdd3d3c1f7049898cbdae10298eeb3ecbf7fd58bf7914cccd3fad719c49bfe9d19a4f4c6970fd8f7f781059dd2d2ab059a8cf1bd0391e4e4cd01b6d0dca30185f6f6ef3cf09ee124c3ac871390fed908d996d7059bf48101ded1ab01ddbabd018890a12db08b2cb1e11b9ced0cb0830989cf04908102bce701a5f901f000060290018b01001c0290019001000604a4018d6fd3098601dfc5f9eb9cbccb65ceabdfa49bc53cfbe785fc90c31ff7dac696ad9d0ec2869ff2f1d308daea9391dde502f3ce86b0c9f701e6d18e9ac9a101e4b6a7f1eda301e39bc3e6a3854cf0afb3c38b4c928da5f9e12e909cb8c1ed14fbdeb0fb830fb089bdc0cf06feca90a9810498dfd6cbe7029993d1f6f97fe682aab74cd6e7e6a119c7cda28b19a8a1d6e10fdb82a1c7059eabb5ed059ae598eb03929a86db01b6e8f7b5018688d7c93cf8a7e724c897f11393c3af08daaaa1059cccc701deeeed01ddd7eb0188a2a72db68d2cb1e11ba0bb0cb1d5098ae90490c702bd9101a68f01e600060294018d01001b029401108d02000504a501fd02000f9d6fe3098601e1b2e68faba3bb66b9ffefd9bed53dbcb38fe8f2b32099c5b98697ad0ed1b6ebb1adc308e487a6eab4f502f6d7e2a3bca701e8c5bbcf95f101e6a8a9d6cb9301e58ca1cc9e954dc1e99ab1fb4ce2e39ceeb12ec18bf69dfd1591f9e4a4f30fc0aed289ff0785fdf6e1d1049d98add497029bbdc2cac90180edb5c4e74da886c2f119e2d7c0fb19c38adbb10febd4f5f705a3f1d1fd05a0a7d3db0395c497cb01b8aad0c5018796dd993db8f09724eef6c113a7e8df08e3c6f105a290f701e0dafd01dfc2db0189b2d72de69d2cb1e11bbdab0cbee50994b90494f702bfe101a7bf01eb00060291019d01001c029101fc01000606a2019f6fe5098601e1d0b3d3ed90a966c7bab1e093873dc4bcd186bed1209de2e7b494cf0ed3acf4e9958108e59af9a5bfe702f788fde1eacd01e8e481a5dfbb01e6c6c9f396f101e5aaada8fdc74dcc80b79fe94cecedfbdcfb2ec799edf9bf1594dd9ada910fc2b3a4d3950786f4b3c8db049ddfb8c59d029be2e0d5830180feabf88d4db29aaebb19e688e4e919c6b7ebfb0feddfa0bd05a4cab5bf05a0fffb890395f9b9d901b8c2ebd70187a8bdf33dc0f99d24f3e2ab13aaadb508e4dabb05a2e9bd01e0f8bf01dfe0890189c4dd2dec9f2cb1e11bc0f912def90995d30495bd02c08b01a7d565e32d2bcf0f9f01ee001c028c01f9010100000fe302000fb56ffb098667dbbe88a9b3ad3e9da59ecc859b20cca5e5adf6c50ee8bfdccf87ab08f1f384afb7cd02fba6ac8fe7ef01ebb3ffde88e901e993acadd7fb01e7f5aea596ed4ebbfff4d8a34ddbe48f9da92f8ab392e89515b3a2f1a3db0fd8e6b0f88707918bd0b6c904a3edb0a0df029efcabc8810182b8c2acaf4ea1f4cde91a8ba6efa319eba8a2a91084d0f4bf05ac9afc9505a8cbac83039ac3b0f302938fe29f0188ebe5d13e99dcdf25a984b913c6a0e708f1b1e905aab7bf01e3bd9501e2a383018b8b9f2eaeb52cb1e11be8d312f69309a2f1049bbf02c3d901a9c766e12c2bcf0fb501f0001c028501e2010200000fdd02000fbb708109863eb5c1e2a4e9f520d8fdf0b7eeab0eeea1f8f6bde508f5adfbe0d8a302fcb9fecaf2e101ec8fd0e1e5c701e9ee8d83bb9501e8cfd1bbb5834edac5cba1ed4dfa84abe9872f9cdcf9fadb59000701fb01def4a8d3c90793ef86ebe704a5c2d0f3f1029fec85e7af0182eba5c6a14ec0b090c71a95badaed19f5afd487108aeff49105aea5a6db05aad4a28d039be3979d40000701fb01a187df3eb1f7f125b7c7f713cdeee908f4ecc705acc19101e495db01e2fb8d018bc1b12ec0bb2cb1e11bf3bd12f69309a6bf049d9102c4d701aa8966e12b2bcf0fbb42001c01fb01dc01020000000fc37089098620e9f3a9efe3b30ef5fa9ed5dbdd08f9fcc5cd83eb02fdfeecc4abf901ed89e7bc8bef01eae78df5ea8d01e9c880aeb2cb4f83a2bed9a54ea2afa7a3af2fb594d8e8e31fdc9bd8ebbf0fe786f2f8a10797c8fa888f04a7defcb88902a180fe91970183aeff93b94ee8ffbeef1aa2ffeaa51a82e496af1093999ea905b188b4e305adb5bfc5039db89fd50294cb97d90189e88ac73ed29c8925caf79f13d881c108f9baef05afa3a901e58be301e3f0c5018c89c92ed8c32cb1e11c81f513838509aba7049fa902c5ff01aae166e12a2bcf0fc30ee10ed70ec50983038101e701a5694d372321150f0b07050301150fd3010101fe00290101000100
      (by decide) ⟨940, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1861component_01Block6 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1861,1,true⟩,⟨1877,1,true⟩],1909,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      12 2564 0xff702000f8b6fe7098601e1f4d9f5a5ebaf66d7faa9d782a13dceafe5e7b4c720a2fac7cec6990ed5dacf8cb79708e6cffca187c102f7c5a9b5d7eb01e989baedefcd01e78b93be9cbd01e2dec1e0e4894dd8bea4cfef4d83dbea89bf2eced8c996a9159890fead870fc4f2eddce3078885d4e4ad049eb6ccbc9b029c90b49fc50181938c8eab4dbed488cd19ea9c82ef19ce84ccbf0ff2bafd9905a693d4b30599b291a70396f2998501b8f9dceb0187d0ddd73dd39ef924fedfaf13b08db108e7a8ff05a4b29901e1bbb301dd9ca7018890a12db08b2cf9f91b9ced0cb0830989cf04908102bce701a5f901ec00060294018b01001c029401f6010200000ff507000508b401e9098601e292d3c1dba78966e5c8efa9c0a73dd6c5a998f3b120a79e9bd697ef0ed7d3c6e1ade108e7e5aabab58702f7f78e93bcad01e9a8adff93db01e7a9e4f485eb43000708b4014de2e4d586c94d8df6fc81f92ed4efccd0df159af8c5def10fc6fac49af50788fdc1f4fb049efec192fd029cb689dfa30181a49bd9ed4dc8f782db19edd2abc919d1b796f90ff4c8d8ef05a6edc8a54f000608b40197a891e301b9929fad0187e2dba13ddbb58f2583d38913b2d69708e8beb905a58bef01e1d9a526000b08b4012cf9f903001908b4011c028901f401000708b4016ff9098667d2bd9cbdb0d73e97f1c4a4ea8120c9bbbc93a59f0ee79b8488e2b108f1909c85a1b702fb85b481e0bd01eb9fc789b4cb01e99ef0a2d0db3c000708b4014eb597d8bc994ddfd08bc5c92f86a7e8a48f15b1b580edc10fd7b7f88c850790bcaaf9eb04a3bde6c98d029ee3b5dd930182ad98b5fd4e9b8ed3cb1a8984f19919eccbeac91085b6b69f05acbce7b54f000608b4019ad7d7d3040006028c0188f2c7f13e9ce6bf25aaf0d913c79cc708f1ea8905aad99f01e3c8b51c000b08b4012cf9f903001908b4011c028c01e301010300070497019f6ffb098667e08be28feedd3ea08787d6a8eb20cddf909af6f50ee993fbddd8fb08f2a5ca9ecefd02fbb798dfc4ff01ebbeba9ad8d901e9bdc1d8ba893d000708b1014ebfbe88f2f34de9eb9dbe832f8cbeebdec515b49cc89fab0fd9bfceca970791b4988ab904a485db9fef029f898b9cf10182bea881bf4ea5b1cdd91a8cbb99f319effeb5831087c491f505ad96dba74f000608b1019b8dd0b1040007049f0184c5bb3ea4fcd525afe4b313c9e5ad08f2ffc305abb2f501e3e6a71b000b08b1012cf9f903001908b1010ef9020021049f01b57091098620fce7aceef9a70efec6a083f1a908ff90c6b5c3ff02ffdaece796d501ee92acd8e5f301ec8ec1a8c18301e7d5e1f0a3b74fb0e49dccd14eda95e2eb812fd0bc91e19715d38fd9c3b90ff09485f5dd079bdac8c19304aa9cdedaa502a2a7b7d9fb0183fad3c0954f96b28cf31ab290d9d11a95aae881109edb82a705b4f3d68d05a7eecf99039fdf80bb018f000704ad01caaae93efef0c725e5dd9113e6868f08ffebc105b38da701e6af8d01e28499018b8b9f2eaeb52cf9f91be8d312f3c909a2f1049bbf02c3d901a9c766d32a2bcf0fb50ef944001a02a401c901000906b6010c06af01e102000f8d6ffb098601e4a382ccfc9bbb67e1afdd95c6d53ea0e9b7f3aab320ce92d491dfad0ee9abb1f0e5c308f2b3d190bcf502fbbbf0b094a701ebc1aeadfdf101e9c0b2d5d8a101e2fcc9b0e0ff4ec0ba8fa9fb4deae69cc88b2f8d89a2e5fd15b4beb2dcf30fd9d8b6a1ff0791bfbbc9d104a48cbdac97029f8cd0f2c90182bff69ce74ea6adaaf11a8ce4b8fb19f0a7a78b1087ddc2ad05ad9f968f059a8aacd1039b92da8901a9000602890189869e833ea5df8d25b09fbb13ca84a508f38dcb05abbbad01e3e98f01ddb9d10188a2a72db68d2db08b1ba0bb0cb1d5098ae90490c702bd9101a68f66d32d2bcf0f8d43001c028901e00102030006049a018b098668cfa79ffae3e53ee2e4ace3a2a320f0d991adf3bd0ef985cddad7b308fbe9e1e9ce8502fecdf5f8c4d701edbaf194bcc101ebb7e59bd4f13b0008049a0193d0b1beeb4ebda1dec6fb2fbefd848c8d15cb95f69ce30feaa9d6d9af079987a7b4a104a8d197d2c702a1bce7e8990183ca97f5974ef9a7f9c11aa8b7fdeb1a8bdcd5fb1098dfc6bd05b2f597bf4e0007049a01c6a7d903000702890197b7f33ee7df9d25d7ecab13dee3b508fcc4bb05b18fbd01e5dabf1b000c049a01b08b020019049a011c028901cf010007049a01060291018698a7b7b73eeb83dbb1a1a120f581f981b5ff0efb80f197f5d108fd80c3f4e09702ff8096d1cadd01edda89c1a4ab01ebd6dbc4b4bb360008049a019e8395e1b94ec7c996e6e92fc59bc0a0ef15ce80eed4e10fecb3eae0a5079a80a4f1cb04a999e2f7ad02a1e2ead6f30183dbbc909d4f83d7a3ab1aabf2b6b91a8f93abe9109aefe6ff05b3cff7d54e0006049a019efce1b3040008029101cb913eefff9f25dce5f913e1afa708fddba905b1e9ff01e5f8d51a000c049a01b08b02001a049a018b010020029101090497019d708d098668dd96cb81cd833eeb8dc6cde1b520f5878ccda6eb0efb839d809da508fd81f7e6c4e302ff80d2cceca101eddaaedce88701ebd780b7aad701e4ed86b0c8af4f9e8fc9cdad4ec7d5bd8e9d2fc5a2f8fb9b15ce849fdaf50fecb6a8a989079a81b59ea704a99ab9c5b102a1e39885ef0183dbd0dfe14f83e3d3871aabf6c6ad1a8f97b79d109af2abeb05b3d0e3f9059fcc87a1039efda2af019d0007028901a9e0e53ef0898b25dcebed13e1b2b308fddcdd05b1eaeb01e5f8f901dfa4a10189b2d72de69d2db68d1bbdab0cbee50994b90494f702bfe101a7bf3b00060289019d01001c028901cd0100050289010f9f708f098668eaf7acc6bfc13ef3ae8190d9a720f9b0bdc5d9b90efcfee1e5bff708fe98edf08ce102ffb2f9fad9cb01edf9cb9af3ed01ebf5faececdd3e0008028b01a8c3dea6cf4ed1fea4a49f2fcbc29efdc915d0efc8a1e70feec0dfd4c3079afac2e0cd04a9e38eb9fb02a2899ff9e50183ecf7a08b4f8e94aced1aafb1b9cf1a92cec79f109d82f0b905b4abd0934e0006028b019fb3e3a5040006028b018abbf6b73ef8aa9925e1e68f13e3fed108fef3df05b2c5b901e697931c000c028b01b68d020014028b012c010005028b018d01001a028b01cb0101030008028b010fbb02000f9f709f09863fb680af8c99d7219ca4e1e7f5890f8cede6d292a70987dbbdcaf1b10382c994c3d0bb01eff5d8e7effd01edeff5b0aeed01e58b8e80c5a54ffcc8a2cfff4fa5a7908fcf2ffdf894e39915e7e5958a970fffa886f6b307a2ccb1d8dd04aeadeaceeb02a4bcca90f50184f8d09efb4fe1fcf8fd1acba9d2ff1aaea8a2cf10ae9bbc8905ba89948305a0a4a2cb03a2ebf2b50292eaa4ad018bced0e73fbb81e92689e7bf13f8f9a10988b78f05b8a18901e88b8301dfc1cb0189c4dd2dec9f2de69d1bc0f912def90995d30495bd02c08b01a7d566d32b2bcf0f9f0f9d0ed50ec50983038101e701a5694d372321150f0b07050301150fba0102028300110101000100
      (by decide) ⟨954, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1861component_01Block7 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1861,1,true⟩,⟨1877,1,true⟩],1891,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1861component_01Block6 (.nil))
      18 3582 0x10a102000ef36fc3098602aea9bffcbbf1e701ddda95a889e4c364e395a9bed0cd3cbbbfffa5c9fb1fd68385dce9e50eb2debce4b08b08d1d2a4bc9ced02f0c68c9489cf01e4ddeceded8901e2e4a3dba0b901dff5e6a189814c9fa4a4cf834bcc8bf3e0932ddfc8fcafb514e5cfdbb8bb0f9fedd48fe706f79ac992e90494a9c5bebf0296eb8c82a17edf9cde8f4c85f7d28919acd2c6831990fea7930fccc994e50599c386f705918fc9af038fa89de101b5c0eacf01858db4cb3cc0a3c524a6c8c31381f59d08d2a9d30597e5e501dda1f701dabcaf0186b7d92ce7f32cd5ed1af1c50c9cab08fb970489b902b8ef01a3f101f30006029801f301001c029801a00100050ae8010ef96fc9098602afa3a0bf859ed501deb3b9fb83ebe9658be09581dfc73cd3ecf38186911fe2e3dadbfd8f0eb8c4cc92c4c108d58fc7a4dca702f1dac2b6f48d01e5b9fbead1fb01e3bfce96f08b4e00080f8701bdfece9ba94beac4dcfad92df1ff95a9ff14edffcfc1d10fa5ffdcb8d506f9ffefeb9b0495fff6a6dd0297dbb1e3c37f92a2a1cd4ca4c7e0fb19b6eda0a9199b8defd90fd2ed9e8f059bcf8a854d00060f870190c9868301b689f78d0185c382813cd8d2af24b597e91389c9b708d5e7990599f18f01ddfb8526000c0f8701d5ed0200190f87011c0294019901010000108502000f8b6fdb098601e0bfa7f3f281db6685c0d7cb8cb53d9cf3ce93bad3208985d9d9b78d0ec9f6fa9d81e308dfc7afde9ad502f597e59fb3c701e7cea8e180d101e5d1cdc9df814f00080f84019a8dcb809b4cc5ef98caab2ea9a1e099dd15878fabdd930fb8b5f5b39f0782afe3f4b1049b8388dfb7029aaca387a90180abb2ec874d80b88dd119d5bdaf9b19b9bcc9ab0fe5d9ba8d05a1f393af4e00060f840194abbee901b7e59cc70186e3eaa33da1deed24e185db13a0c68508e09feb05a0938d01e086af26000c0f8401d5ed0200190f84011c0294018401020000108302000f8d6fdd098601e0dd89ba9ad9bd669384a68c91b33da582ca87a485208da5f683e89b0ecbeeaa81ddf508e0dbe681859302f5c9a280acb101e7ed838accf701e5f086b2f9c74f00080f8101a4abd8eefd4cd08290fded2eafb3e8c2cb1589f4d2b5c50fbabbf896990783a6f0e797049bcac3d7c1029ad1daa7df0180bcb4d7f14d8ad2e7f719d8f0f7fd19bcecb6ed0fe7e5bd9b05a2ccbf894e00060f810194e18c9f01b7fdcbb10186f5d9b53da9eebb24e5f5bd13a38ce308e1b4ad05a0ec9b01e0a48926000c0f8101d5ed02001a0f8101ed01001a0adf0182010005029401f102000f9d6fed098601e2cb95ece097cd66ffa19a94b9a33de5faa9a5ef9520afa7d8d6f18b0edba9a8a7bf8508e9ff9897d98302f8d58887f38101e9e2d5d7afa701e7e3ccfccdf74900070efe014df69cc7e58d4da199d499fd2ee0c4ab89bb15a09f87f8d50fcaec8eade9078adfd7fdc704a0869b9891029cfd94ab8f0181c4c3b6c14ddca8baa719f48dbe8d19d7eba2fd0ff8c5d68b05a8979cd94f00060efe01988df7cf01b9c0c281018884d2c53deaebab258cf3cd13b7c2d308ead8bd05a6b58b01e291d926000c0efe01d5ed0200190efe011c029401f0010005139401ef02000f9f6fef098601e2e8f7b388efaf678ce4e8d5bea13dee89a599d8c720b3c7f581a2990edda0d88c9b9708eb93cebac3c102f986c4e8ebeb01ea81b080fbcd01e88285e5e8bd4900080efb0180bad5d3ef4dabaccccdbf2ee6d6b3b2a915a384aed1870fccf29190e3078bd6e4f0ad04a0cdd6909b029da2cbcbc50181d5c5a2ab4de6c394cd19f7c186ef19db9b90bf0ffad1d99905a8f0c8b34e00060efb0198c3c58501b9d8f0eb018896c1d73df2faf92591e3af13ba89b108ebecff05a78e9901e2afb326000c0efb01d5ed0200190efb011c028201ee01000606b701b5708509863ec7adf893dfed20e2aaacd3beb30ef2c1e5e090dd08f7f4a3b9d6eb02fda6e1939cf901ecd391cac2ef01ead0f6eb8cbf3600070efe014ef185ee96a54e9afcf984952faa9d8ef3e315c1ded89dad0fe3b4afd1a10795f4f2df8f04a6dfdeb98902a0beabb097018390d9c4b94ed6e8f5ef1a9cf8a7a51a80a9c5951091d5fbb305b0c7a9914f00060efe019d9198d70400060ae80189db889d3ecca6d325c7b0e513d693bb08f8ced505aee2b301e4f6911c000c0efe01d5ed0200190efe011c01fe01d70100060cf901050efe018b098620ef8b81d2d1dd0ef8a7f58ea59308fbb1c6a296a502febb97b687b701edafa0c7a7e101ebaca1a6dc912d00080efe018fe097e2cb4eb9b5e29edb2fbcd3a7eead1ff1d4bdf0a90fe9c6b7fa8f0798da99b7c104a8b68fa1a702a1aed191b90183c3df87f74ef5b984e11aa79381cb1a8ab98ddb1097fa84dd05b2d3ac9f4e00060efe019eb280f90296ac8b85018a90d5d33ee4d5bd25d6808b13dde7d508fc8c9b05b0eddd01e5cf9f26000c0efe01d5ed02001a0efe01ed01001b0d8001200efe01109302000ef96fcf098602b09de3b1ebcd8b01df8da6e0a49ef765b4cbe5f999d93cecadbd95c2cf1fefced6f2f2910ebeafb391a89f08d8cfd1f0e4f902f2eff0d0a1d301e696d59ebea501e49bc2b8ac9501e0cffd90ffe34cdcf1dfbfb74c899692e4872e84c49fd9a114f6b6a5d78f0fac96dff38b06fce7b79d850497d7d4ab830298ccb2a2dd7fc5d184934cc3b0cfa519c1909ab719a5a5cf870fd996b191059ddce5db0593989bad0391eaf09d01b6d3bed30185f8fadf3cf194f124c3f2f71391a3e908d9a7c7059bfe9101ded4db01db94ad0186edeb2cf9f92ce7f31afcaf0ca1a108fee5048b8b02b9ed01a4b365e32e2bcf0ef901fa001b02910110920200050cc7010f8b6fe1098601e19a80f4cbf6c566aeddc0d187ab3db5d1d9fdb7cd20968090d3fed30ecfe8e4d4dcbd08e38bd5ffd18b02f6aec7aac5d901e8abf1e7b88f01e6aeb0c3fddf01e2dec1e0e4894db9a5f7e8854ce4e5c1a9f52ebbfd94d883158fd095858d0fbed4b1c88107859adcacaf049cdceacde9029b9eabd3b70180df9fbd994d9fc68b8f19dfecd98519c3e0caf50fec8a9bd305a483b3f10599b291a70395ceebf701b8afbcd901879aa3fd3dbabef324eff2c513a8a9db08e3e4b505a2a2d301e0e0f101dd9ca7018890a12db08b2ce7f31b9ced0cb0830989cf04908102bce701a5f901e800060291018b01001c029101fd0100060291018d6fe3098601e1b7eebdfb80a366bca6cadae8ed3dbde3f9d08bdb209aa288ed80850ed1e0f8b1c5eb08e4a0c89ddd8d02f6e09889f4af01e8cad8c4f0a901e6ccf5d3bfd901e2fcc9b0e0ff4dc3c896fae34ceefcc6bff32ec291dac9d51592b6cc8a9b0fc0db9e98c707869299ae89049da4c2b59f029bc3f283c10180f0a898ef4da9e4f5a919e3a1d1e319c791e6f30fee978b8505a4dd83d7059a8aacd1039684cf8101b8c7f5af0187ac9aab3dc2d1e524f4e4a313aaf1bd08e4f9b305a2fc8501e0fed701ddb9d10188a2a72db68d2ce7f31ba0bb0cb1d5098ae90490c702bd9101a68f01e700060291018d01001c029101fb0100060291019d6ff3098601e3a6db88f3ce9367a8ef9ba8f4fd3dfef5f6e5accb20bcb1cab58b950ee1a2969890db08edc7da8ebd9d02f9ed9e84e9df01eac18eb0b1f901e8c19ecfcfa901e4ed86b0c8af4e95da9090d34dc0b4efefe32ef3b689d6e515a8ea84b38b0fd192839cf7078dce81bbd904a1e280f0cf029df0a584910181f8edf69f4dfbdbc6f919fec997d319e29bc6e30ffefe869505aaaa8287059fcc87a10399b2e7d101a50007029101bbcd9b3e83e8f5259bf29313bfafcd08eea1a305a8c79501e2ed8701dfa4a10189b2d72de69d2ce7f31bbdab0cbee50994b90494f702bfe101a7bf3b00060291019d01001c029101e901010000000f9f6ff5098601e3c4c8d2a2d7f167b6b8a5b2d6bf3e878896b880d920c0d3c2ce8cc70ee39aa9f4fa8908eedcccacc99f02fa9eeee498b501eadff58dea9301e8dfe3df91a301e58b8e80c5a54e9ffcafa3b14dcacbf585e12ef9cacfc8b715abd0bbb8990fd398efedbd078ec5bebdb304a2a9d8d885029e95ebb49b018289f6d1f54e85fab1931a81fe90b119e5cce2e110818af5c705ab83d1ed05a0a4a2cb0399e8cadb01ac000602850188cdc3c93e8bfbe725a0e3f113c1f7af08efb6a105a9a0c701e38aed01dfc1cb0189c4dd2dec9f2ce7f31bc0f912def90995d30495bd02c08b01a7d566d32d2bcf0f9f43001c028501e7010100000fd102000fb5708b09863ee0d0f2c59df320efc8ece19bed0ef8c482f2818308fbc2b4f7cdb502fec0e6fd99e701edb2df91d4b101ebafdc89e6e101e7d5e1f0a3b74f90f585f1bb4ebac9adf7cb2fbdacd0aabd15cab798f0b30fe9e49ae3bf0798e7ddd09104a8be9ec9d702a1b2f1c5890183c5d6c2a74ef6cdc1b11aa7c4c0bb1a8aea96cb109898beed05b2ddbfcf05a7eecf99039eb88cc90292eaa4ad018a92d9c33ee5cbcd25d6c6fb13de8ce508fc9d8b05b0f7ed01e5d2cf01e28499018b8b9f2eaeb52ce7f31be8d312f3c909a2f1049bbf02c3d901a9c766d32b2bcf0fb501e9001c01fe01d0010200000fcb02000fbb7091098620fcaed5aca0830efeacbe88bd8d08ff818bd1f1bb02ffd5d99ba5e901ee8f93a9fcff01ec8babb8accf01e8aff8e09a994fafdbe3a9d54ed98ebdb9c52fcfeaa1ffb31ffec5bbcab70feff8e0d591079bce94d59f04aa95a5fff902a2a3c4d5a70183f8f0d5a94f95a9ffff1ab1e3aad51a94fdeac5109ebf8d8305b4eaaf8105a9f7a197039fd9b5e702979cc4db018ac8bccd3efe84a325e59c9513e5e48b08ffdc8505b3848301e6ac8101e2dc97018bc1b12ec0bb2ce7f31bf3bd12f3c909a6bf049d9102c4d701aa8966d32a2bcf0fbb0ef30ed50ec50983038101e701a5694d372321150f0b07050301150fca0102028100210101000100
      (by decide) ⟨945, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1861component_01Block8 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1861,1,true⟩,⟨1877,1,true⟩,⟨1879,1,false⟩],1881,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      27 3323 0xee16f9b098602a880cff1bda1e701d988feece8d4c362d5c5a5e9e0cd3b99dce3bfb9fb1f81a4b48ef9e50e8c9c97d8a08b08bac48e9baced02e8ec84deb9cf01dff9efa2bd8901de85c1edf0b901dde7a1d1a4db4ad3a58bbf834a81eba4d0932ce596a0bfb514adfebda8bb0ef787b5bfe706e4d4e9e2e9048999a5eebf02918187d2a17c8c8f8e8f4ababca28918e8e9b68318cddf97930fa2eba4e5058bceb6f7058af5d3b50386fbede101b1db9acf0182a9a4cb3b9eb3c523c5b8c312cf859d08bb99d30589f5e501d8d1f701d8b4b5018595a32cb1e12c93d71ad1870c8dc908f0ad0484c302b5f501a2ab01f00006029b01e101001c029b01d101000504b301c302000eed6fa7098602a9f1a89b90a0bb01dab9bfcfd097e763a5e2deb08ae93bc9eeb8d086bf1f9abff98bbaa10e97d79fe2a68f08c1b4acd4ca8902eb91b9c6ee8301e1affca7c0f501dfba889aace501df9bcfb1929f4b8ffee2c0a74abe82de8ef72d89cc87f3b114bec5bde2ff0f8399ada6bb06ea9794cbd5048cc18cadb30292df86bcad7cf182f8c34af781e1f518fd80cba718e1e0a9f70fafa0e9a1058fe0a38b058f86f7b10389b9e1ed01b2ebdb83018393a0cf3bcec98123e2abe712de96f908c28ab7058e86a101da828b01d9e4b1018681c72cd5ed2c93d71ae6db0c97b508f7c90487e702b7f101a3af01f20006029801ed01001c029801c20100050f9d010ef36fad098602aae9d4aff9dfe501db91e08183f9b963cdf1bad39ff73be1f7a398ace11fa78ddbc9dabf0e9db4e3e7a99108c4ecbbf198d702eca493fb889d01e28b82ea82eb01e094abb0cafb01dff5e6a189814baeabce80f94adc8ebaeea92d9be6fbcdaf14c6e8fe80a10f89a2a999e506ecf8aa808b048e94ffcced0293ce85f1b37da3bceddd4b95a4c1eb19878c95f918ebe0f3a90fb5bbcbbf0591e9999505918fc9af038ad8dbf301b3b3fb9d0183c89ed13be6d3df23f0e5b912e5dfe708c5c2e905908ebf01dada9501dabcaf0186b7d92ce7f32c93d71af1c50c9cab08fb970489b902b8ef01a3f101ef0006029b01f301001c029b01bb0101000010b502000ef96fb3098602abe280c4e39f8f01dbea80b2b7db8b63f68096f6b5853bfa808de0d3831fb3dbbe87fadd0ea392a7ecac9308c8a4cb8de7a502edb6eeafa2b701e2e689acc4e101e0eecec6e99101e0cffd90ffe34bccd8b9c1cb4afa9a97cddb2dae81efa7ad14cf8cbe9dc30f8faba58d8f06efd9bfb4c1048fe8f2eca70294bd85a6b97dd5f6e2f74bb3c7a1e1199197e0cb18f5e1bcdb0fbbd6addd0593f28f9f0593989bad038bf7d5f901b3fc9bb70183fd9cd33bfedebd23ff9f8b12eda8d508c8fb9b059296dd01dbb29f01db94ad0186edeb2cf9f92c93d71afcaf0ca1a108fee5048b8b02b9ed01a4b301f80005029b010ef902001c029b01b4010005029b019f02000f8b6fc5098602aecb85839fdd8d01ddf2e1c6d3808164eeacabdff4af3cc29acdb9c5e91fd9c4e5c2dbb70eb4aaf3fbb59908d2ccf8e3d38f02f0eefdcbf18501e4f79cf48ac301e2fdb889c3d301e2dec1e0e4894ca7defc83c14bd4bdadebf12de4d2cab5a714e7f6fef5a90fa1c698e78d06f7fcffd1e30494e4cccad502978a83c5cb7eeda4c2c54c8eafc1c319afbac0c11993e398f10fcea6d4b7059a8cf1bd0599b291a7038fd4c48b01b5d4fc8501859c96d93cc6fed724aacc811384839f08d3a4b10598afb701ddbabd01dd9ca7018890a12db08b2c93d71b9ced0cb0830989cf04908102bce701a5f901f20006029b018b01001c029b019e010005029b019d02000f8d6fc7098602aef393dfc2f29b01de909781e4a0c764fbdbf596a6893cca9dc6a6fd9f1fdddedbd7bbc10eb69fb5a7e0ef08d3dfd397eda902f19ff187f9e301e595c9dfcb9501e39bc3e6a38501e2fcc9b0e0ff4cb1edf599874bdec1a28bd72deadbc6a8d114ead894a9df0fa3c997b89b06f8f2dc8df50495ab9dd5930297af83accd7efe8d94a34c98bb8c9519b2e9848719978e86d70fd0afcac1059ae598eb059a8aacd1039089c28d01b5ed86e30185adebaf3ccf82a124afb4c71386c69908d4b797059987c101ddd7eb01ddb9d10188a2a72db68d2c93d71ba0bb0cb1d5098ae90490c702bd9101a68f65e32e2bcf0f8d01f9001c0294019c0100050294018b02000f9d6fd7098601dffbc2daeea4f765e6d8c0c9b3d93d8ab58d92b8cf1fffae8cfdbc910ec5c3c08abe9f08dcf5a6b9bef902f4a78ce8bfd301e788b0bbd0a501e58ca1cc9e9501e4ed86b0c8af4d82e5bec5b74caee0c48a872e9ba3a5c3a11580e1bfcd8f0fb3e18cc18b0780a0bfef850499e0a6a9830299d781e4dd018084d2a2934ce997e1a519cddda0b719b1e4f5870fe0f6fb9105a0a7d3db059fcc87a10393b1b29d01b7addcd30186bb90df3d8f9ef124d5f8f7139adde908ddcdc7059ec89101dfc2db01dfa4a10189b2d72de69d2c93d71bbdab0cbee50994b90494f702bfe101a7bf65e32d2bcf0f9d01f2001c0294018a01020000108902000f9f6fd9098601e098f895ffc5bd65f48889ffe5b33d92b885fff0852083c883929c9b0ec7b881b6e9f508de8880edd99302f4d880a4c8b101e7a6dda790f701e5aaada8fdc701e58b8e80c5a54d8cf4b7dafd4cb8e4b8a9ed2ea1aca1b6cb1583c2d581c50fb5e48b92990781969cab97049aa6f7b3c10299fc81cbdf018095baf3f14cf3a3abf719d18be3fd19b58fe2ed0fe2fff19b05a0fffb8905a0a4a2cb0393e6b09f01b7c5e7b10186cce5b53d97a2bb24dae1bd139da0e308dee0ad059fa09b01dfe08901dfc1cb0189c4dd2dec9f2c93d71bc0f912def90995d30495bd02c08b01a7d566d32d2bcf0f9f01f8001b028c011088010200000ff102000fb56fef0986678793b1d688913dead8b7b3d1d720b1e596f6bd890edcb9d09ecaa708ead5e3abf9b102f8f1f6b9a8bb01e9f4cac5d7fd01e7f5aea596ed01e7d5e1f0a3b74dfc98ecc7ff4da78fb787cf2ee48ef4ab9915a1efc0c2970fcc84fc8eb3078ba595c0dd04a0aff3a6eb029d92ffb8f50181ceb9f6fb4de2a2e0fd19f68bcaff19d9e79acf0ff9e2848905a8cbac8305a7eecf990398ad9ab501b9ceddbb01888f88e73defc9e9258fdfbf13b981a108ebaf8f05a6e98901e2a38301e28499018b8b9f2eaeb52c93d71be8d312f69309a2f1049bbf02c3d901a9c701ea0006028901b501001c028901f001020000000fbb6ff5098667afa28df99d9f3e82e1a1fbf7f920beb2f9b4dda70ee29794a3cda908ee8df2c8c7ff02fa84d0edc2d501eacfd18899f301e8cfd1bbb58301e8aff8e09a994e9ac5d888d14dc59b93e7812ef6a9e885975d0007028201d28df881dd078e86aaf59304a283e6c6a5029e81feedfb018280f3ec954e80c5c0f31a809795d119e3e7e4810ffffce6a705aad4a28d05a9f7a1970399cc94bb40000602820188c486e93e87d4c7259e999113c0ca8f08eee7c105a8f1a701e2fb8d01e2dc97018bc1b12ec0bb2c93d71bf3bd12f69309a6bf049d9102c4d701aa8966e12c2bcf0fbb43001c028201e9010006028201c36ffd09863ea2ed85b1d5d120cf9ad287ddcf0ee9e999d4fc8108f2d8dc99b0e702fbc89edde5cd01ebc984b69cbb01e9c880aeb2cb01e9a897a08df14ec381bcdee94dedaae4e6992f8ecdd7d2bf4f000701fb01da99f2c6950791dd9ce5db04a49eaaf09d029f95fe8a830182c496b38d4ea8f3ebbb1a8dd1a3e919f1939b991088a0becf05adb5bfc505acd88ebf039ba08cc340000701fb018ad9c13ea7e2ef25b1bba913cad5f708f3b2d905abd1cf01e3f0c501e3d1bf018c89c92ed8c32c93d71c81f512f69309aba7049fa902c5ff01aae166e12b2bcf0fc342001c01fb01e101000601fb01c97083098620dbe8b4c5fded0eefc6ddd9ff8308f690ebb5ffb502fcdaf991ffe701eca48af8deb101eaa2a3c4d0e101ea82ae9084d34ee1aea89fbb4e8bb6c1c5cb2fa0e8cbacbd48000701f401e0a2eeb9bf0794beb29a9104a5f29e8fd702a084fdbf890182f6d0a8a74ec796cbb11a97dceebb19fb93e4cb108ebba0ed05afbeb5cf05aee0e0bd039cbf86c902938fe29f0189bfd7c33ebfedcd25bff4fb13d29ee508f6eb8b05add9ed01e4c8cf01e4a9bd018cbfdb2eeac92c93d71c8cdf12f69309aef504a0fb02c6fd01aba366e12a2bcf0fc90189001c01f401db01010000000fcd708709860ef3afe0b2d6af08f8b6a09eb3e902fdbce08a91a301ece0e4cfdfd501eadebafe8fc501eabebdaffebf4ef5cc9acac74e9fbeaa85972facfac393911fc2b69bd0cb0fe4a8ebdbdb0796a9eb92b504a6ffc0a4d302a0cefd8d8d018398a1cbe34edbade0d51a9eb9f5c71a81e9c0971092cd8d8105b0ef84ab05b0919791039da982cd0295bec4cf0189e380ef3ecff4e125c9c68713d7a4d908f990d705af8a8101e583ab01e4e491018ce3e72ef6cd2c93d71c93fb12f69309b1a904a28702c7d101abcf66e1292bcf0fcd0ed70ed50ec50983038101e701a5694d372321150f0b07050301150fd7010100000fd50216040302011c051f0120150403010101011906160407110c03011a050fd30203029c00330101000100
      (by decide) ⟨940, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1861component_01Block9 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1861,1,true⟩,⟨1877,1,false⟩],1879,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1861component_01Block8 (.cons fangEightIntervalAt1861component_01Block7 (.nil)))
      25 2610 0x10b702000eed6fb1098602abbc9eb4dfeb9d01dbcea7af9bced163e9b4e6f5a3df3bf2b9a49395b91fafe186dfafe70ea1ac8ed9f2e908c79abc82debf02ed88e9abca9501e2c9bff7beb301e0d2a4a8b1c301df9bcfb1929f4bc395a7ea914af0e1b890c12da8a6b1bfd714ccbfff9cf90f8db7bb959d06eeead589d3048fa6b385e502949a9adebb7dc68c93d54baa87a5b3198e82b79118f2cfcdc10fb9dcf8e705939efdcd058f86f7b1038bc5e4fb01b3e5c5950183eccca93bf7978723fadad112eaf8cf08c7f1810591c3e701db96cd01d9e4b1018681c72cd5ed2cb1e11ae6db0c97b508f7c90487e702b7f101a3af01f30006029b01ed01001c029b01b601000506c601af02000ef36fb7098602acb59cc78c96c301dca783efefaa8f6491deed8487c13c8ad2c1b5d1a71fbcb7b4c6e1b90ea78dc6b7b7f708cad4f787d4e102ee9ca7d7f1cb01e3a584bd9bed01e1ad84fe94dd01dff5e6a189814be1d6e9decf4b8f81d4dc9f2dbacdd985c914d4e99199e70f93c4c8acc306f1cddb88cd0490fbb6d1fb029589e5e1e57df8e8b88b4bc8bed4ed199894f1cf18fcd6ff9f0fbffbf8b90595a9a89305918fc9af038ce5cba501b4ae96cb0184a1eeb73c8fb29924899e8f12f2c6d108cbabdf0593cdb901dbef9301dabcaf0186b7d92ce7f32cb1e11af1c50c9cab08fb970489b902b8ef01a3f101f20006029801f301001c029801ae01020000000ef96fbd098602adae9ad9b8c1e901dcffe0b0c385cd64ba88f392eba33ca2ebded88d951fc98de2ae938b0eaceefe94fd8508ce8fb28ccb8302efafe684998101e480c982f9a701e287e5d3f7f701e0cffd90ffe34c8098abd38d4bada1f1a7fd2dccf580cbbb14dd92a396d50f99d1d5c3e906f4b0e187c70492d0ba9e910295f9b0e58f7eabc4dcc14be6f684a719a2a7ac8d1986deb0fd0fc69af88b0597b3d2d90593989bad038e85b1cf01b4f6e8810184d790c53ca7cdab2497e1cd12fa94d308cee6bd0595d78b01dcc7d901db94ad0186edeb2cf9f92cb1e11afcaf0ca1a108fee5048b8b02b9ed01a4b365e32e2bcf0ef901fc001c029301a701010000109302000f8b6fcf098601df89f5f2be988765b38785bf96c93cebb7b6bfc0df1fef90ebe4a8810ebe93a5adccaf08d8bee39bade902f2eaa1898fa301e69396d491d501e49887d5a1c501e2dec1e0e4894cdbdcf1b0c74c8882c78b972e83eaf79d9114f68dd98d9f0fabf8fd89db06fcd9f384b50497cfc582d30298c891ef8d7fc3d9c9e34cc29c92d519c0dedbc719a4f4c6970fd8f7f781059dd2d2ab0599b291a70391e4e4cd01b6d0dca30185f6f6ef3cf09ee124c3ac871390fed908d996d7059bf48101ded1ab01dd9ca7018890a12db08b2cb1e11b9ced0cb0830989cf04908102bce701a5f901f000060293018b01001c0293019201020000109102000f8d6fd1098601dfa7bfb2da8bf165c0bfdceee2bf3cf3bfeaf5d4d91ff3add0b1b8c70ec0898da28e8908d9d2a1c7d59f02f39bb5ed9cb501e6b1d896869301e4b6a7f1eda301e2fcc9b0e0ff4ce5f2dcd7b14c928da5f9e12e89f884b4b714f8f0df8c990fadfdac91bd06fdd09fd9b3049896c69c850298edaaf09b7fd4cdd5f54cccaecd9319c48fc4b119a8a1d6e10fdb82a1c7059eabb5ed059a8aacd103929a86db01b6e8f7b5018688d7c93cf8a7e724c897f11393c3af08daaaa1059cccc701deeeed01ddb9d10188a2a72db68d2cb1e11ba0bb0cb1d5098ae90490c702bd9101a68f65e32d2bcf0f8d01f7001b0294011090020005029401ff02000f9d6fe1098601e1948bb4b9aac166ac8597ebc1ef3db4838ea6f4a9209593f59abcf70ecfb7ccc69bd908e2ee94aa90cf02f6a4dc8e85c501e8a5e4a5aa8301e6a8a9d6cb9301e4ed86b0c8af4db7a1b78e814ce2e39ceeb12ebae0edeee7158f898f83e90fbea0a4cfcd0785838581a3049ccecfe795029b96f2f98b0180dbeeb7854d9dc2a18319df968b8119c38adbb10febd4f5f705a3f1d1fd059fcc87a10395c497cb01b8aad0c5018796dd993db8f09724eef6c113a7e8df08e3c6f105a290f701e0dafd01dfa4a10189b2d72de69d2cb1e11bbdab0cbee50994b90494f702bfe101a7bf01eb00060294019d01001c029401fe010005029401fd02000f9f6fe3098601e1b1d4f4d59eab66b9bdef9b8de53dbc8bc2dd88a32099b0d9e7cdbd0ed1adb4baddb308e481d2d6b88502f6d5f0f292d701e8c4a5e79ec101e6c6c9f396f101e58b8e80c5a54dc1b7a2b4eb4cecedfbdcfb2ec0edfb868d1591ec9582e30fc0a4d3d7af0785f9b1d6a1049d95d180c7029bbc8bfa990180ece2c3974da7d4dbc119e2c6f3eb19c6b7ebfb0feddfa0bd05a4cab5bf05a0a4a2cb0395f9b9d901b8c2ebd70187a8bdf33dc0f99d24f3e2ab13aaadb508e4dabb05a2e9bd01e0f8bf01dfc1cb0189c4dd2dec9f2cb1e11bc0f912def90995d30495bd02c08b01a7d566d32d2bcf0f9f01f2001c028c01fc010005028c01e502000fb56ff9098667cdadb0a6d0f73e94e883b0e3e120c7edacb883bf0ee6bdabbcb09108f0d880bde9d702faf2d5bfa39d01eb93f6bc9feb01e993acadd7fb01e7d5e1f0a3b74eb1a7bedff94ddbe48f9da92f83fe8c86af15b0add6f7a10fd6d4d9ace507908f9cfd8b04a3a2de97ed029ed59f86b30182a6dfc8dd4e979fdeeb1a87dff4f919eba8a2a91084d0f4bf05ac9afc9505a7eecf99039ac3b0f30292eaa4ad0188ebe5d13e99dcdf25a984b913c6a0e708f1b1e905aab7bf01e3bd9501e28499018b8b9f2eaeb52cb1e11be8d312f3c909a2f1049bbf02c3d901a9c766d32c2bcf0fb501ea001c028501e4010005028501df02000fbb6fff09863ead81a0d39fcf20d4c3da9fb5910eec9ee399f59f08f492bbc2dff902fc8693ebcad301ebefbb81fda501e9ee8d83bb9501e8aff8e09a994ecfe980d4b74dfa84abe9872f96a5b3cca153000701fe01dce1e6c48b0792f2a2fc8504a4f7e1e483029fc4ea89dd0182d9bbed934eb5d78ea51a91f2afb719f5afd487108aeff49105aea5a6db05a9f7a197039be3979d40000701fe01a187df3eb1f7f125b7c7f713cdeee908f4ecc705acc19101e495db01e2dc97018bc1b12ec0bb2cb1e11bf3bd12f3c909a6bf049d9102c4d701aa8966d32b2bcf0fbb42001c01fe01de01000501fe01d702000fc37087098620e5b6ecd3f7a90ef3f682ebfc8708f8e0b4f3fdd102fdcae6fbff9b01ece9c189cf9d01eae78df5ea8d01e9a897a08df14ef8c0adefdf4ea2afa7a3af2faed9e8a9b91fd7f2c2bc8d0fe4f3a2e3930796cbd5cffd04a793e6c9cb02a0d9ce8e9501839d8c9ddb4edea0f89d1a9fb5d2df1a82e496af1093999ea905b188b4e305acd88ebf039db89fd50294cb97d90189e88ac73ed29c8925caf79f13d881c108f9baef05afa3a901e58be301e3d1bf018c89c92ed8c32cb1e11c81f513838509aba7049fa902c5ff01aae166d32a2bcf0fc30ee10ed50ec50983038101e701a5694d372321150f0b07050301150fd6010200000fd10202200221200d06020403020119013c040202030114050fcf020202010102231d2003018d0c440c080a010102010114050fcd020502b4002f0101000100
      (by decide) ⟨939, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1861component_01Block10 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1861,1,true⟩,⟨1873,1,true⟩],1909,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      14 2810 0xf8b6fe3098601e1b78a929de3e366bbf8fcd3adad3dbdc8cae59b9b209a93de84a0c50ed1dab6b0bdab08e49cd3e9f1cd02f6def1a3a5ef01e8c9f181fae901e78b93be9cbd01e2a0d58fa4f54dc3a5d5fea34d83dbea89bf2ec1fd80b2951592ad97b9db0fc0d4aae68707868f87e8c9049da2d1bedf029bc2f3ea810180efeeeaaf4da9c2bfe919e39695a319ce84ccbf0ff2bafd9905a693d4b30597fcd0fb0396f2998501b8f9dceb0187d0ddd73dd39ef924fedfaf13b08db108e7a8ff05a4b29901e1bbb301dcdffb018890a12db08b2cf9f91b9ced0cb0830989cf04908102bce701a5f901e900060291018b01001c029101fb01010300060ac201e5098601e1d4fbc8f88bf566c9c3e6fcb3fb3dc5dbf0fdebfd209eb69cdaa6a30ed3d2ea91e2ed08e5b1d9a4a1db02f790c8b6e0c901e8e8dbdcb09f01e7a9e4f485eb4300070ac2014dcdc99ee5b54d8df6fc81f92ec892ac89d3159593fce1bd0fc2dbb9adf1078786d4a0bf049deab2c6d9029be8bf86c7018180f9e0894db3e2d39f19e6cbc6b519d1b796f90ff4c8d8ef05a6edc8a54f00060ac20197a891e301b9929fad0187e2dba13ddbb58f2583d38913b2d69708e8beb905a58bef01e1d9a526000b0ac2012cf9f90300190ac2011c029101f90100070ac2016ff5098601e3c486fecacd8567b69ab9c4e8eb3e86f6a2c2f28d20c0ca928ad4930ee396889c8efd08eeda84f7a2cb02fa9e81d2b69901eadfb1afdbcf01e99ef0a2d0db4400080aba019fe5e59ec54ddfd08bc5c92ef9bd89c5c315abcaa79fcd0fd394adecc1078ec3b7dfef04a2a8bb86a9029e9598eaf7018289d18dd94e85e3eecf1a81f6cfc519eccbeac91085b6b69f05acbce7b54e00060aba019ad7d7d304000602890188f2c7f13e9ce6bf25aaf0d913c79cc708f1ea8905aad99f01e3c8b51c000b0aba012cf9f90300120aba010608b1019d01001c028901e70100070aba016ff7098667c3e5a3edefb93e8f89c8dbc2ef20c4ecd0e0d9f10ee58ebbfdb4bf08efef8ab1d2d902facfd8e5f0f301eafe9c8a918501e9bdc1d8ba893c00070aba014eaa89ae85d74de9eb9dbe832effd2b59d8115aeb18cc7af0fd59bbcb4ab078fbb8497e504a2f09c8ea3029ebae487bd01829adc83b34e908482851a85ac80d719effeb5831087c491f505ad96dba74f00060aba019b8dd0b104000706a80184c5bb3ea4fcd525afe4b313c9e5ad08f2ffc305abb2f501e3e6a71b000b0aba012cf9f90300190aba010ef902001f06a8010fcf02000fb5708d09863ee8ddeceabba520f3e8829398fb0efabaf5abd19508fcd6c6b3e3f302fef297bbf6d101edd1b1ecdcd701ec8ec1a8c18301e796c986bccb4f9b90cef49d4eda95e2eb812fc3bd95dfab15cd9be6fce50febe9dccab90799deccfef704a985c7e5e102a1d89fc1bf0183d6d492914f80e5d7d71aaaf79d9d1a95aae881109edb82a705b4f3d68d05a6b595c5039fdf80bb019b000706ac01caaae93efef0c725e5dd9113e6868f08ffebc105b38da701e6af8d01e1c6c5018b8b9f2eaeb52cf9f91be8d312eeb509a2f1049bbf02c3d901a9c73b00060eda01b501001c01fe01ce010200000fc902000fbb709309862180cfbe95aa950f80a490cfc1db098095d6e2f49d0380879cf6a6df01eeadf1fbfcf901eceab5c9fd8d01e7f0c7a9e4c54fb9fba9a9d34ef8e798d4af2fd5fd98e5e52082d685ab810ff1ff88a1f7079cc5b2a6d904aadceafdcf02a2c9819791018489f4f39f4f9fc691f91ab597b0d31a9fc2c7af10a58495a905b781b1e305a8bd9fab03a180ead502988cfeb1018b80a3c73f97b38925f4b89f13ede0c10983abef05b59aa901e788e301e29eab018bc1b12ec0bb2cf9f91bf3bd12eeb509a6bf049d9102c4d701aa8966b72a2bcf0fbb0ef901e4001a02a501c801000e0cdc010c06ab018d6ff7098601e3e4e0aeb294ff67c588f296e6d13e8febde8dd79720c5a086d0a7c90ee5a5ebded7e708effd8db8e7f102fad4af92f7fb01eb818fb7f4bd01e9c0b2d5d8a101e2bed4c5dcf34eab8592d1bf4deae69cc88b2f809cd7fdd915aed2ede7d70fd5b49da9f3078fc6a4cd9d04a2f6fcaeab029ebea8e1b501829ca9e6bb4e90ffbdbd1a85d594bf19f0a7a78b1087ddc2ad05ad9f968f0598d4d49d039b92da8901a5000602890189869e833ea5df8d25b09fbb13ca84a508f38dcb05abbbad01e3e98f01dcfd9d0188a2a72db68d2db08b1ba0bb0cb1d5098ae90490c702bd9101a68f66b72d2bcf0f8d43001c028901e50101030006049a0187098668b2e2b6cce1a13ed1d4d3faedc720e7dd8dc0ad990ef4fbe39da09708f9b0d591c6c102fde5c785eceb01ecfa8e96a2cd01ebb7e59bd4f13b0007049a014efe84dce0ef4ebda1dec6fb2fb282eaeda915c5a499a6870fe680f8f9e307978c88b7ad04a7bab8a19b02a0edecdac50183a6a5e3ab4ee3e3bbcd1aa1a193ef1a8bdcd5fb1098dfc6bd05b2f597bf4f0007049a01c6a7d903000702890197b7f33ee7df9d25d7ecab13dee3b508fcc4bb05b18fbd01e5dabf1b000c049a01b08b020019049a011c028901d3010007049a0106029101bdcf93c0cb3ed9f1e2d8c0ad20ec84deaeadf30ef6f6c295899d08fac78e8cd2ab02fe97da849bb901ed999e8288af01ebd6dbc4b4bb360008049a0188b4d682e54ec7c996e6e92fb89fcd9ba315c88eaedded0fe88ac4b3e1079884e4f4cf04a882efdfc902a193e599d70183b7c5a2f94eee8ffbaf1aa4dad3e51a8f93abe9109aefe6ff05b3cff7d54e0006049a019efce1b3040008029101cb913eefff9f25dce5f913e1afa708fddba905b1e9ff01e5f8d51a000c049a01b08b02001a049a018b010020029101090497019d7089098668c0cdfdb199a73ed9fbcb9dc2b120ec89f0c6a8ef0ef6f8edabcce108fac8c1cdae8702fe9895ef8fad01ed99c393b8db01ebd780b7aad701e4aecff99ce34f88c186bdc94ec7d5bd8e9d2fb8a783f1df15c891deedf10fe88d81a5f5079885f4f9fb04a883c695fd02a19492bca30183b7d9eced4eee9ca7db1aa4dee2c91a8f97b79d109af2abeb05b3d0e3f9059e94eead039efda2af019d0007028901a9e0e53ef0898b25dcebed13e1b2b308fddcdd05b1eaeb01e5f8f901dee7ad0189b2d72de69d2db68d1bbdab0cbee50994b90494f702bfe101a7bf3b00060289019d01001c028901d10100050289010f9f708b098668ceaafed0c9cd3ee299e5c9f8fb20f0b28ac59ae50ef8f3edc2af8b08fbdf8ec1b5ed02fecaafc0bccf01edb8d78fb28901ebf5faececdd3e0008028b0192f2afe6834ed1fea4a49f2fbec4cff0b515cafca4a7bb0fea96effae70798fee1b7e904a8cc87a1bf02a1ba8fffa10183c8fbd18f4ef8ca97891aa898dd831a92cec79f109d82f0b905b4abd0934e0006028b019fb3e3a5040006028b018abbf6b73ef8aa9925e1e68f13e3fed108fef3df05b2c5b901e697931c000c028b01b68d020014028b012c010005028b018d01001a028b01cf0101030008028b010fbf02000f9f709b09863fa4d9fcd5bdeb21939cebfc81f50f88dec8acddfb09859f91e7d1fd0381dfdba2c5ff01efb49ff9ffd901edeff5b0aeed01e4cccfafd4e14fe6dffdfff34fa5a7908fcf2ff0ece599c515e1ebd0f4ab0ffaf9ccb39707a0cec5d1b904ad95c3b0ef02a3ece6abf10184d4aec2bf4fcc9bf4d91ac489a6f31aaea8a2cf10ae9bbc8905ba899483059eecf1cf03a2ebf2b502929fa8c9018bced0e73fbb81e92689e7bf13f8f9a10988b78f05b8a18901e88b8301df84cf0189c4dd2dec9f2de69d1bc0f912def90995d30495bd02c08b01a7d566b72b2bcf0f9f0f9d0ed10ec50983038101e701a5694d372321150f0b07050301150fbe0102028300110101000100
      (by decide) ⟨954, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1861component_01Block11 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1861,1,true⟩,⟨1873,1,true⟩],1891,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1861component_01Block10 (.nil))
      20 3813 0xef36fbf098602add7849e83b7bb01dd9dd8b893cae764c7d6dfabe7e93cab80ecb3f1bf1fcdb19aa7afa10eaee7e986a18f08cfa4d8d0c78902efe1c89aed8301e49fbac999f501e2e4a3dba0b901dfb8dc82858d4c8abe98b3a74bcc8bf3e0932dd38bdbb8b114dff9d88dff0f9bd99ebdbb06f5a8c884d5049398ab9cb302969f84adad7ebcd3b7c34bf198baf519a5ddbea71990fea7930fccc994e50599c386f7058fdca9e3038fa89de101b5c0eacf01858db4cb3cc0a3c524a6c8c31381f59d08d2a9d30597e5e501dda1f701da80e30186b7d92ce7f32cd5ed1af1c50c9cab08fb970489b902b8ef01a3f101f00006029b01f301001c029b01a5010005138f019f02000ef96fc5098602aed0c3c5c2ded101ddf6e4ddd389d564f096c1ebca9b3cc3a78df3dfdd1fda8eb1f9cac30eb4ccadfd8acd08d2e181fe9ffb02f0f5d5ffb5a901e4fbb0b5d9bf01e3bfce96f08b51000810f401a99091f3954beac4dcfad92de5bcf191f314e8a7a7e59d0fa1e9d0b0d106f88d8da1df0494eea1c7b902978f8bbde77eefcb84e94c8fe09cbf19aff5b495199b8defd90fd2ed9e8f059bcf8a854d000610f40190c9868301b689f78d0185c382813cd8d2af24b597e91389c9b708d5e7990599f18f01ddfb8526000c10f401d5ed02001910f4011c0291019e01000619c4018b6fd7098601e08289ce91c69f65e9d5e9aaf1b13d8c99f2b3aab72080a5f8f09ca90ec5f9fce1c78708dd95fe87aad102f4b1ffad8e9b01e78f91fb989d01e5d1cdc9df8145000810f7018585feb2df4cc5ef98caab2e9cd0b29eb91581b096eaf70fb49ae68a930780badcf8fd0499f084c8cb0299dfa0ef95018088b1ecdb4cebb7c19d19cebd95df19b9bcc9ab0fe5d9ba8d05a1f393af4e000610f70194abbee901b7e59cc70186e3eaa33da1deed24e185db13a0c68508e09feb05a0938d01e086af26000c10f701d5ed02001910f7011c029101890100060291018d6fd9098601e09fe385a6db9965f795dfc092973d94a6d2f3a4c12084c580e0fadf0ec7f0e98994f108deaa8bebf2f702f4e3aeced0fd01e7ade3f4d88b01e5f086b2f9c745000810fa018fa1a6f2d94cd08290fded2ea2e0e491cf158494dc88810fb6a0a1b0c50781b1c9adab049ab7ac81cd029a84cdf4d3018099af86bd4cf5cfb78b19d1efe7d919bcecb6ed0fe7e5bd9b05a2ccbf894e000610fa0194e18c9f01b7fdcbb10186f5d9b53da9eebb24e5f5bd13a38ce308e1b4ad05a0ec9b01e0a48926000c10fa01d5ed02001a10fa01ed01001a0cd201870100060291019d6fe9098601e28daebed082e966e39590ea98c73dd58cd6f2f59120a6bdbfe6ee8f0ed7a7cbc683c108e7cafa90b5a702f7eea8dae78d01e9a2f3c0d6fb01e7e3ccfccdf745000710fd014de0fbeaf2a94da199d499fd2ed3e3f3aaff159ab985f0d10fc6cbfbe3d50788e8acd09b049ef1e7c9dd029cafb6a0c30181a198d4cd4dc78ee5fb19ed84f7a919d7eba2fd0ff8c5d68b05a8979cd94f000610fd01988df7cf04000702910184d2c53deaebab258cf3cd13b7c2d308ead8bd05a6b58b01e291d91b000c10fd01d5ed02001910fd011c029101f50100060291019f6feb098601e2ab87f5e597e366f0d586ffb9ad3ddd99b7b2ef9b20aadcc7d7ccc50ed99eb7edd1ab08e8df87f4fdcd02f89fd7fca9ef01e9c1c5ba96e901e88285e5e8bd4500071180014deb9793b2a34dabaccccdbf2ed9f4a59e95159d9dcb8ddb0fc8d1b78a870789df9984c9049fb98f82df029cd4e3a6810181b295eeaf4dd1a6dbe919f0b7c9a319db9b90bf0ffad1d99905a8f0c8b34f000611800198c3c5850400070eec0196c1d73df2faf92591e3af13ba89b108ebecff05a78e9901e2afb31b000c118001d5ed0200191180011c028201f301010300061180018109863eb6a5dcf2ae8920d9b29eafdb970eeeb9dfa1a9b908f5bc9fc798ef02fcbedfed88a501ec92caf2d5a301ead0f6eb8cbf340008118001dbc3d0f1e14e9afcf984952f9da8ca918715bbefc4cdc90fdf8dc3b0ad0793fac1c4c304a5c9c0f5f5029fefd2e2ab0182ecf789e54ec1adeca31a95e4cee11a80a9c5951091d5fbb305b0c7a9914e00061180019d9198d70400060cea0189db889d3ecca6d325c7b0e513d693bb08f8ced505aee2b301e4f6911c000c118001d5ed0200191180011c028201db010006028201bb0100050efe01cecbfeb29ca720e68fb681f6b90ef49ea49892f708f8f8c8f4f1e102fdd2edd1d0cb01eceec0df94ed01ebaca1a6dc9130000710fc014efa95cab1cf4eb9b5e29edb2fafd9dfeac912000701f401e59df5a3c30796df86e1cd04a79fb7a0fb02a0dfd9f2e501839feed78b4edff5cded1a9ffcc4cf1a8ab98ddb1097fa84dd05b2d3ac9f36000610fc019eb280f904000701f40190d5d33ee4d5bd25d6808b13dde7d508fc8c9b05b0eddd01e5cf9f1b000c10fc01d5ed02001410fc012b01000510fc01ed01001b0efe010501f4010fc3708f09860efbf9d5b6ca9f08fdc9808792f902ff98aad7dbd301ede988c594a501eca684cbc6a901e8e8c583c4bd4fa382ecb1b74ee281c3ece32fc89ba7b7a11fe8fb8dc4950fedb3e2bd8b079abab8b38504a9bcd5858302a1f58e88dd0183e3e3be934f88d5a5a51aadc78cb71a97f8c3e310a0aa919505b5b8db8705ab9dacb303a088b6d10296ac8b85018ad8929b3f8593f525e9bf9313e882cd0980dea305b3d29501e6c68701e393b3018c89c92ed8c32cd5ed1c81f512eeb509aba7049fa902c5ff01aae166b7292bcf0fc30eed01d4001a08f401cd0101000400220f87010ef96fcb098602afcae582b49a8f01ded0b981e2828b6598f780e6de853cdbe180bdd2831fe6f5edfbdbdd0ebab5c9a0fb9308d6a092adb0a502f28adbb9e5b701e5d7f0c4f9e101e49bc2b8ac9501e092daa5ad874cc7faeca8cb4c899692e4872df7fcf498ad14f0dbd7dcc30fa7fefc888f06faf3f2c9c10496c5c4dfa70297ffed93b97fa2ebe5f74caec0d6e119ba95c7cb19a5a5cf870fd996b191059ddce5db0591e4b3c90391eaf09d01b6d3bed30185f8fadf3cf194f124c3f2f71391a3e908d9a7c7059bfe9101ded4db01dad8c90186edeb2cf9f92ce7f31afcaf0ca1a108fee5048b8b02b9ed01a4b366b72e2bcf0ef901f6001c0294019701010000108302000f8b6fdd098601e0dcc9f097d5816692e7b2ff8faf3da4f19ecca2e9208d9cebba9eb70ecbea99c9829908e0d9a8f8ce8f02f5c8b8a89a8501e7ecc1bec9c301e6aeb0c3fddf01e2a0d58fa4f54da495ea98c14ce4e5c1a9f52eafa6d9a8a71589eed792a90fbab7c8b88d0783a4f2b0e3049bc9ab83d5029ad18aaccb0180bc90abc54d8abd80c319d8e9d5c119c3e0caf50fec8a9bd305a483b3f10597fcd0fb0395ceebf701b8afbcd901879aa3fd3dbabef324eff2c513a8a9db08e3e4b505a2a2d301e0e0f101dcdffb018890a12db08b2ce7f31b9ced0cb0830989cf04908102bce701a5f901f100060294018b01001c0294018201020000108102000f8d6fdf098601e0faafa78fb3c766a0ace39ea3893dad81a1f8c89f2091bdceddd0c10ecde1e9cdbbef08e1edf2c88aa902f5f9fbc2d8e301e88b9fe8c49501e6ccf5d3bfd901e2bed4c5dcf34daeb5a2ec874ceefcc6bff32eb5b9c88dd1158cd4acb4df0fbcbdedaf9b07849c8ee6f5049c90efa493029af6c6bdcd0180cd94b3a34d94d9859519dc9dd78719c791e6f30fee978b8505a4dd83d70598d4d49d039684cf8101b8c7f5af0187ac9aab3dc2d1e524f4e4a313aaf1bd08e4f9b305a2fc8501e0fed701dcfd9d0188a2a72db68d2ce7f31ba0bb0cb1d5098ae90490c702bd9101a68f01f100060294018d01001b0294011080020005029401ef02000f9d6fef098601e2e8dadecda7f7678cd7e597c0d93dee81bcdaf3cf20b3c3e8f8e1910edd9ee9f1899f08eb92bfc3ebf902f9869596ced301ea8192b899a501e8c19ecfcfa901e4aecff99ce34e80b0e888b74dc0b4efefe32ee6d0beb8a115a381d6c88f0fccf094e88b078bd5f2988504a0cd91a883029da2a7c5dd0181d5b4f1934de6b9aaa519f7bde3b719e29bc6e30ffefe869505aaaa8287059e94eead0399b2e7d101a90007029401bbcd9b3e83e8f5259bf29313bfafcd08eea1a305a8c79501e2ed8701dee7ad0189b2d72de69d2ce7f31bbdab0cbee50994b90494f702bfe101a7bf3b00060294019d01001c029401ee010200000fed02000f9f6ff1098601e386c095c586bd679a9d95b6d4b33df691c087998520b7e4cc9c939b0edf96b9f5c2f508eca78993a89302f9b7d8b18db101ea9ff0e293f701e8dfe3df91a301e4cccfafd4e14e8ad0a0dbfd4dcacbf585e12eece3ad9dcb15a5e7abeac50fcef6b9df99078ccd8ece9704a194d5c8c1029dc7e3d6df0181e6b8f8f14df0d5aef719faf1e4fd19e5cce2e110818af5c705ab83d1ed059eecf1cf0399e8cadb01af000602820188cdc3c93e8bfbe725a0e3f113c1f7af08efb6a105a9a0c701e38aed01df84cf0189c4dd2dec9f2ce7f31bc0f912def90995d30495bd02c08b01a7d566b72d2bcf0f9f43001c028201ec0100050480010fb5708709863ecfc1e4eeb4d720e6cd90a1ba890ef4baaaa6bda708f989b2fdbeb102fdd8bbd4bfbb01ecf1feafd8fd01ebafdc89e6e101e796c986bccb4efbaa8ff2ff4ebac9adf7cb2fb0b2eff89915c4c5d5e5970fe5bbcffdb30796ecc7a1dd04a7a7c4adeb02a0e3f991f50183a1e5cdfb4ee189e1fd1aa0adf5ff1a8aea96cb109898beed05b2ddbfcf05a6b595c5039eb88cc902929fa8c9018a92d9c33ee5cbcd25d6c6fb13de8ce508fc9d8b05b0f7ed01e5d2cf01e1c6c5018b8b9f2eaeb52ce7f31be8d312eeb509a2f1049bbf02c3d901a9c766b72b2bcf0fb501e0001c01fe01d5010100000fcf02000fbb708d098620f3afba8bd0a70efaa19ab3eaa908fcc78febf2ff02feed85a3fbd501edce99adc8f301ec8babb8accf01e7f0c7a9e4c54f9a88b9edd14ed98ebdb9c52fc2ebbca8971ff5e8c9b7cb0febcebee2dd0799d29cc49304a8fe918fa502a1d4adc4fb0183d4f1e5954effddeff31aaac9fad11a94fdeac5109ebf8d8305b4eaaf8105a8bd9fab039fd9b5e702979cc4db018ac8bccd3efe84a325e59c9513e5e48b08ffdc8505b3848301e6ac8101e29eab018bc1b12ec0bb2ce7f31bf3bd12eeb509a6bf049d9102c4d701aa8966b72a2bcf0fbb0ef30ed10ec50983038101e701a5694d372321150f0b07050301150fce0102028100210101000100
      (by decide) ⟨945, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1861component_01Block12 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1861,1,true⟩,⟨1873,1,true⟩,⟨1879,1,false⟩],1881,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      27 3530 0x10d702000ee16f9709860589e9ababaef0b502a7aff0e595a7bb01d8cde3e3e4fae762bad0a1dcb7e93b89c9e184a1bf1ef8e9d7b2ffa10e88b084e8d18f08b89ce9a5978902e889cde1dd8301dfbce3f5a9f501de85c1edf0b901ddaae1988d9f4abef6d1e3a74a81eba4d0932cd8fab188b114a8b7d0bdff0ef2fe90adbb06e2e7f094d504888b908cb30290b6cbbdad7beaa2a7c34aa694caf518e286eea718cddf97930fa2eba4e5058bceb6f70589c48cb10386fbede101b1db9acf0182a9a4cb3b9eb3c523c5b8c312cf859d08bb99d30589f5e501d8d1f701d7f9b1018595a32cb1e12c93d71ad1870c8dc908f0ad0484c302b5f501a2ab65e32f2bcf0ee10282001c029801d601000604b301ed6fa3098602a9a087bb86d5ff01d9fdf4b3eba5bb638ad7e9829cd53bb9cea5b4c4b31f91feabfd85ad0e93e7fcdbdfc308bf8b97d0d2f502eaaeb2c5c6a701e0f2bfa49bf101dfba889aace501dededddedd934afbbfe1b3fb4abe82de8ef72cfda6a0ebfd14b8fa8ef6f30eff8ce0a3ff06e8a8daa7d1048bb282fe970292948de0c97ccefacee74ae2c9c8f118f698c2fb18e1e0a9f70fafa0e9a1058fe0a38b058dd49ffd0389b9e1ed01b2ebdb83018393a0cf3bcec98123e2abe712de96f908c28ab7058e86a101da828b01d9a8fd018681c72cd5ed2c93d71ae6db0c97b508f7c90487e702b7f101a3af01ee0006029b01ed01001c029b01c70100050af301c102000ef36fa9098602aa9892e5ffada101dad5fcdbeebae563b2dbccd58f8b3bd1d0c7ccd5ed1f9ec8d6a288b30e99c3f8d5a6dd08c2c2aee6b0eb02ebc0e4f7baf901e1cdacfbd4ef01e094abb0cafb01dfb8dc82858d4b99e4a99ca54adc8ebaeea92d8fbc98dde314c19bae93ad0f8594889fa106eb898fb18f048d85bcb789029382eef2977d81a6e2b94b80e487ef1980a1ada518ebe0f3a90fb5bbcbbf0591e99995058fdca9e3038ad8dbf301b3b3fb9d0183c89ed13be6d3df23f0e5b912e5dfe708c5c2e905908ebf01dada9501da80e30186b7d92ce7f32c93d71af1c50c9cab08fb970489b902b8ef01a3f101f20006029801f301001c029801c0010005158b010ef96faf098602ab909e90f884c301dbae8583f1d08f63dadfb0a881c13be9d2e9e4e7a71fab9380c78bb90e9f9ff4ceedf708c5f9c5fc8ee102ecd397a9afcb01e2a89ad38ded01e0eecec6e99101e092daa5ad874bb888f184cf4afa9a97cddb2da1d290cfc914c9bccdafe70f8b9bb09ac306ede9c4bacd048ed8f5effb0293f1d083e57db3d2f68b4b9efec6ed198aaa97cf18f5e1bcdb0fbbd6addd0593f28f9f0591e4b3c9038bf7d5f901b3fc9bb70183fd9cd33bfedebd23ff9f8b12eda8d508c8fb9b059296dd01dbb29f01dad8c90186edeb2cf9f92c93d71afcaf0ca1a108fee5048b8b02b9ed01a4b365e32e2bcf0ef901f6001c029801b90100060298018b6fc1098602adf8c091e28aa901ddb69dfbfb908d64d2eadba0d8e33cb1d9d0ad9bd51fd0f1ffb694cb0eb0b3e8bbc3c508d09f8bbda8c302f08aaebf8dc101e4b8e3d9b8e701e2fdb889c3d301e2a0d58fa4f54c92f6c8bdcd4bd4bdadebf12dd893f8a4fb14e2a0ab85950f9db1a88ca906f68ae3d7870493d3a29ad10296bdf3b8cf7ecad7b1814bf9ce83e719a8c4d6cd1993e398f10fcea6d4b7059a8cf1bd0597fcd0fb038fd4c48b01b5d4fc8501859c96d93cc6fed724aacc811384839f08d3a4b10598afb701ddbabd01dcdffb018890a12db08b2c93d71b9ced0cb0830989cf04908102bce701a5f901ee00060298018b01001c029801a30100060298018d6fc3098602aea0c3f5b4fcdf01ddd3cbb3fc979b64e096d1e6fef53cb9dab18acc931fd58ae2ed95cd0eb2a7e78edba308d1b1bdef9d9502f0bb94cfdf8701e4d788a1a19101e39bc3e6a38501e2bed4c5dcf34c9d82e0b5db4bdec1a28bd72dde9ba0a09d14e580e08ed30f9fb3e08adf06f780a084f1049499e082f70296e2e993e97edbbbb7c74c83d6ee9119abf2a4db19978e86d70fd0afcac1059ae598eb0598d4d49d039089c28d01b5ed86e30185adebaf3ccf82a124afb4c71386c69908d4b797059987c101ddd7eb01dcfd9d0188a2a72db68d2c93d71ba0bb0cb1d5098ae90490c702bd9101a68f66b72e2bcf0f8d01f5001c029001a101000510b7010f9d6fd3098601dfbeb6f484d08b65caf68699b0853cf9e0b6f5d0831ff6d0fea59ddd0ec1c7dca8999308dac4d0fec2a502f3c1c5d4ebb701e6c9acdfe3e101e58ca1cc9e9501e4aecff99ce34cede49ff6cb4caee0c48a872e8ed5dffaad14fb8488dac30fafc79ffe8f06feac82f3c10498cdcec5a702998a96edb97fe1dbebf74cd49dc0e119c6df95cb19b1e4f5870fe0f6fb9105a0a7d3db059e94eead0393b1b29d01b7addcd30186bb90df3d8f9ef124d5f8f7139adde908ddcdc7059ec89101dfc2db01dee7ad0189b2d72de69d2c93d71bbdab0cbee50994b90494f702bfe101a7bf01e700060293019d01001c0293018f01010000108d02000f9f6fd5098601dfdbe4ac85d79965d8a1fcdfd6973d81e197d380c11ffae9e1dc9edf0ec3bbdafbb0f108dbd783b0b6f702f3f2abe5bcfd01e6e7d1a7cc8b01e5aaada8fdc701e4cccfafd4e14cf7f0b7eed94cb8e4b8a9ed2e94dd87f5cf14fde4bde4810fb1c9d7fcc506ffa1bfa1ab0499948cadcd0299af8cc8d37ff2bff2bd4cdea6ab8b19ca8ce3d919b58fe2ed0fe2fff19b05a0fffb89059eecf1cf0393e6b09f01b7c5e7b10186cce5b53d97a2bb24dae1bd139da0e308dee0ad059fa09b01dfe08901df84cf0189c4dd2dec9f2c93d71bc0f912def90995d30495bd02c08b01a7d566b72d2bcf0f9f01f7001b028c01108c020005028c01f502000fb56feb098666eb8594e4f9dd3dd9e9bfd695eb20a8faa7b9a9f50ed8b7cc8eb5fb08e8a1add5b9fd02f88b8f9cbdff01e9b4e3bdc7d901e7f5aea596ed01e796c986bccb4de6f6bf97f34da78fb787cf2ed7adbfc1c5159c8985ccab0fc7e4bfeb970789add799b9049f9bb4a8ef029cc59bb3f10181ab8cbabf4dcd87bcd919ef82bef319d9e79acf0ff9e2848905a8cbac8305a6b595c50398ad9ab502929fa8c901888f88e73defc9e9258fdfbf13b981a108ebaf8f05a6e98901e2a38301e1c6c5018b8b9f2eaeb52c93d71be8d312f69309a2f1049bbf02c3d901a9c701e30006028c01b501001c028c01f4010005028c01ef02000fbb6ff10986679388f8b7ec933df1ebe1eea7a520b5c4d1deacfb0ede93c887fd9508ebd8c4eb97f302f99dc1ceb2d101ea8fd19580d701e8cfd1bbb58301e7f0c7a9e4c54e859b87809d4dc59b93e7812ee9c3b7b3ab5a0007028501cdebe7e6b9078c8e8ca2f704a0eeede1e1029db3fcc5bf0181ddb8ce914deba1fbd719f98ba99d19e3e7e4810ffffce6a705aad4a28d05a8bd9fab0399cc94bb40000602850188c486e93e87d4c7259e999113c0ca8f08eee7c105a8f1a701e2fb8d01e29eab018bc1b12ec0bb2c93d71bf3bd12f69309a6bf049d9102c4d701aa8966e12c2bcf0fbb43001c028501ee010005028501e702000fc36ff909863e91eee4e3e99d20c6a7dfbab1830ee5e3c2d4dc8d08f0a28eb2eabb02fae0da90f8e901eb88e3b4a1ff01e9c880aeb2cb01e8e8c583c4bd4eadcbe6e0d54dedaae4e6992f81e0d7a0b3530007028501d5f5c7e091078fe3fdda9f04a388e582f9029ec7d3b2a70182a0c8e8a94e93c5a4ff1a86c1e1d519f1939b991088a0becf05adb5bfc505ab9dacb3039ba08cc302938fe29f01898ad9c13ea7e2ef25b1bba913cad5f708f3b2d905abd1cf01e3f0c501e393b3018c89c92ed8c32c93d71c81f512f69309aba7049fa902c5ff01aae101820006028501c301001c028501e6010005028501e102000fc96fff09863ea9f186fbfad720d2f289dfb4890eebbfbecea3a708f3d9a5c8c8b102fbf38cc2edbb01ebe3d18bdafd01eaa2a3c4d0e101e9c2c3a6ecb74ecbf0aec8ff4e8bb6c1c5cb2f93f6cf929953000701fe01dbfcefdbb30792c4b2e3dd04a4dc9ebbeb029fb6b4c3f50182d2f4fbfb4eb1dfe3fd1a90cacbff19fb93e4cb108ebba0ed05afbeb5cf05ada5b699039cbf86c940000701fe01bfd7c33ebfedcd25bff4fb13d29ee508f6eb8b05add9ed01e4c8cf01e3eb99018cbfdb2eeac92c93d71c8cdf12f69309aef504a0fb02c6fd01aba366e12b2bcf0fc942001c01fe01e0010200000fdd02000fcd7083098620dba3d0cdb68d0eefa7bbf4d2e308f5fe8aacb1d502fcd4d8e490c701eca09a9babd101eadebafe8fc501e9fec293dcb34ee088deb99b4e9fbeaa85972fa0859f88dd52000701f401e081dfd89f0794afabbfb104a5e99a8cb702a0809ffaa90182f4bd89874ec5f1b8d11a97a5e89b1a81e9c0971092cd8d8105b0ef84ab05aed5bcdd039da982cd40000701f401e380ef3ecff4e125c9c68713d7a4d908f990d705af8a8101e583ab01e4a5dd018ce3e72ef6cd2c93d71c93fb12f69309b1a904a28702c7d101abcf66e12a2bcf0fcd42001c01f401dc01020000000fcf708509860ef19bbac7eac108f790bcdea6a702fd85bef4e28d01ecbebee393fb01eafcc6daeef701ea9cc1ca94b14eea94f6b1a94ea9c29ea4fd2fa68cc783ff1fb9e9dcc7cf0fe28497d6d50795a4e7ed9b04a6afd7f4dd02a0a595d5c3018385a18fcd4ecffaa2fb1a9ad3b6a91a8594adfd1094d6838b05b1c7abd905afadbfff039dde80cf0294f2ec830189f4d5c53ed7f8ab25ceaecd13d9e7d308faa3bd05afe28b01e5a0d901e4c2ff018cf5ed2efccf2c93d71c97c912f69309b2c304a2cd02c7fb01abe566e1292bcf0fcf0ed70ed10ec50983038101e701a5694d372321150f0b07050301150fd9010101f700330101000100
      (by decide) ⟨940, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1861component_01Block13 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1861,1,true⟩,⟨1873,1,true⟩,⟨1877,1,false⟩],1879,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      28 3805 0x10e702000ed76f8b09860585d8f9bb9bf0b902a5bfda8fa3f8f701d79dd393ded09361eac8dab6d2fd3ad9c59cd3fecb1edfd582e8f9950dfcf88cf5c2db08b1aebaf9db9d02e5e4e8fdf3df01de8788c6b7f901dcd0fbc1b48d01dc94e487f5a94a82adc292d349c5d3eb91af2cb4cec1a4e51497f592858b0ee6efc0b6f706dda78681d90484e49d9acf028ed9899a917b85ca809f49e9dfccf918cdf599d318b9de84af0f96b5e0a90587bccae305868bfc870384bdf9d501b0cada9b0181bfa8c73aee9e8923a8c59f12bff3c108b4a8ef0585e5a901d7a1e301d6e7870184bb852c93d72c8dd51abf810c85af08eaab0481e502b4a301a1bd01fb000602a001d701001c02a001e601000606d601e16f950986058990e784beeb8f02a787d1df90f6c101d8b0a2ac94f98562ad9b9fdafceb3b81c3c69cfe8d1ef4ce86a7c8930e86badffadafd08b789d396b6cb02e7d8c6b2929901df9eaadcdfcf01dde7a1d1a4db01ddaae1988d9f4ab4e3c9cac549f7e0c5e1c92cd2eef8f9c314a5d5ababcd0ef0faa8a8c106e1f1e3e3ef0487c4a2a2a9029091bccef77bd9b2e9d94a9c84f2cf18ded6fbc518cab286c90fa0e0fa9f058af5d3b50589c48cb10386c6cbd301b1c2ffbd018297c3f13b96aabf23c0ccd912ccc0c708ba868905899d9f01d8b4b501d7f9b1018595a32cb1e12c8dd51ad1870c8dc908f0ad0484c302b5f501a2ab65e32f2bcf0ee101fd001c029b01d901000506ce01cb02000eed6fa1098602a8f7c7d8c6f3cd01d9e09afcd690c162fd97f2ecfbef3bb1c1c4f4caa91f8ddfa48ca6f70e91f190b491d908bdf789ec8acf02e9fd83a483c501e0d3edaadc8301df9bcfb1929f01dededddedd934af1a4b8f4814ab3efe5dbb52cf795eef8e714b695c9d9e90efd87a4fdcd06e7b1edf3a3048aeadbc5950291eee0db8b7cbdfdb5854ad8b1d38318f2e5f18118deb0bcb50fad94e693058f86f7b1058dd49ffd03898494b701b2d3ac99018381b1bd3bc6b9b323ddbc8512dbd09b08c0f5f5058dad9301d9e4b101d9a8fd018681c72cd5ed2c8dd51ae6db0c97b508f7c90487e702b7f101a3af01f20006029b01ed01001c029b01ca0102000010c302000ef36fa7098602a9efc2d5a1f29301dab897a4f6dc9f63a5969cb5fbb13bc9c0c4a0b0b71f9aa7f2fed6a90e97cca8d0ed8708c1ade596f4d102eb8fa1dcfc9b01e1aeced1da9d01dff5e6a1898101dfb8dc82858d4b8fc4f0c8df4ad1f7b5d8ab2d89a9a9f8b914beb5d8f0f70f838de3a89306ea91f2fafd048cbdf896cb0292ddb2e1957cf0a2dadb4af6c8839d18fcedabdf18e8afd7ab0fb3aedc8d05918fc9af058fdca9e3038aa2f8e901b39bc2c70183b6a8a33bdec0ed23ebf3db12e3988508c4adeb058fb58d01dabcaf01da80e30186b7d92ce7f32c8dd51af1c50c9cab08fb970489b902b8ef01a3f101f80006029801f301001c029801c201000504b3010ef96fad098602aae7bdd1fcf0d901db9093cd97a7fd63cd94c5fefaf33be1bfc3cc96c51fa6f0c1f185db0e9da7c0edc8b508c4e4c0c1ded302eca1c095f4f101e289aff8d8b701e0cffd90ffe301e092daa5ad874bade5a89dbd4aefff85d5a12d9bbce4f88b14c6d5e888850f8994a1d2d906ecf1f882d7048e9194e8810293cc84e79f7da2c880b14b94deb3b71986f4e6bd18f2aef2a10fb9c8d2870593989bad0591e4b3c9038bc1dd9b01b3e3d8f50183eb9f893bf6c8a723faabb112eadfef08c7e5e10591bd8701db94ad01dad8c90186edeb2cf9f92c8dd51afcaf0ca1a108fee5048b8b02b9ed01a4b365e32e2bcf0ef901f6001c029b01bb0101000010a702000f8b6fbf098602adcfaec88decab01dd9888c5f98b9764c58fc2d9f9b93ca9bcc1cfc8ef1fcccaaec893f10eaeb989c3dabf08cf88d2c29cd902efd89bc0def301e499d3edd38501e2dec1e0e48901e2a0d58fa4f54c88c6cf9bd74bca95f5cc832dd1f795f78114dfb695cdaf0f9ba7dcd2ab06f5928799e504938aeadca3029697faf9bd7eb9b7f1b34befa1c48519a58b96d71990acc3830fcc96b3f50599b291a70597fcd0fb038f9e8ab101b5bc9bff01858a83bb3cbeded524a5d2b31381b7ad08d28dc30597d4f501dd9ca701dcdffb018890a12db08b2c8dd51b9ced0cb0830989cf04908102bce701a5f901f800060298018b01001c029801a601000512d3010f8d6fc1098602adf7acf1d6ebed01ddb5b1fe83f9e164d2b9d0c7cecf3cb1bc96de95c91fd0e2c8eea3d70eb0ace6f7f8f908d09af0fb95af02f088fafeb1e501e4b7f4a5a7e301e2fcc9b0e0ff01e2bed4c5dcf34c92d1b78da14bd498baf5d52dd7fdd4a1c714e2969ad5890f9da9f1b5ed06f687b3c7830493d19ef7b50296bcebd0eb7eca99d3a54bf9a8fee319a8b8aaa11993d6f6d50fce9f85f3059a8aacd10598d4d49d038fd3819701b5d4a3b901859bd5dd3cc6e19324aabaa51383f9fb08d3a0950598acf301ddb9d101dcfd9d0188a2a72db68d2c8dd51ba0bb0cb1d5098ae90490c702bd9101a68f66b72e2bcf0f8d01f6001c029001a30100060290019d6fd1098601df9ffdbedaeeb165bd8abfb4f7ff3cf1b9bfd2fb991ff2a49b9fa2870ebfcad299ecc908d9ace4c2dadf02f38ef6ebc8f501e6a9f7e2cdd301e4ed86b0c8af01e4aecff99ce34ce3a7f699f14ca4ace5c2e52e88b1c6f5f714f896c392d90fadbb97d1fd06fdb296b0f3049884c0d0c50298e3f18bdb7fd0a7e2b54cc9e4d4d319c3a1c6f119aeaa93e50fdee495e3059fcc87a1059e94eead0392fab7c701b794df890186a8e7ed3d86f58324d0f9b513988eeb08dcb5a5059dece301dfa4a101dee7ad0189b2d72de69d2c8dd51bbdab0cbee50994b90494f702bfe101a7bf01e600060290019d01001c029001910100060290019f6fd3098601dfbda6f6e5dcfb65cab4cda2cd953cf9b994e1c7f31ff6bcb5c5b1ed0ec1beafce8b8308dabf82fbd3b502f3bfd6a99be701e6c8989aa2b101e58b8e80c5a501e4cccfafd4e14cedb2de8bbb4caeafaaecb72e8eb885a0bd14faf6c89ab30fafbdacb5bf06fea7c2de910498caf4ebd7029988e1e3897fe189c4a74cd3ec8fb119c6cedabb19b1d4c7b70fe0ece7e105a0a4a2cb059eecf1cf0393afaead01b7ace6c30186baba8f3d8ef7c124d5e1a7139ad1b908ddc7f7059ec4e101dfc1cb01df84cf0189c4dd2dec9f2c8dd51bc0f912def90995d30495bd02c08b01a7d566b72d2bcf0f9f01ed001b028901108f01010000000fb56fe9098666dd83e5d8f6873dd1b5bd8293d120a4c6d6e8dfcf0ed6b7b38cda8108e787d1ee82e702f7d7f0cfabcd01e994fcfec6bb01e7d5e1f0a3b701e796c986bccb4ddca9d4ece94d9ccba5b6bd2ed0ffb2f4bf159996ffef910fc5d590fc950788b2aacfdb049ed1b3969d029c9eb9a483018199bcf98d4dc2be95bb19ebbfb1e919d6a6ffbd0ff7cbedcb05a7eecf9905a6b595c50397f5c98f02929fa8c90187fcc3853de792eb258ad88d13b6ae9308ea94fd05a68ccb01e2849901e1c6c5018b8b9f2eaeb52c8dd51be8d312f3c909a2f1049bbf02c3d901a9c701e70006028c01b501001c028c01f7010100000ff102000fbb6fef09866785828fa1f5c93de9b4bcadf9df20b18fa5db8f810edc92cba9b5af08eabead98ece902f8ea8f88a4a301e9efdea5c4d501e8aff8e09a9901e7f0c7a9e4c54dfaca8cc1c74dbad2f5b3b32ee392edf491600007028501cbdbcfa6db078b92afd7b504a0a4cfe7d3029d8d8baa8d0181cbe29ee34de0d4c5d519f5c6ecc719e0a69ab30ffde5e3c505a9f7a19705a8bd9fab039994adc1400007028501b1b9eb3dff9aa525998fe313bdf5fd08edccf305a894c501e2dc9701e29eab018bc1b12ec0bb2c8dd51bf3bd12f3c909a6bf049d9102c4d701aa8966d32c2bcf0fbb42001c028501f0010005028501e902000fc36ff709863e89b390e8acc720c1f08ef3ce990ee3e1c0faaf9708ef87a6fccfc102faad8cfeefeb01eae8e08497cd01e9a897a08df101e8e8c583c4bd4ea2f5ac87ef4de2dd8ad9fb2efbace79ea9530007028501d3e4a2b4e3078ee7e18cad04a2bea0d49b029ea0ce87c501828ee9a6ab4e88f2b0cd1a82fbbaef19edcfe8fb108688abbd05acd88ebf05ab9dacb3039ae888d90292eaa4ad0188f882f33e9fa49d25acafab13c880b508f297bb05aaf4bd01e3d1bf01e393b3018c89c92ed8c32c8dd51c81f512f3c909aba7049fa902c5ff01aae101820006028501c301001c028501e8010005028501e302000fc96ffd09863ea1b2909492d520ceb8dde5fdcb0ee9bcd9978ac508f2be82a7b9c302fbbfabb7e8c101ebc3c1ab95e701ea82ae9084d301e9c2c3a6ecb74ec195e3dccd4e80e4dad6f12f8dc0a29dfb53000701fe01d9eae0dfa90791c7e6948704a491bda5d1029f8fa08dcf0182c18ecc814ea788e0e71a8d82f5cd19f7cf83f1108ca2a1b705aee0e0bd05ada5b699039c86ed8b40000701fe01acf9d93eb7abd725bae78113cfc89f08f5cfb105acfcb701e4a9bd01e3eb99018cbfdb2eeac92c8dd51c8cdf12f3c909aef504a0fb02c6fd01aba366d32b2bcf0fc942001c01fe01e201000501fe01df02000fcd7081098620d6e992b29d970eeda493ffc7b908f4e2bf99aaef02fca0eab38ea501ec80829abfa301eabebdaffebf01e9fec293dcb34ed5abb3bfe14e94e9e5aa952f99cd9ef3874c000701fe01ddef8aa6ad0793b2beeec304a59ea5dbf5029fd981bcab0182e2d28fe54ebb97d6a31a93dd9ce119fea3eb951090b3c5b305b091979105aed5bcdd039cf0dad740000701fe01d09e9d3ec7b0d325c4b6e513d4cdbb08f7f4d505aeacb301e4e49101e4a5dd018ce3e72ef6cd2c8dd51c93fb12f3c909b1a904a28702c7d101abcf3b000601fe01cd01001c01fe01de010200000fdd02000fcf7083098620db81acd8acfd0eef97f1b3e5f308f5f4ddd2a3c502fcd1c9f0e19701ec9ea2d2948101eadcc4fffbb501ea9cc1ca94b14edfb69bb1ab4e9eecaad3e72f9fd3dd9dcd1fb5c59df6bd0fdff19f89ef0794a7eb9be104a5e4d9f787029ffdf293d90182f3b3f1d74ec59f91811a978ab0ab1a81ce9ee71092bc97b105b0e9b2bb05afadbfff039da5d1bd0294cd8f990189e1f0bf3ecfb39125c99ed713d7908908f987a705af84b101e581bb01e4c2ff018cf5ed2efccf2c8dd51c97c912f3c909b2c304a2cd02c7fb01abe566d32a2bcf0fcf0ed50ed10ec50983038101e701a5694d372321150f0b07050301150fdc0102028100350101000100
      (by decide) ⟨939, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1861component_01Block14 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1861,1,true⟩,⟨1873,1,false⟩],1875,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1861component_01Block13 (.cons fangEightIntervalAt1861component_01Block12 (.cons fangEightIntervalAt1861component_01Block11 (.nil))))
      29 2797 0xeed6fad098602aaeac6a7c5c1f901db92b3c7d58e9d63ce97b7ecc0d33be28e87f4a6e51fa799d3b0ddbb0e9dba9aa1e4d508c4efdcc7bcb302eca59eed949101e28bd983db9701e0d2a4a8b1c301dededddedd934baec8abf3dd4af0e1b890c12d9bf89aabeb14c6f0e988a50f89a888e3f906ecfaf8adb7048e96c89ba10293ceeefbff7da3eccfd14b95c19697198795dcdd18f2cfcdc10fb9dcf8e705939efdcd058dd49ffd038bc5e4fb01b3e5c5950183eccca93bf7978723fadad112eaf8cf08c7f1810591c3e701db96cd01d9a8fd018681c72cd5ed2cb1e11ae6db0c97b508f7c90487e702b7f101a3af01f00006029801ed01001c029801bb01000506c3010ef36fb3098602abe3a3b9d2d4e701dbeaf7eec593c363f6b6bdf0f1cd3bfaa0d8aa90fb1fb3ecc6d382e50ea39a88ebc78b08c8a99ef3dded02edb8b4fbf4cf01e2e784cdba8901e1ad84fe94dd01dfb8dc82858d4bcd81c4be834b8f81d4dc9f2dae9ac2d8b514cf97d8bfbb0f8fb3c0f2e706efdd9dbfe9048feb91d9bf0294be9bc7a17dd6bb898f4bb3f09f891991a5b58318fcd6ff9f0fbffbf8b90595a9a893058fdca9e3038ce5cba501b4ae96cb0184a1eeb73c8fb29924899e8f12f2c6d108cbabdf0593cdb901dbef9301da80e30186b7d92ce7f32cb1e11af1c50c9cab08fb970489b902b8ef01a3f101ef0006029b01f301001c029b01b30101000010ad02000ef96fb9098602acdc80cbdfe7d501dcc3bc95b598e9649ed5c3f5a2c73c92b3a8dffb911fc0bfb9f5a88f0ea8f9f7b5a9c108cbe2e19fffa702eecbcb8ad58d01e3c2b09798fb01e287e5d3f7f701e092daa5ad874bebbadd88a94bada1f1a7fd2dc0bceb84ff14d7bec7f6d10f95bef981d506f2bfc2d29b0491bfdb97dd0295adc892c37e8989c2cd4bd29fa7fb199bb58da91986deb0fd0fc69af88b0597b3d2d90591e4b3c9038e85b1cf01b4f6e8810184d790c53ca7cdab2497e1cd12fa94d308cee6bd0595d78b01dcc7d901dad8c90186edeb2cf9f92cb1e11afcaf0ca1a108fee5048b8b02b9ed01a4b365e32e2bcf0ef901ff001c029001ac01020000000f8b6fcb098601decd898a85a8db6597b2d682b5b53cdaeb9a81b9d31fe6b893dc988d0eba99c392d0e308d68fa8a4e3d502f2858db6f6c701e5d4b2f4b5d101e49887d5a1c501e2a0d58fa4f54cc6e6a6e79b4c8882c78b972df7a3e48add14f0b3969c930fa7e1a1ae9f06fae6b289b10496bdb7d2b70297fbcdf4a97fa0f4ef874cadacc2d119b9e4969b19a4f4c6970fd8f7f781059dd2d2ab0597fcd0fb0391e4e4cd01b6d0dca30185f6f6ef3cf09ee124c3ac871390fed908d996d7059bf48101ded1ab01dcdffb018890a12db08b2cb1e11b9ced0cb0830989cf04908102bce701a5f901ed00060290018b01001c029001970100060290018d6fcd098601deeacac1d5aabd65a4e7d883f0b33ce2f1b4e8dd851fead3e4e7cf9b0ebc8ee880c6f508d7a2beb3c49302f2b694e6c1b101e5f2ec8cfff701e4b6a7f1eda301e2bed4c5dcf34cd0f9aefffd4c928da5f9e12dfdaf9c99cb14f395bbaec50fa9e589b39906fbdcbeba97049784a5bcc10298a0dce2df7fb1e4acf14cb7bc9af719bd9488fd19a8a1d6e10fdb82a1c7059eabb5ed0598d4d49d03929a86db01b6e8f7b5018688d7c93cf8a7e724c897f11393c3af08daaaa1059cccc701deeeed01dcfd9d0188a2a72db68d2cb1e11ba0bb0cb1d5098ae90490c702bd9101a68f01e600060291018d01001c029101950100060291019d6fdd098601e0d6d5fed5b8cd66908fe88fc8a33da3a38ba2f895208cb0edc3888b0ecbb98eeff88508e0bbefa9c88302f5becfe3988101e7e6b5d1d2a701e6a8a9d6cb9301e4aecff99ce34da291f0c68d4ce2e39ceeb12eae8add90bb1589a7e4c1d50fba83c9dae907838da1c0c7049bbb948d91029ac9d3d68f0180b8e09bc14d88b9dda719d8939f8d19c38adbb10febd4f5f705a3f1d1fd059e94eead0395c497cb01b8aad0c5018796dd993db8f09724eef6c113a7e8df08e3c6f105a290f701e0dafd01dee7ad0189b2d72de69d2cb1e11bbdab0cbee50994b90494f702bfe101a7bf01e700060291019d01001c029101830100060291019f6fdf098601e0f497b6a5baaf669dc4ea9183a13daba9a68a9bc72090ccbecebf990ecdaeb3ddee9708e1cf85b8a8c102f5efd792e2eb01e884eeea9ccd01e6c6c9f396f101e4cccfafd4e14daca4f8deef4cecedfbdcfb2eb496959fa9158c8a89d4870fbc87b1dfe3078483adf1ad049c8281f79b029aeee2c4c50180c9cfd9ab4d92c9b5cd19dbc391ef19c6b7ebfb0feddfa0bd05a4cab5bf059eecf1cf0395f9b9d901b8c2ebd70187a8bdf33dc0f99d24f3e2ab13aaadb508e4dabb05a2e9bd01e0f8bf01df84cf0189c4dd2dec9f2cb1e11bc0f912def90995d30495bd02c08b01a7d566b72d2bcf0f9f01ee001b0289011081020006028901b56ff5098667b18c80a18c8b3e83edccfaa0ed20befcbacc9db30ee2b8c99781dd08eea1f8dacdeb02fa8ba89e99f901ead3e3f8cdef01e993acadd7fb01e796c986bccb4e9bf6d2efa54ddbe48f9da92ef793fec2e315aac3a29ead0fd2b1aa96a1078e96b68a8f04a28dba8689029e878683970182839a81b94e81f680ef1a80d280a519eba8a2a91084d0f4bf05ac9afc9505a6b595c5039ac3b0f302929fa8c90188ebe5d13e99dcdf25a984b913c6a0e708f1b1e905aab7bf01e3bd9501e1c6c5018b8b9f2eaeb52cb1e11be8d312eeb509a2f1049bbf02c3d901a9c766b72c2bcf0fb501e6001c028201e901010000000fbb6ffb09863e9c809db08b8320cbcfadeec2dd0ee898b7e0e49308f1dbbb86efa502fb9ebeacfab701ebaf8fc2ace101e9ee8d83bb9501e7f0c7a9e4c54ebaafebb9cb4dfa84abe9872f89b6a6efad560007028501d8bce2a58f0790f8db9cc104a3e283c4a7029ef6b2ceb90182b5e8baf74ea0a589e11a8ae1d8cb19f5afd487108aeff49105aea5a6db05a8bd9fab039be3979d400007028501a187df3eb1f7f125b7c7f713cdeee908f4ecc705acc19101e495db01e29eab018bc1b12ec0bb2cb1e11bf3bd12eeb509a6bf049d9102c4d701aa893b0006028501bb01001c028501e3010100000fdb02000fc3708309863ebc9988cd98cb20dcbdf29c9f950eefedcb98bcdb08f6a893c1f19d02fce2dbeba5df01eca8f4a4d5f901eae78df5ea8d01e8e8c583c4bd4ee2fc8c9cd34ea2afa7a3af2fa1e487aae559000701f701e0cc82b8f70794d18cdfd904a5fdbaeccf02a08aee88910182f9a6b29f4ec8e3eaf91a98a1a3d31a82e496af1093999ea905b188b4e305ab9dacb3039db89fd50294cb97d90189e88ac73ed29c8925caf79f13d881c108f9baef05afa3a901e58be301e393b3018c89c92ed8c32cb1e11c81f513838509aba7049fa902c5ff01aae166b72b2bcf0fc30189001c01f701da01000501f701d502000fc9708909860ef5cdb9e29f9108f9e1d5ee92d702fdf5f1fa869d01ed849feeb4eb01ebc1eecbcda701e9c2c3a6ecb74f81b5a4e6f94ec0cfc3ef8d2fb486afd7af1fcfa095dda90fe6d7bac7e50797b3b1f28b04a7d284aaed02a0fa9ad3b30183abf4ebdd4ee792f3eb1aa2b0fbf91a8cebc88d1099b89dfb05b392dfa905ada5b699039ed885ff0296afbc95018a9dacd53eeab79b25d9badd13dfcfc308fcf5cd05b1acfb01e5e4a901e3eb99018cbfdb2eeac92cb1e11c8cdf13838509aef504a0fb02c6fd01aba366b7292bcf0fc90ee10ed10ec50983038101e701a5694d372321150f0b07050301150fd4010200000fd1022d080402020201201d032d0804028600060101011f01140a010e080407011e05020e00370101000100
      (by decide) ⟨937, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1861component_01Block15 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1861,1,true⟩,⟨1871,1,true⟩],1909,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      14 2872 0xf8b6fe1098601e198a2a0d9dffd66adf8a691c2f33db594fda48ec52095e0a99f8ddb0ecfdaaa82c0b508e382ffcea6d302f6abd59a8cf101e8aa8c8c80b701e78b93be9cbd01e281dee6c5ab4db8d9aed5bd4d83dbea89bf2ebbcf9c808b158fbba480850fbec589aad9078593e1aad7049cd8d48081029b9c93cf9f0180dea098b14d9ef9dbb719dfd39ebd19ce84ccbf0ff2bafd9905a693d4b30597a1f0e50396f2998501b8f9dceb0187d0ddd73dd39ef924fedfaf13b08db108e7a8ff05a4b29901e1bbb301dcc1e5018890a12db08b2cf9f91b9ced0cb0830989cf04908102bce701a5f901e900060291018b01001c029101fd01010300060acd01e3098601e1b68fccc6beab66bbc1a2e5ede53dbda794f0a8a3209a829d9cadbd0ed1d2bbe9fdb308e497f0d9988502f6dda5c8b2d701e8c8f2cafec101e7a9e4f485eb4300070acd014dc2fbc3d4eb4d8df6fc81f92ec1e3dbe68d1592a1d8a2e30fc0cbf3f7af07868b9db6a1049da0aba0c7029bc1d9da990180efa8e3974da998bbc119e38893eb19d1b796f90ff4c8d8ef05a6edc8a54f00060acd0197a891e301b9929fad0187e2dba13ddbb58f2583d38913b2d69708e8beb905a58bef01e1d9a526000b0acd012cf9f90300190acd011c029401fb01000504a501eb02000f9d6ff3098601e3a4faabacb19b67a8898888c4f53dfeb8d1d1f69320bc91bd86abcd0ee193caa5e5a308edbef9b0a39502f9eaa8bae18701eabfa6c2ef9101e99ef0a2d0db4900080ac501958cebcfdb4ddfd08bc5c92ef387da969d15a8d4fab8d30fd182c8dcdf078dc6fe92f104a1dde5a4f7029dee8ab1e90181f7edb9c74dfb8ebc9119feafbedb19eccbeac91085b6b69f05acbce7b54e00060ac5019ad7d7d304000602910188f2c7f13e9ce6bf25aaf0d913c79cc708f1ea8905aad99f01e3c8b51c000b0ac5012cf9f90300120ac501060291019d01001c029101ea0100070f8e010606a801c2e7d7998fc967b5d284dcefe73e86cae99e8ff120c0b3b183cbaf0ee38bdc8da2a108eed3eabb94c702fa9bf8e986ed01eade8d81ed9b01e9bdc1d8ba893e00080ac0019faf80cf894de9eb9dbe832ef99c99fc9f15abbbaedbb10fd389b3a9b5078ebeba9ebb04a2a5bcc5bd029e93d0bce3018288f684ad4e85ad9c9b1a81e4b48919effeb5831087c491f505ad96dba74e00060ac0019b8dd0b104000706a80184c5bb3ea4fcd525afe4b313c9e5ad08f2ffc305abb2f501e3e6a71b000b0ac0012cf9f90300120ac0010606a8019f0ef903002006a801d102000fb5708b09863ee092ece4aafb20efa8ace5a8e50ef8b59fffc18b08fbb9c6b2f3ed02febdece6a6cf01edb0f4b6d88901ec8ec1a8c18301e6f6fcd1c9954f90a6e7c8834eda95e2eb812fbcfdd7deb515caa1edd9bb0fe9d4c7f4e70798e0cf9de904a8b9fcabbf02a1b0d3b5a10183c4d4bb8f4ef5ffbd891aa7aabf831a95aae881109edb82a705b4f3d68d05a5d8b8db039fdf80bb019a000706af01caaae93efef0c725e5dd9113e6868f08ffebc105b38da701e6af8d01e1a7db018b8b9f2eaeb52cf9f91be8d312ebeb09a2f1049bbf02c3d901a9c73b00060f8901b501001c01fe01d001000506af01cb02000fbb7091098620fc8e88dd888b0efe9dd5b5f88508fef899d3c88302ffd2ddf1988101ee8da7f3d2a701eceab5c9fd8d01e7d0eecec9db4faf8da6c68d4ef8e798d4af2fcfbb9790bb1ffea5ebae9f0fefe987dae9079bc783c0c704aa91828d9102a2a1a5d68f0183f7ee9bc14f94dbdda71ab1c99f8d1a9fc2c7af10a58495a905b781b1e305a7e09eb503a180ead502988cfeb1018b80a3c73f97b38925f4b89f13ede0c10983abef05b59aa901e788e301e1ffb5018bc1b12ec0bb2cf9f91bf3bd12ebeb09a6bf049d9102c4d701aa8966a92a2bcf0fbb0ef901de001a02a501ca010203000901010f06d9018d6ff5098601e3c5cf9f8d91e167b6f5bcd7b6cf3e87acf19aedc920c0e6dfefcbd70ee3a388d5d0f908eee1ebccfdaf02faa0cec4a9e501eae0fffcefe301e9c0b2d5d8a101e29fda909aed4ea0aad4a5a14deae69cc88b2ef9e6b2c9c715abdd8bad890fd3a290eded078ec9d98f8304a2ac9befb5029e9794d8eb01828ac3cba54e86a8c6e31a828dc2a119f0a7a78b1087ddc2ad05ad9f968f0597f9e883039b92da8901a50006028c0189869e833ea5df8d25b09fbb13ca84a508f38dcb05abbbad01e3e98f01dcdf830188a2a72db68d2db08b1ba0bb0cb1d5098ae90490c702bd9101a68f66a92d2bcf0f8d43001c028c01e7010100000fd707000504c90185098668a4c081f5dfff3ec98ce7c6d39920e39f8bc9ca870ef2f6edfec4c908f8948ee5c2df02fdb1afccc0f501ecd9dcd795d301ebb7e59bd4f13b000804c901f39ef2b1f14ebda1dec6fb2fabc5de9df715c2abaaead90fe3ecca89fd07968eb8f8f304a6ef88c8c502a0c6af93db018394acdab54ed9819cd31a9dd5def11a8bdcd5fb1098dfc6bd05b2f597bf4e000704c901c6a7d9030007028c0197b7f33ee7df9d25d7ecab13dee3b508fcc4bb05b18fbd01e5dabf1b000c04c901b08b02001904c9011c028c01d6010203000702bd019f01000602bd0199aac9c5953ed1a8e6ac8ff320e7c69184e9ed0ef4f1aad3d38308f9aab398cbb502fde3bbddc3e701ecf8e8a2bab101ebd6dbc4b4bb36000704c6014efdcdb693bb4ec7c996e6e92fb1e1d3d8bd15c5958ee2b30fe5f5f19dbf07978784f69104a7b7b693d702a0eca2bb890183a5c9eca74ee3aca7b11aa18ee2bb1a8f93abe9109aefe6ff05b3cff7d54f000604c6019efce1b304000802bd01cb913eefff9f25dce5f913e1afa708fddba905b1e9ff01e5f8d51a000c04c601b08b02001a04c6018b01001f02bd010fbd02030201020301030101011a071d0219070178250307191d0311101a050fbb020323000501010a049c01d502000f9d7087098668b2a9d6c8ffb93ed1b2cdc5b2ef20e7cba2c2e9f10ef4f3d5c1a4bf08f9abe6c0e2d902fde3f7c0a0f301ecf98daee18501ebd780b7aad701e48fb4ddc6fd4efdd9e4f5d74ec7d5bd8e9d2fb1e989ad8115c598beb7af0fe5f8ade4ab07978894e7e504a7b88cbea302a0eccfd7bd0183a5deb3b34ee3b8d2851aa192f0d71a8f97b79d109af2abeb05b3d0e3f9059db9a1f3039efda2af01a10007028901a9e0e53ef0898b25dcebed13e1b2b308fddcdd05b1eaeb01e5f8f901dec8f30189b2d72de69d2db68d1bbdab0cbee50994b90494f702bfe101a7bf3b00060289019d01001c028901d40102030006028f0189098668c084e7d5ced33ed9cfd7e6c8e520ebf2f184fbbb0ef6eeb3b0e6d508fac29eea8ab302fe968aa3ae9101ed989d89d19701ebf5faececdd3b00080288018889d8c5dd4ed1fea4a49f2fb885e8a9eb15c882d2aaa50fe881f88df9079880f0e3b704a880c3d5a102a192c881ff0183b6fde9d14eede58c971aa4ccaedd1a92cec79f109d82f0b905b4abd0934e00060288019fb3e3a50400060288018abbf6b73ef8aa9925e1e68f13e3fed108fef3df05b2c5b901e697931c000c028801b68d0200140288012c0100050288018d01001a028801d101000b0288010f9f709909863f9c86e3ba8ff5218ed8f18688ab0f86d6f99a83e5098480fbf682a30381aafed280e101ef93c3c387c701edeff5b0aeed01e4adb0879cbf4fdbebebd7ed4fa5a7908fcf2feaa78db4db15deeeeee9b50ff8e2af91c9079fcfcfcde704acc9afe1f102a3c4f4b9af0184c29dd4a14fc1abb2c71ac0b990ed1aaea8a2cf10ae9bbc8905ba899483059e91999103a2ebf2b50291f9ead7018bced0e73fbb81e92689e7bf13f8f9a10988b78f05b8a18901e88b8301dee6910189c4dd2dec9f2de69d1bc0f912def90995d30495bd02c08b01a7d566a92b2bcf0f9f0f9d0ecf0ec50983038101e701a5694d372321150f0b07050301150fc1010101ff00110101000100
      (by decide) ⟨954, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1861component_01Block16 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1861,1,true⟩,⟨1871,1,true⟩],1891,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1861component_01Block15 (.nil))
      20 3818 0xef36fbd098602adade6aee79aa501dcffba8098bdf964b9f7baa2b3b73ca2e1a2fb85a11fc988a4ccd1ff0eacecbf9799d108ce8df2dadc9702efafa69e9edd01e480a1b6f0ab01e2e4a3dba0b901df9a96f2c3934c808b92a5b94bcc8bf3e0932dcced8afcef14dd8ed6b8e10f99cf83d4a506f4afc7bdcb0492cfde8bad0295f980c2f37eabaee49d4be6e8efab19a2a2fab91990fea7930fccc994e50599c386f7058f82d9fd038fa89de101b5c0eacf01858db4cb3cc0a3c524a6c8c31381f59d08d2a9d30597e5e501dda1f701d9e2fd0186b7d92ce7f32cd5ed1af1c50c9cab08fb970489b902b8ef01a3f101f00006029b01f301001c029b01a7010005139801a102000ef96fc3098602aea79588e1becf01ddd8ba8efad8cb64e2b1d8a0bfc53cbb849bad8cc31fd5e3ddc8b19d0eb2d09ef2add308d1c9dfab81e502f0c39fe3d5f701e4dc8adb9da101e3bfce96f08b51000810fd019ed8f3df8b4beac4dcfad92ddf9bdf85ed14e5bb93f7830f9fdecaaccf06f793dbfd810494a5b797e70296e8f8aaf97ede9fb6b74c85acbaa119acb9be8b199b8defd90fd2ed9e8f059bcf8a854d000610fd0190c9868301b689f78d0185c382813cd8d2af24b597e91389c9b708d5e7990599f18f01ddfb8526000c10fd01d5ed02001910fd011c029001a00100060acf018b6fd5098601dfe3babba1a8c165dbe0b29ae3ef3d83ed84c3a2a91ffbf688bbcef70ec3fbbe83e9d908dbfda59bf2cf02f3ff8cb3fbc501e6efc6c8a48301e5d1cdc9df814500071180014cfac2988c814cc5ef98caab2e96a7dba0e714fec0ccb1e90fb28d9eb5cd06ffc099bba30499a6c2bd950299b8dfe38b7ff6f1ad854ce0f79b8319cafd898119b9bcc9ab0fe5d9ba8d05a1f393af4e000611810194abbee901b7e59cc70186e3eaa33da1deed24e185db13a0c68508e09feb05a0938d01e086af26000c118101d5ed0200191181011c0291018b0100060291018d6fd7098601e0818feaecdc8765e99ebc9a92c93d8bf8d7a9a4df208094c68fc4810ec5f288ccf0af08dd919ee1a9e902f4b0b4f5e3a301e78e94a9ddd501e5f086b2f9c745000811840184dc8df4c74cd08290fded2e9cb7a1f9911581a4e0f19f0fb492b5fddb0780b6f5d0b50499ede096d30299de87db8d018087ec9de34ceb8dded519ceaf9fc719bcecb6ed0fe7e5bd9b05a2ccbf894e000611840194e18c9f01b7fdcbb10186f5d9b53da9eebb24e5f5bd13a38ce308e1b4ad05a0ec9b01e0a48926000c118401d5ed02001a118401ed01001a0cdc01890100060291019d6fe7098601e1eebae7c7f8b766d58f8c9588993dccd5edd9b88f20a288b3aeecd10ed5a6dd95a5df08e6b0eb8ce3b902f7baf984a19301e98382b5aae501e7e3ccfccdf7450008118701d6abbcb8f74da199d499fd2ecdb3d7bbe11597c684eccf0fc4bbf2becb0787ecd6f9c5049ea7cde2c3029c88c79b9d01818fc3a3d34dbcc1fbe519e9c0d3f719d7eba2fd0ff8c5d68b05a8979cd94e0006118701988df7cf04000702910184d2c53deaebab258cf3cd13b7c2d308ead8bd05a6b58b01e291d91b000c118701d5ed0200191187011c029101f7010006069f019f6fe9098601e28c909793abfd66e2cd9694b6f33dd4e1c0bfbac520a6a6f182e1db0ed79da7deacb508e7c4e4d29ad302f7eca1c688f101e9a1d096e4b701e88285e5e8bd450008118a01e0c5b2a1bd4dabaccccdbf2ed3c39e948b159aaa99ac850fc6c18a86d90788e3b38ed7049eeeebbc81029cadef939f0181a0be94b14dc6d8bfb719ecf2eabd19db9b90bf0ffad1d99905a8f0c8b34e0006118a0198c3c5850400070ef60196c1d73df2faf92591e3af13ba89b108ebecff05a78e9901e2afb31b000c118a01d5ed020019118a011c028c01f5010100000fdf02000fb56fff098667f6f8848db8d13eade1cfa1d59720d4f6979de9c90eecb5dc81f5e708f4a09dcdf9f102fc8adf99fdfb01ebf2a7c6debd01ead0f6eb8cbf470008118001d0e2c29fbf4e9afcf984952f96eea7dfd915b8f7fae5d70fdcfa8d9ff30792fda8f79d04a4feb294ab029fc8a6bbb50182db85ecbb4eb6d0a7bd1a929ae2bf1a80a9c5951091d5fbb305b0c7a9914e00061180019d9198d70400060cea0189db889d3ecca6d325c7b0e513d693bb08f8ced505aee2b301e4f6911c000c118001d5ed0200141180012c2bcf0fb505001c028201de0102030005118001060efe0184c7d3dcb920e1d1d099c8e70ef299bbdd89e908f7dc8a9e9fbf02fd9ed8dfb59501ecce90eb8bb301ebaca1a6dc912f000710f9014eefb0a3d9914eb9b5e29edb2fa99cfbe8d712000701f401e389d3f89d0795e1bdb6d304a6d48ba0e502a0b89ea3bb01838df6bed54ed593f2b31a9cb1a6911a8ab98ddb1097fa84dd05b2d3ac9f36000610f9019eb280f904000701f40190d5d33ee4d5bd25d6808b13dde7d508fc8c9b05b0eddd01e5cf9f1b000c10f901d5ed02001410f9012b01000510f901ed0100210efe01c3708d09860ef9f3e681a4c108fcabf0b3fca702fee3fae6d48d01edc8c7f0f1fb01eca684cbc6a901e8c8dbf59fe34f9897fafba94ee281c3ece32fc1db96c9ff1fe4ceb5ae8b0feb9eb298d50799bcae8b9b04a8f18286dd02a1cdbe83c30183d1e281cd4efdee80fb1aa9fa80a91a97f8c3e310a0aa919505b5b8db8705aabffbad03a088b6d10296ac8b85018ad8929b3f8593f525e9bf9313e882cd0980dea305b3d29501e6c68701e2f4ad018c89c92ed8c32cd5ed1c81f512ebeb09aba7049fa902c5ff01aae166a9292bcf0fc30eed01d3001a08f401cf0101000400220f84010ef96fc9098602afa1a5ead8c0d101deb28292c0f3d5658b8cce9dc09b3cd3bae291d9dd1fe2c9b9c090c30eb8b8d4a8e4cd08d588b2cbd5fb02f1d890eec7a901e5b8be9897bf01e49bc2b8ac9501dff488efc3d94cbdbfb2dd954c899692e4872df1d99eb7f314edeeb0df9d0fa5f38a92d106f9fa909fdf0495fcbcf9b90297d9cacbe77f91b996e94ca488dabf19b6d89e9519a5a5cf870fd996b191059ddce5db05918abfd70391eaf09d01b6d3bed30185f8fadf3cf194f124c3f2f71391a3e908d9a7c7059bfe9101ded4db01dabad70186edeb2cf9f92ce7f31afcaf0ca1a108fee5048b8b02b9ed01a4b366a92e2bcf0ef901f6001c0294019901010000108502000f8b6fdb098601e0bdeeadfdc49f6684ecac9693b13d9cc180f3d8b72088eb98edaea90ec9eaf483958708dfc092b58cd102f595b0e7849b01e7cce9aa929d01e6aeb0c3fddf01e281dee6c5ab4d99cde3b0df4ce4e5c1a9f52ea8fbbbd0b91586fdf898f70fb8a993f0930782a9fdb2fd049affcb9ecb029aaab9d9950180aac8e2db4cfff8bb9d19d5a893df19c3e0caf50fec8a9bd305a483b3f10597a1f0e50395ceebf701b8afbcd901879aa3fd3dbabef324eff2c513a8a9db08e3e4b505a2a2d301e0e0f101dcc1e5018890a12db08b2ce7f31b9ced0cb0830989cf04908102bce701a5f901f100060294018b01001c0294018401020000108302000f8d6fdd098601e0dbcfdbd9cd996692afefc080973da4cff68ce6c1208d8bb1d5f8df0ecbe2a29bb6f108e0d4c7dda0f702f5c6ed9f8afd01e7ebc3baae8b01e6ccf5d3bfd901e29fda909aed4da3ebe8e4d94ceefcc6bff32eaf8dbeefcf1589e39cca810fbaaf94fac50783a189c3ab049bc785dbcd029acff0dad30180bbcac0bd4d8a938d8b19d8dbd9d919c791e6f30fee978b8505a4dd83d70597f9e883039684cf8101b8c7f5af0187ac9aab3dc2d1e524f4e4a313aaf1bd08e4f9b305a2fc8501e0fed701dcdf830188a2a72db68d2ce7f31ba0bb0cb1d5098ae90490c702bd9101a68f01f100060294018d01001b0294011082020005029401f102000f9d6fed098601e2c9dac9ba94e966fecc8a8ee6c73de5c79fd5d79120af8cf89acc8f0edb9d93ddc5c108e9f7f29ec3a702f8d2d0dfc18d01e9e194bc8cfb01e8c19ecfcfa901e48fb4ddc6fd4df5dc9484a94dc0b4efefe32ee09dd8e8ff15a08dbfd2d10fcadf9dcdd5078ad9eac69b04a082d9c3dd029cfba8e6c30181c3d8aecd4ddbe89bfb19f3f889a919e29bc6e30ffefe869505aaaa8287059db9a1f30399b2e7d101a90007029401bbcd9b3e83e8f5259bf29313bfafcd08eea1a305a8c79501e2ed8701dec8f30189b2d72de69d2ce7f31bbdab0cbee50994b90494f702bfe101a7bf3b00060294019d01001c029401f0010200000fef02000f9f6fef098601e2e7bbf7969de3678c8fcdb8d3ad3dedd694eee59b20b3ad918396c50edd94c1f5e7ab08eb8ca7c6d7cd02f9848d97c7ef01e9ffeecca8e901e8dfe3df91a301e4adb0879cbf4dfffa99b8a34dcacbf585e12ee6afdc889515a2f2e483db0fcce59ed887078bd0f6d6c904a0ca9480df029da0dfe8810181d4da8caf4de682ede919f7abcfa319e5cce2e110818af5c705ab83d1ed059e9199910399e8cadb01af000602820188cdc3c93e8bfbe725a0e3f113c1f7af08efb6a105a9a0c701e38aed01dee6910189c4dd2dec9f2ce7f31bc0f912def90995d30495bd02c08b01a7d566a92d2bcf0f9f43001c028201ee01020000000fb5708509863ec6fa9e83808920e28fa281c9970ef2b5be80dbb908f7ecf280b6ef02fda4a68092a501ecd1cdfedba301ebafdc89e6e101e6f6fcd1c9954ef0c4d4f3e14ebac9adf7cb2fa9f5ffdf8715c1ccf49fc90fe3a7aacaad0795eefc8ac304a6dc979ff502a0bcbcf8ab01838fed93e54ed6a7f2a31a9ce2d0e11a8aea96cb109898beed05b2ddbfcf05a5d8b8db039eb88cc90291f9ead7018a92d9c33ee5cbcd25d6c6fb13de8ce508fc9d8b05b0f7ed01e5d2cf01e1a7db018b8b9f2eaeb52ce7f31be8d312ebeb09a2f1049bbf02c3d901a9c766a92b2bcf0fb501e6001c01fb01d701000501fb010fbb708b098620eeefecbba8b90ef89bc8c9c0f708fbaa91f8f3e102feb8dba8a6cb01edaddcafaeed01ec8babb8accf01e7d0eecec9db4f8f9ee58fcf4ed98ebdb9c52fbcac89bcc91ff1ba90ae950fe9b9ade9c30798d4a0bbcd04a8b2c6d6fb02a1ace1fce50183c2f2ad8b4ef4f7e7ed1aa6fda2cf1a94fdeac5109ebf8d8305b4eaaf8105a7e09eb5039fd9b5e702979cc4db018ac8bccd3efe84a325e59c9513e5e48b08ffdc8505b3848301e6ac8101e1ffb5018bc1b12ec0bb2ce7f31bf3bd12ebeb09a6bf049d9102c4d701aa8966a92a2bcf0fbb0ef30ecf0ec50983038101e701a5694d372321150f0b07050301150fd1010101f800210101000100
      (by decide) ⟨945, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1861component_01Block17 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1861,1,true⟩,⟨1871,1,true⟩,⟨1879,1,false⟩],1881,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      27 3536 0xee16f950986058990c2dde9a9eb02a787c19f81aaa501d8b0969fa38df962ad95dfd5e3b73b81c09fe6d5a11ef4cca98581ff0e86b9fbb0e9d108b78996ea8c9702e7d8b2a3aedd01df9e9e9ee0ab01de85c1edf0b901dd8cc0fbc1c14ab4dfb4f5b94a81eba4d0932cd2ecb9acef14a5d49a88e10ef0f9bde4a506e1f1b3adcb0487c4859bad029091adb2f37bd9abf49d4a9c80dfab18ded5cab918cddf97930fa2eba4e5058bceb6f70588eba8ef0386fbede101b1db9acf0182a9a4cb3b9eb3c523c5b8c312cf859d08bb99d30589f5e501d8d1f701d7dbef018595a32cb1e12c93d71ad1870c8dc908f0ad0484c302b5f501a2ab65e32f2bcf0ee101ff001c029b01d901000506ce01cb02000eed6fa1098602a8f7b78b81f0e101d9e08ee5f8eca562fd92aeaba5cb3bb1be9be6e3ad1f8dddc5b5eaf30e91f0ab98bc9d08bdf6cd8ed7ab02e9fcef84f2b901e0d3e0e2c9af01dfba889aace501dec0a4f5c2cd4af1a0a0ede54abe82de8ef72cf793ada8a314b694b7c0ed0efd86b9e2e106e7b1bd95cf048aeabea6c90291eed1b2d77cbdf6b9f94ad8adbcaf18f2e4bee518e1e0a9f70fafa0e9a1058fe0a38b058cfaf4a30389b9e1ed01b2ebdb83018393a0cf3bcec98123e2abe712de96f908c28ab7058e86a101da828b01d98ba3018681c72cd5ed2c93d71ae6db0c97b508f7c90487e702b7f101a3af01f20006029b01ed01001c029b01ca0102000010c302000ef36fa7098602a9efb2818293ff01dab88b89a3dbbb63a590d5d686d53bc9bd99e6eab31f9aa693ce9fad0e97cbc38ca5c308c1ada8a0fcf502eb8f8db5d4a701e1aec284bdf101e094abb0cafb01df9a96f2c3934b8fc0d6e9fb4adc8ebaeea92d89a6e7a5fd14beb4c69cf30f838cf7e1ff06ea91c289d1048cbddaec970292dda3b2c97cf09bdce74af6c3eaf118fcebf8fb18ebe0f3a90fb5bbcbbf0591e99995058f82d9fd038ad8dbf301b3b3fb9d0183c89ed13be6d3df23f0e5b912e5dfe708c5c2e905908ebf01dada9501d9e2fd0186b7d92ce7f32c93d71af1c50c9cab08fb970489b902b8ef01a3f101f80006029801f301001c029801c201000504b3010ef96fad098602aae7acf782b79d01db9087accecad163cd8efd80e7df3be1bc97e6f1b91fa6eee1e6d3e70e9da6db808ee908c4e483b3a2bf02eca1abe6b69501e289a3a6b2b301e0eecec6e99101dff488efc3d94bade18ce6914afa9a97cddb2d9bbaa1a3d714c6d4d4f8f90f8993b5e19d06ecf1c6fdd3048e90f7b1e50293cbf5b2bb7da2c0ffd54b94da99b31986f3b39118f5e1bcdb0fbbd6addd0593f28f9f05918abfd7038bf7d5f901b3fc9bb70183fd9cd33bfedebd23ff9f8b12eda8d508c8fb9b059296dd01dbb29f01dabad70186edeb2cf9f92c93d71afcaf0ca1a108fee5048b8b02b9ed01a4b365e32e2bcf0ef901f6001c029b01bb0101000010a702000f8b6fbf098602adcf9dd983a0f701dd97fc96cf989364c589f3818afd3ca9b991e786cb1fccc8ccaff1950eaeb8a2dbcadb08cf8894ea939d02efd886f8dbdf01e499c78c8ff901e2fdb889c3d301e281dee6c5ab4c88c2aedad34bd4bdadebf12dd1f4cf9ce514dfb5818d8b0f9ba6efdef706f591d5d9d904938acd82cf029697ebb2917eb9b0e89f4bef9da4f919a589e1d31993e398f10fcea6d4b7059a8cf1bd0597a1f0e5038fd4c48b01b5d4fc8501859c96d93cc6fed724aacc811384839f08d3a4b10598afb701ddbabd01dcc1e5018890a12db08b2c93d71b9ced0cb0830989cf04908102bce701a5f901f800060298018b01001c029801a601000512d3010f8d6fc1098602adf79c80ae828101ddb5a5cd8892c564d2b4808fabab3cb1b8e6bcb3cd1fd0e0e6b882d30eb0ac808298bd08d09ab39af58b02f088e6b3d1d901e4b7e7c28c8f01e39bc3e6a38501e29fda909aed4c92cd9684854bdec1a28bd72dd7fb8d9c8314e29586818d0f9da984b48106f6878280af0493d18199e90296bcdc87b77eca92c9994bf9a4df8f19a8b6f58519978e86d70fd0afcac1059ae598eb0597f9e883039089c28d01b5ed86e30185adebaf3ccf82a124afb4c71386c69908d4b797059987c101ddd7eb01dcdf830188a2a72db68d2c93d71ba0bb0cb1d5098ae90490c702bd9101a68f66a92e2bcf0f8d01f6001c029001a30100060290019d6fd1098601df9ff180cfe5d565bd84e981ae9b3cf1b68be79bdd1ff2a2b6f98ec30ebfc9eab786cd08d9aca6a183fb02f38ee28b81a901e6a9eaf1edbf01e58ca1cc9e9501e48fb4ddc6fd4ce3a3d0cf954caee0c48a872e88aefd95f314f895ada19d0fadbaa9dcd106fdb1e4b5df049884a2d3b90298e3e1b1e77fd0a0d0e94cc9e0b0bf19c3a0909519b1e4f5870fe0f6fb9105a0a7d3db059db9a1f30393b1b29d01b7addcd30186bb90df3d8f9ef124d5f8f7139adde908ddcdc7059ec89101dfc2db01dec8f30189b2d72de69d2c93d71bbdab0cbee50994b90494f702bfe101a7bf01e600060290019d01001c029001910100060290019f6fd3098601dfbd9ab788e08765caaef68fcec93cf9b5e0bcc8df1ff6bad181a0810ec1bdc7ddd4af08dabec4d1e5e902f3bfc1c5f7a301e6c88ba7e9d501e5aaada8fdc701e4adb0879cbf4cedaeb7f8c74cb8e4b8a9ed2e8eb5bb959114faf5b2959f0fafbcbeb1db06fea790dcb50498cad6ead3029988d2878d7fe182b1e34cd3e7ead519c6cda3c719b58fe2ed0fe2fff19b05a0fffb89059e9199910393e6b09f01b7c5e7b10186cce5b53d97a2bb24dae1bd139da0e308dee0ad059fa09b01dfe08901dee6910189c4dd2dec9f2c93d71bc0f912def90995d30495bd02c08b01a7d566a92d2bcf0f9f01ed001b028901108f01010000000fb56fe9098666dcfe86acb2c33dd1b283e7b7f520a4c4efdae0ab0ed6b6ca86abe508e78792ea9aa302f7d7dbce88e101e994eff9bfc701e7f5aea596ed01e6f6fcd1c9954ddca5a8bfed4da78fb787cf2ed0fce58cdb159995e891b50fc5d4a1d9c90788b1f885e7049ed194e9f1029c9ea9b1af018199b5dca14dc2b9eac719ebbdf8ed19d9e79acf0ff9e2848905a8cbac8305a5d8b8db0398ad9ab50291f9ead701888f88e73defc9e9258fdfbf13b981a108ebaf8f05a6e98901e2a38301e1a7db018b8b9f2eaeb52c93d71be8d312f69309a2f1049bbf02c3d901a9c701e70006028c01b501001c028c01f7010100000ff102000fbb6fef09866784fcadd793cd3de9b181e7befb20b18dbdf394e50edc91e1fa958b08eabdedfcbfed02f8e9f9feeacf01e9efd19bb48901e8cfd1bbb58301e7d0eecec9db4dfac5debc834dc59b93e7812ee3909f8ab5600007028501cbdadfd8e7078b91fcf9e904a0a4b1afbf029d8cfbb1a10181cbdaff8f4de0d0998919f5c5b38319e3e7e4810ffffce6a705aad4a28d05a7e09eb50399cc94bb40000602850188c486e93e87d4c7259e999113c0ca8f08eee7c105a8f1a701e2fb8d01e1ffb5018bc1b12ec0bb2c93d71bf3bd12f69309a6bf049d9102c4d701aa8966e12c2bcf0fbb43001c028501f0010005028501e902000fc36ff709863e89afd4bcf38320c1eea693dadd0ee3e0d794cc9308ef86e7bfc7a502faacf7eac2b701eae8d2f3a4e101e9c880aeb2cb01e8c8dbf59fe34ea2f0fbe1cb4dedaae4e6992efbaa9787ad530007028501d3e3b2ad8f078ee7ae94c104a2be828ca7029ea0be86b901828ee282f74e88ee81e11a82fa80cb19f1939b991088a0becf05adb5bfc505aabffbad039ba08cc302938fe29f01898ad9c13ea7e2ef25b1bba913cad5f708f3b2d905abd1cf01e3f0c501e2f4ad018c89c92ed8c32c93d71c81f512f69309aba7049fa902c5ff01aae101820006028501c301001c028501e8010005028501e302000fc96ffd09863ea1aed2bcfa8920ceb6f4ac8f970ee9bbef88b5b908f2bdc2d1ecef02fbbf969ba4a501ebc3b49599a301eaa2a3c4d0e101e9a2cdf2a0a94ec191b1dde14e8bb6c1c5cb2f8dbdd1858753000701fe01d9e9f0acad0791c7b388c304a4919ed1f5029f8f9086ab0182c187a5e54ea784b0a31a8d81bae119fb93e4cb108ebba0ed05afbeb5cf05acc7e187039cbf86c940000701fe01bfd7c33ebfedcd25bff4fb13d29ee508f6eb8b05add9ed01e4c8cf01e3cc87018cbfdb2eeac92c93d71c8cdf12f69309aef504a0fb02c6fd01aba366e12b2bcf0fc942001c01fe01e201000501fe01df02000fcd7081098620d6e7a8bcb2930eeda3a9d5d0fd08f4e1ffb3b0cb02fca0d591909901ebfff58191cf01eadebafe8fc501e9dec4c5cbad4ed5a780b0c54e9fbeaa85972f99cacd83c34c000701fe01ddee99d6c10793b28bd5ef04a59e8780a9029fd8f1b0f70182e2cae7d94ebb93a4cf1a93dbe1c51a81e9c0971092cd8d8105b0ef84ab05adf7cfc3039da982cd40000701fe01e380ef3ecff4e125c9c68713d7a4d908f990d705af8a8101e583ab01e486c3018ce3e72ef6cd2c93d71c93fb12f69309b1a904a28702c7d101abcf3b000601fe01cd01001c01fe01de010200000fdd02000fcf7083098620daffc2c4c3d10eef9786fc9edf08f5f49de492b902fcd1b4cc869301ec9e95b78de501eafcc6daeef701e9fcbfefa0ef4edfb1e7d9f74ea9c29ea4fd2f9fd18b82e11fb5c3bd83910fdff0aeabcb0794a7b7fcc504a5e4bb97c3029ffde2869d0182f3acc8d34ec59adee51a9788f4f71a8594adfd1094d6838b05b1c7abd905aecfc6e1039dde80cf0294ccffdd0189f4d5c53ed7f8ab25ceaecd13d9e7d308faa3bd05afe28b01e5a0d901e4a3e1018cf5ed2efccf2c93d71c97c912f69309b2c304a2cd02c7fb01abe566e12a2bcf0fcf0ed70ecf0ec50983038101e701a5694d372321150f0b07050301150fdc0102028100330101000100
      (by decide) ⟨940, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1861component_01Block18 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1861,1,true⟩,⟨1871,1,true⟩,⟨1877,1,false⟩],1879,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      28 3810 0xed76f890986058580d989e88ee702a597cbb380e3e901d7809dd8cdafcd61dd999180a1a33ad1c2a3e6c7951edbbb8cd4998b0dfb83cbc9978508b09be0c5c18302e5b3f5c1eb8101dde8dbdaf7a701dcd0fbc1b48d01dbf6d8ab95f749f89ec8fd8d49c5d3eb91af2caec5c5b1bb149593fcd0d50ee4ecc1e5e906dcb1a9c5c704849dcc9091028eb489b38f7af4e1aec149dfd482a718cac6d68d18b9de84af0f96b5e0a90587bccae30585b3d4d90384bdf9d501b0cada9b0181bfa8c73aee9e8923a8c59f12bff3c108b4a8ef0585e5a901d7a1e301d6c9d90184bb852c93d72c8dd51abf810c85af08eaab0481e502b4a301a1bd01f8000602a301d701001c02a301e901000506d601dd02000ee16f9309860588b88ac3eb8fd102a6dfa7d98292df01d892d8ebf9859b629fe2c8abb0f53af9bb91e6ea931ef0b1a1dab7cd0e84c4f88699a308b5f694ea8f9502e7a7b1ce858701deffe99aeb9101dde7a1d1a4db01dd8cc0fbc1c14aaacddea3db49f7e0c5e1c92ccce1ebe29d14a2f2a5acd30eeef5f9a0df06e0fbb78ef10486fda188f7028feca3cde97bc8beddc74a91f2b89118dba692db18cab286c90fa0e0fa9f058af5d3b50588eba8ef0386c6cbd301b1c2ffbd018297c3f13b96aabf23c0ccd912ccc0c708ba868905899d9f01d8b4b501d7dbef018595a32cb1e12c8dd51ad1870c8dc908f0ad0484c302b5f501a2ab65e32f2bcf0ee10281001c029b01dc01000506ce01cd02000eed6f9f098602a8cefced83e4d301d9c2b9b6adb8df62efd4a4abf6f13ba9b2c980e0f71f89bf87e1f5e90e8ff9e0cfb5c708bce2d3c9a09102e9cbc6c38adb01e0b593818fdd01df9bcfb1929f01dec0a4f5c2cd4ae786ab859f4ab3efe5dbb52cf183e6cff914b3b0a381b70efb81a29ad306e6bae180bd048aa3a0cd8b0291c9a9bad57cacfbc99b4ace96f8dd18efb2a89f18deb0bcb50fad94e693058f86f7b1058cfaf4a303898494b701b2d3ac99018381b1bd3bc6b9b323ddbc8512dbd09b08c0f5f5058dad9301d9e4b101d98ba3018681c72cd5ed2c8dd51ae6db0c97b508f7c90487e702b7f101a3af01f20006029801ed01001c029801cc0100050afc010ef36fa5098602a9c6e7b784cdcd01da9aa9dbc7d2c16397cd92ac99ef3bc1aea4cddca91f9685fae5d4f70e95d494f483d908c098f2f8e8cf02eaddd0fdcdc501e18fe7f4a28301dff5e6a1898101df9a96f2c3934b85a2d1b6814ad1f7b5d8ab2d8394e486e714bbcfa1ebe90f8186f6d7cd06e99ab5f9a3048bf6a0af950292b7ecb18b7cdf99ff854aeca9998318f9b8b38118e8afd7ab0fb3aedc8d05918fc9af058f82d9fd038aa2f8e901b39bc2c70183b6a8a33bdec0ed23ebf3db12e3988508c4adeb058fb58d01dabcaf01d9e2fd0186b7d92ce7f32c8dd51af1c50c9cab08fb970489b902b8ef01a3f101ef0006029b01f301001c029b01c50101000010bf02000ef96fab098602aabed28185b6c701daf29a80e1eca363bfc680acbced3bd9aa809ad7db1fa2ccede9b4850e9baec998d1eb08c3cf92a8b18d02ebefdbb890af01e1eabce7b4a901e0cffd90ffe301dff488efc3d94ba3bef7e6e34aefff85d5a12d95a5e1bdd514c3eea0d69b0f878ccb94c706ebfa8af289048dc9a0919f0293a6afa7c17d91b8b4ef4b8abbb9a91983bebde318f2aef2a10fb9c8d2870593989bad05918abfd7038bc1dd9b01b3e3d8f50183eb9f893bf6c8a723faabb112eadfef08c7e5e10591bd8701db94ad01dabad70186edeb2cf9f92c8dd51afcaf0ca1a108fee5048b8b02b9ed01a4b365e32e2bcf0ef901ff001c029b01be010005029b01a902000f8b6fbd098602ada691df87f1b501dcf9eaf0b0b9c964b7b0caada5e73ca19d9381c9f11fc8a1c6f4d1af0eacbde686bca108cdf1f0b78ac702efa5fae7d8ed01e3fabbc0eb9b01e2dec1e0e48901e281dee6c5ab4bfe93eaf9894bca95f5cc832dcbd8d9e29f14dccb9d95b10f999dc8cbb506f49989dcbb0492c29fb7bd0295f1f88ae37ea893d6ad4be4f29a9b19a1d0de891990acc3830fcc96b3f50599b291a70597a1f0e5038f9e8ab101b5bc9bff01858a83bb3cbeded524a5d2b31381b7ad08d28dc30597d4f501dd9ca701dcc1e5018890a12db08b2c8dd51b9ced0cb0830989cf04908102bce701a5f901f20006029b018b01001c029b01a8010005029b01a702000f8d6fbf098602adce8acd8894b301dd9790a7b997bf64c4d8ef82dc913ca99bdc9b9dd71fccb997f5f1890eaeb1a292d6a708cf83faf1cdb102efd6d3d0c4bb01e498d7e79bfd01e2fcc9b0e0ff01e29fda909aed4c889da2b3ff4bd498baf5d52dd1deae9f9914dfaaf28e970f9b9fba8ab306f58ea684dd049388ca82eb029696e3dcf57eb8f392fb4beef8a4fd19a4fdb6ff1993d6f6d50fce9f85f3059a8aacd10597f9e883038fd3819701b5d4a3b901859bd5dd3cc6e19324aabaa51383f9fb08d3a0950598acf301ddb9d101dcdf830188a2a72db68d2c8dd51ba0bb0cb1d5098ae90490c702bd9101a68f66a92e2bcf0f8d01f9001c029301a601020000109502000f9d6fcf098601df81bbdfff86ef65af9b94ae8ee13ce990a5e8bc871fedf69fffeed90ebdcd82f4a6d708d894cec5e48102f2dc9a97a1ab01e68aba9aa28d01e4ed86b0c8af01e48fb4ddc6fd4cd8e8de8baf4ca4ace5c2e52e828bd286e914f5a899d4c70fabaec682a306fcb888c6ed0497bb9edddb0298bdc0ee857fbeeef7eb4cbfa8fb8d19bfe2feaf19aeaa93e50fdee495e3059fcc87a1059db9a1f30392fab7c701b794df890186a8e7ed3d86f58324d0f9b513988eeb08dcb5a5059dece301dfa4a101dec8f30189b2d72de69d2c8dd51bbdab0cbee50994b90494f702bfe101a7bf01f000060290019d01001c029001940100050ea8010f9f6fd1098601df9ee19787e4e565bcc3b983c58b3cf18eef828fed1ff28df1818eb30ebfc0bf80c0dd08d9a6d980a6eb02f38cf3808cf901e6a8d6c0d2ef01e58b8e80c5a501e4adb0879cbf4ce2f295c6a54caeafaaecb72e8891a6c3e314f887eecdad0fadb0b7c1a106fdada4ef8f049881c9a9890298e2acc0977fcfceb4b94cc9af85ef19c38fd7a519b1d4c7b70fe0ece7e105a0a4a2cb059e9199910393afaead01b7ace6c30186baba8f3d8ef7c124d5e1a7139ad1b908ddc7f7059ec4e101dfc1cb01dee6910189c4dd2dec9f2c8dd51bc0f912def90995d30495bd02c08b01a7d566a92d2bcf0f9f01ee001b0289011091020006028901b56fe7098666cefeccaf9ad93dc8ff949ca9cf20a091ec8eeb910ed4b6d486df9f08e5edcc8485f902f7a4c481acd301e8f58de6eba501e7d5e1f0a3b701e6f6fcd1c9954dd1d9f7ceb74d9ccba5b6bd2ecacfc7e2a11596a494fe8f0fc3c597f68b0787b6dcaa85049e879de683029bf7ccc7dd018187e8cf934db7f1fca519e7fba9b719d6a6ffbd0ff7cbedcb05a7eecf9905a5d8b8db0397f5c98f0291f9ead70187fcc3853de792eb258ad88d13b6ae9308ea94fd05a68ccb01e2849901e1a7db018b8b9f2eaeb52c8dd51be8d312f3c909a2f1049bbf02c3d901a9c701df0006028901b501001c028901f901010000000fbb6fed098666f6f7baafbdd73de0faefe9a58120acd8df92ca9f0eda9188abadb108e9a3ebb3ceb702f8b6cebbefbd01e9cfe2d9fdcb01e8aff8e09a9901e7d0eecec9db4deff69dff994dbad2f5b3b32edce0c5998f5d0007028501c9caecb385078a96b1a2eb049fda9dc88d029ce68fbe930181ba8784fd4dd6849ccb19f281b49919e0a69ab30ffde5e3c505a9f7a19705a7e09eb5039994adc1400007028501b1b9eb3dff9aa525998fe313bdf5fd08edccf305a894c501e2dc9701e1ffb5018bc1b12ec0bb2c8dd51bf3bd12f3c909a6bf049d9102c4d701aa8966d32c2bcf0fbb42001c028501f3010100000feb02000fc36ff509863e80f594cff49920bdb7a397c9870ee1def8dc95c908edec959dd9df02f9f9b1df9df501eac8d3f3c0d301e9a897a08df101e8c8dbf59fe34e989bfbeaf14de2dd8ad9fb2ef4f7978cf7590007028501d1d2b2aefd078deba2c3f304a1f3c7f5c5029df9be86db0181fd84f7b54dfe9cc7d319ffb497f119edcfe8fb108688abbd05acd88ebf05aabffbad039ae888d90292eaa4ad0188f882f33e9fa49d25acafab13c880b508f297bb05aaf4bd01e3d1bf01e2f4ad018c89c92ed8c32c8dd51c81f512f3c909aba7049fa902c5ff01aae101820006028501c301001c028501ea010005028501e502000fc96ffb09863e98f0f09cefcb20c9fe969ba8950ee7b9ad80e3db08f1a2b4cda29d02fb8bbc99e0df01eba3a8e6d2f901ea82ae9084d301e9a2cdf2a0a94eb6b8a29bd34e80e4dad6f12f878894c3e553000701fe01d7d886ebf70790caf7bcd904a3c6c7d7cf029ee880fd910182afa3ad9f4e9caee7f91a89baa2d319f7cf83f1108ca2a1b705aee0e0bd05acc7e187039c86ed8b40000701fe01acf9d93eb7abd725bae78113cfc89f08f5cfb105acfcb701e4a9bd01e3cc87018cbfdb2eeac92c8dd51c8cdf12f3c909aef504a0fb02c6fd01aba366d32b2bcf0fc942001c01fe01e401000501fe01e102000fcd6fff098620d2adb89de7c90eeba0a59997e708f3c6c9c2a7f102fbecedebb7fb01ebdfe1b3b4bd01eabebdaffebf01e9dec4c5cbad4ecacb9191bf4e94e9e5aa952f9393bdbdd94c000701fe01dbdbe9e9f30792b5b08d9d04a4d39ceeab029fb1d8a1b50182d0e2a6bb4eb0bafdbd1a9093d4bf19fea3eb951090b3c5b305b091979105adf7cfc3039cf0dad740000701fe01d09e9d3ec7b0d325c4b6e513d4cdbb08f7f4d505aeacb301e4e49101e486c3018ce3e72ef6cd2c8dd51c93fb12f3c909b1a904a28702c7d101abcf3b000601fe01cd01001c01fe01e0010200000fdf02000fcf7081098620d6c5899f87a30eed93e1a5b1ed08f4d8d3fceadb02fc9dc6d4a3c901ebfdfdd9e59f01eadcc4fffbb501e9fcbfefa0ef4ed4d4c8ccb54e9eecaad3e72f999991fad31fb19fc9ade30fdddddba8f10793aaccb5bf04a599c7b9d9029fd6c3f3c70182e1c1e3894ebac1889f1a93c0adb51a81ce9ee71092bc97b105b0e9b2bb05aecfc6e1039da5d1bd0294a7a8870189e1f0bf3ecfb39125c99ed713d7908908f987a705af84b101e581bb01e4a3e1018cf5ed2efccf2c8dd51c97c912f3c909b2c304a2cd02c7fb01abe566d32a2bcf0fcf0ed50ecf0ec50983038101e701a5694d372321150f0b07050301150fde0102028100350101000100
      (by decide) ⟨939, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1861component_01Block19 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1861,1,true⟩,⟨1871,1,true⟩,⟨1873,1,false⟩],1875,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      32 4311 0x10f102000ed56f8309860582f9889a99c1c102a49fe0e8fffaef01d6a8adb3b395eb61b5a0a2fffea53ab9c6c899cbe31ecef499d0b9fd0df5a997a4c8f308ace5c195f8c502e4a1eb87a89701dd8e86e7e58101dbf6e4d1bdab01dbd8dd81c0b549da82a2ccab49a7cc9b94b92c9cb4c7facd148cf4fde6a30edee6eda8ef06d9d1d4cce10482caccae87028dc5c6bcd97ac2c2f8d749c1c1e28118c0c0cbab18afdee9b90f909beaaf0585b3f8e50584dbddbb03839f95a301b082c3ed01818ab1e13ad696cf239a8dc912b8abd708b0f0f90583ddaf01d6c9e501d6acbb0184a8ff2c8dd52c81d11abbb30c83dd08e99104819f02b3f901a1a701fb000602a301d501001c02a301f001000506de01ef02000ed76f8509860583d0e0c392b0bb02a4c7cee4aba1d501d6c5caebdbbae961c2c4f6e3e0c73ac1c2fabbed911ed38ad8c3f68f0df79c90fbfbc108adf7a3e3fda702e4d2b6cbff8d01ddac9aeefefb01dc94e487f5a901dbf6d8ab95f749e488faaaa949b1cc82d1e32ca2b8c9b2ff148fd3f2e8d10ee0e898bbd506dac6d0f89b048390e3e1dd028deaa888c37ad39deccd49cbc58dfb18c3ecafa918b388a8e30f92a3f49505868bfc870585b3d4d90383d3fdd101b09ac4df01819bff9b3ade96f5239ef49312baedcd08b283a30584b59501d6e78701d6c9d90184bb852c93d72c81d11abf810c85af08eaab0481e502b4a301a1bd01fa000602a001d701001c02a001ee01000606d601e16f8f09860587879a8feedb9d02a68ef4cd83e3d301d7d7de85a4f3df6284fc99d6cbf13ae9b0f5e793f71ee7fb9385a2e90e80daf1b0f8c708b3d090ea959102e6c5b0a3b1db01dec2ff9380dd01ddaae1988d9f01dd8cc0fbc1c14a96aab1809f49e3cb8884b52cc0ccd0ccf9149daebbf4b70eeaeef099d306df8fbed1bd0485efd8e48b028fa29083d57ba6e4b09b49fdd5e9dd18d4c7a39f18c3d7e5b50f9ccca5930589c48cb10588eba8ef0385dc87b701b192c9990181f482bd3b8698b323b6f58512c7b79b08b7def50587ec9301d7f9b101d7dbef018595a32cb1e12c81d11ad1870c8dc908f0ad0484c302b5f501a2ab65e32f2bcf0ee101fd001c029b01e10100050afe01d302000eed6f9b098602a7fe88b187ccb701d9878ed796d1d362d4d890ad99bd3b999ba3b4dc8b1f81828cba8bd50e8c8ccbbda89b08babae0beb1dd02e8e8f5bfbb9f01dff7f7be9cb901dededddedd9301dec0a4f5c2cd4ad2d2bfb4934a9fc9f4f4b12ce4e4d99fa514ade7fa82cb0ef6f6f38ab706e4cda8d699048994e59a8f0290fed9cad17c8b85e7df4ab9e9f1b918e8cdfb9318d7d0e1b10fa8fcdff7058dd49ffd058cfaf4a3038898f9cb01b2a2cec50182ddd3993bb69a9723d3dcc112d6c2df08beccf1058bfaf701d9a8fd01d98ba3018681c72cd5ed2c81d11ae6db0c97b508f7c90487e702b7f101a3af01f20006029b01ed01001c029b01d20100050af601cb02000ef36fa1098602a8f5d2a389c0e901d9dee7808fc0cd62fcc68bd8c0a33bb190ba9bc0951f8dc5c994c08b0e91e5b8c3c08508bdf088a8c08302e9fad88dc08101e0d2b3d3eaa701dfb8dc82858d01df9a96f2c3934af0e6c6ce8d4abdc9abacaf2cf6f0ddc8bb14b684d989d50efcfaf4c2e906e7ac9dd8c7048ae7abb5910291ecfeae8f7cbd96c3c14ad7f3f5a718f2d1a78d18e1cd9faf0faf94fda9058fdca9e3058f82d9fd0389b7b2d501b2ead19b018392bbc73bce9b8923e2909f12de88c108c283ef058e82a901da80e301d9e2fd0186b7d92ce7f32c81d11af1c50c9cab08fb970489b902b8ef01a3f101f20006029801f301001c029801ca0100050f8e010ef96fa7098602a9ed9c958bb59b01dab6bfa988afc763a4b48783e7893bc985d182a49f1f9a8985eef4c10e97bea5c9d7ef08c1a5b092cea902eb8cbadbc4e301e1acefe9b89501e092daa5ad8701dff488efc3d94b8efacde8874adbc8e1e4ad2d88fce1f1d114bea1b890df0f82fef5fb9b06ea8b92daf5048cb9f1d0930292dba391cd7cefa79fa34af5fdf99518fcd4d38718ebc9ddad0fb5ad9adb0591e4b3c905918abfd7038ad5ebdf01b3b2d3f10183c7a3f53be69bfb23f0c3fd12e5cea308c5baed059089db01dad8c901dabad70186edeb2cf9f92c81d11afcaf0ca1a108fee5048b8b02b9ed01a4b365e32e2bcf0ef901f6001c029801c30100060298018b6fb9098602acd3f9eb9192b101dcbdc8a3f2fcb5649bfdf985dbbb3c90e595b6d0bd1fbfd3bbfe91e30ea8c8ecdc9fad08cbc5a7d0f99b02eec1e2c5d38901e3bca4aaa1df01e2a0d58fa4f501e281dee6c5ab4be9b6e3b5f54bb5c7858ca72dbfa0eeed9314d6f7d5a5fd0f958afaa4b106f2a7f1e1ff0491b1c4a1990295a691bc877e85d9b2c94bd09c84df199aded6f51989bf97a70fc7f5f2f10597fcd0fb0597a1f0e5038eb196fd01b58adbf30184e5dcff3cae9ed1249bdf9712fc9fc908cfdfe705969ff101dcdffb01dcc1e5018890a12db08b2c81d11b9ced0cb0830989cf04908102bce701a5f901ee00060298018b01001c029801ad0100060ce7018d6fbb098602acfbe7e6bcb99701dcdae5dc9ba1b364a9a2cce9bddd3c98e1c7d8f1eb1fc3e9faf1cdf50eaabbe6b3d1fb08ccd78a9efdfd02eef2ae8aa9ff01e3dab8b1bbd901e2bed4c5dcf301e29fda909aed4bf3bdbb93f34bbfc6ecc9d12dc5a4f0a5c514d9d6caa8ab0f978ca5b79706f39cee8db90491f7dbd4ef0295caf387f17e96b4a6bf4bda9fb0d9199e8abaf3198ce8d6d10fc9fdfcd70598d4d49d0597f9e883038ee5ffab01b5a2dce50184f7aab93cb69ef724a0c5e112fee1bf08d0f2910596f7d701dcfd9d01dcdf830188a2a72db68d2c81d11ba0bb0cb1d5098ae90490c702bd9101a68f66a92e2bcf0f8d01f5001c029301ab01010000109902000f9d6fcb098601dec4d19eddc9a36593c7eb87cfed3cd8c4d9eafcdb1fe59df28daf850eb9d3b3eee6eb08d5e59f8fa48d02f1f78aafe1af01e5cbd8eb8ba901e4aecff99ce301e48fb4ddc6fd4cc3f2f983e34c8fc5a8b4a12df5c4fbe8d514efcdf2bb9b0fa796fecdc706fac4d0e9890496a996f29f0297f0ffe6c17f9c8bc5ef4caaba90a919b8e8dae319a7b4d1a10fdabecb87059e94eead059db9a1f303928cc29b01b6e2e3f501868496893cf6a1a724c6fab11392f0ef08da84e1059cb68701dee7ad01dec8f30189b2d72de69d2c81d11bbdab0cbee50994b90494f702bfe101a7bf01f000060293019d01001c0293019801020000109702000f9f6fcd098601dee1eed785eea165a0ecbeebb28f3ce0c18c8d9e891fe9b4b180eb970ebbc6adc699b908d6f781dda8ef02f2a7d5f4b8a501e5e9ecf2a5a301e4cccfafd4e101e4adb0879cbf4ccdf9d0e1e14c99c58ff1cb2dfbc8fda18714f2ace7bdc90fa998a9e0ad06fbb9cd94c30496efaea5f5029895e1b2ab7face6b9e54cb4bdbca319bc94bee119aade90cb0fdcc6d4ed059eecf1cf059e9199910392c1aac901b6fae4e7018695e3c33cfea1cd24cbe0fb1395b2e508db978b059d8ded01df84cf01dee6910189c4dd2dec9f2c81d11bc0f912def90995d30495bd02c08b01a7d501f000060294019f01001b0294011096020005029401ff02000fb56fe3098601e1a3b2c2c1858b66b2ffd8b4eb853db899b5868d832097abe4f780dd0ed0b6e887c69308e3babeb7dda502f6be94e7f4b701e8b5c9c1c2e101e796c986bccb01e6f6fcd1c9954dbcc395ebcb4d87c38294992ebdf58d8dad1590c0eed7c30fbfa784af8f0785c0a4f2c1049cf3afdea7029baa92f4b90180e4ceb4f74da2e29fe119e0f68acb19cfa6c9990ff39fc0cf05a6b595c505a5d8b8db039786a6c301b982eecd0187d7b7c13dd6a4ef2580c9a913b187f708e7e0d905a4d3cf01e1c6c501e1a7db018b8b9f2eaeb52c81d11be8d312eeb509a2f1049bbf02c3d901a9c766b72d2bcf0fb501f2001c028c01fe010200000ff902000fbb6fe9098666daedd3e091eb3dd08ecbecf18d20a3efa1d1b5930ed68fd58dddfd08e6efe6a1ebcb02f7cff7b5f99901e99085d790cf01e7f0c7a9e4c501e7d0eecec9db4ddad79d85c54da5c2b8cc972ed08191b6c3600007028901c5ab85e7c107889f99f4ef049ec5f5f9a9029c98b7d7f7018196df90d94dc0eca3cf19eaf9b6c519d9a387970ff9b7de8105a8bd9fab05a7e09eb50398a4dfcd4000070289018c9fef3deea5e1258efd8713b8cdd908eb97d705a6db8101e29eab01e1ffb5018bc1b12ec0bb2c81d11bf3bd12eeb509a6bf049d9102c4d701aa893b0006028901bb01001c028901f801020000000fc36ff10986679080a2ef9af33df08094f5f6c520b4c99d9fa5db0edddbbbeba8b508ebb6f0d9fed302f992a5c8d4f101ea88d5f3f8b701e8e8c583c4bd01e8c8dbf59fe34e82f1fbfdbd4dcdc1d6c1bf2ee89197988b5d0007028201cdb0b2b2d9078bf38ba2d704a0ded3c881029dabbe879f0181d9cae0b14de8f9d3b719f8a8c6bd19e6c984bf1081d8859905ab9dacb305aabffbad0399f8818502929fa8c90188d2d5d73e8ea6f925a297af13c2d5b108efe0ff05a9ba9901e393b301e2f4ad018c89c92ed8c32c81d11c81f512eeb509aba7049fa902c5ff01aae166b72c2bcf0fc30189001c028201ef010006028201c96ff709863e87f5abdcdacf20c18cd9f9da910ee3b4a8f1c09f08eeec98c48cf902faa48896d9d301eae39289c6a501e9c2c3a6ecb701e9a2cdf2a0a94ea1868397b74debc18cf9bd2efa9d9bc1a14f0007028201d3b4b3eb8b078ed280a58504a2b199e383029e99e2eadd01828bdbbc934e8783d7a51a82abf2b719f0c5c2bd1087f0a2cb05ada5b69905acc7e187039b96ba8f40000702820187be853ea6a7eb25b0cb8d13ca9b9308f397fd05abc1cb01e3eb9901e3cc87018cbfdb2eeac92c81d11c8cdf12eeb509aef504a0fb02c6fd01aba33b0006028201c901001c028201e9010006028201cd6ffb09863e97ee90a19dab20c9b9d7e0d2b50ee79a9ca0a5bb08f18fdde096bd02fb859fa087bf01eb9fba97fa9901e9fec293dcb301e9dec4c5cbad4eb593b2d3b34dffc0dbf4912f86a59eb2854f000701fb01d7b78a90d70790bbf8fbf904a3bdc8caaf029ee3a682b10182ad91a3ff4e9b8aaf991a8983bab319f798c191108c80b69705aed5bcdd05adf7cfc3039c808aeb40000701fb01aad8f93eb6a8b725ba98a113cf9eff08f5bcd105acf19701e4a5dd01e486c3018ce3e72ef6cd2c81d11c93fb12eeb509b1a904a28702c7d101abcf66b72b2bcf0fcd42001c01fb01e501000601fb01cf6ffd098620cdd096d48ec70ee98d95f7d88908f2a1c0ae9b9f02fbb5eae4deb501ebbdce9f949301ea9cc1ca94b101e9fcbfefa0ef4ebf9a8ab1b14e89c0c3b1bb2f8ca99feab748000701f401d9b8b5a3bd0791b0f5a7b304a483dffe85029f8887ce9b0182bdec97f54ea58ddb931a8caf9eb119fac280bb108e88bffd05afadbfff05aecfc6e1039cb4f39940000701f401bca6b33ebea8dd25befeeb13d1e0f508f6cefb05adc8fd01e4c2ff01e4a3e1018cf5ed2efccf2c81d11c97c912eeb509b2c304a2cd02c7fb01abe566b72a2bcf0fcf42001c01f401e301000501f4010fd3708109860eecf389a6bda508f4c585caa4e302fc9781ee8ca101ebf9f6adc88701ead8c0b784ad01eab8b6c2cbf34ed3a7b9edad4e9dc092ac8f2f98b1a2db9b1fa8d7e283870fddbb8bc98907939aedfea704a5908ee5b1029fd1cae5ef0182dfa1ffe14eb994b3871a9386e6ad1a8194ff8f109298d3c905b0ddc6c305afffb59d039d9ec3f50293dbf8db0189dfc1a73ecea9a925c8cbff13d6e4e108f8f3cf05aef8c901e4fdc301e4de9d018d99f92f88d32c81d11c9ee512eeb509b4f704a3d902c8cf01ac9166b7292bcf0fd30ed10ecf0ec50983038101e701a5694d372321150f0b07050301150fdf010101f1003d0101000100
      (by decide) ⟨937, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1861component_01Block20 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1861,1,true⟩,⟨1871,1,false⟩],1873,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1861component_01Block19 (.cons fangEightIntervalAt1861component_01Block18 (.cons fangEightIntervalAt1861component_01Block17 (.cons fangEightIntervalAt1861component_01Block16 (.nil)))))
      30 2803 0xeed6fab098602aac1daa0f8ada701daf4b9d3f1ee8363c0c8e0a88f8d3bd9f8b9e4efbb1fa2f5f9d9b4a50e9bc1a085ddcb08c3daace9ebad02ebf3b9cdf98f01e1ece5c9e9c901e0d2a4a8b1c301dec0a4f5c2cd4ba4a1edf8c34af0e1b890c12d95e18ee1f514c4899dfdfb0f87a0afcba706ec8389ffa9048dced2e5ff0293a9998ae17d92dcedcf4b8b9e8ec91983dfafc318f2cfcdc10fb9dcf8e705939efdcd058cfaf4a3038bc5e4fb01b3e5c5950183eccca93bf7978723fadad112eaf8cf08c7f1810591c3e701db96cd01d98ba3018681c72cd5ed2cb1e11ae6db0c97b508f7c90487e702b7f101a3af65e32e2bcf0eed01f7001c029b01bd0101000010b702000ef36fb1098602abbaa6f2f5f3f901dbccf1edf0889d63e8e2a6a7a6d33bf287e3e4b0e51fafc78fd993bb0ea1a0aa85ced508c793b2e9e2b302ed86bbcdf69101e2c884d5c99701e1ad84fe94dd01df9a96f2c3934bc2d6f1eddd4b8f81d4dc9f2da880f7c1eb14ccaefc92a50f8daafd95f906eee4fedbb7048fa2ff9da1029498b6b9ff7dc5a4b1d14ba9c98497198dedd6dd18fcd6ff9f0fbffbf8b90595a9a893058f82d9fd038ce5cba501b4ae96cb0184a1eeb73c8fb29924899e8f12f2c6d108cbabdf0593cdb901dbef9301d9e2fd0186b7d92ce7f32cb1e11af1c50c9cab08fb970489b902b8ef01a3f101f80006029801f301001c029801b601020000000ef96fb7098602acb2f3c4f3bacb01dca5aa87eea2b76490fbeca6be993c8a978de3f28f1fbc98a5d8f2d10ea6ffb485bfdf08caccb8e9d9b902ee99bdcdf39301e3a3a3e1a8e501e287e5d3f7f701dff488efc3d94be18bf5e2f74bada1f1a7fd2dbaa0e0a1e114d4d4daa6cf0f93b5cae0cb06f1c6f3b7c50490f7abd4c3029587d3e99d7df7ebf5d34bc7f3f9e51997fbfdf71986deb0fd0fc69af88b0597b3d2d905918abfd7038e85b1cf01b4f6e8810184d790c53ca7cdab2497e1cd12fa94d308cee6bd0595d78b01dcc7d901dabad70186edeb2cf9f92cb1e11afcaf0ca1a108fee5048b8b02b9ed01a4b301f500050298010ef902001c029801af0100060298018b6fc9098602af9cd9baec8ec101deaed2d5e8f1856589c8bea484eb3cd2c58be2b68d1fe28be7d890930eb89cd28592fd08d4f7cae9becb02f1d2c3cdea9901e5b58184c7cf01e49887d5a1c501e281dee6c5ab4cbcab81c2c54c8882c78b972df1809ac1c314edc5f4e3cd0fa5d5b3c0c106f9ecd1cbef0495f4b0faa90297d5abf6f77f8fc2c1d94ca2f4dacf19b6a6f3c519a4f4c6970fd8f7f781059dd2d2ab0597a1f0e50391e4e4cd01b6d0dca30185f6f6ef3cf09ee124c3ac871390fed908d996d7059bf48101ded1ab01dcc1e5018890a12db08b2cb1e11b9ced0cb0830989cf04908102bce701a5f966a92e2bcf0f8b01f5001c029001990100060290018d6fcb098601decc908992f9e36596fbd5ceb7ad3cdaca99e2a19b1fe6a6ef82dac50eba91d5afe3ab08d68acce9bbcd02f283c4a393ef01e5d3b688bce901e4b6a7f1eda301e29fda909aed4cc6bcd894a34c928da5f9e12df78ae88c9514f0a7e9bfdb0fa7d8f8848706fae2cdeac90496bb958cdf0297fab5dc817fa0afd8af4cad8381e919b9d6aba319a8a1d6e10fdb82a1c7059eabb5ed0597f9e88303929a86db01b6e8f7b5018688d7c93cf8a7e724c897f11393c3af08daaaa1059cccc701deeeed01dcdf830188a2a72db68d2cb1e11ba0bb0cb1d5098ae90490c702bd9101a68f01e600060291018d01001c029101970100060291019d6fdb098601e0b7fba3e3bfd366829590a1cbbd3d9af389e0fa8b2087ffa9d7add50ec9b9f084e69b08dfa2dce9a3dd02f58bc9cde19f01e7c6dea7e6b901e6a8a9d6cb9301e48fb4ddc6fd4d97ca8da2934ce2e39ceeb12ea7dfd4e1a51586b78fa0cb0fb7f59ca0b7078292afe099049af1b6a08f029aa38484d10180a7998ddf4cfdf5bbb919d4d1e99319c38adbb10febd4f5f705a3f1d1fd059db9a1f30395c497cb01b8aad0c5018796dd993db8f09724eef6c113a7e8df08e3c6f105a290f701e0dafd01dec8f30189b2d72de69d2cb1e11bbdab0cbee50994b90494f702bfe101a7bf01e700060291019d01001c029101850100060291019f6fdd098601e0d5b8d78dc8b1668fc8a7cbfdff3da2f897e0e599208c9ab181f8870ecbaef3afb6c908e0b5dee9a0df02f5bccaa38af501e7e593abdbd301e6c6c9f396f101e4adb0879cbf4da1dbe3f3f14cecedfbdcfb2eadeaa2abf715899983fcd90fb9f8e0e3fd078388abfef3049bb89ab2c5029ac88de9db0180b886a4b54d8883e2d319d881a0f119c6b7ebfb0feddfa0bd05a4cab5bf059e9199910395f9b9d901b8c2ebd70187a8bdf33dc0f99d24f3e2ab13aaadb508e4dabb05a2e9bd01e0f8bf01dee6910189c4dd2dec9f2cb1e11bc0f912def90995d30495bd02c08b01a7d566a92d2bcf0f9f01ee001b0289011083020006028901b56ff3098667a2fba89ea9d53dfbb0b1deffb320bac481d6aaad0ee0b69884aac308ed86f4e8fff502f9d7d1cdd5a701eab3dad6e4f101e993acadd7fb01e6f6fcd1c9954e919e9cf6fb4ddbe48f9da92ef0def7e0fd15a7ce87f1f30fd09fd2caff078d9a82d0d104a1c2e7fd97029ddff9c1c90181f1b79de74df7a191f119fd8b85fb19eba8a2a91084d0f4bf05ac9afc9505a5d8b8db039ac3b0f30291f9ead70188ebe5d13e99dcdf25a984b913c6a0e708f1b1e905aab7bf01e3bd9501e1a7db018b8b9f2eaeb52cb1e11be8d312ebeb09a2f1049bbf02c3d901a9c701df0006028901b501001c028901eb010006028901bb6ff9098667cb94ee9dc19b3e93bfdbdec0dd20c79597d689c30ee695a2849bcd08f0bffae8f6fb02faead3cdd2a901eb8ef9e2c4bf01e9ee8d83bb9501e7d0eecec9db4eafd3a0ec954dfa84abe9872f82fee0c0f3560007028201d6aaa095d1078ffbf7acdf04a39794b4b9029ecf96f0e70182a3fee1e94e95cc87bf1a8799ad9519f5afd487108aeff49105aea5a6db05a7e09eb5039be3979d400007028201a187df3eb1f7f125b7c7f713cdeee908f4ecc705acc19101e495db01e1ffb5018bc1b12ec0bb2cb1e11bf3bd12ebeb09a6bf049d9102c4d701aa8966a92c2bcf0fbb42001c028201e5010006028201c3708109863eb3d493dded9520d881b580b38b0eede9afaedd8508f58c82e8eb8302fcaed6a2f98101ec88cdf299a701eae78df5ea8d01e8c8dbf59fe34ed899fbb38d4ea2afa7a3af2f9ba996ebbb4f000701fb01deb8b2a3e90793d3e8a7c704a5b2a4fe91029fe3be858f0182e7b3bcc14ebe85a4a71a94d78c8d1a82e496af1093999ea905b188b4e305aabffbad039db89fd50294cb97d90189e88ac73ed29c8925caf79f13d881c108f9baef05afa3a901e58be301e2f4ad018c89c92ed8c32cb1e11c81f513838509aba7049fa902c5ff01aae166a92b2bcf0fc30189001c01fb01dd01010000000fc97087098620e4d2cb8092a10ef3c8b9aece8f08f8c588e8e28902fdc1d8a2f68301ece3ecfdf8f501ebc1eecbcda701e9a2cdf2a0a94ef6ceffa8a74ec0cfc3ef8d2fadc8ffcbb11fcaf6ffadf70fe4c2ffeebb0796b5dd83d504a786d1b5b302a0d2dbb4ad018399fb80c34edcb099f51a9ee5b3a71a8cebc88d1099b89dfb05b392dfa905acc7e187039ed885ff029689b68b018a9dacd53eeab79b25d9badd13dfcfc308fcf5cd05b1acfb01e5e4a901e3cc87018cbfdb2eeac92cb1e11c8cdf13838509aef504a0fb02c6fd01aba366a92a2bcf0fc90ee10ecf0ec50983038101e701a5694d372321150f0b07050301150fd7010100000fd3020501011d231527020101201d0101010504080e02140502029a00390101000100
      (by decide) ⟨936, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1861component_01Block21 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1861,1,true⟩,⟨1867,1,true⟩],1909,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      14 3258 0x108302000f8b6fdd098601e0dad2bdd1d8b16691f6f98dedff3da4ade2a1f599208cf9bfd4e8870ecbda91a6c6c908e0cfd79790df02f5c59d87daf501e7eac2a08bd301e78b93be9cbd01e1c3f29586974da3c0e083f14d83dbea89bf2eaef3d39bf71589d7bd8cd90fbaa6c6b3fd07839d94aef3049bc4d982c5029aced399db0180bb82f4b54d89e892d319d8cdb0f119ce84ccbf0ff2bafd9905a693d4b30595ecb0b90396f2998501aa0007029401d0ddd73dd39ef924fedfaf13b08db108e7a8ff05a4b29901e1bbb301dc85b9018890a12db08b2cf9f91b9ced0cb0830989cf04908102bce701a5f93b00060294018b01001c029401820102000010810700050acd01df098601e0f8b7d3e3a397669fbc9ab8e1b93dacbddcd5a0ef20919a9ea0bbf10ecdd1df9ab2bf08e1e49fc384d902f5f6dfebd6f301e889a0a89b8501e7a9e4f485eb4300070acd014dade08db3d74d8df6fc81f92eb586bb9f81158cbd8fa5af0fbcace98aab078494afe1e5049c8c9cd4a3029af48f81bd0180cc86e9b34d94848c8519dc81aed719d1b796f90ff4c8d8ef05a6edc8a54f00060acd0197a891e304000602940187e2dba13ddbb58f2583d38913b2d69708e8beb905a58bef01e1d9a51c000b0acd012cf9f90300190acd011b0294011080020005029401ef02000f9d6fef098601e2e6e184eff9c7678be6a58ffd893dedbdafeffe9f20b3a092fddac10edd8eceb991ef08eb88e2a2a4a902f982f68bb6e301e9ff90e9969501e99ef0a2d0db4900070ac5014dffdaf8b2874ddfd08bc5c92ee69cfbb7d115a2eaa0eadf0fccdefebd9b078bce8af8f504a0c8b9e293029d9fedbfcd0181d4a691a34de5e3d79519f7a19d8719eccbeac91085b6b69f05acbce7b54f00060ac5019ad7d7d304000602940188f2c7f13e9ce6bf25aaf0d913c79cc708f1ea8905aad99f01e3c8b51c000b0ac5012cf9f90300120ac501060294019d01001c029401ee010203000706a5019f01000606a50184c69b81c4ad6799abc6baf0c33df5cdaaa3a9f520b7c0f1c9aeab0edf869cacfde508ec9daace98a302f9b4b8efb2e101ea9deef1a5c701e9bdc1d8ba893e00080abd0189faa5e1ed4de9eb9dbe832eecafe3badb15a5cff383b50fcee5a193c9078cc5a6abe704a18ffdb3f1029dc5a9a7af0181e5aa86a14defffd0c719fad59aed19effeb5831087c491f505ad96dba74e00060abd019b8dd0b104000706a50184c5bb3ea4fcd525afe4b313c9e5ad08f2ffc305abb2f501e3e6a71b000b0abd012cf9f90300120abd010606a5019f0ef903001b06a501080abd018709863ecefcecd88aa720e6a98289c8b90ef4a9f5a7a0f708f8ffc6b193e102fdd597bb86cb01eceff9caceed01ec8ec1a8c1833400070ab6014efad398efcf4eda95e2eb812faffedbdcc915c4adfb92e70fe5aa9ec9c30796e4d3dbcd04a7a2e5b6fb02a0e1bb9ce50183a0d58d8b4ee0b387ed1aa09182cf1a95aae881109edb82a705b4f3d68d4f00060ab6019fdf80bb04000706af01caaae93efef0c725e5dd9113e6868f08ffebc105b38da701e6af8d1b000b0ab6012cf9f90300120ab6010612da01b501001c01fb01d501000501fb010fbb708d098620f38b9decc3f70efa90df82e4d908fcbd9fb4efcf02fee9dfe6fac501edcc93e2fd8301eceab5c9fd8d01e791bd9894874f99b1a0ff814ef8e798d4af2fc2b793e5e71ff5c5b7b4db0febbd86cccd0799caa5f4a304a8f9b0ac9502a1d1eed48b0183d3e0ec854eff86f4831aaaacfc811a9fc2c7af10a58495a905b781b1e305a6a69cc903a180ead502988cfeb1018b80a3c73f97b38925f4b89f13ede0c10983abef05b59aa901e788e301e1c1c9018bc1b12ec0bb2cf9f91bf3bd12e6d709a6bf049d9102c4d701aa8901d2000608bb01bb0ef903001a02a801cf01000a08bb010f08b301ed02000f8d6ff1098601e387ad80c38ba5679aced1d8d6cb3df6af97b59aad20b7f492ae93f30edf9dc2c3c39d08ecaba7f5a8ab02f9b98da78db901eaa0e186e6af01e9c0b2d5d8a101e1e1e5a596e14e8af5d7cce54deae69cc88b2eecf9e7e1a315a5f1c6b7ed0fcefdf7f5e1078cd0c292cf04a196daf1c9029dc8ecc7d70181e6f794f94df0fad9af19fafe9de519f0a7a78b1087ddc2ad05ad9f968f0596c48fcf039b92da8901a90006028c0189869e833ea5df8d25b09fbb13ca84a508f38dcb05abbbad01e3e98f01dca2cf0188a2a72db68d2db08b1ba0bb0cb1d5098ae90490c702bd9101a68f668d2d2bcf0f8d43001c028c01ec010005028c01db010005069f018109866887fb98c7ddbb3eb7fd8ede9ebd20daa387dc83e30eeeed83c18dad08f5db828dbb9b02fcc980d9e98901ec98f9d8fbdf01ebb7e59bd4f13b0008069f01ddd39dd3f54ebda1dec6fb2f9ecbc4ff9315bcb9cdf3fd0fdfc3ecaab107949399fbff04a5d8a99799029ff7b486870182f0bac8c94ec3bcdedf1a96bef4f51a8bdcd5fb1098dfc6bd05b2f597bf4e0007069f01c6a7d9030007028c0197b7f33ee7df9d25d7ecab13dee3b508fcc4bb05b18fbd01e5dabf1b000c069f01b08b020019069f011c028c01da01020300070493019f010006049301d0e1b5cea93ec096edd3aeff20dec8f6b1e1e10ef0e6fbd0e6cf08f6f0fdb0bdc902fcfaff9094c301ecb7fce39eb501ebd6dbc4b4bb360008069f01e7fef6b4e74ec7c996e6e92fa4e5e0d2f115bfa2ceebbf0fe1cccaf0fb07958bc4f99504a6a0c2fbf302a09d9cfded018381d2ff834ecde4ffb51a99f6ffe71a8f93abe9109aefe6ff05b3cff7d54e0006069f019efce1b3040008049301cb913eefff9f25dce5f913e1afa708fddba905b1e9ff01e5f8d51a000c069f01b08b02001a069f018b01001b04930108069f01990986218de9b7e0ebcb0f86a4a4fdbcc50983e2c9b1d7c30381a0ede5f2c101ef8d9ed49be701eeaaf184cfe92d0008069801d9dfc6decd4fb8fb81c5a32fe98690ebfb15dea5d98e950ff8acdaf9a9079fb79dda8704acbadecfd102a3bd9fa3cf0184bedfd6814fbf9fe6e71abfdff7cd1ab4ecdca310b2a2ccd505bbb699c74e0006069801a3d3dc9104000708a401f19edb3fcadfb526939fd313fdf28d098ad6e305b9cdd501e8c4c71b000c069801b08b0200140698012a0100050698018b01001a029801c101010004000e069701d902000f9d708309866895e188f8cbdd3ec0a0d29593eb20dece86bbebf50ef0e9a5ecd3fb08f6f2b0a7cbfd02fcfbbae2c3ff01ecb8a1e5b1d901ebd780b7aad701e3d0fea69bb14ee88ba1e5f34ec7d5bd8e9d2fa4ed94a3c515bfa5fdcaab0fe1cf86e19707958cd4c3b904a6a1998eef02a09dca8df1018381e7c0bf4ecdf1a6d91a99fb8cf31a8f97b79d109af2abeb05b3d0e3f9059c8288ff039efda2af01a10007028c01a9e0e53ef0898b25dcebed13e1b2b308fddcdd05b1eaeb01e5f8f901de8bff0189b2d72de69d2db68d1bbdab0cbee50994b90494f702bfe101a7bf3b0006028c019d01001c028c01d8010200000fd702000f9f7085098668a3b8b9dfd8df3ec8bbbc9fe8b920e2f4be84bce70ef2e3bf8dd5e908f888bfbbb3bf02fdadbfe9919501ecd7a8fe8fb301ebf5faececdd4700070480014ef2b8aa85914ed1fea4a49f2fab88999cd715c28faeaff90fe3d888b49d0796858fbad304a6e9bcbce502a0c3b887bb018393829ad54ed89af6b31a9db3d2911a92cec79f109d82f0b905b4abd0934f00060480019fb3e3a504000601f4018abbf6b73ef8aa9925e1e68f13e3fed108fef3df05b2c5b901e697931c000c048001b68d0200140480012c2bcf0f9f05001c01f401d601020000000fb5709b09860f88a3d4f8eaa30984fbe695a6950381d3f7b1e28701efacf88e969101eecabdb9c39f01e6b7e3e7e2a94fe4a884dcdb4fc3bf9396b52fefb1cfd19d15e196c78dd30ffabb9ac5df07a0b297d9f104ad84c1b5f702a3e3f1c0e90184d0a7fac74fc9e4e3911ac3a1cbdb1ab8acf7b510b4b8e39305bc92f6b105a49eff8703a48badb7018f0006028c018c83e4bd3fd396b32698a7851480c59b098bf0f505baaa9301e8e3b101e0ea87018b8b9f2eaeb52db68d1be8d312e6d709a2f1049bbf02c3d901a9c7668d292bcf0fb50f8d45001a028c01bf01000f028c010f9f709509863f8ae0b183b4892185d0fb9a95970f82c7daf4cfb90981c4d092e2ef0380c1c5b0f6a501eed28ad597a301edeff5b0aeed01e3eef1b6abfb4fc683c787e14fa5a7908fcf2fdd9bddeb8715d8f5aad3c90ff4b3f4cead079dd1e3c6c304abb188c3f502a2f590d4ab01849dfbf7e54fabcaaea31ab998e4e11aaea8a2cf10ae9bbc8905ba899483059cd9e89503a2ebf2b50291aeeef3018bced0e73fbb81e92689e7bf13f8f9a10988b78f05b8a18901e88b8301dea9950189c4dd2dec9f2de69d1bc0f912def90995d30495bd02c08b01a7d5668d2b2bcf0f9f0f9d0ecb0ec50983038101e701a5694d372321150f0b07050301150fc5010101ff00110101000100
      (by decide) ⟨954, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1861component_01Block22 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1861,1,true⟩,⟨1867,1,true⟩,⟨1901,1,false⟩],1903,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      20 2326 0x10ad02000ef36fb9098602acdbaad0aedff901dcc2fd90a2a49d649eb8f08fcad33c92a29089ace51fc0b6b99797bb0ea8f5ebb98ad508cbe0a6ef86b302eecae2a5829101e3c1ef929d9701e2e4a3dba0b901dedd8cd3bf9f4beba58689dd4bcc8bf3e0932dc0afea85eb14d7b8d38ea50f95bace81f906f2bdc6afb70491bec3e9a10295acf8edff7e88e5bdd14bd289d897199badf2dd1990fea7930fccc994e50599c386f7058dcfbab1038fa89de101b5c0eacf01858db4cb3cc0a3c524a6c8c31381f59d08d2a9d30597e5e501dda1f701d9a7b10186b7d92ce7f32cd5ed1af1c50c9cab08fb970489b902b8ef01a3f101f30006029801f301001c029801ac01020000000ef96fbf098602add4b88f9efecb01dd9be4f1c9f6b764c6e8858aaa993caabeb69fe68f1fcd8eb4e5fed10eaed880dcf3df08cf9b9a84c5b902efdeb3ac979301e49dbfa6a4e501e3bfce96f08b01dfb6e683f0fd4c89eab7b6f74beac4dcfad92dd2d9baede114dfe2ec9acf0f9bc8bea4cb06f5a0f9b3c5049393e2b8c302969cd2859d7ebbc899d34bf0c4f5e519a5c1d1f7199b8defd90fd2ed9e8f059bcf8a85058fd6d7f30390c9868301b689f78d0185c382813cd8d2af24b597e91389c9b708d5e7990599f18f01ddfb8501d9fef30186edeb2cf9f92cd5ed1afcaf0ca1a108fee5048b8b02b9ed01a4b3668d2e2bcf0ef901fc001c029301a501010000109102000f8b6fd1098601dfa69c95c0ed8565bff5c3fac8eb3cf393a8e3928d1ff396a7d2b4930ebffec0c8aefd08d9cbf3c582cb02f399a6c1d69901e6b0afe2bbcf01e5d1cdc9df8101e1c3f29586974ce5bacbbec54cc5ef98caab2e89d6ada5c314f8e1b7bfcd0fadf28f8cc106fdcb92bfef049893bea6a90298ebddcaf77fd3f0add94ccbf6cecf19c3fcefc519b9bcc9ab0fe5d9ba8d05a1f393af0595ecb0b90394abbee901b7e59cc70186e3eaa33da1deed24e185db13a0c68508e09feb05a0938d01e086af01dc85b9018890a12db08b2cd5ed1b9ced0cb0830989cf04908102bce701a5f901f000060293018b01001c0293019001020000108f02000f8d6fd3098601dfc3e9b5f8dde365cdaff5ce93ad3cfb9ce095a59b1ff7b3d0ecd6c50ec1f4c7d4a7ab08dadfc4cc97cd02f3cac1c487ef01e6cef593e8e901e5f086b2f9c701e1e1e5a596e14cefd1dbf8a34cd08290fded2e8fe49dc89514fbc4eac3db0faff6df988706fec1ce96c90498dac8c0df029990fba8817fe4e6ccaf4cd68aade919c7ae8fa319bcecb6ed0fe7e5bd9b05a2ccbf890596c48fcf0394e18c9f01b7fdcbb10186f5d9b53da9eebb24e5f5bd13a38ce308e1b4ad05a0ec9b01e0a48901dca2cf0188a2a72db68d2cd5ed1ba0bb0cb1d5098ae90490c702bd9101a68f01f000060294018d01001b029401108e020005029401fd02000f9d6fe3098601e1b0d3b9b7e3d366b98382eae7bd3dbbe89ba6be8b20999e9abee9d50ed1a580b3ea9b08e3fccd85bfdd02f6d499d7959f01e8c3a09ed2b901e7e3ccfccdf701e3d0fea69bb14dc18adfc6934da199d499fd2ec0d39fdda51591e082e4cb0fc09bdff4b70785f5abcc99049d939a948f029bbae990d10180ec98c1df4da7a8a7b919e2b88d9319d7eba2fd0ff8c5d68b05a8979cd9059c8288ff03988df7cf01a9000702940184d2c53deaebab258cf3cd13b7c2d308ead8bd05a6b58b01e291d901de8bff0189b2d72de69d2cd5ed1bbdab0cbee50994b90494f702bfe101a7bf3b00060294019d01001c029401fc010005029401fb02000f9f6fe5098601e1cea0d9efd4b166c6bdb4beb1ff3dc3f1d2d8d199209dbbc3d98c870ed39b87bfe2c908e5909e8cd4df02f785b4d9c6f501e8e1e5cfffd301e88285e5e8bd01e3eef1b6abfb4dcba1effff14dabaccccdbf2ec6e18ffff71594c3b5e8d90fc2a0affffd0786ebe7a2f3049ddaa4aec5029be086eddb0180fd8ee0b54db1bc86d319e5e9acf119db9b90bf0ffad1d99905a8f0c8b3059cd9e8950398c3c58501a90006028c018896c1d73df2faf92591e3af13ba89b108ebecff05a78e9901e2afb301dea9950189c4dd2dec9f2cd5ed1bc0f912def90995d30495bd02c08b01a7d5668d2d2bcf0f9f43001c028c01fa010005028c01e302000fb56ffb098667dabfd6d5e5d53e9cd9b480a3b320cbfe88fa86ad0ee8add5c38ec308f1e899dbbbf502fba2ddf3e9a701ebb1e0eef0f101ead0f6eb8cbf01e6b7e3e7e2a94ebba0a4fafb4e9afcf984952f89f9e2fcfd15b388e795f30fd8d3a0feff079182f7dcd104a3e894d197029ef9cdedc90182b7a3b1e74ea1959df11a8b8789fb1a80a9c5951091d5fbb305b0c7a99105a49eff87039d9198d70291aeeef30189db889d3ecca6d325c7b0e513d693bb08f8ced505aee2b301e4f69101e0ea87018b8b9f2eaeb52cd5ed1be8d312e6d709a2f1049bbf02c3d901a9c7668d2c2bcf0fb501ea001c028501e2010005028501dd02000fbb708109863eb4f5da96dcdd20d8d684c8edc30eee8feae6f7cd08f5a38cf0fafb02fcb6aefafea901ec8db182f8bf01ebaca1a6dc9101e791bd9894874ed9e5d6a8954eb9b5e29edb2f9ca3b3e4f353000701fe01dee191a1d10793e6aae0df04a5bdb3a0b9029fe9a784e70182ea868de94ebfd0bbbf1a959ae9951a8ab98ddb1097fa84dd05b2d3ac9f05a6a69cc9039eb280f90296ac8b85018a90d5d33ee4d5bd25d6808b13dde7d508fc8c9b05b0eddd01e5cf9f01e1c1c9018bc1b12ec0bb2cd5ed1bf3bd12e6d709a6bf049d9102c4d701aa89668d2b2bcf0fbb0189001c01fe01dc01000501fe01d502000fc37089098620e9cba9b1f78b0ef5e88796d98508f9f1d18dcf8302fdfb9b84c58101ed87c6c8ada701eca684cbc6a901e88989d8d6af4f82c2988f8d4ee281c3ece32fb4daf4efbb1fdbf58581f70fe6f3d1cfe90797c099bbc704a7d9dc8a9102a0fe9df98f0183addf88c14ee89fb8a71aa2dfe88d1a97f8c3e310a0aa919505b5b8db8705a98599a103a088b6d102979efa8b018ad8929b3f8593f525e9bf9313e882cd0980dea305b3d29501e6c68701e2b6a1018c89c92ed8c32cd5ed1c81f512e6d709aba7049fa902c5ff01aae1668d2a2bcf0fc30eed0ecb0ec50983038101e701a5694d372321150f0b07050301150fd4010200000fcf021b03020101201c013e01010101051c1504071a010202010118050fcd0203029e00250101000100
      (by decide) ⟨951, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1861component_01Block23 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1861,1,true⟩,⟨1867,1,true⟩,⟨1889,1,false⟩],1891,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      25 3063 0x10c302000eed6fa7098602a9f08293de848301dab8c5ecabadcf63a5abb19fac813bc9cd9dc680e71f9aaec6aae1f90e97cfabcdcfb708c1afcdaec9a102eb8fef8fc38b01e1aefed686ad01e0d2a4a8b1c301de83b3a38dc14b8fd4f2828f4af0e1b890c12d89b2f7ce8914beba87e9a70f8390fd9a8306ea93ada38d048cbee7fbbb0292ddeda8a57cf0bda9cb4af6d7ffad18fcf2d58f18f2cfcdc10fb9dcf8e705939efdcd058bc89cef038bc5e4fb01b3e5c5950183eccca93bf7978723fadad112eaf8cf08c7f1810591c3e701db96cd01d8cfef018681c72cd5ed2cb1e11ae6db0c97b508f7c90487e702b7f101a3af01f30006029801ed01001c029801c201000511a9010ef36fad098602aae8ade5bcb29d01db90e5ecc5f1d163cdb9f79490df3be1d5fad8f0b91fa6fca1e5b4e70e9dacecb9dde908c4e7dad5ebbf02eca2c8f1f99501e28a84e5e7b301e1ad84fe94dd01dedd8cd3bf9f4bae81cccd914b8f81d4dc9f2d9bcde194d714c6ddc3b7f90f8999f5dc9d06ecf4c192d3048e92daa4e50293ccec9fbb7da2f782d54b94faceb31986fe9a9118fcd6ff9f0fbffbf8b90595a9a893058dcfbab1038ce5cba501b4ae96cb0184a1eeb73c8fb29924899e8f12f2c6d108cbabdf0593cdb901dbef9301d9a7b10186b7d92ce7f32cb1e11af1c50c9cab08fb970489b902b8ef01a3f101ef0006029b01f301001c029b01bb0101000010b502000ef96fb3098602abe0d9b79ae0b701dbe985ece0b5d363f5c8bd88f5bd3bf9ded7ebe08b1fb3c9fda087d50ea38aada5ec9b08c89fe7fd8ddd02edb5a2d4af9f01e2e58af5c8b901e287e5d3f7f701dfb6e683f0fd4bccaea798934bada1f1a7fd2dade8cadba514cf80ff86cb0f8fa2ee9eb706efd5d58299048fe6ccce8f0294bbeb96d17dd5b0dbdf4bb39d9db9199189df931986deb0fd0fc69af88b0597b3d2d9058fd6d7f3038e85b1cf01b4f6e8810184d790c53ca7cdab2497e1cd12fa94d308cee6bd0595d78b01dcc7d901d9fef30186edeb2cf9f92cb1e11afcaf0ca1a108fee5048b8b02b9ed01a4b301f80005029b010ef902001c029b01b4010005029b019f02000f8b6fc5098602aec9dcacb5eb8501ddf1e5edb081d964edf48ee7a3d73cc1f8efa4af811fd9b38fd0809f0eb4a2efea97b108d2c88ff2f4b702f0edaffbd1bd01e4f69da4ebcb01e49887d5a1c501e1c3f29586974ca7b4b6f9994c8882c78b972de4b987af8f14e7ebb1f2c10fa1bdd7e58506f7f990d0eb0494e2a3ca8d029788e7fc937eecdde6fd4c8e858acb19afacae9919a4f4c6970fd8f7f781059dd2d2ab0595ecb0b90391e4e4cd01b6d0dca30185f6f6ef3cf09ee124c3ac871390fed908d996d7059bf48101ded1ab01dc85b9018890a12db08b2cb1e11b9ced0cb0830989cf04908102bce701a5f901f20006029b018b01001c029b019e010005029b019d02000f8d6fc7098602aef1eaf2aacfe301de8f9b988e98af64fba3d0e3c5a13cc9fbe3d5a9c71fddcd83b8f1990eb697b08e9c9708d3dae9d5aac102f19ea39cb8eb01e594c9ffb6cd01e4b6a7f1eda301e1e1e5a596e14cb1c3aabcef4c928da5f9e12deac1fff1a914eaccc5e2870fa3c0d5a5e306f8eeeccbad0495a8f4ad9b0297ade7cec57efdc6afab4c9890cfcd19b2daefef19a8a1d6e10fdb82a1c7059eabb5ed0596c48fcf03929a86db01b6e8f7b5018688d7c93cf8a7e724c897f11393c3af08daaaa1059cccc701deeeed01dca2cf0188a2a72db68d2cb1e11ba0bb0cb1d5098ae90490c702bd9101a68f668d2e2bcf0f8d01f9001c0294019c0100050294018b02000f9d6fd7098601dffac5edffcddf65e69fe0c5d1f13d8a9386dcfdf71fff9ca1fff8e90ec5bbb2aec2c708dcf0b7e8db9102f4a5bda2f3db01e787afd48edd01e6a8a9d6cb9301e3d0fea69bb14d82bac6da9f4ce2e39ceeb12e9b89c482f91580d5e4deb70fb3d8c1abd307809ccc9fbd0499ddfac68b0299d5e4e1d50180848af29b4ce8ecf7dd19cdcefd9f19c38adbb10febd4f5f705a3f1d1fd059c8288ff0395c497cb01b8aad0c5018796dd993db8f09724eef6c113a7e8df08e3c6f105a290f701e0dafd01de8bff0189b2d72de69d2cb1e11bbdab0cbee50994b90494f702bfe101a7bf01eb00060294019d01001c0294018a01020000108902000f9f6fd9098601e097fb98dde4b565f3cfa2c1f3bb3d9295fb8df8bd2083b695e8e9e30ec7aff2d2c7ad08de8391cb919b02f4d6b0c3db8901e7a5dcaed9df01e6c6c9f396f101e3eef1b6abfb4d8cc9ba9df54cecedfbdcfb2ea192bcc5931583b6f8cdfd0fb5dbbeecb1078192a899ff049aa4cba9990299fae4b487018094f3bac94cf2f8bcdf19d0fdbef519c6b7ebfb0feddfa0bd05a4cab5bf059cd9e8950395f9b9d901b8c2ebd70187a8bdf33dc0f99d24f3e2ab13aaadb508e4dabb05a2e9bd01e0f8bf01dea9950189c4dd2dec9f2cb1e11bc0f912def90995d30495bd02c08b01a7d5668d2d2bcf0f9f01f8001b028c011088020005028c01f102000fb56fef09866786d9f898e4e93deab5fba8bcbf20b1d38feac4a10edcb1b5defc8f08ead0ed85e48902f8f0a4accc8301e9f3c89392f501e993acadd7fb01e6b7e3e7e2a94dfbedb186a74ddbe48f9da92ee3f4ea9db115a1e3d398ff0fcbfca3b4bb078ba19bddd504a0adc3ebb3029d91e0bead0181cdf1d6c34de1f7b3f519f5fd91a719eba8a2a91084d0f4bf05ac9afc9505a49eff87039ac3b0f30291aeeef30188ebe5d13e99dcdf25a984b913c6a0e708f1b1e905aab7bf01e3bd9501e0ea87018b8b9f2eaeb52cb1e11be8d312e6d709a2f1049bbf02c3d901a9c701e30006028c01b501001c028c01f0010200000feb02000fbb6ff5098667aee8be8dc9c73e82bed8bbac9120bea0eba5978f0ee28ef6cb8ac108ee88faad86a702fa82fe8f828d01eacecea2f3fb01e9ee8d83bb9501e791bd9894874e9a9a8bd1a94dfa84abe9872ef68fd3e3ff600007028201d2859bf6d5078e82afcd9b04a281b694dd029e80dfb5c3018280abafcd4e809a82fb1a8088d6a919f5afd487108aeff49105aea5a6db05a6a69cc9039be3979d0294cb97d90189a187df3eb1f7f125b7c7f713cdeee908f4ecc705acc19101e495db01e1c1c9018bc1b12ec0bb2cb1e11bf3bd12e6d709a6bf049d9102c4d701aa89668d2c2bcf0fbb0189001c028201ea01020000000fc36ffd09863ea2caa9ff96a920cf88bac8daf70ee9e0f7db9dd908f2d3e1b6decf02fbc6cb929fc501ebc8818da08301eae78df5ea8d01e88989d8d6af4ec2d5d9e0814ea2afa7a3af2f8eb3b5ece756000701fb01da9191f9cd0791d99fb7a304a49bf9a195029f94ddff8b0182c3cdd1854ea8c897831a8dc2dd811a82e496af1093999ea905b188b4e305a98599a1039db89fd540000601fb0189e88ac73ed29c8925caf79f13d881c108f9baef05afa3a901e58be301e2b6a1018c89c92ed8c32cb1e11c81f513838509aba7049fa902c5ff01aae1668d2b2bcf0fc343001c01fb01e101000601fb01c97083098620dbd69683ade50eefbeb8c7ac8b08f68beede80ed02fcd9a4f4d5cf01eca3879d818901ebc1eecbcda701e8e2e389888d4ee182b4ab834ec0cfc3ef8d2fa0ce9fb3b548000701f401e09a8abbe70794bab3a6e904a5efebcabf02a083dcf6a10182f687aa8f4ec6eae6891a97cea2831a8cebc88d1099b89dfb05b392dfa905ab8cb6e3039ed885ff40000701f4019dacd53eeab79b25d9badd13dfcfc308fcf5cd05b1acfb01e5e4a901e38de3018cbfdb2eeac92cb1e11c8cdf13838509aef504a0fb02c6fd01aba3668d2a2bcf0fc942001c01f401db01010000000fcd708709860ef3a7b98fb5d708f8b1a2a2ed8102fdbb8bb6a4ab01ecdfe0d2978d01ebfeaf84e4e301e99ec9a9a9a14ef5a09bb2af4ed4e581cca12face090b7e91fc2a4d2cf930fe4a085bda30796a5eb9bed04a6fd8d90db02a0cddc9b85018397d8baeb4edb81f08d1a9eaba5af1a93c5e9a1109dccf38705b4c4a6ad05acbbf58f039fc2ca9b0295bda9f7018ac0ee893efac9a725e392b113e4d8ef08ff9ce105b2de8701e69fad01e3c88f018ce3e72ef6cd2cb1e11c93fb13838509b1a904a28702c7d101abcf668d292bcf0fcd0ee10ecb0ec50983038101e701a5694d372321150f0b07050301150fd7010100000fd502150804030101013525061a0401012119180a0101030116050fd302030298002f0101000100
      (by decide) ⟨945, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1861component_01Block24 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1861,1,true⟩,⟨1867,1,true⟩,⟨1879,1,false⟩],1881,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 3577 0x10df02000ee16f9109860587def1c2de9cd702a6b6e292d9aff901d7f4fb969fb49d6292a0dbc8bad33af1ad9dabbce51eec91cca987bb0e82cde8c19ad508b4e1f1f3f6b302e6f5fba6d29101dee192f1cd9701de85c1edf0b901dcd080c2aa854aa0b0fb99dd4a81eba4d0932cc6d0c9f5eb14a08dad9ea50eecf098d1f906e084b9dfb70486b5efb9a1028fc6f19dff7bb7bf8dd14a87d9889718d7f382dd18cddf97930fa2eba4e5058bceb6f70587b9e1eb0386fbede101b1db9acf0182a9a4cb3b9eb3c523c5b8c312cf859d08bb99d30589f5e501d8d1f701d7a0eb018595a32cb1e12c93d71ad1870c8dc908f0ad0484c302b5f501a2ab65e32f2bcf0ee10282001c029801de01000506ce010eed6f9d098602a8a696aaf8a6a501d9a4c3ca93f9f962e287b8fdb7b73ba19e88cba1a11f859bf8a7b5ff0e8e818891f5d108bbcdb88ae09702e999e883cadd01e096a3dfa4ab01dfba889aace501de83b3a38dc14adce19fe1b94abe82de8ef72ceaedc6a0ef14b0c988d4e10ef8f9ece0a506e5c382f1cb0489dbb4f7ad0291a3d8d6f37c9bee909d4ac3f5a3ab18ebfcb6b918e1e0a9f70fafa0e9a1058fe0a38b058bc89cef0389b9e1ed01b2ebdb83018393a0cf3bcec98123e2abe712de96f908c28ab7058e86a101da828b01d8cfef018681c72cd5ed2c93d71ae6db0c97b508f7c90487e702b7f101a3af01ef0006029b01ed01001c029b01cf01000506ce01c902000ef36fa3098602a99df0b787e1bb01d9fca7e48e9ce76389fae7d7f5e93bb996be9b93bf1f91e18ea6cda10e93dad7faa38f08bf839b96958902eaabdeb2878301e0f0ec968ff501e094abb0cafb01dedd8cd3bf9f4afaf9b285a74adc8ebaeea92cfcfc84b6b114b8e6f6afff0efefed6e7bb06e8a2a7bad5048bae97d6b30292928cb3ad7cce85d1c34ae283b0f518f68190a718ebe0f3a90fb5bbcbbf0591e99995058dcfbab1038ad8dbf301b3b3fb9d0183c89ed13be6d3df23f0e5b912e5dfe708c5c2e905908ebf01dada9501d9a7b10186b7d92ce7f32c93d71af1c50c9cab08fb970489b902b8ef01a3f101f20006029b01f301001c029b01c801000506ce01c102000ef96fa9098602aa95cac3979cd101dad48bfe88bfd563b1ee96b2b49b3bd18ef3eb85dd1f9ea6a4a5e4c30e99b4a7e2d0cd08c2b8fea1c9fb02ebbdd4e0c3a901e1cbb4ccfbbf01e0eecec6e99101dfb6e683f0fd4b9991c4a9954afa9a97cddb2d8f8ac2cbf314c184e48b9d0f8583c0eed106eb81cc83df048d80fab5b9029380c08fe77d809d92e94b8091bebf198085ea9518f5e1bcdb0fbbd6addd0593f28f9f058fd6d7f3038bf7d5f901b3fc9bb70183fd9cd33bfedebd23ff9f8b12eda8d508c8fb9b059296dd01dbb29f01d9fef30186edeb2cf9f92c93d71afcaf0ca1a108fee5048b8b02b9ed01a4b301f200050298010ef902001c029801c00100060ae5018b6fbb098602acfcd8e7c5ce9301dcdbb8cbf7a89f64a9c8a2c1efb13c98f894dadcb71fc3f5e6a3aaa90eaac1979bd98708ccdaa7c3e8d102eef3b7ebf89b01e3db8df1be9d01e2fdb889c3d301e1c3f29586974bf3d9fb94df4bd4bdadebf12dc5b5fd8cb914d9dead9cf70f9791ff849306f39fb9defd0491f9a2d2cb0295cbdba5957e96e3d6db4bdabbe79d199e93f7df1993e398f10fcea6d4b7059a8cf1bd0595ecb0b9038fd4c48b01b5d4fc8501859c96d93cc6fed724aacc811384839f08d3a4b10598afb701ddbabd01dc85b9018890a12db08b2c93d71b9ced0cb0830989cf04908102bce701a5f901ee0006029b018b01001c029b01ab0101000010a902000f8d6fbd098602ada4cc96a08cc501dcf8d9ffa0899964b6eedce084973ca0f5d1a082c11fc88cedcddcdf0eacb4b1e992f108cdec9df2a4f702efa489fbb6fd01e3f9a683e28b01e39bc3e6a38501e1e1e5a596e14bfde281a0d94bdec1a28bd72dcbbae793cf14dcbdd1e6810f9993cd86c506f494c5f7ab0492bfc3c7cd0295f0c1eed37ea7c0ecbd4be4c0c18b19a1c095d919978e86d70fd0afcac1059ae598eb0596c48fcf039089c28d01b5ed86e30185adebaf3ccf82a124afb4c71386c69908d4b797059987c101ddd7eb01dca2cf0188a2a72db68d2c93d71ba0bb0cb1d5098ae90490c702bd9101a68f668d2e2bcf0f8d01ff001c029301a80100050293019702000f9d6fcd098601dee2e599e690e965a1a2aed1aac73ce0e1b5cab3911fe9c5a8a0f08f0ebbce86d4e1c108d6fbd0e687a702f2a99af7ad8d01e5eae79680fb01e58ca1cc9e9501e3d0fea69bb14ccea2b280a94caee0c48a872dfbe1b7ccff14f2b7f6aed10fa9a0bd99d506fbbda7ba9b0496f1caefdd029896f6bac37fadaa9acd4cb4e68ffb19bca285a919b1e4f5870fe0f6fb9105a0a7d3db059c8288ff0393b1b29d01b7addcd30186bb90df3d8f9ef124d5f8f7139adde908ddcdc7059ec89101dfc2db01de8bff0189b2d72de69d2c93d71bbdab0cbee50994b90494f702bfe101a7bf01ea00060293019d01001c0293019601020000109502000f9f6fcf098601df8086cd8ef1e365aec8e8efbfad3ce8def28fd99b1feddcafcba2c50ebdc1a1a29bab08d88dc794c3cd02f2d9ed86ebef01e688ffa8a4e901e5aaada8fdc701e3eef1b6abfb4cd8aab88ca34cb8e4b8a9ed2e81e6a1d49514f5979af7db0faba28b9c8706fcb2b3d2c90497b7ebe4df0298bbdd84817fbe87b0af4cbeeae9e919bfcea3a319b58fe2ed0fe2fff19b05a0fffb89059cd9e8950393e6b09f01b7c5e7b10186cce5b53d97a2bb24dae1bd139da0e308dee0ad059fa09b01dfe08901dea9950189c4dd2dec9f2c93d71bc0f912def90995d30495bd02c08b01a7d5668d2d2bcf0f9f01f7001b028c0110940200050a9e01fd02000fb56fe5098666c0efe9bba48f3dc0c38c89fc89209bda809dcd970ed2b4c5f697b908e4d2dd93daef02f6f0f4b19ea501e8d588f1afa301e7f5aea596ed01e6b7e3e7e2a94dc782fb8fe14da78fb787cf2ec49bb0a3871593afad9bc90fc1b3e5b6ad0786bab9dec3049dbcd5ebf5029bd0c5acab0180f6889fe54dad9ec6a319e4b4ece119d9e79acf0ff9e2848905a8cbac8305a49eff870398ad9ab50291aeeef301888f88e73defc9e9258fdfbf13b981a108ebaf8f05a6e98901e2a38301e0ea87018b8b9f2eaeb52c93d71be8d312f69309a2f1049bbf02c3d901a9c7668d2c2bcf0fb501ea001c028901fc01020000000fbb6feb098666e8e39895e2c13dd8bbc1d9eea720a89f969ce4b90ed88e95dec4f708e888c09f8fe102f882eadfdacb01e9afd1a89aed01e8cfd1bbb58301e791bd9894874de59b8db3cf4dc59b93e7812ed6a9eeb8c95d0007028901c7b8cfbdc3078999dea7cd049f8fb8cafb029cbef988e50181a89fe18b4dcbacd3ed19eeb9c6cf19e3e7e4810ffffce6a705aad4a28d05a6a69cc90399cc94bb02938fe29f0188c486e93e87d4c7259e999113c0ca8f08eee7c105a8f1a701e2fb8d01e1c1c9018bc1b12ec0bb2c93d71bf3bd12f69309a6bf049d9102c4d701aa8901820006028901bb01001c028901f5010006028901c36ff30986679dfd818eb5d93df8b1b3ef86cf20b8fbb3c6ae910edfdb8094ac9f08ecd099d980f902f9c5b39dd5d301eaa8b1f1aaa501e9c880aeb2cb01e88989d8d6af4e8dbba5e3b74dedaae4e6992eeebd96d5a1560007028201cfbf87c78b078cee8f898504a1a8bc9f83029dd293aedd0181eb94b8934df3bfbba519fbeabeb719f1939b991088a0becf05adb5bfc505a98599a1039ba08cc34000070282018ad9c13ea7e2ef25b1bba913cad5f708f3b2d905abd1cf01e3f0c501e2b6a1018c89c92ed8c32c93d71c81f512f69309aba7049fa902c5ff01aae166e12c2bcf0fc342001c028201ed01010000000fc96ff909863e90a9e9bef8ed20c5c0c9c5c5b30ee5b4cffcd9dd08f085fce4b5eb02fad7a9cc91f901eb82faa895ef01eaa2a3c4d0e101e8e2e389888d4eabd3b887a54e8bb6c1c5cb2f80cbd4eae356000701fe01d5c3f1cea1078fcdb3d28f04a2fb9efe89029ec0c78b9701829dabf9b94e91cdc8ef1a85ef98a519fb93e4cb108ebba0ed05afbeb5cf05ab8cb6e3039cbf86c940000701fe01bfd7c33ebfedcd25bff4fb13d29ee508f6eb8b05add9ed01e4c8cf01e38de3018cbfdb2eeac92c93d71c8cdf12f69309aef504a0fb02c6fd01aba366e12b2bcf0fc942001c01fe01e7010100000fe302000fcd6ffd098620cdeed89aaa9f0ee99b8597cdb108f2a9e9c1aeb702fbb8cdeb8fbd01ebbfaaccddcb01eadebafe8fc501e99ec9a9a9a14ebfe3c49f994e9fbeaa85972f8cd5a8f98f52000701fe01d9c78dd3850791b7cc82eb04a487e0e88d029f8a949e930182bee6a4fd4ea5d6fccb1a8cc7d4991a81e9c0971092cd8d8105b0ef84ab05acbbf58f039da982cd40000701fe01e380ef3ecff4e125c9c68713d7a4d908f990d705af8a8101e583ab01e3c88f018ce3e72ef6cd2c93d71c93fb12f69309b1a904a28702c7d101abcf3b000601fe01cd01001c01fe01e201000501fe01e102000fcf6fff098620d285dfc4dcd50eeb8e9fe5879b08f3bbdfefeadd02fbe99fface9f01ebddc2df81b901eafcc6daeef701e9bcbcb9b9eb4ec9ebcaab934ea9c29ea4fd2f92da9380a51facf6fdfa950fdbc8dbd5b70792acd89b9904a4ce81dd8f029faefae7d10182cfc3badf4eafdbd6b91a8ff3f2931a8594adfd1094d6838b05b1c7abd905ad93d4a5039dde80cf029481a7910189f4d5c53ed7f8ab25ceaecd13d9e7d308faa3bd05afe28b01e5a0d901e3e5a5018cf5ed2efccf2c93d71c97c912f69309b2c304a2cd02c7fb01abe566e12a2bcf0fcf0ed70ecb0ec50983038101e701a5694d372321150f0b07050301150fe0010200000fdd021d231c241c01010136040406120402010102010114050fdb0203029a00370101000100
      (by decide) ⟨940, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1861component_01Block25 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1861,1,true⟩,⟨1867,1,true⟩,⟨1877,1,false⟩],1879,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 4043 0x10ef02000ed76f8509860583d098a780cbc302a4c7adfabab9cd01d6c5b2e2aaeec161c2b9fe93bdef3ac1bcb28bd8a91ed387a0aad8f70df79ac8f0bfd908adf6abdd8ccf02e4d28ec9d9c501ddac8283f68301dcd0fbc1b48d01dbbac0f1d79349e480d6d28149c5d3eb91af2ca2b3cdcae7148fd1d1e7e90ee0e6c4c3cd06dac5f0cda3048390a9fb95028dea89e58b7ad3908b8549cbbced8318c3e9cf8118b9de84af0f96b5e0a90587bccae305848385fd0384bdf9d501b0cada9b0181bfa8c73aee9e8923a8c59f12bff3c108b4a8ef0585e5a901d7a1e301d68efd0184bb852c93d72c8dd51abf810c85af08eaab0481e502b4a301a1bd01fb000602a001d701001c02a001ee01000606d601e16f8f0986058786d1c2c3d8d502a68ed3cce4cb9b01d7d7c5ebc19dc76284f199cc99893ae9aaa8fac29f1ee7f7d8c096c10e80d9a89d95ef08b3cf9891c0a902e6c58885eae301dec2e697829501dde7a1d1a4db01dcd080c2aa854a96a287d68749f7e0c5e1c92cc0c7d1b3d1149dac99aedf0eeaed9b919b06df8edde4f50485ef9ed693028fa1f1cbcd7ba6d6c5a349fdcdc39518d4c4c18718cab286c90fa0e0fa9f058af5d3b50587b9e1eb0386c6cbd301b1c2ffbd018297c3f13b96aabf23c0ccd912ccc0c708ba868905899d9f01d8b4b501d7a0eb018595a32cb1e12c8dd51ad1870c8dc908f0ad0484c302b5f501a2ab65e32f2bcf0ee101fd001c029b01e10100050afe01d302000eed6f9b098602a7fde795fdc6df01d986f6a9dc899b62d4cd87a9ecf53b9994d1998e931f80fecf8d93cd0e8c8b8185fda308bab9e783cb9502e8e8cd81998701dff7deadf79101df9bcfb1929f01de83b3a38dc14ad2ca8fa7db4ab3efe5dbb52ce4dfd5fe9d14ade5d5d0d30ef6f59cd4df06e4ccc79af1048994aadcf70290febaf9e97c8af7f1c74ab9e1c49118e8cb96db18deb0bcb50fad94e693058f86f7b1058bc89cef03898494b701b2d3ac99018381b1bd3bc6b9b323ddbc8512dbd09b08c0f5f5058dad9301d9e4b101d8cfef018681c72cd5ed2c8dd51ae6db0c97b508f7c90487e702b7f101a3af01f20006029b01ed01001c029b01d20100050af601cb02000ef36fa1098602a8f5b0faca84c101d9decec8e9bf8562fcbafe98d6eb3bb189e5a8b48d1f8dc28ab3d2930e91e3edbab0fd08bdef8ebcd0cb02e9faafbef09901e0d29ab9b1cf01dff5e6a1898101dedd8cd3bf9f4af0de9390c54ad1f7b5d8ab2cf6ebd8a3c314b682b3e1cd0efcf99db6c106e7abbbf5ef048ae6f0e0a90291ecdfd0f77cbd88c7d94ad7ebc4cf18f2cec1c518e8afd7ab0fb3aedc8d05918fc9af058dcfbab1038aa2f8e901b39bc2c70183b6a8a33bdec0ed23ebf3db12e3988508c4adeb058fb58d01dabcaf01d9a7b10186b7d92ce7f32c8dd51af1c50c9cab08fb970489b902b8ef01a3f101f20006029801f301001c029801ca0100050f8e010ef96fa7098602a9ecfadf96c2a301dab6a6e7f6f4ef63a4a8f587c0e13bc8fef9b7da871f9a85c5da90d90e97bcd9eee4d708c1a4b5f5d68102eb8c91fcc7ab01e1acd6c4ec8d01e0cffd90ffe301dfb6e683f0fd4b8ef296f9af4aefff85d5a12d88f7dac8e914be9f91f2c70f82fd9e98a306ea8ab0d0ed048cb9b6e3db0292db84a8857cef999deb4af5f5c58d18fcd1ecaf18f2aef2a10fb9c8d2870593989bad058fd6d7f3038bc1dd9b01b3e3d8f50183eb9f893bf6c8a723faabb112eadfef08c7e5e10591bd8701db94ad01d9fef30186edeb2cf9f92c8dd51afcaf0ca1a108fee5048b8b02b9ed01a4b301ef00050298010ef902001c029801c30100060298018b6fb9098602acd3d88cfbfbc901dcbdafc59f96ad649bf2d9d3fec33c90deb5e5cbf51fbfcff7cdccab0ea8c79f8bffe508cbc4aca0e6a302eec1b9b5cce101e3bc8ae79bc701e2dec1e0e48901e1c3f29586974be9aea2b3ed4bca95f5cc832dbf9be1b8db14d6f5aca5b50f9589a0bdc906f2a78ee1e70491b188edf10295a5f2adaf7e85cba0a14bd093c6c7199adbeced1990acc3830fcc96b3f50599b291a70595ecb0b9038f9e8ab101b5bc9bff01858a83bb3cbeded524a5d2b31381b7ad08d28dc30597d4f501dd9ca701dc85b9018890a12db08b2c8dd51b9ced0cb0830989cf04908102bce701a5f901ee00060298018b01001c029801ad0100060ce7018d6fbb098602acfbc683eae5bf01dcdaccfaa3d2fb64a997abf8f7953c98dae795adf31fc3e6b6858bed0eaaba98c8918308ccd68edebdb502eef284f4e9e701e3da9eeb84b101e2fcc9b0e0ff01e1e1e5a596e14bf3b4f981bb4bd498baf5d52dc59fe29abd14d9d4a180b30f978acbb3bf06f39c8b80910491f7a099d70295cad3f5897e96a692a74bda96f1b1199e87d0bb1993d6f6d50fce9f85f3059a8aacd10596c48fcf038fd3819701b5d4a3b901859bd5dd3cc6e19324aabaa51383f9fb08d3a0950598acf301ddb9d101dca2cf0188a2a72db68d2c8dd51ba0bb0cb1d5098ae90490c702bd9101a68f668d2e2bcf0f8d01f5001c029301ab01010000109902000f9d6fcb098601dec4b8a2c7b7eb6593bcbea0bca53cd8bdf293bde31fe59aa9c187fd0eb9d1e4a99af308d5e4a2cbf6c502f1f6e0eed29701e5cbbf89cb8101e4ed86b0c8af01e3d0fea69bb14cc3eaadeeab4ca4ace5c2e52df5bfe8a8cd14efcbc6d8a30fa795a2e2ef06fac3ecf2e10496a8daf8870297f0e0b2d97f9bfda2d74caab1c88119b8e5edab19aeaa93e50fdee495e3059fcc87a1059c8288ff0392fab7c701b794df890186a8e7ed3d86f58324d0f9b513988eeb08dcb5a5059dece301dfa4a101de8bff0189b2d72de69d2c8dd51bbdab0cbee50994b90494f702bfe101a7bf01f000060293019d01001c0293019801020000109702000f9f6fcd098601dee1d5d7cbf4b965a0e190c5b4f73ce0baa3c39fe11fe9b0e7f8c7bf0ebbc4dde5ac9108d6f68589cdd702f2a7acadef9d01e5e9d38db3eb01e58b8e80c5a501e3eef1b6abfb4ccdf184bbf94caeafaaecb72dfbc3e98aaf14f2aabbb3a10fa996cdd8e506fbb8e9918b0496eef2a3ed029895c1fab37facd894dd4cb4b4f2eb19bc91d0f919b1d4c7b70fe0ece7e105a0a4a2cb059cd9e8950393afaead01b7ace6c30186baba8f3d8ef7c124d5e1a7139ad1b908ddc7f7059ec4e101dfc1cb01dea9950189c4dd2dec9f2c8dd51bc0f912def90995d30495bd02c08b01a7d5668d2d2bcf0f9f01f7001b0294011096020005029401ff02000fb56fe3098601e1a3999efd8f9366b2f499dbe3fd3db892c2d0d5cb2097a896db82950ed0b595fae9db08e3b9c0b08c9d02f6bdeae5aedf01e8b5afb7b4f901e7d5e1f0a3b701e6b7e3e7e2a94dbcbabd91d34d9ccba5b6bd2ebdeff1bde51590bebf9c8b0fbfa5a5e9f70785bfbfded9049cf2f385cf029ba9f38f910180e4bffb9f4da2d9c9f919e0f398d319d6a6ffbd0ff7cbedcb05a7eecf9905a49eff870397f5c98f0291aeeef30187fcc3853de792eb258ad88d13b6ae9308ea94fd05a68ccb01e2849901e0ea87018b8b9f2eaeb52c8dd51be8d312f3c909a2f1049bbf02c3d901a9c766d32d2bcf0fb501f2001c028c01fe010200000ff902000fbb6fe9098666dae290cacdf33dd087d6dffbc520a3ebd281c0db0ed68e82af9db508e6eee7e991d302f7cfcda385f101e98febc2efb701e8aff8e09a9901e791bd9894874ddacec0fabd4dbad2f5b3b32ecffbf3e38b600007028901c5a9a6cbd907889eb4b9d7049ec5b98981029c9897e69f018196d0d1b14dc0e3cab719eaf6c3bd19e0a69ab30ffde5e3c505a9f7a19705a6a69cc9039994adc10292eaa4ad0188b1b9eb3dff9aa525998fe313bdf5fd08edccf305a894c501e2dc9701e1c1c9018bc1b12ec0bb2c8dd51bf3bd12f3c909a6bf049d9102c4d701aa8901820006028901bb01001c028901f801020000000fc36ff10986678ff4d9deb0bb3deff99c9f83bd20b4c5cbdfbee30eddd9e89fe2ad08ebb5f1dfee9b02f991fb9ffa8901ea88bbd292df01e9a897a08df101e88989d8d6af4e82e99bb0f54de2dd8ad9fb2ee88bf6ea935d0007028201cdaed2a3b1078bf2a5b2ff04a0de96b899029dab9e85870181d9bc99c94de8f0f5df19f8a5d1f519edcfe8fb108688abbd05acd88ebf05a98599a1039ae888d940000602820188f882f33e9fa49d25acafab13c880b508f297bb05aaf4bd01e3d1bf01e2b6a1018c89c92ed8c32c8dd51c81f512f3c909aba7049fa902c5ff01aae166d32c2bcf0fc343001c028201ef010006028201c96ff709863e87eeb0aea9b720c1898785fda90ee3b2d4d4968708eeeb9998f3d102faa3ddddd19b01eae2f7ddcd9d01ea82ae9084d301e8e2e389888d4ea0fd9f99df4e80e4dad6f12efa97f98fb94f0007028201d3b2d38593078ed19a8dfd04a2b0dcbbcb029e99c2dc9501828bccefdb4e86faf69d1a82a8fcdf19f7cf83f1108ca2a1b705aee0e0bd05ab8cb6e3039c86ed8b400007028201acf9d93eb7abd725bae78113cfc89f08f5cfb105acfcb701e4a9bd01e38de3018cbfdb2eeac92c8dd51c8cdf12f3c909aef504a0fb02c6fd01aba33b0006028201c901001c028201e9010006028201cd6ffb09863e97e7938dedb320c9b683f4fcad0ee798c7ccb8c308f18ede94a1f502fb84f4dc8ba701eb9f9fe59ef101eabebdaffebf01e99ec9a9a9a14eb58accb4fb4e94e9e5aa952f869ffad2fd4f000701fb01d7b5a8f0ff0790bb92cad104a3bd8b9397029ee385ebc90182ad82d3e74e9b81cbf11a8980c3fb19fea3eb951090b3c5b305b091979105acbbf58f039cf0dad740000701fb01d09e9d3ec7b0d325c4b6e513d4cdbb08f7f4d505aeacb301e4e49101e3c88f018ce3e72ef6cd2c8dd51c93fb12f3c909b1a904a28702c7d101abcf66d32b2bcf0fcd42001c01fb01e501000601fb01cf6ffd098620cdccc2acbbef0ee98bc188c9e108f2a0c0d1f98702fbb5c09ba8ad01ebbdb3e987db01eadcc4fffbb501e9bcbcb9b9eb4ebf91a382c94e9eecaad3e72f8ca3fbb4df48000701f401d9b6d3e6f50791b08ee8fb04a483a2befd029f87e7b3a30182bdddc5ed4ea584f6db1a8caca7c91a81ce9ee71092bc97b105b0e9b2bb05ad93d4a5039da5d1bd40000601f40189e1f0bf3ecfb39125c99ed713d7908908f987a705af84b101e581bb01e3e5a5018cf5ed2efccf2c8dd51c97c912f3c909b2c304a2cd02c7fb01abe566d32a2bcf0fcf43001c01f401e301000501f4010fd3708109860eecf1b480ec9d08f4c485cda7ab02fc96d799e2b901ebf9dbf0d9af01eb98d49ff5a101e9f8a2d9daff4ed39ed09de54eb2f1b5a78b2f98abfcf8a31fa8d4a09caf0fddb9a9d2e107939a87a5cf04a58fd196c9029fd1aac2d70182df93a9f94eb98bccaf1a9383eee51a88a3868b1096cdbbad05b299e98f05aec392d1039e8fbf890293dbd9e3018a8595833edfb88d25d2eebb13dc95a508fbaccb05b0b4ad01e5bc8f01e49fd1018d99f92f88d32c8dd51c9ee512f3c909b4f704a3d902c8cf01ac9166d3292bcf0fd30ed50ecb0ec50983038101e701a5694d372321150f0b07050301150fdf010101f100390101000100
      (by decide) ⟨939, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1861component_01Block26 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1861,1,true⟩,⟨1867,1,true⟩,⟨1873,1,false⟩],1875,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      32 4327 0x10f702000ed56eff09860581c98fc9d8aa8502a3cfe495edfbeb01d5eddac39db8d7619acc87a4d3f93aa9c79dfcb2af1ec6c3e5849ab10df1c1dcbc8bff08aac184a4879902e3c0ac8c82b301dcd1c5f8bbc501dbf6e4d1bdab01db9ccde1c6c949c5ecd2e99749a7cc9b94b92c90a7cba5c11487b4f3d6ef0edae2c3e1eb06d7e6fbf2a50481bde3f7e3028cfbe58dfd7aa0ffb4f349adb2ecc518b9e6a49718afdee9b90f909beaaf0585b3f8e50583aba6e703839f95a301b082c3ed01818ab1e13ad696cf239a8dc912b8abd708b0f0f90583ddaf01d6c9e501d5f1e70184a8ff2c8dd52c81d11abbb30c83dd08e99104819f02b3f901a1a701fb000602a001d501001c02a001f601000604c301d76f8109860582a0cff38c85e702a3f7c79d85bce901d68aeffbd9accd61a7ed89d794a33ab1c1b9818c951ecad991d5f48b0df3b493d5cc8508abd2bf80948302e3f0eaaadc8101dcefd1dfaea701dc94e487f5a901dbbac0f1d79349cff0caba8d49b1cc82d1e32c96a9f9bcbb148a9388d5d50edce3a8bee906d8dbd89cc7048283e89191028da0bcd28f7ab1d5dfc149b7b3b9a718bd91938d18b388a8e30f92a3f49505868bfc8705848385fd0383d3fdd101b09ac4df01819bff9b3ade96f5239ef49312baedcd08b283a30584b59501d6e78701d68efd0184bb852c93d72c81d11abf810c85af08eaab0481e502b4a301a1bd01f6000602a301d701001c02a301f301000506d301e702000ee16f8b09860585d691c28ed0d102a5beb6c0fb81df01d79cdb9684f09b61ea9295d3d5f53ad9a4c098cd931edfc3f0eeb4cd0dfcf0a7d58ca308b1a9e4ccd49502e5e3a1c49c8701de868ce1ec9101ddaae1988d9f01dcd080c2aa854a8284a0cedb49e3cb8884b52cb4b5e0af9d1497e9f1cfd30ee6e7a08fdf06dda3a5eff10484e1fd8ff7028ed7f2a6e97b8585b4c749e9b6b99118cde7bddb18c3d7e5b50f9ccca5930589c48cb10587b9e1eb0385dc87b701b192c9990181f482bd3b8698b323b6f58512c7b79b08b7def50587ec9301d7f9b101d7a0eb018595a32cb1e12c81d11ad1870c8dc908f0ad0484c302b5f501a2ab65e32f2bcf0ee10281001c029801e60100050b81010eed6f97098602a7ad88ec8887d301d8cbdbe8eca7df62b9d8a482d7f13b8981e2b4e7f71ef8c3fcd8cee90e889ef2ee8cc708b892c4f5a19102e88696fcb5db01dfbad3cb9cdd01dededddedd9301de83b3a38dc14abe9beeb49f4a9fc9f4f4b12cd8c3f5b8f914a89eefc8b70ef2ebfcbdd306e2dfcfedbd04888696a88b0290b3ffbfd57be98bb49b4aa5ba85dd18e1e8d79f18d7d0e1b10fa8fcdff7058dd49ffd058bc89cef038898f9cb01b2a2cec50182ddd3993bb69a9723d3dcc112d6c2df08beccf1058bfaf701d9a8fd01d8cfef018681c72cd5ed2c81d11ae6db0c97b508f7c90487e702b7f101a3af01ef0006029801ed01001c029801d70100050af9010ef36f9d098602a8a4b281cecacd01d9a39c92a083c162e1bbab9a98ef3ba0f0b3c2f5a91f858482cddbf70e8df698baccd908bbc6f589c7cf02e997d1d8c2c501e094f6fff58301dfb8dc82858d01dedd8cd3bf9f4adca7d5a7814abdc9abacaf2ceacafffde714b0b9aec4e90ef8eeaad4cd06e5bde4eca30489d8a2f4950291a2868c8b7c9b8eb4854ac3bbec8318ebe9a48118e1cd9faf0faf94fda9058fdca9e3058dcfbab10389b7b2d501b2ead19b018392bbc73bce9b8923e2909f12de88c108c283ef058e82a901da80e301d9a7b10186b7d92ce7f32c81d11af1c50c9cab08fb970489b902b8ef01a3f101ef0006029b01f301001c029b01cf0101000010c902000ef96fa3098602a99bdb97958dc701d9fadcbbd3dfa363899eb2b1d9ed3bb8df84d182db1f91c488c2e9850e93cdbe878ceb08befba59dee8d02eaa98cb4cfaf01e0ef9ab4cda901e092daa5ad8701dfb6e683f0fd4afab3bc99e34adbc8e1e4ad2cfcd28ac2d514b8d3edc19b0efef0d8ebc706e89bf9eb89048baaafc09f0292908cd8c17ccd91b3ef4ae1bdd2a918f5e9f0e318ebc9ddad0fb5ad9adb0591e4b3c9058fd6d7f3038ad5ebdf01b3b2d3f10183c7a3f53be69bfb23f0c3fd12e5cea308c5baed059089db01dad8c901d9fef30186edeb2cf9f92c81d11afcaf0ca1a108fee5048b8b02b9ed01a4b301f80005029b010ef902001c029b01c8010005029b01b302000f8b6fb5098602ac81d6d7e8d6b501dc819db7eef2c96480c7c7f89ce73c80aaf7fbaaf11fb7849aa290af0ea4d3aeeccda108c998b5dae1c702edddbcc8f5ed01e2fe84d2d69b01e2a0d58fa4f501e1c3f29586974bd4d6f0f2894bb5c7858ca72db2e7aa919f14d1a3aab6b10f90f7e3b0b506f0b6b8e7bb0490a0d5a4bd0294daa0bde37de39ab3ad4bbbc3859b1993ebd7891989bf97a70fc7f5f2f10597fcd0fb0595ecb0b9038eb196fd01b58adbf30184e5dcff3cae9ed1249bdf9712fc9fc908cfdfe705969ff101dcdffb01dc85b9018890a12db08b2c81d11b9ced0cb0830989cf04908102bce701a5f901f20006029b018b01001c029b01b20102000010b102000f8d6fb7098602aca9b9df8097b301dc9eb2f0aae6bf648de8caaadd913c88a5938084d71fbb99c6f3ea890ea6c5e6868da708caa9f0b6eeb102ee8dfae7cfbb01e39c90b9c8fd01e2bed4c5dcf301e1e1e5a596e14bdedae8c2ff4bbfc6ecc9d12db8e9d8a89914d481bfb5970f92f8c88db306f1ab9591dd0490e6d9bdeb0294fef881f57df3f0ddfb4bc5c3d1fd199796c5ff198ce8d6d10fc9fdfcd70598d4d49d0596c48fcf038ee5ffab01b5a2dce50184f7aab93cb69ef724a0c5e112fee1bf08d0f2910596f7d701dcfd9d01dca2cf0188a2a72db68d2c81d11ba0bb0cb1d5098ae90490c702bd9101a68f668d2e2bcf0f8d01ff001c029001b00100060cce019d6fc7098601de87deb48a85ef64f7f0ddbedfe13cc7f6eba5d3871fdcc4ac81b7d90eb5d99fd28dd708d3b5c697d58102f191ecdd9cab01e58ceef0df8d01e4aecff99ce301e3d0fea69bb14caefaa5caaf4c8fc5a8b4a12de8fcc9dfe914e9f2e7abc70fa2feedf5a306f8d0f7e3ed049596fb88db0297a4b4a3857ef9a3b2eb4c95c8b88d19b1edbdaf19a7b4d1a10fdabecb87059e94eead059c8288ff03928cc29b01b6e2e3f501868496893cf6a1a724c6fab11392f0ef08da84e1059cb68701dee7ad01de8bff0189b2d72de69d2c81d11bbdab0cbee50994b90494f702bfe101a7bf01e600060290019d01001c0290019d0100060290019f6fc9098601dea4f3ecc5f9e5658591dff1a08b3ccff186aaaced1fe0d9d8d391b30eb7cbd6ebcddd08d4c780f3e1eb02f1c2aafbf5f901e5aafad7d1ef01e4cccfafd4e101e3eef1b6abfb4cb8fe9d9ba54c99c58ff1cb2deefef7f6e314ecd0fcaaad0fa4ffd2d2a106f9c5d48e8f0495dcffa2890297c98be7977f89f9ddb94c9fc984ef19b598aca519aade90cb0fdcc6d4ed059eecf1cf059cd9e8950392c1aac901b6fae4e7018695e3c33cfea1cd24cbe0fb1395b2e508db978b059d8ded01df84cf01dea9950189c4dd2dec9f2c81d11bc0f912def90995d30495bd02c08b01a7d501e600060291019f01001c0291019b0100060ab001b56fdf098601e0e5dfd9d8f4f76696fcfa9ce3d93da7b1afde88cf208ec4c3d5ec910eccb6b6848e9f08e18786e8eef902f5d7d7cdcfd301e7f5fcc3c0a501e796c986bccb01e6b7e3e7e2a94da7a9c195b74d87c38294992eb198f3f3a1158adce39d8f0fbb88a6d18b0783c9cbdf85049bdfadb983029adcced4dd0180c1afb2934d8dcfd1a519d9eff0b719cfa6c9990ff39fc0cf05a6b595c505a49eff87039786a6c30291aeeef30187d7b7c13dd6a4ef2580c9a913b187f708e7e0d905a4d3cf01e1c6c501e0ea87018b8b9f2eaeb52c81d11be8d312eeb509a2f1049bbf02c3d901a9c766b72d2bcf0fb501ee001b028c011083010100000ffd02000fbb6fe5098666bee081b4a4d73dbfa080ec9681209b84c9caf99f0ed28ddbd0ceb108e4bbb6fd95b702f6e992a9dcbd01e8d09ff898cb01e7f0c7a9e4c501e791bd9894874dc5b5a888994da5c2b8cc972ec39ffeb88f610007028c01c18ad4e8850786a7e0ddeb049db1ba858d029bcad5a1930180f3b2b1fd4dabd1b7cb19e3f0bd9919d9a387970ff9b7de8105a8bd9fab05a6a69cc90398a4dfcd02929fa8c901888c9fef3deea5e1258efd8713b8cdd908eb97d705a6db8101e29eab01e1c1c9018bc1b12ec0bb2c81d11bf3bd12eeb509a6bf049d9102c4d701aa8901820006028c01bb01001c028c01fc010005028c01f502000fc36fed098666f3e48afea5ff3ddf88ecfefd9920abd9fc91e0870ed9d7b8b6cec908e981a1edc8df02f8ab8ba4c2f501e9c8cf93e3d301e8e8c583c4bd01e88989d8d6af4dedc586cbf14dcdc1d6c1bf2edba9b793f75a0007028501c98de7dbfd0789fad286f3049fc9caeac5029cddb3b1db0181b68bdcb54dd3d3ead319f19bf8f119e6c984bf1081d8859905ab9dacb305a98599a10399f8818540000602850188d2d5d73e8ea6f925a297af13c2d5b108efe0ff05a9ba9901e393b301e2b6a1018c89c92ed8c32c81d11c81f512eeb509aba7049fa902c5ff01aae166b72c2bcf0fc343001c028501f4010200000fef02000fc96ff309863df6f7be8d8acb20b89a8286ed950edfaede838edb08ecb5d281ef9d02f9bcc680cfdf01eaa2f2c8bbf901e9c2c3a6ecb701e8e2e389888d4e8bd0edbed34debc18cf9bd2eedb0c1d8e5590007028201cf9095f2f7078cd8e785d904a19bd7b6cf029dcbb9fe910181e88edc9f4df1d5d0f919fb9cc5d319f0c5c2bd1087f0a2cb05ada5b69905ab8cb6e3039b96ba8f40000702820187be853ea6a7eb25b0cb8d13ca9b9308f397fd05abc1cb01e3eb9901e38de3018cbfdb2eeac92c81d11c8cdf12eeb509aef504a0fb02c6fd01aba33b0006028201c901001c028201ee01020000000fcd6ff709863e86ebf496be9720c0c4dbaaa0c90ee393ccb68ee708eed8c7ba88f102fa9dc2be82fb01eadf8a96a1bd01e9fec293dcb301e99ec9a9a9a14e9fd8dce0bf4dffc0dbf4912ef9b59e86d9560007028201d391dfacf3078ec29fda9d04a2a7dfe9ab029e94e986b5018289bbb1bb4e85d6eabd1a81f2a3bf19f798c191108c80b69705aed5bcdd05acbbf58f039c808aeb400007028201aad8f93eb6a8b725ba98a113cf9eff08f5bcd105acf19701e4a5dd01e3c88f018ce3e72ef6cd2c81d11c93fb12eeb509b1a904a28702c7d101abcf3b0006028201cd01001c028201e9010006028201cf6ff909863e8ee68f9b97fd20c4da87fbfaa30ee58683cfceed08efea829695db02face80dcdcc901eafd95fd949f01ea9cc1ca94b101e9bcbcb9b9eb4ea9dcd4b1b54e89c0c3b1bb2effb7cc9dd34f000701fb01d592c489f1078fb6fc84bf04a2ede482d9029eb9c0cac701829a91dc894e8fd7b79f1a859d92b519fac280bb108e88bffd05afadbfff05ad93d4a5039cb4f39940000701fb01bca6b33ebea8dd25befeeb13d1e0f508f6cefb05adc8fd01e4c2ff01e3e5a5018cf5ed2efccf2c81d11c97c912eeb509b2c304a2cd02c7fb01abe566b72b2bcf0fcf42001c01fb01e701000501fb010fd36ffd098620cd84e19fadd70ee8eaf282cef908f28cf7ceafaf02fbaefd9a8fe501ebb9adcaf9e301ead8c0b784ad01e9f8a2d9daff4ebde4c3d3a14e9dc092ac8f2f8bbca8cbc71fa08ee4e0e30fd9948dc3ed0791a0b4d98304a3f9ecb5b5029f82efd2eb0182bbbeb1a54ea3d8d0e31a8bf2f0a11a8194ff8f109298d3c905b0ddc6c305aec392d1039d9ec3f5029390bf870189dfc1a73ecea9a925c8cbff13d6e4e108f8f3cf05aef8c901e4fdc301e49fd1018d99f92f88d32c81d11c9ee512eeb509b4f704a3d902c8cf01ac9166b72a2bcf0fd30ed10ecb0ec50983038101e701a5694d372321150f0b07050301150fe3010101f8003d0101000100
      (by decide) ⟨937, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1861component_01Block27 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1861,1,true⟩,⟨1867,1,true⟩,⟨1871,1,false⟩],1873,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 4609 0x10ff02000ed16ef9098604ffc2cecdbd96df02a2d8bb80a7b8f101d5969a99e9dcf560f2e9808d92fb3a91d8cceea4fd1eba83df8f8da30debeab6efcbed08a78cd48fe0db02e2aef1aff5c901dbf7a2c3e39f01db9ce6ae95b101dae0e7c1a5b549a7e0ebf6b54989cce4dcbb2bfea0c0e0d313ff9ab4dabd0ed4e095caf106d588e6f3bf03ffebd7abd9028c8ddec1c779eefcb589498fb1869f18afe5d7b518a5e2abbb0f8a83ccfd0583abeeff0581fbe8bb038280dc9901afbac1970180d5c9b33abe95dd238bd9eb12b0e5f508adb9fb0581d5fd01d5f1ff01d5b7bb018484f32c81d12bfbcf1ab4970c80b908e6dd04809302b3a501a0fb01fb000602a301d101001c02a301fe01000502a301f902000ed56efd09860580f1b7aacaf49b02a3a7f69eff91f501d5d0bd8e98fc89618da7b4ffdba73aa1caecccd0b11ec2ada6ccdaef0defcee2fffae108a9afa1e6b08702e38fe0cce5ad01dcb3b1f4d2db01dbd8dd81c0b501db9ccde1c6c949bbe5fc9bc9499dc9d5eae72c8aa3cac3df1484d5fefbf10ed8e198ebf506d6f1ffd3fb0480f7cccbfd028cd783c6a37a90a4c2ed49a3afc1db18b6bac0c918acb4b5e70f8e9398b10584dbddbb0583aba6e70382ea9ebd01afeabcb30180f8dfbf3ace94912395a5d712b5e98908afdea7058385b101d6acbb01d5f1e70184a8ff2c8dd52bfbcf1abbb30c83dd08e99104819f02b3f901a1a701fa000602a301d501001c02a301f801000508f601f702000ed76eff09860581c8ebd991e2f902a3cfd3eeaafeb701d5edcec8b0cbd3619ac6cfb8ffbd3aa9c3fcbbe68b1ec6c28aabc1d50df1c0f988929b08aac0c8d1d7dd02e3c0989b9d9f01dcd1b9cd8ab901dbf6d8ab95f701dbbac0f1d79349c5e8c4ae9349a7c88eb1fd2c90a58fb5a51487b3e48ccb0edae1dabcb706d7e6cc84990481bdc79c8f028cfbd688d17aa0f8c9df49adaedfb918b9e4f59318afddbafd0f909afe8b0585b3d4d905848385fd03839effcf01b082ba8101818aaac53ad693ab239a8bcd12b8aad308b0f0bd0583dd8b01d6c9d901d68efd0184bb852c93d72bfbcf1abf810c85af08eaab0481e502b4a301a1bd01fa000602a001d701001c02a001f601000508ee010ee16f8909860584fdf1c1f48ccf02a596a7fb869d8101d6ffa5eba6d9c561dce2d3d7b4ab3ad1a1cbe7d2cd1edba9fd85c3d30dfafbe7b187bd08b0978aea9e8b02e5b2aea3b4d901dde7e087a18f01dd8cc0fbc1c101dcd080c2aa8549f7f5ad8b8549d9c0a995eb2caeace7ed83149588dde08d0ee4e4a2cf8106dcadc9f5af04849bacace9028eb2f2d4b77af49cec9949dfaaf48f18cab8fc8518c0aad4eb0f9ac1facd0588eba8ef0587b9e1eb0385a6e5a901b0faae870181e2a1e33afe8fad23b2899b12c4f2c508b6cbab058793cd01d7dbef01d7a0eb018595a32cb1e12bfbcf1ad1870c8dc908f0ad0484c302b5f501a2ab65e32f2bcf0ee101fe001c029801e90100050fa4010eed6f95098602a784d9d78da88d01d8ae8ec8b4b78162ac9df2af8daf3b80f8ab82d4e91ef4a6d3beacb70e86a8ebe2949908b6fef3ee8c8f02e7d4fbfa848501df9c8e99efc301dec0a4f5c2cd01de83b3a38dc14ab484ddfac14a95b6fcc0ef2cd2b68596a714a5bbbcc4a90ef0e7acb28d06e1e99496e30487bf8c8dd502908ee1e2cb7bd89595c54a9ba6a6c318deb7b7c118d4a0f3ef0fa6f0dce9058cfaf4a3058bc89cef0387e3ac9501b28a9fdb0182cbe4873bae8ac923ceecdf12d3fc8108bdb8af058ba1e901d98ba301d8cfef018681c72cd5ed2bfbcf1ae6db0c97b508f7c90487e702b7f101a3af01ef0006029b01ed01001c029b01d901000506ce01d302000ef36f9b098602a7fbf2c590edd301d985c2f6fba5df62d3fbc1daf9f13b98e3dad095f71f80e4fedae0e90e8bffadfadac708bab2e8b0839102e8e6a2e5abdb01dff6a5a396dd01df9a96f2c39301dedd8cd3bf9f4ad28cb6b29f4ab3b2a696b12ce4bad3eaf914add4ebf6b70ef6e8f1a3d306e4c6f9a7bd048990fbfe8b0290fcd9a9d57c8a91aa9b4ab9a3ffdd18e8b6d59f18de9c83b10fad888df7058f82d9fd058dcfbab1038981cfcb01b2d298c5018380c5993bc6889723dd9ec112dbc0df08c0eef1058da8f701d9e2fd01d9a7b10186b7d92ce7f32bfbcf1af1c50c9cab08fb970489b902b8ef01a3f101f20006029b01f301001c029b01d201000506ce01cb02000ef96fa1098602a8f38bb394b39901d9dcf7a5c294bd62fbd99186e6b33bb0cf8a9dd7851f8da3a9f7959b0e91d5f093a0f508bde6dcf1fa9302e9f7c9d0d3b101e0d0bcacbdf701dff488efc3d901dfb6e683f0fd4af0948ee9fd4ad1adcfebf32cf6bfa2bfcb14b5ee9ba8c50efceab6959906e7a4deb897048ae2ebeec10291ead0f0df7cbc8dbef14ad7a1d8f718f2b5f2fd18e89792f30fb39fbf8505918abfd7058fd6d7f3038a9ff38101b39a91af0183b5a6ab3bde85e523ebd0a312e385bd08c4a5b3058fb08501dabad701d9fef30186edeb2cf9f92bfbcf1afcaf0ca1a108fee5048b8b02b9ed01a4b3668d2e2bcf0ef901f9001c029801ca01000606c6018b6fb3098602abd8d5fd9f83eb01dbe394b196e0d763f2f1ff8aabf93bf89199869aaf1fb2deabccb2b10ea2d9b6dcf3ff08c882bab7df9902edabbe92cab301e2df81c8b3c501e281dee6c5ab01e1c3f29586974bcaab9891974bab9fccecb92daccd8ebdc114cebaa9beef0f8eef84e9eb06efbe8deaa5048fd8bbbfe30294b4b7c5fd7dd281fcf34bb19ae4c51990b3cc97198688c1b90fc5e5d2af0597a1f0e50595ecb0b9038dfadda301b4f1fbed0184d3c9e13ca5fecf2496e5c912f9d3d708cec8f90595c5af01dcc1e501dc85b9018890a12db08b2bfbcf1b9ced0cb0830989cf04908102bce701a5f901ee0006029b018b01001c029b01b50101000010b302000f8d6fb5098602ac80b3cccaf0ad01dc80a5ebaeb0a164809199c3d08f3c808aa8f5b0891fb6f38fab99970ea4cbcce58bb908c993e1a386ef02eddbf5e182a501e2fd89a0eba301e29fda909aed01e1e1e5a596e14bd4ade0a3e14bb59e85b3cf2db2ced3af8714d1988ecfc90f90efc6baad06f0b2da9ac304909eb68ff50294d98a88ab7de2d683e54bbb9a82a31993de80e11989b1c6cf0fc7edb8890597f9e8830596c48fcf038eafbeb501b589f9bb0184e594e73cadfde9249bcbbf12fc95a108cfdb8f05969d8901dcdf8301dca2cf0188a2a72db68d2bfbcf1ba0bb0cb1d5098ae90490c702bd9101a68f66a92e2bcf0f8d01ff001c029301b20102000010a102000f9d6fc5098601dde9b1bcebacf164ea8aed8df1bf3cbfd3a7eeddd91fd899ada1cfc70eb3dcfda6c78908d29e97fdc49f02f0dfb2d4c1b501e4edc6e4a99301e48fb4ddc6fd01e3d0fea69bb14ca4c2a1b8b14c8591c9ecff2de2dafabbb714e786b7d5990fa0f3d3bebd06f7d7bd9cb30494ce8b91850296fe9e9b9b7ee7f6baf54c8b93f09319aeb1a5b119a3f9efff0fd8abe5d9059db9a1f3059c8288ff0391d5c7c501b6c9e6ab0185f1ed973cedf7b924c1faef1390a1f108d8ecbf059bdad901dec8f301de8bff0189b2d72de69d2bfbcf1bbdab0cbee50994b90494f702bfe101a7bf01f000060290019d01001c029001a001000510c3010f9f6fc7098601de86c2f782fcbb64f7aa87c795d53cc7ccb7ddf3b31fdcae9180b6ad0eb5cf93aedec308d3afbee8ebf502f18feaa2f9a701e58bcebce0f101e4adb0879cbf01e3eef1b6abfb4caec4e9cafb4c8f9082b4952de8dcbfacfd14e9e49ce5f30fa2f4958eff06f8cc89ccd104959485e1970297a2f0ddc97ef8cac1e74c95938df119b1dbd9fb19a7a2f5950fdab3cbb3059e919991059cd9e89503928aa8d701b6e1e3f9018683b89d3cf5f6d324c6e0e51392e3bb08d9fed5059cb2b301dee69101dea9950189c4dd2dec9f2bfbcf1bc0f912def90995d30495bd02c08b01a7d501e700060291019f01001c0291019d010006029101b56fdd098601e0c782f786e7e9668981aabda3c73d9f80e6a4e291208a92da93a18f0ecab78688e0c108dfedea85a0a702f5a4ce81e08d01e7d6a389c5fb01e6f6fcd1c99501e6b7e3e7e2a94d9ce18397a94cfcfef0c3872eaaedb58dff1587ebf59dd10fb8f9e784d50782ced1df9b049b95cad2dd029ab5fcb7c30180afe78dcd4d838ad4fb19d6ae9ca919cbe6ae870ff189aa9105a5d8b8db05a49eff870396ced59d0291aeeef30187c4f1df3dcdedf124fbc1f713aeb4e908e6c6c705a3f79101e1a7db01e0ea87018b8b9f2eaeb52bfbcf1be8d312ebeb09a2f1049bbf02c3d901a9c766a92d2bcf0fb501ee001b028901108501010000000fbb6fe3098666b0def9e990893db6ec95f2a39f2096d185afd5c10ed08dc8a1a6ef08e3a1dec797a902f6b5f4ed87e301e8b0ba92ed9501e7d0eecec9db01e791bd9894874dbae8dbcf874d9afa9a98c92ebcf283e2d15e0007028c01befbabf69b0785acb6eff5049ce7bac393029ba3f3fecd0180e1e3a2a34da188ae9519e0adba8719d5e1bdc90ff7a0db9f05a7e09eb505a6a69cc90397ecf8d30291f9ead70187f9d2f13de5ebbf2589f3d913b5f9c708e9fd8905a5fe9f01e1ffb501e1c1c9018bc1b12ec0bb2bfbcf1bf3bd12ebeb09a6bf049d9102c4d701aa8901820006028c01bb01001c028c01ff010100000ff702000fc36feb098666e5dbe3cea0e13dd6d0d5aefa8720a7a494aaf0d90ed7d6a0c284d708e7e6f9f4b68102f7f7d3a6e7ab01e9a8d8f4cc8d01e8c8dbf59fe301e88989d8d6af4de2f2fc99af4dc2f3fcb5a12ed4f897a8e9600007028501c6fdb2b8a30788fee8b0ed049effa583db029cb6be88850181a4b3bdeb4dc985a58d19edd78caf19e385d2a10fffbff28705aabffbad05a98599a10399bffd9b400007028501bfff893e85e8a7259d8bb113bfffef08eec5e105a8dd8701e2f4ad01e2b6a1018c89c92ed8c32bfbcf1c81f512ebeb09aba7049fa902c5ff01aae166a92c2bcf0fc342001c028501f6010005028501f102000fc96ff109863deebc84fcbb9520b3e2bfc7a58b0eddace2dacb8508eb9aeeb6ad8302f988fa928f8101ea82effdf3a701e9a2cdf2a0a901e8e2e389888d4e80fad4d18d4de0efa68ae32ee6fce5fdbb530007028501ccfef7a9e9078bdccdc1c704a0d194f491029da4b5cf8f0181d6afd2c14de782fea719f7d6aa8d19ed80e1e31085d7a39505acc7e18705ab8cb6e3039adea0d140000602850188f4e09b3e9de5f525abbd9313c7c4cd08f1fca305aae49501e3cc8701e38de3018cbfdb2eeac92bfbcf1c8cdf12ebeb09aef504a0fb02c6fd01aba33c0006028501c901001c028501f0010005028501ed02000fcd6ff509863dfeaea4dae6c920bc8c8784f2d70ee1918eeaf9f908edbdbc8cfcaf02f9e9e9aefee501eabeffaee2e301e9dec4c5cbad01e99ec9a9a9a14e94ffe4f6a14df4ec97998f2ef2ffefe0c7530007028501d0fffacaed078dc5e6a28304a1dd8a94b5029deddad3eb0181f7d7e0a54dfb81b9e319feab93a119f3d2ec8f1089e6eec905adf7cfc305acbbf58f039bc7e2f540000702850197f6a73eade4a925b588ff13ccc7e108f4a0cf05ac93c901e486c301e3c88f018ce3e72ef6cd2bfbcf1c93fb12ebeb09b1a904a28702c7d101abcf3b0006028501cd01001c028501ec010005028501eb02000fcf6ff709863e86a7b4c9fca320c0a0eae3d9bd0ee383a4f391b308eecee2f8a48502fa9aa0fdb6d701eadd87879ac101e9fcbfefa0ef01e9bcbcb9b9eb4e9f82ad88eb4dfeeacfe0a52ef981b4d28d53000701fe01d380bc9baf078ebab2d2a104a2a384e4c7029e92ad9699018288abe7974e8580d7c11a81d5c7eb19f6fbf1a5108beed4a305aecfc6e105ad93d4a5039bfcc48740000701fe01a9c1ad3eb5e3c325b9eef513cf89ab08f5b2e505aceba301e4a3e101e3e5a5018cf5ed2efccf2bfbcf1c97c912ebeb09b2c304a2cd02c7fb01abe566a92b2bcf0fcf42001c01fe01ea010200000fe702000fd36ffb098620c8cab2a1a7890ee6e7d183c0a708f0f1b0cef3b102fafb909aa6bb01eb9996b889fd01eab8b6c2cbf301e9f8a2d9daff4eb387bdadff4e92e7c0eed12f8584beb5991f9bec8782fd0fd781bfbcb30790a3cbb2dd04a3aefa84eb029edbd29af50182a9d3f4fb4e98ff92fd1a88aab0ff19fdcdfbd1108ffe9fd705afffb59d05aec392d1039ce686ab0292eaf1d90189ccd7b93ec5e1f725c3bae113d48cbf08f7d79105ae9ad701e4de9d01e49fd1018d99f92f88d32bfbcf1c9ee512ebeb09b4f704a3d902c8cf01ac9166a92a2bcf0fd30ecf0ecb0ec50983038101e701a5694d372321150f0b07050301150fe601020281003f0101000100
      (by decide) ⟨936, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1861component_01Block28 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1861,1,true⟩,⟨1867,1,false⟩],1869,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1861component_01Block27 (.cons fangEightIntervalAt1861component_01Block26 (.cons fangEightIntervalAt1861component_01Block25 (.cons fangEightIntervalAt1861component_01Block24 (.cons fangEightIntervalAt1861component_01Block23 (.cons fangEightIntervalAt1861component_01Block22 (.cons fangEightIntervalAt1861component_01Block21 (.nil))))))))
      28 1995 0x109f02000ef96fc5098602aecea7bba18dd501ddf594b3fed6e964efb7e98b84c73cc2eea5b9e9911fd9f0d0c8fa8f0eb4beeab8b7c108d2d8f388a1a702f0f2fbd88b8d01e4f9d9bed2fb01e49bc2b8ac9501dfb6e683f0fd4ca8c8bfc6a94c899692e4872de591f2f6ff14e893e2e4d10fa1dba6a7d506f886cbcc9b0494eaadaddd02978d85bcc37eeed3f8cd4c8f98e1fb19afddcba919a5a5cf870fd996b191059ddce5db058fd6d7f30391eaf09d01b6d3bed30185f8fadf3cf194f124c3f2f71391a3e908d9a7c7059bfe9101ded4db01d9fef30186edeb2cf9f92ce7f31afcaf0ca1a108fee5048b8b02b9ed01a4b3668d2e2bcf0ef901fa001c0291019e01020000000f8b6fd7098601e080b7a9c9a2db65e8f69ec49bb53d8be0c5c2c3d3208087f3d3ce8d0ec5eca8f7bae308dd8de5ae89d502f4afa1e4d8c701e78db981a3d101e6aeb0c3fddf01e1c3f29586974d84bdd5e19b4ce4e5c1a9f52e9ca580a0dd15819cbaa6930fb48caae09f0780b493b7b10499ec8bd4b70299dd98b2a9018087b9d1874ceaefb0d119cea5909b19c3e0caf50fec8a9bd305a483b3f10595ecb0b90395ceebf701b8afbcd901879aa3fd3dbabef324eff2c513a8a9db08e3e4b505a2a2d301e0e0f101dc85b9018890a12db08b2ce7f31b9ced0cb0830989cf04908102bce701a5f901ee00060291018b01001c029101890100060291018d6fd9098601e09e90c4ee80bd65f6b68883bab33d93ed9eb5a3852084a6f7c6c99b0ec7e393b7acf508dea1f287ce9302f4e0d0d7efb101e7ac8ade81f701e6ccf5d3bfd901e1e1e5a596e14d8ed8f4d5fd4ceefcc6bff32ea2b5acb3cb158480fcf4c50fb691e491990781aafefc97049ab3b2cac1029a82c594df018098b6daf14cf5879cf719d1d7defd19c791e6f30fee978b8505a4dd83d70596c48fcf039684cf8101b8c7f5af0187ac9aab3dc2d1e524f4e4a313aaf1bd08e4f9b305a2fc8501e0fed701dca2cf0188a2a72db68d2ce7f31ba0bb0cb1d5098ae90490c702bd9101a68f01e700060291018d01001b02910110870200060291019d6fe9098601e28bda9f93eecd66e2b4d3fdb2a33dd4d2e5cb9e9520a69f96dea28b0ed799e7b6be8508e7c2d7d3f28302f7ebc7f1a68101e9a198c3f4a701e8c19ecfcfa901e3d0fea69bb14de0b2ebfc8d4dc0b4efefe32ed3b88dcabb159aa591e7d50fc6bdaf98e90788e1dba2c7049eede9fb91029cadaba88f0181a09fa9c14dc6c5ffa719ececd58d19e29bc6e30ffefe869505aaaa8287059c8288ff0399b2e7d101a50007029101bbcd9b3e83e8f5259bf29313bfafcd08eea1a305a8c79501e2ed8701de8bff0189b2d72de69d2ce7f31bbdab0cbee50994b90494f702bfe101a7bf3b00060291019d01001c029101f50100060291019f6feb098601e2a9b3bab8ccaf66eff4bdbcd1a13ddcdfbebdfdc720aabe9ad19d990ed990d1f6b09708e8d6e4adb6c102f89cf6e4bceb01e9bfeaa0d2cd01e8dfe3df91a301e3eef1b6abfb4deace8af0ef4dcacbf585e12ed9c8b9dda9159d89d4b6870fc8c2e8c9e30789d8c6e7ad049fb590f19b029cd2d88ac50181b19cb3ab4dd0ddebcd19f09fa3ef19e5cce2e110818af5c705ab83d1ed059cd9e8950399e8cadb01a5000602820188cdc3c93e8bfbe725a0e3f113c1f7af08efb6a105a9a0c701e38aed01dea9950189c4dd2dec9f2ce7f31bc0f912def90995d30495bd02c08b01a7d5668d2d2bcf0f9f43001c028201f3010006028201b5708109863eb5eb90ac96ed20d993c5c1e7b30eeeabe5b597dd08f5b3f086a7eb02fcbbfad7b7f901ec90ed9cdfef01ebafdc89e6e101e6b7e3e7e2a94edaf9def5a54ebac9adf7cb2f9cfc9face315bbdbb194ad0fdefedfe4a10793f3e5dc8f04a5c5bd8489029fedc4c5970182ebfc9fb94ec0e492ef1a95cc86a51a8aea96cb109898beed05b2ddbfcf05a49eff87039eb88cc90291aeeef3018a92d9c33ee5cbcd25d6c6fb13de8ce508fc9d8b05b0f7ed01e5d2cf01e0ea87018b8b9f2eaeb52ce7f31be8d312e6d709a2f1049bbf02c3d901a9c701d80006028201b501001c028201db010006028201bb708709863ece919b84b58320e5f0d19ad8dd0ef490a4f4ee9308f8f09692f5a502fdd087b0fcb701ecece2b2fae101ec8babb8accf01e791bd9894874ef9cbbbd3cb4ed98ebdb9c52fafada3e5ad4f000701f401e58f8bf78f0796d8a8aac104a79bb1e6a702a0ddcaecb901839ef3bcf74edfabd7e11a9fe3f2cb1a94fdeac5109ebf8d8305b4eaaf8105a6a69cc9039fd9b5e702979cc4db018ac8bccd3efe84a325e59c9513e5e48b08ffdc8505b3848301e6ac8101e1c1c9018bc1b12ec0bb2ce7f31bf3bd12e6d709a6bf049d9102c4d701aa89668d2b2bcf0fbb0189001c01f401d501000501f4010fc3708f09860efbebcef4b6db08fdc0c8f9879d02ff95c2fdd7df01ede7a9a5f3f901ed85bff6b4b701e88989d8d6af4fa2b8b7a6d34f81ead291bd2fc7eed4b0e51fe8dd9e9ba90feda4f1baf7079ab3d6bdd904a9b8cdbecf02a1f2fdf6910183e2e7e49f4f888b88f91aadaeadd31aa2c2dabd10a6f2cacb05b7d0ee9905a98599a103a1b0c28f02988fe295018b9096853f9ecfeb25f8e38d13f083930984affd05b5e9cb01e7a39901e2b6a1018c89c92ed8c32ce7f31c81f512e6d709aba7049fa902c5ff01aae1668d292bcf0fc30ef30ecb0ec50983038101e701a5694d372321150f0b07050301150fcd010101f100350101000100
      (by decide) ⟨934, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1861component_01Block29 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1861,1,false⟩],1863,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1861component_01Block28 (.cons fangEightIntervalAt1861component_01Block20 (.cons fangEightIntervalAt1861component_01Block14 (.cons fangEightIntervalAt1861component_01Block9 (.cons fangEightIntervalAt1861component_01Block5 (.cons fangEightIntervalAt1861component_01Block2 (.cons fangEightIntervalAt1861component_01Block1 (.nil))))))))
      26 1787 0xef36fcf098602b0a0f397e5a0eb01df8fcbf7ecb1d765b5d187f78af93cecfdb7fad3af1feff8c7fd99b10ebec2b7fedcff08d8db87ff9e9902f2f3d7ffdfb301e69983dbe6c501e2e4a3dba0b901e1ad84fe94dd4cddd6c9a2974bcc8bf3e0932e8580df94c114f6d1e5b7ef0facaaf586eb06fcf0ccbda50497dd94a4e30298cfa380fd7fc6f8d1f34cc49597c519c1b1dd971990fea7930fccc994e50599c386f70595a9a893038fa89de101b5c0eacf01858db4cb3cc0a3c524a6c8c31381f59d08d2a9d30597e5e501dda1f701dbef930186b7d92ce7f32cd5ed1af1c50c9cab08fb970489b902b8ef01a3f101f00006029b01f301001c029b019101010000108b02000ef96fd5098602b19bb7abccdee101dfe9b9d39692a565debd8ec49fcb3d85bea2a8f9ad1ffce3d58394f30ec4ada6d2f29d08dc9b979891ab02f48987ddb0b901e6f5de89bbaf01e3bfce96f08b01e287e5d3f7f74cfcca8393e54beac4dcfad92e97c681f2a314ff88c6d6ed0fb2c280d0e106ffd897c7cf0499b4f4c4c90299c0a4d4d77ffaa7f7f94ce2feaeaf19cbd4e4e5199b8defd90fd2ed9e8f059bcf8a850597b3d2d90390c9868301b689f78d0185c382813cd8d2af24b597e91389c9b708d5e7990599f18f01ddfb8501dcc7d90186edeb2cf9f92cd5ed1afcaf0ca1a108fee5048b8b02b9ed01a4b365e32e2bcf0ef901ff001b029401108a020005029401f702000f8b6fe7098601e1f782e593b48f66d981a2abddc13dcf80e1b3eba720a3a4fc9587b90ed5edf2cfb1f708e6dbc4e2eae102f7c996f6a3cb01e98bed92b9ed01e5d1cdc9df8101e49887d5a1c54dd9a4b0e8cf4cc5ef98caab2ecf95ea8bc91598aceab3e70fc587a3aec307888ef8e6cd049ebc95a3fb029c93a9cfe5018194b5ea8b4dbfb9f2ed19eabdfbcf19b9bcc9ab0fe5d9ba8d05a1f393af059dd2d2ab0394abbee901b7e59cc70186e3eaa33da1deed24e185db13a0c68508e09feb05a0938d01e086af01ded1ab018890a12db08b2cd5ed1b9ced0cb0830989cf04908102bce701a5f901eb00060294018b01001c029401f6010005029401f502000f8d6fe9098601e294fcd8f6d4a966e6cff9f08f873dd796afc3a2d120a7c8d5ecb0cf0ed7e6ecebb98108e7f0f4c0bbe702f7fafc95becd01e9aae0ccabbb01e5f086b2f9c701e4b6a7f1eda34de3caeee3e94cd08290fded2ed5acf5d5bf159b94b5be910fc78efcc795078986e794db049f848ad99d029cb8ffc1830181a5c5cc8d4dc9dcfabb19edf4a8e919bcecb6ed0fe7e5bd9b05a2ccbf89059eabb5ed0394e18c9f01b7fdcbb10186f5d9b53da9eebb24e5f5bd13a38ce308e1b4ad05a0ec9b01e0a48901deeeed0188a2a72db68d2cd5ed1ba0bb0cb1d5098ae90490c702bd9101a68f65e32d2bcf0f8d01f2001c028c01f4010005028c01e302000f9d6ff9098667d3c5b6939bb73e98c3a0bedda120c9e6a3a6f9ff0ee7aebecbf1d108f19bf2adc49702fb89a68f96dd01eba1fc9bb8ab01e7e3ccfccdf701e6a8a9d6cb934eb5fedebdb94da199d499fd2f86e5d2a4ef15b1d18e90e10fd7ccc68ca50790c5da85cb04a3c3b683ad029ee6aecaf30182aec3dc9d4e9bf5b7ab1a89a792b919d7eba2fd0ff8c5d68b05a8979cd905a3f1d1fd03988df7cf01b9c0c281018884d2c53deaebab258cf3cd13b7c2d308ead8bd05a6b58b01e291d901e0dafd0189b2d72de69d2cd5ed1bbdab0cbee50994b90494f702bfe101a7bf01e30006028c019d01001c028c01e2010200000fe102000f9f6ffb098667e1948dd7ccfd3ea0d8eece94cb20ce89fcfea3950ee9a7b8e7f8db08f2b1a28b959d02fbbb8baeb1df01ebc0efd5a9f901e88285e5e8bd01e6c6c9f396f14ec0a59cb8d34dabaccccdbf2f8cfcddeee515b4b8d99b8b0fd9d49fa4f70791bdc8b3d904a48babb8cf029f8c84bc910182bfd3be9f4ea698bef91a8cddbfd319db9b90bf0ffad1d99905a8f0c8b305a4cab5bf0398c3c58501b9d8f0eb018896c1d73df2faf92591e3af13ba89b108ebecff05a78e9901e2afb301e0f8bf0189c4dd2dec9f2cd5ed1bc0f912def90995d30495bd02c08b01a7d565e32c2bcf0f9f01f0001c01fb01e001020000000fb57091098620fd92d7bee8870efed9f99cc6c908ff9caf9190df02ffdee585daf501ee94e5d28bd301ead0f6eb8cbf01e993acadd7fb4fb1ccc683f14e9afcf984952fd0fadd9bf715d3ac938cd90ff0a8f4b3fd079be486aef304aaa2b782c502a2aab599db0183fc80f4b54f979a92d31ab2b3b0f11a80a9c5951091d5fbb305b0c7a99105ac9afc95039d9198d70294cb97d90189db889d3ecca6d325c7b0e513d693bb08f8ced505aee2b301e4f69101e3bd95018b8b9f2eaeb52cd5ed1be8d312def909a2f1049bbf02c3d901a9c765e32a2bcf0fb50eed0ee10ec50983038101e701a5694d372321150f0b07050301150fc9010101fe00310101000100
      (by decide) ⟨931, rfl⟩ (by decide +kernel)
end

theorem fangEightIntervalAt1861component_01_closed : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1861,1,false⟩],1863,4⟩ : Box).ClosedBelow (10 ^ 21) :=
  fangEightIntervalAt1861component_01Block29

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1.H1 := by
  change rawFangClosedBelow [(3, 1, true), (5, 1, true), (7, 1, true), (11, 1, true), (1861, 1, false)] 1863 4 (10 ^ 21)
  exact box_closedBelow_iff_raw.mp fangEightIntervalAt1861component_01_closed
