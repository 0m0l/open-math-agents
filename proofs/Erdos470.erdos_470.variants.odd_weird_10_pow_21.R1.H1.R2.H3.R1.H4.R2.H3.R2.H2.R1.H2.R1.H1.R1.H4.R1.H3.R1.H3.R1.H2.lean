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
  private theorem fangEightIntervalAt1867component_01Block0 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1867,1,true⟩,⟨1901,1,false⟩],1903,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      12 2804 0xfef02000ef96fff098601e2d7d8f7fb89b16784f9f0daecff3de9afc3d08e9920b18cdaa3ef870edc91b4d68fc908eabdd2e6efdf02f8e9f0f7cff501e98fb1b7d9bd01e4f9d9bed2fb01e49dbfa6a4e54ddabb92c8bf4ca8c8bfc6a92ecff0a4ded91598d5f9b6d70fc5a5b6f4f307889cd3929d049ec4b1f1ab029c97d0feb5018196b0b9bb4dc0d0a2bd19eaf08bbf19afddcba90fd996b191059ddce5db059bcf8a850391eaf09d01b6d3bed30185f8fadf3cf194f124c3f2f71391a3e908d9a7c7059bfe9101ded4db01ddfb850186edeb2cf9f92ce7f31afcaf0ca1a108fee5048b8b02b9ed01a4b301ec00050294010ef902001c029401ee010005029401db01000508c30191098601e4e8db96f7acb3688186c4cdc2dd3eb3eaa994f4eb20d88d83a3aaf50eedeed2f8e4fb08f58f9895a2fd02fcafddb1e0ff01eba893dccfd701e78db981a3d143000808c301b886c9c59d4d84bdd5e19b2f8883f8f6ab15b29988b5e50fd881a8a7b90790ddd891f704a3d1e88ae1029eedf3bcbf0182b1faa7914e9dfccad71a89feee9d19cea5909b0fec8a9bd305a483b3f14e000608c30195ceebf701b8afbcd901879aa3fd3dbabef324eff2c513a8a9db08e3e4b505a2a2d301e0e0f126000c08c301e7f302001908c3011c029401da01000508c301d901000508c30193098601e587868c93b0a5688eebbfdaa1cb3ebc8da69cc7ad20dcb7dd9586f30eefeae4c3e09d08f6a6bca8d3ab02fce2948dc6b901ebc7aceef9a101e7ac8ade81f743000808bb01c2b9cfd38b4d8ed8f4d5fd2f8ea2c9b1ed15b5848a8b830fda8bc390cf0791d6d8d98104a49ab59be7029f93f7a6f90182c39efab74ea8ac96a11a8db9b28b19d1d7defd0fee978b8505a4dd83d74e000608bb019684cf8101b8c7f5af0187ac9aab3dc2d1e524f4e4a313aaf1bd08e4f9b305a2fc8501e0fed726000c08bb01e7f302001208bb010606af018d01001c028901d801000808bb01a3098668fd9398c098bb3efea58ed9dbbd20ff8daca2e6e30effcbf19bbaad08ffe0ddc3d69b02fff5c9ebf28901edc0f681c5f101e9a198c3f4a73b000808b40195d280c1fb4de0b2ebfc8d2fc097cd8dfd15cbdc97b4f30feadd99d9ff07999edd91d104a8df9ea49702a1c495fac90183cdc494e74efba8f2f11aa98dd0fb19ececd58d0ffefe869505aaaa82874e000608b40199b2e7d101ba8bbadf0188bbcd9b3e83e8f5259bf29313bfafcd08eea1a305a8c79501e2ed8726000c08b401e7f302001208b4010606b2019d01001c028201c701000808b401a509863f86c88be1adff2183b88694c2e10f81c882e6b5cf0980f881d786c90380a880c7d7c301ede08f93efbb01e9bfeaa0d2cd34000808b401a08586cfe94deace8af0ef2fc6b69dc9bf15cec7998a910fece7b4c395079a97ddd8db04a9a7ebb59d02a1ea99e5830183dee8e88d4f85d8bebb1aacc894e919f09fa3ef10818af5c705ab83d1ed4e000608b40199e8cadb01baa3f3b50188cdc3c93e8bfbe725a0e3f113c1f7af08efb6a105a9a0c701e38aed26000c08b401e7f302001a08b401f301001a02a401c501000608b4010f08b001d502000f8b7097098601e5c4eec3d1f7b968aaf887bcc1f73eccfb9e8adae120e5a289d4ecbf0ef3ecca9af79108f8dadfdcfad702fdc8f59efe9d01ec86f5f5aca501e7eac2a08bd301e6b0afe2bbcf4ed7d1fcb9b74da3c0e083f12f9afdfdefa115bae7e7e18f0fdea9ffa58b0793cda2cb8504a5aeaead83029fe1b6e0dd0182e6bbe6934ebdbdbda51a94bf94b719d8cdb0f10ff2bafd9905a693d4b305a1f393af0396f2998501b8f9dceb0187d0ddd73dd39ef924fedfaf13b08db108e7a8ff05a4b29901e1bbb301e086af018890a12db08b2cf9f91b9ced0cb0830989cf04908102bce701a5f9668d2d2be10f8b01f2001c028c01d401000508a801d3010005069c0199098668b8e2c9afa9813ed5a1c5cfcbe720e9cec2f8f6f90ef5e9c1abaab708f9f2c0e6e6a102fdfbc0a2a28b01eca69bcfe8c301e889a0a89b853b0007069c014ee2899acdc14dade08db3d72fa19f8ffba715bdd3fbcfa90fe0b585a98d0794c6d3efe304a5f798dcd502a087c9f3cb0182f7e7b4c54ec7f19fc31a97fb8ac119dc81aed70ff4c8d8ef05a6edc8a54f0006069c0197a891e301b9929fad0187e2dba13ddbb58f2583d38913b2d69708e8beb905a58bef01e1d9a526000b069c012cf9f9030019069c011c028201d2010005089a010f9d70a909863f97d481f6d497218cb28d99cac90f85d0faaec4e70983b0c9b5c2f103819098bcc0fb01eea0c9a3cab301e9ff90e996953700070698014fb5c38bee914dffdaf8b2872fd3a8a0dbd715d4b59ac0f90ff18db5c99d079c91de95d304aabdebd9e502a2b8e38abb018482c4a7d54f9b8fb1b31ab3dabb9119f7a19d871085b6b69f05acbce7b54f00060698019ad7d7d301bad6b3bd0188f2c7f13e9ce6bf25aaf0d913c79cc708f1ea8905aad99f01e3c8b526000b0698012cf9f9030012069801060282019d01001c028201c10100050282010f9f70ab09863f9ffaa9bbc59d2190dec6bdd5830f87cdf1bef88d0984c8aabfaebb0381c2e3bfe4e901eebfeefe86d101ea9deef1a5c701e8e1e5cfffd34fbffaaa829b4e89faa5e1ed2fd9c9b2e7dd15d7a1aeaf930ff398bbcd9f079d8b8fbab104ab86d689b702a2def69da9018493eff6874fa5c393d11ab796b19b19fad59aed1087c491f505ad96dba705a8f0c8b3039b8dd0b101baeef5ff018984c5bb3ea4fcd525afe4b313c9e5ad08f2ffc305abb2f501e3e6a701e2afb30189c4dd2dec9f2cf9f91bc0f90cc0b70995d30495bd02c08b01a7d5668d2b2be10f9f0ef901e2001a029801bf0101030006010109049001bf02000f8d70ab098669b6c7e6aebfa33fa0dea3e8d995219192f4a4c78b0f87e5d7e289850984d6cea19f830381c7c4e0b58101eec2e7f2b6a901eaa0e186e6af01e6cef593e8e94fc0f7fbbce34e8af5d7cce52fda94e3d7d515d7c3d09c9b0ff3b1cbf2c7079d96c5b48904ab8dc39f9f02a2e2c1d9c1018495c0e2ef4fa6c0bba91ab7c093e319fafe9de51087ddc2ad05ad9f968f05a2ccbf89039b92da8901baf19da70189869e833ea5df8d25b09fbb13ca84a508f38dcb05abbbad01e3e98f01e0a4890188a2a72db68d2db08b1ba0bb0cb1d5098ae90490c702bd9101a68f668d2c2be10f8d01ea001c01fe01be010200000faf070005028401bb098621b4a0affdf5fb0f97e095e7e495098ea08d8b88f30384e084aeadd101f0bfc389d7f901ec98f9d8fbdf2d00080284019596adf2d34eddd39dd3f5308cda9bc4e515eec0a3e58b10849e8996f707a4eae1a1d904afd9d3facf02a596caba910185a1c4e09f4ffac2ecf91ad3c0f9d31a96bef4f51098dfc6bd05b2f597bf4e0007028401c6a7d901bcb79dd7018a97b7f33ee7df9d25d7ecab13dee3b508fcc4bb05b18fbd01e5dabf25000c028401b08b02001a0284018b01001a028401ae01000a0284010fad02000f9d70bd098621b8d7a5d0979d0f99e1ee98e7d3098fbadbdbd7e5038593c99ec7f701f0dfb495848f01ecb8a1e5b1d901e8c3a09ed2b9509fe6dcac854ee88ba1e5f330938ab7b48315f1b3a4e98d1086ae92bc8107a5e6b6f8af04b0a3ede1e902a5bdb9bfb70185b39a919950858fd78f1ad7859d851a99fb8cf3109af2abeb05b3d0e3f905a8979cd9039efda2af01bcd09ba1018aa9e0e53ef0898b25dcebed13e1b2b308fddcdd05b1eaeb01e5f8f901e291d90189b2d72de69d2db68d1bbdab0cbee50994b90494f702bfe101a7bf668d2a2be10f9d0f8d0eed0ecb0983038101e701a5694d372321150f0b07050301150fac010201fc00130101000100
      (by decide) ⟨951, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1867component_01Block1 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1867,1,true⟩,⟨1889,1,true⟩],1903,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      14 3284 0xffd02000ef96ff3098601e1a0c4b0afadb566b1d9a1cfdabb3db7b5c7afe9bd2096f7bde298e30ed09f84e6e8ad08e3ac9cbdd89b02f6b9b494c88901e7d383ab8bf101e4f9d9bed2fb01e2e58af5c8b94d9bd6b983fb4ca8c8bfc6a92eaa9aa29bfd1587c68fc6f30fb8de8bb3ff0782c28597d1049b8e838e97029ab281d0c90180ae80dee74d8280b8f119d68092fb19afddcba90fd996b191059ddce5db0597b3d2d90391eaf09d01b6d3bed30185f8fadf3cf194f124c3f2f71391a3e908d9a7c7059bfe9101ded4db01dcc7d90186edeb2cf9f92ce7f31afcaf0ca1a108fee5048b8b02b9ed01a4b301ec00050294010ef902001c029401fc010005029401e902000f8b7085098601e3afea82f6a9bf67ad81d2e4aa913e81b49888ffd720bdd8a4fecf890ee1edf9c598a708edf595dcdbb102f9fcb1f49ebb01e9ea82e283f301e78db981a3d149000708f1014df8d6a0d6d14d84bdd5e19b2ee280c6e79715a0f4ceddb90fcbaaecf7dd078afc9a9f9304a097a9aca5029d868fc7fb0181c8ccf2954ddee1aaf319f4f5e3d119cea5909b0fec8a9bd305a483b3f14f000608f10195ceebf701b8afbcd901879aa3fd3dbabef324eff2c513a8a9db08e3e4b505a2a2d301e0e0f126000c08f101e7f302001908f1011c029401e801000506a901e702000f8d7087098601e3cdfcb6e1e1f967badbbbe6cfb73e89d0bdbdc9a120c1ffbed78dff0ee3e8bfb39dd108ef8bbfd1f89702faaebff0d2dd01ea8982d9f4e501e7ac8ade81f749000808ee018380f3a6f74d8ed8f4d5fd2ee89a91fde115a3ddab8acf0fcdb3b0d4cb078bf4b983c504a0dfbbe8c3029dabf4d59d0181d9e3c9d34de988c5e519f8adc1f719d1d7defd0fee978b8505a4dd83d74e000608ee019684cf8101b8c7f5af0187ac9aab3dc2d1e524f4e4a313aaf1bd08e4f9b305a2fc8501e0fed726000c08ee01e7f302001908ee011c028901e601020300060f9b0197098668a8aa83f8f9e73ecbb2e8e295f120e4b98c9b85af0ef3bceea3c8a108f8be8efbdec702fdbfafd3f4ed01ec818298fbf501e9a198c3f4a73b000808f101d5d688a9a74de0b2ebfc8d2f99e6ebb2b115baa38df3ff0fddf7cebbbb0793b6afa6d504a5a0cfcab3029fda9dbfad0182e39985c34ebbc29cf51a93ebb4a719ececd58d0ffefe869505aaaa82874e000608f10199b2e7d101ba8bbadf0188bbcd9b3e83e8f5259bf29313bfafcd08eea1a305a8c79501e2ed8726000c08f101e7f302001908f1011c028c01d501000506e501d301000508f10199098668b683ecfb9f8d3ed3cf8e96dfbb20e8e0a5f3c4a50ef5b7b491cdcb08f9d4b8f0fbad02fdf1bdd0a98f01eca08290ece701e9bfeaa0d2cd3b000808f101e080daf9cd4deace8af0ef2fa080b6c8fb15bd8beaa1950fe0809298a90794aece8b8704a5e8e286d102a08082cccf0182f4afdd814ec5e9b7e71a97a392cd19f09fa3ef10818af5c705ab83d1ed4e000608f10199e8cadb01baa3f3b50188cdc3c93e8bfbe725a0e3f113c1f7af08efb6a105a9a0c701e38aed26000c08f101e7f302001a08f101f301001a02c801d201000506e501bd021a04010101330a03350403020120011e011803010201010218050fbb020320000801011008c6018b708b098601e48bb2f58587dd67d6d1a9c88f933e9ab0e5debca520cae2d9eeb7fb0ee7e785f8829508f1bde9fb9af302fb94cdfeb3d101eac898b1cdf901e7eac2a08bd301e4f69da4ebcb4e988890c4d34da3c0e083f12ef4eba3c2e515a9bcb3878b0fd1ceb6c0f7078de9bbd7d904a1f2bdb4cf029df8f5c0910181fce3fa9f4dfe88e2f919ffadcbd319d8cdb0f10ff2bafd9905a693d4b3059dd2d2ab0396f2998501b8f9dceb0187d0ddd73dd39ef924fedfaf13b08db108e7a8ff05a4b29901e1bbb301ded1ab018890a12db08b2cf9f91b9ced0cb0830989cf04908102bce701a5f901e700060291018b01001c029101e1010103000606b5018d098601e4a9d1bae1c4cb67e4b0d4f293c53ea2d0b2f7d8c320cf8bd1c4e59d0ee9e2b0d9b9d308f2d4d0b5d5e502fbc6f091f1f701eae7a4e7be8f01e889a0a89b8543000706ad014ea2b6f7ea854dade08db3d72efb87aea68315aca6a0d78d0fd3d7e4e281078ee28af2af04a2baecf7e9029e9ee9e9b701828e81c7994e88b4918f1a82e6db8519dc81aed70ff4c8d8ef05a6edc8a54f000606ad0197a891e301b9929fad0187e2dba13ddbb58f2583d38913b2d69708e8beb905a58bef01e1d9a526000b06ad012cf9f903001406ad012d2be10f8d05001c028c01df010100000fcf02000f9d709d098668d2abafc2b6d53ee4cd9cc1bab320f1d38ef7cfad0ef9bd86e4f5c308fc8b8489acf502fed981ade4a701ece08896bfbf01e9ff90e9969547000706a3014ef5adb295954dffdaf8b2872face884bff315c2f58dd79d0fe4a2d6ead10796a784c7df04a6fde991b902a0ce8cb3e7018397eeaee94edb8f82bf1a9eafd69519f7a19d871085b6b69f05acbce7b54f000606a3019ad7d7d301bad6b3bd0188f2c7f13e9ce6bf25aaf0d913c79cc708f1ea8905aad99f01e3c8b526000b06a3012cf9f903001206a30106028c019d01001c028c01ce010200000fcd02000f9f0b0005029501e08adaecbb873eecece9dad6d120f5fc86cdfccf0efbb8b1c6ad8108fda1eac3e7e702ff8ba3c1a2cd01ecff94ccafd501ea9deef1a5c73700070699014effdc99bac74e89faa5e1ed2fb3848fa39115c5defba79f0fe6ac858bdb07979fd3e2b504a7c698d4d302a0f480dd8d0183a98bfbe34ee5bab0d51aa1e8e5c719fad59aed1087c491f505ad96dba74f00060699019b8dd0b101baeef5ff018984c5bb3ea4fcd525afe4b313c9e5ad08f2ffc305abb2f501e3e6a726000b0699012cf9f9030012069901060295019f0ef903001a029501cc01020000000007000c0695018d709f098668e1b0a094dfef3eedd093a686a920f6b08a8deaf70efbd084cc8dd908fdb082e0eecf02ff9080f5cfc501ed828b909a8d01eaa0e186e6af01e594c9ffb6cd4f80d985b3af4e8af5d7cce52fb3cf839ee915c68181bcc70fe6c5818aa30797ab80beed04a7cd80a5db02a0f7c9a6850183aadbbfeb4ee6b6f38d1aa292a6af19fafe9de51087ddc2ad05ad9f968f059eabb5ed039b92da8901baf19da70189869e833ea5df8d25b09fbb13ca84a508f38dcb05abbbad01e3e98f01deeeed0188a2a72db68d2db08b1ba0bb0cb1d5098ae90490c702bd9101a68f668d2c2be10f8d01e6001c028201cb0101030006048c01af09863fb09cb7dfa7f92199a1978dada70f8bbdd0a8fda90986f1e3b297ff0382a5f6bbb2d501eefd9a8f8a9d01ec98f9d8fbdf340008048c01d4b3afd8df4eddd39dd3f52fe5ebcfe8b915dceb8d80f70ff7a3eff893079ef984aafd04ac95b5e6cb02a3a9d991950184b5eeaadb4fb9f5b39d1abdfcbbdf1a96bef4f51098dfc6bd05b2f597bf4e0007048c01c6a7d903000702820197b7f33ee7df9d25d7ecab13dee3b508fcc4bb05b18fbd01e5dabf1b000c048c01b08b020019048c011c028201bb010007048c0106028a01c5fca6bc93219dcfa8dda5cd0f8dbba9e4cba3098889ffbcad950382d8d5948f8701ef9ccbfef89f01ecb7fce39eb52f0008048c01deeed4fdb54ee7fef6b4e72fec8f99b1d315dfd8aeb9bd0ff9afdde5f1079ff2e4e8bf04acdebcbed902a3cffb8ec70184c7a0d8894fc4ad9b9f1ac1b9deb51a99f6ffe7109aefe6ff05b3cff7d54e0006048c019efce1b3040008028a01cb913eefff9f25dce5f913e1afa708fddba905b1e9ff01e5f8d51a000c048c01b08b02001a048c018b01001b028a010d048c010f9d70b109863fb8cff3d4b48f219dd4c2d6f0d10f8dbdd8bee1df09888bb58c87b90382d991d9ad9301ef9cf1b8f68b01ecb8a1e5b1d901e787afd48edd4fdefb92fcd94ee88ba1e5f32fec96d897cf15dfdbe2a2810ff9b29db2c5079ff3f68bab04acdf93d3cd02a3d0a8e2d30184c7b5b8bd4fc4b9d58b1ac1bdf1d91a99fb8cf3109af2abeb05b3d0e3f905a3f1d1fd039efda2af01970007028201a9e0e53ef0898b25dcebed13e1b2b308fddcdd05b1eaeb01e5f8f901e0dafd0189b2d72de69d2db68d1bbdab0cbee50994b90494f702bfe101a7bf3b00060282019d01001c028201b90100050282010f9f70b309863fc0fac5bd8ec521a2839ea68ddb0f8fbbd3cbc0b50989a3e5ada6d303838bf78f8cf101efbca7bdb99901ecd7a8fe8fb301e7a5dcaed9df4fe9b7e9e8b34ef2b8aa85912ff2bb8ca58515e2c9b490eb0ffbbeaee1d707a0ede6daf904ada8a483af02a3f6cfe9b10184d8ea8cff4fcef2ee991ac4fbcfb31a9db3d291109d82f0b905b4abd09305a4cab5bf039fb3e3a50295bda9f7018abbf6b73ef8aa9925e1e68f13e3fed108fef3df05b2c5b901e6979301e0f8bf0189c4dd2dec9f2db68d1bc0f90cc0b70995d30495bd02c08b01a7d567a72b2be10f9f0f8d0ee10ecb0983038101e701a5694d372321150f0b07050301150fb7010101ff00150101000100
      (by decide) ⟨951, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1867component_01Block2 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1867,1,true⟩],1891,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1867component_01Block0 (.nil))
      14 1661 0xf8b709d098668d58bb6b6dba93ee6a0baa0e9ff20f2c1e1c886e10ef9efacacb1cf08fca99acdeac902fee388efa3c301ece6a4d79bbb01e7eac2a08bd301e78db981a3d14ef7b6f2b3e94da3c0e083f12fae87ab85bf15c3bdc28e910fe4d7e3d7950796bf9684db04a78ca6e99d02a0d5d7b18301839ba7dc8d4edd97eabb1a9f87f8e919d8cdb0f10ff2bafd9905a693d4b305a483b3f10396f2998501b8f9dceb0187d0ddd73dd39ef924fedfaf13b08db108e7a8ff05a4b29901e1bbb301e0e0f1018890a12db08b2cf9f91b9ced0cb0830989cf04908102bce701a5f901e100060289018b01001c028901cd01010300060adb019f098668e2fbc3cdf3df3eeeca8efbc5b920f6effbd2ffe70efbed89d4a2e908fdc1b8ffaebf02ff95e8aaba9501ed85d783fddd3400070adb010806a20181f2abff9f4dade08db3d72fb4ab80e5f915c6aae98bb70fe6e3d5ccd30797b8f8aebd04a7d5aecf8b02a0fbf9f8d50183acdaab9b4ee7cfe6dd1aa2c5a29f19dc81aed70ff4c8d8ef4900050ad9010606a20197a891e301b9929fad0187e2dba13ddbb58f2583d38913b2d69708e8beb905a58bef01e1d9a526000b06a2012cf9f903001906a2011c028501cb0100050ad401bb02000f9d70af09863fb197b4d1a1892199e1ccaac8970f8bdaf493acb9098783ac8bcdef0382abe483efa501ef80e9ea8fed01e9ff90e996953a00070691014fd5cdf8dacf4dffdaf8b2872fe6c8aee9c915dd95a0f5e70ff7c2e4f8c3079f878afccd04ac9decfdfb02a3ae8eb5e50184b7efa48b4fbb8fc8ed1abeafedcf19f7a19d871085b6b69f05acbce7b54f00060691019ad7d7d301bad6b3bd0188f2c7f13e9ce6bf25aaf0d913c79cc708f1ea8905aad99f01e3c8b526000b0691012cf9f9030012069101060285019d01001c028501ba01020300070291019f70b109863fb9c189abfcc3219e8fe6b5c19d0f8dd8d1bb9dd309889bcabd91e50382dec3bf85f701efa09c96f28f01ea9deef1a5c701e9bfeaa0d2cd4fe089b2a6854e89faa5e1ed2fecec84ca8315e082c7f38d0ff9ced6ee8107a080eda6af04ace6f4e3e902a3d4b0fdb70184c9a1f3994fc5c7c58f1ac1ed978519fad59aed1087c491f505ad96dba705ab83d1ed039b8dd0b101baeef5ff018984c5bb3ea4fcd525afe4b313c9e5ad08f2ffc305abb2f501e3e6a701e38aed0189c4dd2dec9f2cf9f91bc0f90cc0b70995d30495bd02c08b01a7d501d8000606ca019f0ef903001d0298010f04bd01b902000f8d70b1098669e193c9bbaefd3fbaa5ac8a82cb219ec4a9aff5950f8df0c1ad86db0988a9f481b79d0382e3a6d5e7df01efa396a3c4b73a000804b201e7ac8ade81f74fe187b6c1bd0c000604b2012fedb7d3f48b15e0a4f7cc850ff9e7f1a6d907a08ca7eed704acede4dc8102a3d7fdf39f0184caf3b4b14fc6c59fb71ac2978abd34001004b201a4dd83d704002804b201e0fed703001e04b2012c2be10f8d05001c01f401b801020000000f9d70c109860f9df1b8c797cb0991f7a1f7c1ad0385fd8ba7eb8f01f1a0d7c6fee701ec98f9d8fbdf01e9a198c3f4a750b5c7ecffcd4eddd39dd3f530a091c1b2fb15f7aaef9795108adb95e6a907a7e3cfdd8704b1bbe384d102a68d838ecf0185d7affb81509ae9c9e71adea398cd1a96bef4f51098dfc6bd05b2f597bf05aaaa8287039ec6a7d901bcb79dd7018a97b7f33ee7df9d25d7ecab13dee3b508fcc4bb05b18fbd01e5dabf01e2ed870189b2d72de69d2db08b1bbdab0cbee50994b90494f702bfe101a7bf668d292be10f9d0f8b0ef301dc001802be01a701010300093701a5020402010500050c0118192202030103010101012015040e000802b40104042003001302b6010f8d70b709863fd3ecb4abac8121abf5debba39f0f93fbaaf884b1098bfd99e1cfb70383ff88cb9abd01f083c4d4d2c501eaa0e186e6af01e889a0a89b85508196f1c6974e8af5d7cce53080dac490c115e9869efbef10809e96daeb07a3828aa9a504aece8698e302a4cdba8cfd018580a685f34fe6ca83c51accee819719fafe9de51087ddc2ad05ad9f968f05a6edc8a5039b92da8901baf19da70189869e833ea5df8d25b09fbb13ca84a508f38dcb05abbbad01e3e98f01e1d9a50188a2a72db68d2db08b1ba0bb0cb1d5098ae90490c702bd9101a68f668d2b2be10f8d0f8b0ef90ecb0983038101e701a5694d372321150f0b07050301150fb1010100000fa1022302040101020320192205130204040320190202031101010204050101011e050202a500170101000100
      (by decide) ⟨945, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1867component_01Block3 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1867,1,true⟩,⟨1879,1,true⟩],1903,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      14 3699 0x108902000ef96fe9098602b1c4fa9f93a18701e087f39fb0a0e365eca8dfdbe0ad3d8de59feaa09b208190bbabbbc50ec6aab29fb2ab08ddb384c684cd02f4bbd6ecd6ef01e6b687cba0c701e4f9d9bed2fb01e1cbb4ccfbbf4ce7ad998aed4ca8c8bfc6a92e8ae7f5b9db14f9a3ccd4b50faea2d1e8c906fde199c6e70498a0dc90f10298f2d4eaaf7fd783d3a14ccde8cbc719c4cdc3ed19afddcba90fd996b191059ddce5db0593f28f9f0391eaf09d01b6d3bed30185f8fadf3cf194f124c3f2f71391a3e908d9a7c7059bfe9101ded4db01dbb29f0186edeb2cf9f92ce7f31afcaf0ca1a108fee5048b8b02b9ed01a4b366e12e2be10ef901fa001b029401108802000506b101f502000f8b6ffb098601e295e187cae78966e6fdc9a280a73dd7b1df94b3b120a7d7818ad7ef0ed7edaf84ede108e7f4e982f58702f7fca380fcad01e8cbc9fbefb501e78db981a3d14900080ac901c3edfecfe74d84bdd5e19b2ec2a8b2aff11592c0f3febf0fc0e2e68ffb078695d1aa95049da6cab2f3029bc4fca6ed0180f0e786834daa8ad0b519e3ae9ae719cea5909b0fec8a9bd305a483b3f14e00060ac90195ceebf701b8afbcd901879aa3fd3dbabef324eff2c513a8a9db08e3e4b505a2a2d301e0e0f126000c0ac901e7f30200190ac9011c029101f401020300050ac9016ffd098601e2b3df84f8b5ff66f4ce8df0f5d13ddfc8bbc3e09720abfba5a3bec90ed9e6cb9090e708e98aad89d6f102f8ae8f839cfb01e8eab4f386b301e7ac8ade81f74400080ac901ce91d182914d8ed8f4d5fd2ec8bde3e7d71595a7dbf4f90fc2e9f6cd9d07878d9ed1d3049deeabfde5029beac7e6bb018181f28bd54db4aaedb319e6e3cf9119d1d7defd0fee978b8505a4dd83d74e00060ac9019684cf8101b8c7f5af0187ac9aab3dc2d1e524f4e4a313aaf1bd08e4f9b305a2fc8501e0fed726000c0ac901e7f30200190ac9011c028c01f10100050edb01e101000512f3018d098667e1d2b2e8a0a13ea0fe9ebec6c720ce9dc6e9f4990ee9b0abeaa99708f2b6cdbfe5c102fbbcef95a1eb01eae18cacbea301e9a198c3f4a73b00080ac601a0aee494e14de0b2ebfc8d2ef9e8efa68715abde9ba8c90fd3a2fab7ad078eca898dc304a2acb8d4f5029e97a3e3ab01828acab8e54e86acd5a31a828ef1e119ececd58d0ffefe869505aaaa82874e00060ac60199b2e7d101ba8bbadf0188bbcd9b3e83e8f5259bf29313bfafcd08eea1a305a8c79501e2ed8726000c0ac601e7f30200190ac6011c028c01e001000512f301df01000512f3018f098667efa2f7b795cb3ea994faedf3ad20d2c1eb82daf30eeba9c7f5cc9d08f3cc91c6c7ab02fbeedb97c2b901eafff7a3d5a101e9bfeaa0d2cd3b00080ac301aad2b6c78b4deace8af0ef2efffea0dded15aec5839f830fd5aa8af4cf078fc1d6b58104a2f49a9fe7029ebcefa2f901829bd5beb74e90ccf2a11a85c4a68b19f09fa3ef10818af5c705ab83d1ed4e00060ac30199e8cadb01baa3f3b50188cdc3c93e8bfbe725a0e3f113c1f7af08efb6a105a9a0c701e38aed26000c0ac301e7f30200190ac3011c01fb01de0100050cba010fb570a509862181d0f993c4d10f80defcf1cddf0980b8fe90fbb9038092ffb0a99301edd38fc2d28b01ec90ed9cdfef3000080abf019bdac0f0d94edaf9def5a52fc3e9c0c3cf15cdaffab6810febf8c096c50799e5a8e7ab04a989cbd7cd02a1daadded30183d7cefcbd4f81afb18b1aab8fe5d91a95cc86a5109898beed05b2ddbfcf4e00060abf019eb88cc90400070abf0192d9c33ee5cbcd25d6c6fb13de8ce508fc9d8b05b0f7ed01e5d2cf1b000c0abf01e7f30200140abf012a0100050abf01f301001a02a501c701000502a501000100140abb018b7081098601e2f0ebf3c4fffb6790b185fcba953df09db6e4a2f320b4d8c7aeb6ed0edde2b7daf68308ebbb87e9e0b502f993d7f8cae701e9a99fe3e9ff01e7eac2a08bd301e3db8df1be9d4de38acbf8d54da3c0e083f12ed586adc8b3159b82f1e6dd0fc7828f9891078980fba29f049f80c9faf9029cb794baa70181a4dae0a94dc99cecff19eddef9d519d8cdb0f10ff2bafd9905a693d4b3059a8cf1bd0396f2998501b8f9dceb0187d0ddd73dd39ef924fedfaf13b08db108e7a8ff05a4b29901e1bbb301ddbabd018890a12db08b2cf9f91b9ced0cb0830989cf04908102bce701a5f901e700060291018b01001c029101ed010103000608aa0183098601e38ef5fac6dd9d679e878994c1d33df8b7b8d98de520b8fec8aed6bb0edfdcb8959bd508ecd1888cddb302f9c5d8849f9101e9c89790c5b901e889a0a89b8543000708aa014dedb2b097934dade08db3d72edb9e9cf4a5159deaea9dcb0fc98a89d1b70789f8f8df99049fc8c8b98f029cdcef8bd10181b5ecd6df4dd3c19ab919f195de9319dc81aed70ff4c8d8ef05a6edc8a54f000608aa0197a891e301b9929fad0187e2dba13ddbb58f2583d38913b2d69708e8beb905a58bef01e1d9a526000b08aa012cf9f903001908aa011c028901eb0100060289019d70930986688bb7a2d4fdc33eba87c7ffe4f520dbaed0b0d3ab0eefacbbe7c8e508f6818aa4c5a302fcd5d8e1c1e101ebbfd1f6a18901e9ff90e996953d000708ad014ebff0d28b834dffdaf8b2872f8cdd97d3b515b4aaadd4bb0fd9c9dd9be70791b8e4c6e904a488bcaabf029f8ac496a10182befc8a8f4ea5e486891a8ccc828319f7a19d871085b6b69f05acbce7b54f000608ad019ad7d7d301bad6b3bd0188f2c7f13e9ce6bf25aaf0d913c79cc708f1ea8905aad99f01e3c8b526000b08ad012cf9f903001908ad011c028901d901010000000f9f7095098668998da5ed85813ec2a1c9f4cfe720dfd4d1b0f2f90ef1a6bca1eeb708f7978ac7c2a102fd87d8ed968b01ebdec9a2fcc301ea9deef1a5c744000708a9014eca98b6a9c14e89faa5e1ed2f92f586ffa715b792a68ba90fdbd1d7d58d0792b0e283e304a4d0bae8d5029fb09ee7cb0182d08e80c54eb088b3c31a9082e6c119fad59aed1087c491f505ad96dba74f000608a9019b8dd0b104000704980184c5bb3ea4fcd525afe4b313c9e5ad08f2ffc305abb2f501e3e6a71b000b08a9012cf9f903001208a9010606a4019f0ef9030020049801c102000fb570ab09860f86e4c1a38cbd0984898dc8a18b0381add9edb5d901eeb2ea8eeac101eceff9caceed01e8d588f1afa34fbbce84f8eb4efad398efcf2fd6fbcfe28d15d689d2e6e30ff2a99acbaf079cd8c6a2a104aae8aa94c702a2cf83e69901848cd397974fa198a7c11ab5ddb7eb1aa09182cf109edb82a705b4f3d68d05a8cbac83039fdf80bb018c000704ad01caaae93efef0c725e5dd9113e6868f08ffebc105b38da701e6af8d01e2a383018b8b9f2eaeb52cf9f91be8d312f69309a2f1049bbf02c3d901a9c766e1292be10fb50ef944001a02a101c001000b06b2010b06a9018d7095098601e5a0badbb1d2f7689ab1faffa5d93ec384b09996cf20e088b1d09e910ef1bdffa4bc9f08f7a59995f0f902fd8cb387a5d301ebe1bde982cb01eaa0e186e6af01e3f9a683e28b4ecb94cdd6994e8af5d7cce52f93bfc89a8f15b7b49597c10fdbeac2de850792bc8787eb04a4d79deb8d029fb3e4fb930182d1dcb7fd4eb184a1cb1a90ac8b9919fafe9de51087ddc2ad05ad9f968f059ae598eb039b92da8901a50006028c0189869e833ea5df8d25b09fbb13ca84a508f38dcb05abbbad01e3e98f01ddd7eb0188a2a72db68d2db08b1ba0bb0cb1d5098ae90490c702bd9101a68f66e12d2be10f8d43001c028c01d7010100000fc7070005049901a509866988e5f29b95a93f85a3c4c3bfff2182e1ed84f0e10f81a0ebdfa7cf0980e0c0d2e4c90380a095c6a1c301eddba2d3c9bb01ec98f9d8fbdf3b00080492019eb69bede94eddd39dd3f52fc5ba90dbbf15ce8ee4d8910fecbe85c995079a84f6f2db04a99cc7ab9d02a1e4a5af830183dc90fe8d4f848a98bb1aac83b2e91a96bef4f51098dfc6bd05b2f597bf4e0007049201c6a7d903000702850197b7f33ee7df9d25d7ecab13dee3b508fcc4bb05b18fbd01e5dabf1b000c049201b08b0200140492012c2be10f9d05001c028501c60102030007028d019f010006028d01c7b788e59521878d84bbbb8b0f839d99a6d5850981f7f5cab3830380d2d1ee918101edfabfa0f2a901ecb7fce39eb52f0008049201a8eab5d0e34ee7fef6b4e72fcbd9b9e3d515d0fa8ed09b0feec8bdf6c7079afe84f08904a9e59cc39f02a28aadb5c10183edb7c6ef4f8ebaf7a91aafbea7e31a99f6ffe7109aefe6ff05b3cff7d54e00060492019efce1b3040008028d01cb913eefff9f25dce5f913e1afa708fddba905b1e9ff01e5f8d51a000c049201b08b02001a0492018b01001b028d010c0492010fc502000f9d70a709863f8dd1a7d99fb92187929af1e5e70f839fc6b3dce90981f9aa9f84bf0380d38e8aac9501edfae4c1bfdd01ecb8a1e5b1d901e5eae79680fb4fa8f6eb959f4ee88ba1e5f32fcbe0f3bff915d0fdc091b70feecafbead3079aff95b0bd04a9e5f39d8b02a28adaead50183edcc999b4f8ec7a8dd1aafc2b89f1a99fb8cf3109af2abeb05b3d0e3f905a0a7d3db039efda2af019b0007028501a9e0e53ef0898b25dcebed13e1b2b308fddcdd05b1eaeb01e5f8f901dfc2db0189b2d72de69d2db68d1bbdab0cbee50994b90494f702bfe101a7bf3b00060285019d01001c028501c4010200000fc302000f9f70a909863f95f6a6e0aed3218bbdfbf5c38d0f859c95b5b5e3098390f3a086d5038185d18ad7c701ee9a85a0d4df01ecd7a8fe8fb301e688ffa8a4e94fb3acb5c6f54ef2b8aa85912fd28186c49315d3e99a9efd0ff0d5d7c1b1079bf8b3b4ff04aaaed2869902a2b0e7f7870183fef587c94f98f9b7df1ab2fde7f51a9db3d291109d82f0b905b4abd09305a0fffb89039fb3e3a5029481a791018abbf6b73ef8aa9925e1e68f13e3fed108fef3df05b2c5b901e6979301dfe0890189c4dd2dec9f2db68d1bc0f90cc0b70995d30495bd02c08b01a7d566e12b2be10f9f0f8d0ed70ecb0983038101e701a5694d372321150f0b07050301150fc20102028800150101000100
      (by decide) ⟨951, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1867component_01Block4 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1867,1,true⟩,⟨1879,1,true⟩,⟨1889,1,false⟩],1891,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      20 2531 0x10ad02000eed6fcb098602ace0e6a8eaebc101dcc6fe9df9828564a0a28dcea3eb3c93ae8895af8d1fc0ffdfdab7930ea997949dbbfd08cbf4a5debdcb02eed1b79fbf9901e2e8b3b1b08101e1aefed686ad01e096a3dfa4ab4bcdbbe5e5ab4b8fd4f2828f2daebdbd89cd14cfa7caa7a30f8fbf94adef06efe2c3b7e1048feea8bb870294bff0cfd97dd79bf5d74bb4aaad811991b8e4ab18fcf2d58f0fb9dcf8e705939efdcd058fe0a38b038bc5e4fb01b3e5c5950183eccca93bf7978723fadad112eaf8cf08c7f1810591c3e701db96cd01da828b018681c72cd5ed2cb1e11ae6db0c97b508f7c90487e702b7f101a3af01f30006029b01ed01001c029b01ac01000506c601a502000ef36fd1098602addaa6f8faa19f01dda08bbf8ceddb64c8e2a8a8e0b53cabd4cbb286d31fcddd8981eb8d0eaefbe1988de308cfb0d3f4eed502efe5c6d1cfc701e3c484b58cdf01e28a84e5e7b301e0f0ec968ff54bec81bcaef54bae81cccd912dc0e7a49c9314d7d1edc6fd0f95cd8c89b106f2c5f9ecff0491c3c98e990295afcaef877e89ff8fc94bd2e5efdf199bcccff51986fe9a910fbffbf8b90595a9a8930591e99995038ce5cba501b4ae96cb0184a1eeb73c8fb29924899e8f12f2c6d108cbabdf0593cdb901dbef9301dada950186b7d92ce7f32cb1e11af1c50c9cab08fb970489b902b8ef01a3f101f20006029801f301001c029801a40100050ae6010ef96fd7098602aed3e7c989d6fd01ddf998e0a0d9b164f1a2c3839cff3cc3fb8ecede991fdabab2a99f870eb4e0ae92dfc908d2ed828b9fdf02f0f9d683dff501e49fd5b8e9bd01e2e58af5c8b901e1cbb4ccfbbf4c8ac792f8bf4bccaea798932dd3918baed914dffc90e6d70f9bdb83e4f306f5a9b0a29d049398e9e1ab02969fa58eb57ebce2a9bb4bf1a1b2bd19a5e0bbbf199189df930fc69af88b0597b3d2d90593f28f9f038e85b1cf01b4f6e8810184d790c53ca7cdab2497e1cd12fa94d308cee6bd0595d78b01dcc7d901dbb29f0186edeb2cf9f92cb1e11afcaf0ca1a108fee5048b8b02b9ed01a4b3668d2e2be10ef901f6001c0293019d01010000108902000f8b6fe9098601e084c0c3dc9cb365eae39392d2dd3d8ceed8a4e4eb2080d2ae9fbaf50ec68e9582d4fb08dda28cceb2fd02f4b6849a90ff01e6b2c8c3ffd701e4f69da4ebcb01e3db8df1be9d4ce69896d59d4ca7b4b6f9992e8a8ec0e6ab14f8fafac5e50fae84eaf7b906fdd3d3c1f7049898cbdae10298eeb3ecbf7fd58bf7914cccd3fad719c49bfe9d19afacae990fd8f7f781059dd2d2ab059a8cf1bd0391e4e4cd01b6d0dca30185f6f6ef3cf09ee124c3ac871390fed908d996d7059bf48101ded1ab01ddbabd018890a12db08b2cb1e11b9ced0cb0830989cf04908102bce701a5f901f000060293018b01001c0293018801020000108702000f8d6feb098601e0a29aa48dc0a565f8a39c8691cb3d94fbc483d7ad2084f1bc81f6f30ec8858480f09d08deb69c80c3ab02f4e7b48096b901e6d18e9ac9a101e594c9ffb6cd01e3f9a683e28b4cf0afb3c38b4cb1c3aabcef2e909cb8c1ed14fbdeb0fb830fb089bdc0cf06feca90a9810498dfd6cbe7029993d1f6f97fe682aab74cd6e7e6a119c7cda28b19b2daefef0fdb82a1c7059eabb5ed059ae598eb03929a86db01b6e8f7b5018688d7c93cf8a7e724c897f11393c3af08daaaa1059cccc701deeeed01ddd7eb0188a2a72db68d2cb1e11ba0bb0cb1d5098ae90490c702bd9101a68f01f000060294018d01001b0294011086020005029401f502000f9d6ffb098601e28fe8a797dfb566e4a3e3a288bb3dd5e2a1faebbd20a6eaaa95d6e30ed7bbfbf2caad08e7d79791c69b02f7f2b2b0c28901e8c5bbcf95f101e787afd48edd01e5eae79680fb4dc1e99ab1fb4d82bac6da9f2ec18bf69dfd1591f9e4a4f30fc0aed289ff0785fdf6e1d1049d98add497029bbdc2cac90180edb5c4e74da886c2f119e2d7c0fb19cdcefd9f0febd4f5f705a3f1d1fd05a0a7d3db0395c497cb01b8aad0c5018796dd993db8f09724eef6c113a7e8df08e3c6f105a290f701e0dafd01dfc2db0189b2d72de69d2cb1e11bbdab0cbee50994b90494f702bfe101a7bf01eb00060294019d01001c029401f4010200000ff302000f9f6ffd098601e2adc287c983a766f1e3ec95c7a93dddef8dd9ddff20ab89b7f892e10ed9b2eaf0e5cf08e8eba6c3d6c902f8a3e296c7c301e8e481a5dfbb01e7a5dcaed9df01e688ffa8a4e94dcc80b79fe94d8cc9ba9df52ec799edf9bf1594dd9ada910fc2b3a4d3950786f4b3c8db049ddfb8c59d029be2e0d5830180feabf88d4db29aaebb19e688e4e919d0fdbef50feddfa0bd05a4cab5bf05a0fffb890395f9b9d901b8c2ebd70187a8bdf33dc0f99d24f3e2ab13aaadb508e4dabb05a2e9bd01e0f8bf01dfe0890189c4dd2dec9f2cb1e11bc0f90cc0b70995d30495bd02c08b01a7d566e12d2be10f9f01f8001c028201f201020000000fb5709309863eb6fcaeedc9d520d9dfcfb3a6cb0eeeceafdd91c508f5c8cfeb8ac302fcc2eff983c101ebb3ffde88e901e9f3c89392f501e8d588f1afa34ebbfff4d8a34dfbedb186a72f8ab392e89515b3a2f1a3db0fd8e6b0f88707918bd0b6c904a3edb0a0df029efcabc8810182b8c2acaf4ea1f4cde91a8ba6efa319f5fd91a71084d0f4bf05ac9afc9505a8cbac83039ac3b0f301bacd969d0188ebe5d13e99dcdf25a984b913c6a0e708f1b1e905aab7bf01e3bd9501e2a383018b8b9f2eaeb52cb1e11be8d312f69309a2f1049bbf02c3d901a9c701df0006028201b501001c028201db010006028201bb709909863ecfa2f28aa19b20e6bcf8dadac50ef4b2fcd7e3ab08f984fe81bbcd02fdd6ffab93ef01ec8fd0e1e5c701eacecea2f3fb01e9afd1a89aed4edac5cba1ed4e9a9a8bd1a92f9cdcf9fadb15bbcd94c3b50fdef4a8d3c90793ef86ebe704a5c2d0f3f1029fec85e7af0182eba5c6a14ec0b090c71a95badaed1a8088d6a9108aeff49105aea5a6db05aad4a28d039be3979d029481a7910189a187df3eb1f7f125b7c7f713cdeee908f4ecc705acc19101e495db01e2fb8d018bc1b12ec0bb2cb1e11bf3bd12f69309a6bf049d9102c4d701aa8966e12b2be10fbb01df001c01f401d501000501f4010fc370a109860efc8eb8d0d0b308fdd5bbc9fd8502ff9cbec3a9d701ed89e7bc8bef01ebc8818da08301eaa8b1f1aaa54f83a2bed9a54ec2d5d9e0812fb594d8e8e31fe9a7a2c1f10fe786f2f8a10797c8fa888f04a7defcb88902a180fe91970183aeff93b94ee8ffbeef1aa2ffeaa51a8dc2dd811093999ea905b188b4e305adb5bfc5039db89fd50295bda9f70189e88ac73ed29c8925caf79f13d881c108f9baef05afa3a901e58be301e3f0c5018c89c92ed8c32cb1e11c81f513838509aba7049fa902c5ff01aae166e1292be10fc30ee10ed70ecb0983038101e701a5694d372321150f0b07050301150fcd010101f100250101000100
      (by decide) ⟨945, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1867component_01Block5 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1867,1,true⟩,⟨1877,1,true⟩],1903,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      14 3709 0x108b02000ef96fe7098602b19ba9f7cdd7e501dfe9afe8e3d1b965deb8d2c4c7f73d85bbcb8fc4e11ffce2a1a0c2bf0ec4acd4f7c19108dc9ae694c0d702f488f7b1c09d01e696d59ebea501e4f9d9bed2fb01e1acd6c4ec8d4cdcf1dfbfb74ca8c8bfc6a92e84c49fd9a114f6b6a5d78f0fac96dff38b06fce7b79d850497d7d4ab830298ccb2a2dd7fc5d184934cc3b0cfa519c1909ab719afddcba90fd996b191059ddce5db0593989bad0391eaf09d01b6d3bed30185f8fadf3cf194f124c3f2f71391a3e908d9a7c7059bfe9101ded4db01db94ad0186edeb2cf9f92ce7f31afcaf0ca1a108fee5048b8b02b9ed01a4b366d32e2be10ef901fa001b029401108a020005029401f702000f8b6ff9098601e1f6f8eef5a6cb66d8fce0fb91c53dcefe86fd8ac320a3a3c6d9f39d0ed5eda091cbd308e6db93a493e502f7c986b6dbf701e8abf1e7b88f01e78db981a3d14900080acc01b9a5f7e8854d84bdd5e19b2ebbfd94d883158fd095858d0fbed4b1c88107859adcacaf049cdceacde9029b9eabd3b70180df9fbd994d9fc68b8f19dfecd98519cea5909b0fec8a9bd305a483b3f14e00060acc0195ceebf701b8afbcd901879aa3fd3dbabef324eff2c513a8a9db08e3e4b505a2a2d301e0e0f126000c0acc01e7f30200190acc011c029401f6010005029401f502000f8d6ffb098601e294f2e1b093cd66e6cbb7f2fda33dd793d4decb9520a7c7a099958b0ed7e69aa2db8508e7f0c2fb9d8302f7faebd3df8101e8cad8c4f0a901e7ac8ade81f74900080ac901c3c896fae34d8ed8f4d5fd2ec291dac9d51592b6cc8a9b0fc0db9e98c707869299ae89049da4c2b59f029bc3f283c10180f0a898ef4da9e4f5a919e3a1d1e319d1d7defd0fee978b8505a4dd83d74e00060ac9019684cf8101b8c7f5af0187ac9aab3dc2d1e524f4e4a313aaf1bd08e4f9b305a2fc8501e0fed726000c0ac901e7f30200190ac9011c028c01f4010005028c01e30100050ac9018b098667d3c0efb1db933e98c0c2ead0a520c9e4ec93a3fb0ee7adebabd69508f19bc0b3e6f302fb8995bbf7d101eac18eb0b1f901e9a198c3f4a73b00080ac90195da9090d34de0b2ebfc8d2ef3b689d6e515a8ea84b38b0fd192839cf7078dce81bbd904a1e280f0cf029df0a584910181f8edf69f4dfbdbc6f919fec997d319ececd58d0ffefe869505aaaa82874e00060ac90199b2e7d101ba8bbadf0188bbcd9b3e83e8f5259bf29313bfafcd08eea1a305a8c79501e2ed8726000c0ac901e7f30200190ac9011c028c01e201000512fa01e101000512fa018d098667e18fc6a9c6f13ea0d690cc90f720ce88c5d2c5e90ee9a6e5bce5c708f2b0f08af09102fbbafad8fadb01eadff58dea9301e9bfeaa0d2cd3b00080ac6019ffcafa3b14deace8af0ef2ef9cacfc8b715abd0bbb8990fd398efedbd078ec5bebdb304a2a9d8d885029e95ebb49b018289f6d1f54e85fab1931a81fe90b119f09fa3ef10818af5c705ab83d1ed4e00060ac60199e8cadb01baa3f3b50188cdc3c93e8bfbe725a0e3f113c1f7af08efb6a105a9a0c701e38aed26000c0ac601e7f30200190ac6011c01fb01e001020300060ac601a3098620fd919e8abaa30efed9a4f98eed08ff9bfcc8d5db02ffded4989cc901edb2df91d4b101ec90ed9cdfef2d00080ac60190f585f1bb4edaf9def5a52fbdacd0aabd15cab798f0b30fe9e49ae3bf0798e7ddd09104a8be9ec9d702a1b2f1c5890183c5d6c2a74ef6cdc1b11aa7c4c0bb1a95cc86a5109898beed05b2ddbfcf4e00060ac6019eb88cc90400070ac60192d9c33ee5cbcd25d6c6fb13de8ce508fc9d8b05b0f7ed01e5d2cf1b000c0ac601e7f302001a0ac601f301001a02a501c90100060ac601140ac2018b6fff098601e2d1f7a6b898816782aacbd3dcaf3de7e6adb29de920b0a3aa8883b70edbe1c1d58d9908eaa0f499bb8f02f8e0a6dde98501e989baedefcd01e7eac2a08bd301e3bc8ae79bc74dd8bea4cfef4da3c0e083f12eced8c996a9159890fead870fc4f2eddce3078885d4e4ad049eb6ccbc9b029c90b49fc50181938c8eab4dbed488cd19ea9c82ef19d8cdb0f10ff2bafd9905a693d4b30599b291a70396f2998501b8f9dceb0187d0ddd73dd39ef924fedfaf13b08db108e7a8ff05a4b29901e1bbb301dd9ca7018890a12db08b2cf9f91b9ced0cb0830989cf04908102bce701a5f901e700060291018b01001c029101ef010103000608b10181098601e2effda0f4c8c7678ffee0b4fe893defffa09fe59f20b4c8e090d3c10edddba087c8ef08ebb6e084c5a902f992a081c1e301e9a8adff93db01e889a0a89b8543000708b1014de2e4d586c94dade08db3d72ed4efccd0df159af8c5def10fc6fac49af50788fdc1f4fb049efec192fd029cb689dfa30181a49bd9ed4dc8f782db19edd2abc919dc81aed70ff4c8d8ef05a6edc8a54f000608b10197a891e301b9929fad0187e2dba13ddbb58f2583d38913b2d69708e8beb905a58bef01e1d9a526000b08b1012cf9f903001908b1011c028c01ed01000508b101dd01000508b10191098667fda086bf8bd93eb1c6b78ca0cf20d6f490d5d4910eeda9939ba69f08f4e5bedd96f902fca1ea9f87d301eb9fc789b4cb01e9ff90e996953b000708b1014eb597d8bc994dffdaf8b2872f86a7e8a48f15b1b580edc10fd7b7f88c850790bcaaf9eb04a3bde6c98d029ee3b5dd930182ad98b5fd4e9b8ed3cb1a8984f19919f7a19d871085b6b69f05acbce7b54f000608b1019ad7d7d304000602890188f2c7f13e9ce6bf25aaf0d913c79cc708f1ea8905aad99f01e3c8b51c000b08b1012cf9f903001908b1011c028901dc0100050ab6010f9f70930986688af49ba0adb33eb9dfa9f9e88520db99c6dea49b0eefa2f1cde1f508f5fbaac8a19302fcd3e3c2e0b101ebbeba9ad8d901ea9deef1a5c73e000708ad014ebfbe88f2f34e89faa5e1ed2f8cbeebdec515b49cc89fab0fd9bfceca970791b4988ab904a485db9fef029f898b9cf10182bea881bf4ea5b1cdd91a8cbb99f319fad59aed1087c491f505ad96dba74f000608ad019b8dd0b1040007049c0184c5bb3ea4fcd525afe4b313c9e5ad08f2ffc305abb2f501e3e6a71b000b08ad012cf9f903001208ad010606a8019f0ef903001b049c010501fb010fb570a90986218ab599bd95890f84ddfff8f2a70982ebcce291b10380f999cbb0bb01ee92acd8e5f301eceff9caceed01e8b5afb7b4f94fb0e49dccd14efad398efcf2fd0bc91e19715d38fd9c3b90ff09485f5dd079bdac8c19304aa9cdedaa502a2a7b7d9fb0183fad3c0954f96b28cf31ab290d9d11aa09182cf109edb82a705b4f3d68d05a7eecf99039fdf80bb0190000704ad01caaae93efef0c725e5dd9113e6868f08ffebc105b38da701e6af8d01e28499018b8b9f2eaeb52cf9f91be8d312f3c909a2f1049bbf02c3d901a9c766d32a2be10fb50ef944001a02a101c3010103000901010b06a9018d7093098601e5819cdfc1e7b5688c98d9fb80bb3ebac282e3b3bd20dbcd9ff78ee30eefbab1b692ad08f689b7a0be9b02fcd8bd8aea8901ebc1aeadfdf101eaa0e186e6af01e3da9eeb84b14ec0ba8fa9fb4e8af5d7cce52f8d89a2e5fd15b4beb2dcf30fd9d8b6a1ff0791bfbbc9d104a48cbdac97029f8cd0f2c90182bff69ce74ea6adaaf11a8ce4b8fb19fafe9de51087ddc2ad05ad9f968f059a8aacd1039b92da8901a50006028c0189869e833ea5df8d25b09fbb13ca84a508f38dcb05abbbad01e3e98f01ddb9d10188a2a72db68d2db08b1ba0bb0cb1d5098ae90490c702bd9101a68f66d32d2be10f8d43001c028c01d9010100000fc9070005049901a3098668fabdcbe79dab3efcd893f191cd20fea1fe9ce4d30eff9b8aea96bd08ffc3b9d9a78b02ffebe8c8b7d901edbaf194bcc101ec98f9d8fbdf3b000804990193d0b1beeb4eddd39dd3f52fbefd848c8d15cb95f69ce30feaa9d6d9af079987a7b4a104a8d197d2c702a1bce7e8990183ca97f5974ef9a7f9c11aa8b7fdeb1a96bef4f51098dfc6bd05b2f597bf4e0007049901c6a7d903000702850197b7f33ee7df9d25d7ecab13dee3b508fcc4bb05b18fbd01e5dabf1b000c049901b08b0200190499011c028501c8010005049901c7010005049901a509863f84faf682edaf2182ccca81bfb10f81979680d6ff0980dada80b49903809e9e8091b301edda89c1a4ab01ecb7fce39eb53400080499019e8395e1b94ee7fef6b4e72fc59bc0a0ef15ce80eed4e10fecb3eae0a5079a80a4f1cb04a999e2f7ad02a1e2ead6f30183dbbc909d4f83d7a3ab1aabf2b6b91a99f6ffe7109aefe6ff05b3cff7d54e00060499019efce1b3040008029401cb913eefff9f25dce5f913e1afa708fddba905b1e9ff01e5f8d51a000c049901b08b02001a0499018b01001b0294010c0499010fc702000f9d70a509866988b2d3c182ed3f8584e5a781db2182d1dfddca850f8199c2e4dbeb0980dc8ebcb78d03809eda9492af01eddaaedce88701ecb8a1e5b1d901e5cbbf89cb814f9e8fc9cdad4ee88ba1e5f32fc5a2f8fb9b15ce849fdaf50fecb6a8a989079a81b59ea704a99ab9c5b102a1e39885ef0183dbd0dfe14f83e3d3871aabf6c6ad1a99fb8cf3109af2abeb05b3d0e3f9059fcc87a1039efda2af01a20007028501a9e0e53ef0898b25dcebed13e1b2b308fddcdd05b1eaeb01e5f8f901dfa4a10189b2d72de69d2db68d1bbdab0cbee50994b90494f702bfe101a7bf66d32c2be10f9d42001c028501c6010200000fc502000f9f70a709863f8da8d3e7b5892186fcf585b4970f8395efb180b90981f3c2ea99ef0380d196a3b3a501edf9cb9af3ed01ecd7a8fe8fb301e5e9d38db3eb4fa8c3dea6cf4ef2b8aa85912fcbc29efdc915d0efc8a1e70feec0dfd4c3079afac2e0cd04a9e38eb9fb02a2899ff9e50183ecf7a08b4f8e94aced1aafb1b9cf1a9db3d291109d82f0b905b4abd09305a0a4a2cb039fb3e3a50293dbd9e3018abbf6b73ef8aa9925e1e68f13e3fed108fef3df05b2c5b901e6979301dfc1cb0189c4dd2dec9f2db68d1bc0f90cc0b70995d30495bd02c08b01a7d566d32b2be10f9f0f8d0ed50ecb0983038101e701a5694d372321150f0b07050301150fc40102028800150101000100
      (by decide) ⟨951, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1867component_01Block6 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1867,1,true⟩,⟨1877,1,true⟩,⟨1889,1,false⟩],1891,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      20 2517 0x10af02000eed6fc9098602acb7e9b4db98f301dca8f7fbfecdff6492cde6f3ddd13c8b958ac5b8971fbcdaa3ffe6c90ea79db3a2e8e708cadeb8aebef102ee9fbdba94fb01e2c9bff7beb301e1aefed686ad01dff7deadf7914bc395a7ea914b8fd4f2828f2da8a6b1bfd714ccbfff9cf90f8db7bb959d06eeead589d3048fa6b385e502949a9adebb7dc68c93d54baa87a5b3198e82b79118fcf2d58f0fb9dcf8e705939efdcd058f86f7b1038bc5e4fb01b3e5c5950183eccca93bf7978723fadad112eaf8cf08c7f1810591c3e701db96cd01d9e4b1018681c72cd5ed2cb1e11ae6db0c97b508f7c90487e702b7f101a3af01f30006029801ed01001c029801ae01000504b3010ef36fcf098602adb199bdf3b1ad01dd81f98ba1b5a164bb88bfa6bb8f3ca3b8a5fdbd891fc9b5efa9ac970ead819baa88b908ce9aa9ffd1ef02efb3b8d59ba501e3a584bd9bed01e28a84e5e7b301e0d29ab9b1cf4be1d6e9decf4bae81cccd912dbacdd985c914d4e99199e70f93c4c8acc306f1cddb88cd0490fbb6d1fb029589e5e1e57df8e8b88b4bc8bed4ed199894f1cf1986fe9a910fbffbf8b90595a9a89305918fc9af038ce5cba501b4ae96cb0184a1eeb73c8fb29924899e8f12f2c6d108cbabdf0593cdb901dbef9301dabcaf0186b7d92ce7f32cb1e11af1c50c9cab08fb970489b902b8ef01a3f101ef0006029b01f301001c029b01a70101000010a102000ef96fd5098602aeaac9c78bc9e701dddafa9ac49cc364e3c397d998cd3cbbdbc1b5c1fb1fd691bad2f1e50eb2e583b1a88b08d1d69bd0e4ed02f0c7b3f0a1cf01e480c982f9a701e2e58af5c8b901e1acd6c4ec8d4c8098abd38d4bccaea798932dccf580cbbb14dd92a396d50f99d1d5c3e906f4b0e187c70492d0ba9e910295f9b0e58f7eabc4dcc14be6f684a719a2a7ac8d199189df930fc69af88b0597b3d2d90593989bad038e85b1cf01b4f6e8810184d790c53ca7cdab2497e1cd12fa94d308cee6bd0595d78b01dcc7d901db94ad0186edeb2cf9f92cb1e11afcaf0ca1a108fee5048b8b02b9ed01a4b3668d2e2be10ef901ff001c029001a001020000000f8b6fe7098601dfe5fdc8acd2a965dcf3a0f1b1873d84c593ddd0d11ffca49ccfc2cf0ec490bbc7878108dc89f0c49de702f483a5c1b4cd01e69396d491d501e4f69da4ebcb01e3bc8ae79bc74cdbdcf1b0c74ca7b4b6f9992e83eaf79d9114f68dd98d9f0fabf8fd89db06fcd9f384b50497cfc582d30298c891ef8d7fc3d9c9e34cc29c92d519c0dedbc719afacae990fd8f7f781059dd2d2ab0599b291a70391e4e4cd01b6d0dca30185f6f6ef3cf09ee124c3ac871390fed908d996d7059bf48101ded1ab01dd9ca7018890a12db08b2cb1e11b9ced0cb0830989cf04908102bce701a5f901ed00060290018b01001c0290018b0100060290018d6fe9098601e083d3a2e2f4df65eab1beacfaf13d8cd0f29afcf72080c2e0b2d9e90ec68788f491c708dd9debdfa49102f4b4cecab6db01e6b1d896869301e594c9ffb6cd01e3da9eeb84b14ce5f2dcd7b14cb1c3aabcef2e89f884b4b714f8f0df8c990fadfdac91bd06fdd09fd9b3049896c69c850298edaaf09b7fd4cdd5f54cccaecd9319c48fc4b119b2daefef0fdb82a1c7059eabb5ed059a8aacd103929a86db01b6e8f7b5018688d7c93cf8a7e724c897f11393c3af08daaaa1059cccc701deeeed01ddb9d10188a2a72db68d2cb1e11ba0bb0cb1d5098ae90490c702bd9101a68f01e600060291018d01001b02910110890200060291019d6ff9098601e1f180f695888f66d6a3aa89c9c13dcdaee685dfa720a2b6fecc93b90ed5bbf3dce5f708e6bdc5b7d6e102f7bf9792c7cb01e8a5e4a5aa8301e787afd48edd01e5cbbf89cb814db7a1b78e814d82bac6da9f2ebae0edeee7158f898f83e90fbea0a4cfcd0785838581a3049ccecfe795029b96f2f98b0180dbeeb7854d9dc2a18319df968b8119cdcefd9f0febd4f5f705a3f1d1fd059fcc87a10395c497cb01b8aad0c5018796dd993db8f09724eef6c113a7e8df08e3c6f105a290f701e0dafd01dfa4a10189b2d72de69d2cb1e11bbdab0cbee50994b90494f702bfe101a7bf01e700060291019d01001c029101f70100060291019f6ffb098601e28ed6d0cbaac566e3e1c7c593ab3dd5bac4c38bcd20a6d5c2afaad30ed7b2c189f0bd08e7d1c0d2dd8b02f7f0c09bc9d901e8c4a5e79ec101e7a5dcaed9df01e5e9d38db3eb4dc1b7a2b4eb4d8cc9ba9df52ec0edfb868d1591ec9582e30fc0a4d3d7af0785f9b1d6a1049d95d180c7029bbc8bfa990180ece2c3974da7d4dbc119e2c6f3eb19d0fdbef50feddfa0bd05a4cab5bf05a0a4a2cb0395f9b9d901b8c2ebd70187a8bdf33dc0f99d24f3e2ab13aaadb508e4dabb05a2e9bd01e0f8bf01dfc1cb0189c4dd2dec9f2cb1e11bc0f90cc0b70995d30495bd02c08b01a7d566d32d2be10f9f01ee001c028201f5010006028201b5709109863eaebbd3e5f2ef20d5a5abf2a9f10eeccb93f9e4bf08f4ad8bfca2d902fc8f83fee0f301eb93f6bc9feb01e9f3c89392f501e8b5afb7b4f94eb1a7bedff94dfbedb186a72f83fe8c86af15b0add6f7a10fd6d4d9ace507908f9cfd8b04a3a2de97ed029ed59f86b30182a6dfc8dd4e979fdeeb1a87dff4f919f5fd91a71084d0f4bf05ac9afc9505a7eecf99039ac3b0f30196000602820188ebe5d13e99dcdf25a984b913c6a0e708f1b1e905aab7bf01e3bd9501e28499018b8b9f2eaeb52cb1e11be8d312f3c909a2f1049bbf02c3d901a9c73c0006028201b501001c028201dd010006028201bb709709863ec6deef9df7e120e280f79befbf0ef2aefc81849108f7e8fdcdb5d702fda2ff99e79d01ebefbb81fda501eacecea2f3fb01e98febc2efb74ecfe980d4b74e9a9a8bd1a92f96a5b3cca115b8d6e8f48f0fdce1e6c48b0792f2a2fc8504a4f7e1e483029fc4ea89dd0182d9bbed934eb5d78ea51a91f2afb71a8088d6a9108aeff49105aea5a6db05a9f7a197039be3979d0293dbd9e30189a187df3eb1f7f125b7c7f713cdeee908f4ecc705acc19101e495db01e2dc97018bc1b12ec0bb2cb1e11bf3bd12f3c909a6bf049d9102c4d701aa8966d32b2be10fbb01df001c01f401d701000501f4010fc3709f09860efa89b1b5aea908fcb8eab9ceff02fee8a3bdefd501ece9c189cf9d01ebc8818da08301ea88bbd292df4ef8c0adefdf4ec2d5d9e0812faed9e8a9b91fe4fca7ee830fe4f3a2e3930796cbd5cffd04a793e6c9cb02a0d9ce8e9501839d8c9ddb4edea0f89d1a9fb5d2df1a8dc2dd811093999ea905b188b4e305acd88ebf039db89fd50295bda9f70189e88ac73ed29c8925caf79f13d881c108f9baef05afa3a901e58be301e3d1bf018c89c92ed8c32cb1e11c81f513838509aba7049fa902c5ff01aae166d3292be10fc30ee10ed50ecb0983038101e701a5694d372321150f0b07050301150fcf010101f100250101000100
      (by decide) ⟨945, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1867component_01Block7 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1867,1,true⟩,⟨1877,1,true⟩,⟨1879,1,false⟩],1881,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      26 3054 0xee16fb3098602a8fae3e8ad94c901d9e2c999a9d3ad62fea1a2e4b1c33bb293fba2d0f51f8e8ababce7ab0e9284e0b2f4e508be82ed84f9a302ea80f9d6fde101dff9efa2bd8901dee192f1cd9701dec2e69782954ad3a58bbf834aa0b0fb99dd2ce596a0bfb514adfebda8bb0ef787b5bfe706e4d4e9e2e9048999a5eebf02918187d2a17c8c8f8e8f4ababca28918e8e9b68318d7f382dd0fa2eba4e5058bceb6f7058af5d3b50386fbede101b1db9acf0182a9a4cb3b9eb3c523c5b8c312cf859d08bb99d30589f5e501d8d1f701d8b4b5018595a32cb1e12c93d71ad1870c8dc908f0ad0484c302b5f501a2ab01f00006029b01e101001c029b01c901000504b301bb02000eed6fbf098602aaec9fbc82f2b501db93d2e7dffec963cedfe9abd0e73be2b9bf9a96f11fa7b0b3b2a4af0e9dc4c5f3f9a108c4f5f6df95c702eca7a7cab1ed01e1affca7c0f501e096a3dfa4ab01dff7deadf7914b8ffee2c0a74adce19fe1b92d89cc87f3b114bec5bde2ff0f8399ada6bb06ea9794cbd5048cc18cadb30292df86bcad7cf182f8c34af781e1f518fd80cba718ebfcb6b90fafa0e9a1058fe0a38b058f86f7b10389b9e1ed01b2ebdb83018393a0cf3bcec98123e2abe712de96f908c28ab7058e86a101da828b01d9e4b1018681c72cd5ed2c93d71ae6db0c97b508f7c90487e702b7f101a3af01f20006029801ed01001c029801ba01000504b3010ef36fc5098602abe4fda5ede1ab01dbec97cefb949763f6ff8ccfa0b93bfacca195f9ef1fb483afed82f10ea3a4b8d4bbbf08c8afbbcca3d902edbabec48bf301e28b82ea82eb01e0f0ec968ff501e0d29ab9b1cf4baeabce80f94afaf9b285a72d9be6fbcdaf14c6e8fe80a10f89a2a999e506ecf8aa808b048e94ffcced0293ce85f1b37da3bceddd4b95a4c1eb19878c95f918f68190a70fb5bbcbbf0591e9999505918fc9af038ad8dbf301b3b3fb9d0183c89ed13be6d3df23f0e5b912e5dfe708c5c2e905908ebf01dada9501dabcaf0186b7d92ce7f32c93d71af1c50c9cab08fb970489b902b8ef01a3f101ef0006029b01f301001c029b01b301000508cc01ad02000ef96fcb098602acdddb8fd8d0a101dcc4dcb696a9e5649f9eaff2f08b3c92df8391dced1fc0d6aca7e1b30ea984abb4fddd08cbe980b9b1eb02eecdd5bde5f901e2e689acc4e101e1cbb4ccfbbf01e1acd6c4ec8d4bccd8b9c1cb4b9991c4a9952dae81efa7ad14cf8cbe9dc30f8faba58d8f06efd9bfb4c1048fe8f2eca70294bd85a6b97dd5f6e2f74bb3c7a1e1199197e0cb198085ea950fbbd6addd0593f28f9f0593989bad038bf7d5f901b3fc9bb70183fd9cd33bfedebd23ff9f8b12eda8d508c8fb9b059296dd01dbb29f01db94ad0186edeb2cf9f92c93d71afcaf0ca1a108fee5048b8b02b9ed01a4b3668d2e2be10ef901f9001c029001ac01000608c5018b6fdd098601deceaaebe7eacf6597fc99dddf813cdb97a98585e71fe6cfa1d7fcf90ebaa483d6c4b708d695cf80dca102f2879aaaf48b01e4f79cf48ac301e3db8df1be9d01e3bc8ae79bc74ca7defc83c14bf3d9fb94df2de4d2cab5a714e7f6fef5a90fa1c698e78d06f7fcffd1e30494e4cccad502978a83c5cb7eeda4c2c54c8eafc1c319afbac0c1199e93f7df0fcea6d4b7059a8cf1bd0599b291a7038fd4c48b01b5d4fc8501859c96d93cc6fed724aacc811384839f08d3a4b10598afb701ddbabd01dd9ca7018890a12db08b2c93d71b9ced0cb0830989cf04908102bce701a5f901e600060290018b01001c029001970100060290018d6fdf098601deebecb8f0f1e965a5b1a5bef9c73ce39dc9d8fc911feaeaf5ebc78f0ebc99a9f6dac108d7a8e5fab6a702f2b8a1fe928d01e595c9dfcb9501e3f9a683e28b01e3da9eeb84b14cb1edf599874bfde281a0d92deadbc6a8d114ead894a9df0fa3c997b89b06f8f2dc8df50495ab9dd5930297af83accd7efe8d94a34c98bb8c9519b2e9848719a1c095d90fd0afcac1059ae598eb059a8aacd1039089c28d01b5ed86e30185adebaf3ccf82a124afb4c71386c69908d4b797059987c101ddd7eb01ddb9d10188a2a72db68d2c93d71ba0bb0cb1d5098ae90490c702bd9101a68f66d32d2be10f8d01ed001c0291019501010000000f9d6fef098601e0d7f9a1b9abb96690da83c8cdf73da3cfcef8aee1208cc8978898bf0ecbc3dbf88b9108e0c29dc886d702f5c0df98829d01e788b0bbd0a501e5eae79680fb01e5cbbf89cb814d82e5bec5b74ccea2b280a92e9ba3a5c3a11580e1bfcd8f0fb3e18cc18b0780a0bfef850499e0a6a9830299d781e4dd018084d2a2934ce997e1a519cddda0b719bca285a90fe0f6fb9105a0a7d3db059fcc87a10393b1b29d01b7addcd30186bb90df3d8f9ef124d5f8f7139adde908ddcdc7059ec89101dfc2db01dfa4a10189b2d72de69d2c93d71bbdab0cbee50994b90494f702bfe101a7bf01ee00060294019d01001c0294018301010000108102000f9f6ff1098601e0f5baeec2b2d3669e8f8fa9e8bd3dabd5efcca58b2090e3eb9be2d50ecdb98298a19b08e1d5b4c1e0dd02f5f1e6eba09f01e7a6dda790f701e688ffa8a4e901e5e9d38db3eb4d8cf4b7dafd4cd8aab88ca32ea1aca1b6cb1583c2d581c50fb5e48b92990781969cab97049aa6f7b3c10299fc81cbdf018095baf3f14cf3a3abf719d18be3fd19bfcea3a30fe2fff19b05a0fffb8905a0a4a2cb0393e6b09f01b7c5e7b10186cce5b53d97a2bb24dae1bd139da0e308dee0ad059fa09b01dfe08901dfc1cb0189c4dd2dec9f2c93d71bc0f90cc0b70995d30495bd02c08b01a7d566e12d2be10f9f01f8001b028901108001020000000fb57087098667b1d790d78cbf3e849ad6e7bad920bf9488f392c70ee2c3a6fa948908eea8b0fcbf9f02fa8dbafeeab501e9f4cac5d7fd01e8d588f1afa301e8b5afb7b4f94dfc98ecc7ff4dc782fb8fe12ee48ef4ab9915a1efc0c2970fcc84fc8eb3078ba595c0dd04a0aff3a6eb029d92ffb8f50181ceb9f6fb4de2a2e0fd19f68bcaff19e4b4ece10ff9e2848905a8cbac8305a7eecf990398ad9ab501b9ceddbb01888f88e73defc9e9258fdfbf13b981a108ebaf8f05a6e98901e2a38301e28499018b8b9f2eaeb52c93d71be8d312f69309a2f1049bbf02c3d901a9c766e12c2be10fb501ee001c028501e9010100000fe302000fbb708d09863e9cadb8e39dd720cbe785adf1890ee8a399dad6a708f1e1f5e9cdb102fba0d1f8c4bb01eacfd18899f301e9afd1a89aed01e98febc2efb74e9ac5d888d14de59b8db3cf2ef6a9e8859715aa9380dfb90fd28df881dd078e86aaf59304a283e6c6a5029e81feedfb018280f3ec954e80c5c0f31a809795d119eeb9c6cf0ffffce6a705aad4a28d05a9f7a1970399cc94bb01ba96fdd50188c486e93e87d4c7259e999113c0ca8f08eee7c105a8f1a701e2fb8d01e2dc97018bc1b12ec0bb2c93d71bf3bd12f69309a6bf049d9102c4d701aa8901e20006028501bb01001c028501e2010005028501db02000fc3709509863ebcc6bbb2f6ff20dcd5d5fc99e10eeff8b2dbaecf08f6aed1d0b5c902fce4f0c5bcc301ebc984b69cbb01eaa8b1f1aaa501ea88bbd292df4ec381bcdee94e8dbba5e3b72f8ecdd7d2bf53000701f701da99f2c6950791dd9ce5db04a49eaaf09d029f95fe8a830182c496b38d4ea8f3ebbb1a8dd1a3e919fbeabeb71088a0becf05adb5bfc505acd88ebf039ba08cc340000701f7018ad9c13ea7e2ef25b1bba913cad5f708f3b2d905abd1cf01e3f0c501e3d1bf018c89c92ed8c32c93d71c81f512f69309aba7049fa902c5ff01aae166e12b2be10fc342001c01f701da01000501f701d502000fc9709b09860ef5d8a5bbf0ed08f9e896bdc3db02fdf887bf96c901eca48af8deb101eb82faa895ef01eae2f7ddcd9d4ee1aea89fbb4eabd3b887a52fa0e8cbacbd1fcfb792eca50fe0a2eeb9bf0794beb29a9104a5f29e8fd702a084fdbf890182f6d0a8a74ec796cbb11a97dceebb1a85ef98a5108ebba0ed05afbeb5cf05aee0e0bd039cbf86c9029481a7910189bfd7c33ebfedcd25bff4fb13d29ee508f6eb8b05add9ed01e4c8cf01e4a9bd018cbfdb2eeac92c93d71c8cdf12f69309aef504a0fb02c6fd01aba366e1292be10fc90ed70ed50ecb0983038101e701a5694d372321150f0b07050301150fd4010200000fd102203c1d0402542204073f3e5e02040e0502028a00310101000100
      (by decide) ⟨940, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1867component_01Block8 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1867,1,true⟩],1879,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1867component_01Block2 (.cons fangEightIntervalAt1867component_01Block1 (.cons fangEightIntervalAt1867component_01Block4 (.cons fangEightIntervalAt1867component_01Block3 (.nil)))))
      21 3278 0x1097020005118f01dd098602afcfd0cc86e19301ded3ffaf9ec79f659ac5c482a0b13cdcdcf5ce93b71fe7b6e296d3a90ebad389dbe08708d6b1ec9db9d102f290cedf939b01e4fd868096d3440008118f01e0f0ec968ff54ca9d7aadcf10c0006118f012de5e7cceaf714e8badd8dd90fa1f7eef8fd06f893c9d9f30494f292cfc50297918fecdb7ef0c1b1b54c90a79dd319b08d89f1330010118f0191e99995040028118f01dada95030023118f011c02980196010008118f01e3098602b0c9f482baddd901dfadd58aab88fd65c3a6d693c9f33cf5979a8bdfc51ff49eb8aadcdb0ec0bcb0f0c1b508d9f183dd8dd302f3a5d6c9d9f101e5d9a1c58e99440008118701e1cbb4ccfbbf4cc8b5ecafb30c00061187012df8a0a7b68514f0ebe3afeb0fa88ae2bcd706faf9a18ff90496c8e0d6af029881c4f6b17fa3cdefff4caefbc39919baa996b333001011870193f28f9f040028118701dbb29f03001e1187012e010007118701d70100180ef7018f01000519bb01fb02000f8b6ff5098601e1bad69bd0ce9766bdca8cc7c6b93dbec687c4c3ef209ad5bae6f8f10ed1f8a6aee5bf08e4aeca9c89d902f6e4ee89adf301e7edf493f4eb420008118401e3db8df1be9d4da4d1b1a6f90c0007118401afcab797af1589fef696a10fbac3bd87e50783aaa7b28b049bcccaeaed029ad2e493b30180bcf3abdd4d8af8b3eb19d8fdbbf93300101184019a8cf1bd040028118401ddbabd03001d118401e10100051184011c029401fa010200000ff902000f8d6ff7098601e1d8c88faa8ee166cb9592cda9cf3dc6d9beaeb2c9209ef88298a6d70ed3f0de8b85f908e5c3d286d0af02f796c6829ae501e88cd2d5c7ad480008118101e3f9a683e28b4daef0f1ed8f0c0007118101b5ddaadb89158ce4cdcca70fbcc9e3c9830784a1c4c48d049c948fc2bb029af8a0c1a50180cdf7c0cb4d9594c0ad19dcb1c08f3300101181019ae598eb040028118101ddd7eb03001d118101e10100051181011c029101f8010203000611810187098601e3c7d7acf693b167b7edc2fbc2ff3e87f4f4fda89920c18cbda395870ee3b49bed89c908eeec90db85df02faa485c981f501ea82c6e2dbbd3c000810f901e5eae79680fb4e80ecf69ebf0c000610f9012ee6f4c6f8d915a39288fcd70fccfc97d2f3078bdbadd49d04a0d0b4ffab029da483b0b50181d698e7bb4de6f5a4bd19f7d1e1bf34001010f901a0a7d3db04002810f901dfc2db03001d10f901e12d2be10f9d06001c028901e701000810f90189098667c5b8c981a6953e9088abe796f320c5af84d4c2ed0ee5acd3c9aa8308f08198c5ccb502fad5ddc1eee701eaa1a5a4adff34000810f901e688ffa8a4e94e8b8cb6e4d50c000610f9012eed87babcb315a5f7e0b2dd0fcf82be9491078cd2cae69f04a197f9d6f9029dc9bfdea70181e79cfca94df191b0ff19fb85e5d534001010f901a0fffb8904002810f901dfe08903001d10f901e101000510f9011c028201e5010006028201b5709f09863ee9de86f3d8d120f4ab95f3bacf0efad9b8c08f8108fce8eed9d5e702fef8a4f39ccd01ecf3b4f6b9d52f000810f501e8d588f1afa34efbe6fce8c70c000710f501b0d7b1a59115c4d6a2859f0fe5c7e5e1db0796f28bacb504a7aaed9ad302a0e5d7d78d0183a2cae1e34ee1c6bad51aa0c293c733001010f501a8cbac8304000510f5010501f4011e10f501e2a38303000e10f501f69302000d10f501e12b2be10fb506001c01f401cd01000606c301bb70a509860f80c2dfd4f0af0980a88699a9e903808dacdde3a301edcfd0bbb19b01ec8db182f8bf01e9afd1a89aed4f9ac5bebb894ed9e5d6a8952fc3908bf09f15cd87a8a7b10febdad9a5b50799d7e2e2bb04a981bba1bd02a1d68ce0e30183d5d7a0ad4f809ae09b1aaadea0891a959ae9951097fa84dd05b2d3ac9f05aad4a28d039eb280f9029481a791018a90d5d33ee4d5bd25d6808b13dde7d508fc8c9b05b0eddd01e5cf9f01e2fb8d018bc1b12ec0bb2cd5ed1bf3bd12f69309a6bf049d9102c4d701aa8966e1292be10fbb0eed0ed701d5001806e001c7010100000500240eff01108b02000ef36fe7098602b19ebb82c5f08501dfebd5f9aadad965dfbeabc1fad73d868be6f4b0811ffd8ca3cf9f9f0ec4bfe1d2c8b108dca6a0feabb702f48ce0aa8ebd01e69983dbe6c501e3c1ef929d9701e28a84e5e7b34cddd6c9a2974beba58689dd2e8580df94c114f6d1e5b7ef0facaaf586eb06fcf0ccbda50497dd94a4e30298cfa380fd7fc6f8d1f34cc49597c519c1b1dd97199badf2dd0fccc994e50599c386f70595a9a893038fa89de101b5c0eacf01858db4cb3cc0a3c524a6c8c31381f59d08d2a9d30597e5e501dda1f701dbef930186b7d92ce7f32cd5ed1af1c50c9cab08fb970489b902b8ef01a3f1668d2e2be10ef301fa001c0290018a0100050cc2010ef96fed098601e0c5e8df99f6eb6688bb9fd1cda53d9ed6dfe494e32089fcd6df90fd0ecaad84c2c1f308dfe7e98ea7c502f5a2cdda8d9701e6f5de89bbaf01e49dbfa6a4e501e2e58af5c8b94cfcca8393e54c89eab7b6f72e97c681f2a314ff88c6d6ed0fb2c280d0e106ffd897c7cf0499b4f4c4c90299c0a4d4d77ffaa7f7f94ce2feaeaf19cbd4e4e519a5c1d1f70fd2ed9e8f059bcf8a850597b3d2d90390c9868301b689f78d0185c382813cd8d2af24b597e91389c9b708d5e7990599f18f01ddfb8501dcc7d90186edeb2cf9f92cd5ed1afcaf0ca1a108fee5048b8b02b9ed01a4b301e700050291010ef902001b02910110830200060291018b6fff098601e2d4a190e7cba16783b1fc80c58f3de8b7cab3c38920b0cdf08ee6970edbf4ed92aeb908eaacc1be9bef02f8e495ea89a501e98bed92b9ed01e6b0afe2bbcf01e4f69da4ebcb4dd9a4b0e8cf4ce5bacbbec52ecf95ea8bc91598aceab3e70fc587a3aec307888ef8e6cd049ebc95a3fb029c93a9cfe5018194b5ea8b4dbfb9f2ed19eabdfbcf19c3fcefc50fe5d9ba8d05a1f393af059dd2d2ab0394abbee901b7e59cc70186e3eaa33da1deed24e185db13a0c68508e09feb05a0938d01e086af01ded1ab018890a12db08b2cd5ed1b9ced0cb0830989cf04908102bce701a5f901e700060291018b01001c029101ef0100060291018d7081098601e2f2a7b2e1ffa7679186a2db8ba93df0d0c883b9ff20b4f3abe9b6e10eddeece8d81cf08ebc2aeee9ac902f9968fcfb3c301e9aae0ccabbb01e6cef593e8e901e594c9ffb6cd4de3caeee3e94cefd1dbf8a32ed5acf5d5bf159b94b5be910fc78efcc795078986e794db049f848ad99d029cb8ffc1830181a5c5cc8d4dc9dcfabb19edf4a8e919c7ae8fa30fe7e5bd9b05a2ccbf89059eabb5ed0394e18c9f01b7fdcbb10186f5d9b53da9eebb24e5f5bd13a38ce308e1b4ad05a0ec9b01e0a48901deeeed0188a2a72db68d2cd5ed1ba0bb0cb1d5098ae90490c702bd9101a68f668d2d2be10f8d01ee001c028901ed0100060289019d7091098667fea8d8afbcf93eb298b582f1af20d79f89bebbb10eedbcd5e29aff08f4f199ee909902fca5ddfa85b301eba1fc9bb8ab01e8c3a09ed2b901e787afd48edd4eb5fedebdb94dc18adfc6932f86e5d2a4ef15b1d18e90e10fd7ccc68ca50790c5da85cb04a3c3b683ad029ee6aecaf30182aec3dc9d4e9bf5b7ab1a89a792b919e2b88d930ff8c5d68b05a8979cd905a3f1d1fd03988df7cf01b9c0c281018884d2c53deaebab258cf3cd13b7c2d308ead8bd05a6b58b01e291d901e0dafd0189b2d72de69d2cd5ed1bbdab0cbee50994b90494f702bfe101a7bf01df00060289019d01001c028901db01010000000f9f70930986688bfcff8a83933ebab1b2d2e8a520dbc4c5998bfb0eefb6b6dcee9508f687879e8ef302fcd7d7dfafd101ebc0efd5a9f901e8e1e5cfffd301e7a5dcaed9df4ec0a59cb8d34dcba1effff12f8cfcddeee515b4b8d99b8b0fd9d49fa4f70791bdc8b3d904a48babb8cf029f8c84bc910182bfd3be9f4ea698bef91a8cddbfd319e5e9acf10ffad1d99905a8f0c8b305a4cab5bf0398c3c58501b9d8f0eb018896c1d73df2faf92591e3af13ba89b108ebecff05a78e9901e2afb301e0f8bf0189c4dd2dec9f2cd5ed1bc0f90cc0b70995d30495bd02c08b01a7d5668d2c2be10f9f01ed001c01fe01d9010100000fc302000fb570a90986218ae0d5fe82a90f84f1e1a281870982f7baae80d10380fd93ba809b01ee94e5d28bd301ebb1e0eef0f101e9f3c89392f54fb1ccc683f14ebba0a4fafb2fd0fadd9bf715d3ac938cd90ff0a8f4b3fd079be486aef304aaa2b782c502a2aab599db0183fc80f4b54f979a92d31ab2b3b0f11a8b8789fb1091d5fbb305b0c7a99105ac9afc95039d9198d70295bda9f70189db889d3ecca6d325c7b0e513d693bb08f8ced505aee2b301e4f69101e3bd95018b8b9f2eaeb52cd5ed1be8d312e6d709a2f1049bbf02c3d901a9c7668d2a2be10fb50eed0ee10ecb0983038101e701a5694d372321150f0b07050301150fc20102028100230101000100
      (by decide) ⟨939, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1867component_01Block9 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1867,1,true⟩,⟨1873,1,true⟩],1909,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      12 2585 0xff502000f8b6ffb098601e2948e8c9ec88d66e69dd782a0e33dd6f89ace93d520a7b8efbb9ccb0ed7dfd5c9bbc508e7ecccf8f0c302f7f9c4a8a5c101e8c9f181fae901e7eac2a08bd301e2fe84d2d69b4dc3a5d5fea34da3c0e083f12ec1fd80b2951592ad97b9db0fc0d4aae68707868f87e8c9049da2d1bedf029bc2f3ea810180efeeeaaf4da9c2bfe919e39695a319d8cdb0f10ff2bafd9905a693d4b30597fcd0fb0396f2998501b8f9dceb0187d0ddd73dd39ef924fedfaf13b08db108e7a8ff05a4b29901e1bbb301dcdffb018890a12db08b2cf9f91b9ced0cb0830989cf04908102bce701a5f901ec00060294018b01001c029401f4010005029401f302000f8d6ffd098601e2b28bedd09f9b66f3ee8ef5f6f53ddf8eefad949320abdd8fd4cdcd0ed9d8efeca3a308e9828ff4959502f8abaffc878701e8e8dbdcb09f01e889a0a89b8549000708b7014dcdc99ee5b54dade08db3d72ec892ac89d3159593fce1bd0fc2dbb9adf1078786d4a0bf049deab2c6d9029be8bf86c7018180f9e0894db3e2d39f19e6cbc6b519dc81aed70ff4c8d8ef05a6edc8a54f000608b70197a891e301b9929fad0187e2dba13ddbb58f2583d38913b2d69708e8beb905a58bef01e1d9a526000b08b7012cf9f903001908b7011c028c01f2010005028c01e10100050cd4018d098667e0f1ce93a8853ea0c495a5988320cdff919fd5dd0ee9a2c282e19308f2aea7cebaa502fbba8d9a93b701eadfb1afdbcf01e9ff90e996953b000808b4019fe5e59ec54dffdaf8b2872ef9bd89c5c315abcaa79fcd0fd394adecc1078ec3b7dfef04a2a8bb86a9029e9598eaf7018289d18dd94e85e3eecf1a81f6cfc519f7a19d871085b6b69f05acbce7b54e000608b4019ad7d7d3040006028c0188f2c7f13e9ce6bf25aaf0d913c79cc708f1ea8905aad99f01e3c8b51c000b08b4012cf9f903001908b4011c028c01e00100050cd401df01000508b4018f098667eec28686fe973ea8daea8498c120d2a3b1b986df0eeb9bdca5c8f108f3c3eac9def702fbebf8edf4fd01eafe9c8a918501ea9deef1a5c73b000708b4014eaa89ae85d74e89faa5e1ed2effd2b59d8115aeb18cc7af0fd59bbcb4ab078fbb8497e504a2f09c8ea3029ebae487bd01829adc83b34e908482851a85ac80d719fad59aed1087c491f505ad96dba74f000608b4019b8dd0b1040007049f0184c5bb3ea4fcd525afe4b313c9e5ad08f2ffc305abb2f501e3e6a71b000b08b4012cf9f903001908b4010ef9020021049f01b570a509862181b293d0a1f50f80d0fda4bdfb0980b0cb95f1fd0380909987a5ff01edd1b1ecdcd701eceff9caceed01e7f5fcc3c0a54f9b90cef49d4efad398efcf2fc3bd95dfab15cd9be6fce50febe9dccab90799deccfef704a985c7e5e102a1d89fc1bf0183d6d492914f80e5d7d71aaaf79d9d1aa09182cf109edb82a705b4f3d68d05a6b595c5039fdf80bb018f000704ad01caaae93efef0c725e5dd9113e6868f08ffebc105b38da701e6af8d01e1c6c5018b8b9f2eaeb52cf9f91be8d312eeb509a2f1049bbf02c3d901a9c766b72a2be10fb50ef944001a02a401c7010103000801010b06b101df02000f8d708f098601e4c2e0e7e290b167efe697f2b5ff3ea9bda7f7ed9920d2d6fcc4f0870eebb395d9bec908f3d1f3b5d8df02fbf0d191f2f501eb818fb7f4bd01eaa0e186e6af01e39c90b9c8fd4eab8592d1bf4e8af5d7cce52f809cd7fdd915aed2ede7d70fd5b49da9f3078fc6a4cd9d04a2f6fcaeab029ebea8e1b501829ca9e6bb4e90ffbdbd1a85d594bf19fafe9de51087ddc2ad05ad9f968f0598d4d49d039b92da8901a9000602890189869e833ea5df8d25b09fbb13ca84a508f38dcb05abbbad01e3e98f01dcfd9d0188a2a72db68d2db08b1ba0bb0cb1d5098ae90490c702bd9101a68f66b72d2be10f8d43001c028901de0100050495010f9d709f098668ddecfeffadaf3eebc1b2ccb4e920f5a2a0ccccb70efb8fc8fff49908fd89abe6ac8f02ff838ecce48501ecfa8e96a2cd01ec98f9d8fbdf3e000704a0014efe84dce0ef4eddd39dd3f52fb282eaeda915c5a499a6870fe680f8f9e307978c88b7ad04a7bab8a19b02a0edecdac50183a6a5e3ab4ee3e3bbcd1aa1a193ef1a96bef4f51098dfc6bd05b2f597bf4f000704a001c6a7d9030007028c0197b7f33ee7df9d25d7ecab13dee3b508fcc4bb05b18fbd01e5dabf1b000c04a001b08b02001904a0011c028c01cd01010300070294019f010006029401cdebf0fca53ef3e1f3f6fde320f9cbd58dc7fd0efd8b8fb4daf308fea0a2ecb6c502ffb5b6a4929701ed999e8288af01ecb7fce39eb536000804a00188b4d682e54ee7fef6b4e72fb89fcd9ba315c88eaedded0fe88ac4b3e1079884e4f4cf04a882efdfc902a193e599d70183b7c5a2f94eee8ffbaf1aa4dad3e51a99f6ffe7109aefe6ff05b3cff7d54e000604a0019efce1b3040008029401cb913eefff9f25dce5f913e1afa708fddba905b1e9ff01e5f8d51a000c04a001b08b02001a04a0018b01001f02940109049e01cb02000f9d70a1098668ebdea0eef5893ef3ebe0c2c69f20f9d0e9b592c10efd8dbbc6d9ef08fea1d6f79ca902ffb5f2a7dee301ed99c393b8db01ecb8a1e5b1d901e58ceef0df8d4f88c186bdc94ee88ba1e5f32fb8a783f1df15c891deedf10fe88d81a5f5079885f4f9fb04a883c695fd02a19492bca30183b7d9eced4eee9ca7db1aa4dee2c91a99fb8cf3109af2abeb05b3d0e3f9059e94eead039efda2af01a10007028c01a9e0e53ef0898b25dcebed13e1b2b308fddcdd05b1eaeb01e5f8f901dee7ad0189b2d72de69d2db68d1bbdab0cbee50994b90494f702bfe101a7bf3b0006028c019d01001c028c01ca010200000fc9070005029201a3098668f9c0f79998c33efc8dadf5c1f520fdfae7a596ab0eff89a3a895e508ffb8e1fec0a302ffe8a0d4eae101edb8d78fb28901ecd7a8fe8fb33b0008028b0192f2afe6834ef2b8aa85912fbec4cff0b515cafca4a7bb0fea96effae70798fee1b7e904a8cc87a1bf02a1ba8fffa10183c8fbd18f4ef8ca97891aa898dd831a9db3d291109d82f0b905b4abd0934e0006028b019fb3e3a5040006028b018abbf6b73ef8aa9925e1e68f13e3fed108fef3df05b2c5b901e697931c000c028b01b68d020014028b012c010005028b018d01001a028b01c801000a028b010fb902000f9f70b309863fbee8fde9e38521a0f3f8e2899b0f8efac2c3ecf50988fcdb8f8e930382fef3daafb101efb49ff9ffd901eed28ad597a301e5aafad7d1ef4fe6dffdfff34fc683c787e12ff0ece599c515e1ebd0f4ab0ffaf9ccb39707a0cec5d1b904ad95c3b0ef02a3ece6abf10184d4aec2bf4fcc9bf4d91ac489a6f31ab998e4e110ae9bbc8905ba899483059eecf1cf03a2ebf2b5029390bf87018bced0e73fbb81e92689e7bf13f8f9a10988b78f05b8a18901e88b8301df84cf0189c4dd2dec9f2de69d1bc0f90cc0b70995d30495bd02c08b01a7d566b72b2be10f9f0f9d0ed10ecb0983038101e701a5694d372321150f0b07050301150fb80102028300110101000100
      (by decide) ⟨954, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1867component_01Block10 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1867,1,true⟩,⟨1873,1,true⟩],1891,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1867component_01Block9 (.nil))
      18 3580 0xef36fd7098602aed3c3f8948bb501ddf8fecfcabbc964f196d2dc83e73cc3f3feb79bf11fdab6d4c1bfaf0eb4ded4faeea108d2ebffe3a8c702f0f9aacbe2ed01e49fbac999f501e3c1ef929d9701e094f6fff5834c8abe98b3a74beba58689dd2dd38bdbb8b114dff9d88dff0f9bd99ebdbb06f5a8c884d5049398ab9cb302969f84adad7ebcd3b7c34bf198baf519a5ddbea7199badf2dd0fccc994e50599c386f7058fdca9e3038fa89de101b5c0eacf01858db4cb3cc0a3c524a6c8c31381f59d08d2a9d30597e5e501dda1f701da80e30186b7d92ce7f32cd5ed1af1c50c9cab08fb970489b902b8ef01a3f101f00006029b01f301001c029b019d01010000109702000ef96fdd098602afcdb5b1b1bdff01ded2afd7b5adbb6599e790bb94d53cdca4a3bd8cb31fe7998cbebdad0ebac5cbbfa7c308d6a9e0bfcaf502f28df5bfeea701e4fbb0b5d9bf01e49dbfa6a4e55700080f8101a99091f3954c89eab7b6f72de5bcf191f314e8a7a7e59d0fa1e9d0b0d106f88d8da1df0494eea1c7b902978f8bbde77eefcb84e94c8fe09cbf19aff5b49519a5c1d1f70fd2ed9e8f059bcf8a854d00060f810190c9868301b689f78d0185c382813cd8d2af24b597e91389c9b708d5e7990599f18f01ddfb8526000c0f8101d5ed0200190f81011c0294019601020000108302000f8b6fef098601e0dec2eef683916693d8c9d8c79f3da5b592ceddf9208dc0b4b5b7a70ecbfaaf8cd3a908e0e382d4b1ff02f5cbd69c90d501e78f91fb989d01e6b0afe2bbcf4f00080efe018585feb2df4ce5bacbbec52e9cd0b29eb91581b096eaf70fb49ae68a930780badcf8fd0499f084c8cb0299dfa0ef95018088b1ecdb4cebb7c19d19cebd95df19c3fcefc50fe5d9ba8d05a1f393af4e00060efe0194abbee901b7e59cc70186e3eaa33da1deed24e185db13a0c68508e09feb05a0938d01e086af26000c0efe01d5ed02001a0efe01ed01001a0ced018201000604a5018d6ff1098601e0fca8c6eefeb766a19e88f8a2993dadc59efbae8f2091e19cb4b6d10ecdf281a3bbdf08e1f7cdc8bdb902f5fd99edbf9301e7ade3f4d88b01e6cef593e8e94500080f81018fa1a6f2d94cefd1dbf8a32ea2e0e491cf158494dc88810fb6a0a1b0c50781b1c9adab049ab7ac81cd029a84cdf4d3018099af86bd4cf5cfb78b19d1efe7d919c7ae8fa30fe7e5bd9b05a2ccbf894e00060f810194e18c9f01b7fdcbb10186f5d9b53da9eebb24e5f5bd13a38ce308e1b4ad05a0ec9b01e0a48926000c0f8101d5ed0200190f81011c029401ff01000504a501ef02000f9d7081098601e2ead686b6d8e7678dca82f5f9e93deec681e0afbf20b3e7dcacb1a10eddaf92d9ff8f08eb9ca4e9998902f989b6f8b38301e9a2f3c0d6fb01e8c3a09ed2b94900070efe014de0fbeaf2a94dc18adfc6932ed3e3f3aaff159ab985f0d10fc6cbfbe3d50788e8acd09b049ef1e7c9dd029cafb6a0c30181a198d4cd4dc78ee5fb19ed84f7a919e2b88d930ff8c5d68b05a8979cd94f00060efe01988df7cf01b9c0c281018884d2c53deaebab258cf3cd13b7c2d308ead8bd05a6b58b01e291d926000c0efe01d5ed0200190efe011c029101ee01020300060efe0183098601e388bbdeafd48d679b8fc295d4e33df6d68e8cffd520b888c4abb0cb0edfa6e4f0e7c508ecb0efdda4c302f9bafac9e1c101e9c1c5ba96e901e8e1e5cfffd34300070ef6014deb9793b2a34dcba1effff12ed9f4a59e95159d9dcb8ddb0fc8d1b78a870789df9984c9049fb98f82df029cd4e3a6810181b295eeaf4dd1a6dbe919f0b7c9a319e5e9acf10ffad1d99905a8f0c8b34f00060ef60198c3c58501b9d8f0eb018896c1d73df2faf92591e3af13ba89b108ebecff05a78e9901e2afb326000c0ef601d5ed0200120ef6010608c8019f01001c028501eb01000508c801d50100050ef6019909863ed08795f7f1c720e6f1bca0a9990ef4caecebe49708f993a7daa2c102fddbe2c8e0eb01ec92caf2d5a301ebb1e0eef0f13400080ef601dbc3d0f1e14ebba0a4fafb2f9da8ca918715bbefc4cdc90fdf8dc3b0ad0793fac1c4c304a5c9c0f5f5029fefd2e2ab0182ecf789e54ec1adeca31a95e4cee11a8b8789fb1091d5fbb305b0c7a9914e00060ef6019d9198d704000601fe0189db889d3ecca6d325c7b0e513d693bb08f8ced505aee2b301e4f6911c000c0ef601d5ed0200190ef6011c01fe01d40100050ef601cf0100050ef6019f098620f3d3f49da7970efab1e3b09db908fcd188b6c4ef02fef0adbceca501eceec0df94ed01ec8db182f8bf2d00070ef6014efa95cab1cf4ed9e5d6a8952fafd9dfeac915c49d94a4e70fe59df5a3c30796df86e1cd04a79fb7a0fb02a0dfd9f2e501839feed78b4edff5cded1a9ffcc4cf1a959ae9951097fa84dd05b2d3ac9f4f00060ef6019eb280f90400070cf80190d5d33ee4d5bd25d6808b13dde7d508fc8c9b05b0eddd01e5cf9f1b000c0ef601d5ed02001a0ef601ed01001b0cf801210ef6010ef96fe3098602b0c889a8c2c5a101dfaca8fbcab2e565c2d8b896978b3cf4e8a1da8ded1ff485ed8ad0b30ec0b19aa7dedd08d9eaa9b1b8eb02f3a3b8bb92f901e5d7f0c4f9e101e4f9d9bed2fb01e0ef9ab4cda94cc7faeca8cb4ca8c8bfc6a92df7fcf498ad14f0dbd7dcc30fa7fefc888f06faf3f2c9c10496c5c4dfa70297ffed93b97fa2ebe5f74caec0d6e119ba95c7cb19afddcba90fd996b191059ddce5db0591e4b3c90391eaf09d01b6d3bed30185f8fadf3cf194f124c3f2f71391a3e908d9a7c7059bfe9101ded4db01dad8c90186edeb2cf9f92ce7f31afcaf0ca1a108fee5048b8b02b9ed01a4b366b72e2be10ef901f6001b029101108f02000606b6018b6ff5098601e1b9a8bdcaa5cf66bcfb90adb4813dbe96d6ceb8e7209abcd1f8a9f90ed1ed82ab87b708e4a7e7e6d1a102f6e2cda29b8b01e7ecc1bec9c301e78db981a3d101e2fe84d2d69b4da495ea98c14d84bdd5e19b2eafa6d9a8a71589eed792a90fbab7c8b88d0783a4f2b0e3049bc9ab83d5029ad18aaccb0180bc90abc54d8abd80c319d8e9d5c119cea5909b0fec8a9bd305a483b3f10597fcd0fb0395ceebf701b8afbcd901879aa3fd3dbabef324eff2c513a8a9db08e3e4b505a2a2d301e0e0f101dcdffb018890a12db08b2ce7f31b9ced0cb0830989cf04908102bce701a5f901e700060294018b01001c029401fb01000506ae01f902000f8d6ff7098601e1d79a9a9fcee966cac68bf78cc73dc6aa8794a191209edf9684c28f0ed3e5b8c7efc108e5bceedea9a702f794a4f4e38d01e88b9fe8c49501e7ac8ade81f701e39c90b9c8fd4daeb5a2ec874d8ed8f4d5fd2eb5b9c88dd1158cd4acb4df0fbcbdedaf9b07849c8ee6f5049c90efa493029af6c6bdcd0180cd94b3a34d94d9859519dc9dd78719d1d7defd0fee978b8505a4dd83d70598d4d49d039684cf8101b8c7f5af0187ac9aab3dc2d1e524f4e4a313aaf1bd08e4f9b305a2fc8501e0fed701dcfd9d0188a2a72db68d2ce7f31ba0bb0cb1d5098ae90490c702bd9101a68f01eb00060291018d01001c029101f8010005089d010f9d7087098601e3c6a7ffca98b967b79de8c4d0f73e87c58bc2e3e120c0f3b6e683bf0ee3a8eaaeb09108eee5a69be9d702faa1e289a39d01ea8192b899a501e9a198c3f4a701e58ceef0df8d4e80b0e888b74de0b2ebfc8d2ee6d0beb8a115a381d6c88f0fccf094e88b078bd5f2988504a0cd91a883029da2a7c5dd0181d5b4f1934de6b9aaa519f7bde3b719ececd58d0ffefe869505aaaa8287059e94eead0399b2e7d101a60007028901bbcd9b3e83e8f5259bf29313bfafcd08eea1a305a8c79501e2ed8701dee7ad0189b2d72de69d2ce7f31bbdab0cbee50994b90494f702bfe101a7bf66b72d2be10f9d42001c028901e701010000000f9f7089098667c4e8e48ea9bd3e8fd8bc88cc8b20c595faf29bd50ee5a1a0cb989b08effaad93c1dd02fad3b9dbeb9f01ea9ff0e293f701e9bfeaa0d2cd01e5aafad7d1ef4e8ad0a0dbfd4deace8af0ef2eece3ad9dcb15a5e7abeac50fcef6b9df99078ccd8ece9704a194d5c8c1029dc7e3d6df0181e6b8f8f14df0d5aef719faf1e4fd19f09fa3ef10818af5c705ab83d1ed059eecf1cf0399e8cadb01a4000602850188cdc3c93e8bfbe725a0e3f113c1f7af08efb6a105a9a0c701e38aed01df84cf0189c4dd2dec9f2ce7f31bc0f90cc0b70995d30495bd02c08b01a7d566b72c2be10f9f43001c028501e5010100000fcf02000fb5709f09863ee9add288c7d920f491e7f8a5c70efacdf588918908fce1f9b88a9f02fef5fde883b501ecf1feafd8fd01ec90ed9cdfef01e7f5fcc3c0a54efbaa8ff2ff4edaf9def5a52fb0b2eff89915c4c5d5e5970fe5bbcffdb30796ecc7a1dd04a7a7c4adeb02a0e3f991f50183a1e5cdfb4ee189e1fd1aa0adf5ff1a95cc86a5109898beed05b2ddbfcf05a6b595c5039eb88cc901a0000701fe0192d9c33ee5cbcd25d6c6fb13de8ce508fc9d8b05b0f7ed01e5d2cf01e1c6c5018b8b9f2eaeb52ce7f31be8d312eeb509a2f1049bbf02c3d901a9c766b72b2be10fb542001c01fe01ce010200000fc902000fbb70a509862180f9b49cee890f80b797dec9a70980a18e9f92b103808b84dfdbbb01edce99adc8f301ecece2b2fae101e8d09ff898cb4f9a88b9edd14ef9cbbbd3cb2fc2ebbca89715ccf6d5ccb90febcebee2dd0799d29cc49304a8fe918fa502a1d4adc4fb0183d4f1e5954effddeff31aaac9fad11a9fe3f2cb109ebf8d8305b4eaaf8105a8bd9fab039fd9b5e7029390bf87018ac8bccd3efe84a325e59c9513e5e48b08ffdc8505b3848301e6ac8101e29eab018bc1b12ec0bb2ce7f31bf3bd12eeb509a6bf049d9102c4d701aa8966b72a2be10fbb0ef30ed10ecb0983038101e701a5694d372321150f0b07050301150fc80102028100210101000100
      (by decide) ⟨945, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1867component_01Block11 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1867,1,true⟩,⟨1873,1,true⟩,⟨1879,1,false⟩],1881,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      26 3093 0xee16faf098602a8a9e3b2f89bb501d9a795d8c78bc962e3a190fdb3e73ba1faa3e4ebf11f85cc9ef7efaf0e8e9782b6bea108bbdacea0d8c702e99e9a8af2ed01dfbce3f5a9f501dee192f1cd9701de868ce1ec914abef6d1e3a74aa0b0fb99dd2cd8fab188b114a8b7d0bdff0ef2fe90adbb06e2e7f094d504888b908cb30290b6cbbdad7beaa2a7c34aa694caf518e286eea718d7f382dd0fa2eba4e5058bceb6f70589c48cb10386fbede101b1db9acf0182a9a4cb3b9eb3c523c5b8c312cf859d08bb99d30589f5e501d8d1f701d7f9b1018595a32cb1e12c93d71ad1870c8dc908f0ad0484c302b5f501a2ab01f00006029b01e101001c029b01cf01000506ce01c102000eed6fbb098602aa9add97e09fb101dad7ef80acfdb563b3c9dda08abb3bd292d1c6b9bd1f9eeba4cfc8e30e99d3d6bbb8ad08c2cbe78a889b02ebc3f7d8d88901e0f2bfa49bf101e096a3dfa4ab01dfbad3cb9cdd4afbbfe1b3fb4adce19fe1b92cfda6a0ebfd14b8fa8ef6f30eff8ce0a3ff06e8a8daa7d1048bb282fe970292948de0c97ccefacee74ae2c9c8f118f698c2fb18ebfcb6b90fafa0e9a1058fe0a38b058dd49ffd0389b9e1ed01b2ebdb83018393a0cf3bcec98123e2abe712de96f908c28ab7058e86a101da828b01d9a8fd018681c72cd5ed2c93d71ae6db0c97b508f7c90487e702b7f101a3af668d2e2be10eed01f9001c029b01c00102000010b902000ef36fc1098602ab939a8a94a1af01dbb09bd49ff6ab63dbde83b1b5e53bea9ee8b7a0a31fabbae7bbb5bd0e9fb280bdf5b308c684b3bee08502ecd6e6bfcad701e1cdacfbd4ef01e0f0ec968ff501e094f6fff5834b99e4a99ca54afaf9b285a72d8fbc98dde314c19bae93ad0f8594889fa106eb898fb18f048d85bcb789029382eef2977d81a6e2b94b80e487ef1980a1ada518f68190a70fb5bbcbbf0591e99995058fdca9e3038ad8dbf301b3b3fb9d0183c89ed13be6d3df23f0e5b912e5dfe708c5c2e905908ebf01dada9501da80e30186b7d92ce7f32c93d71af1c50c9cab08fb970489b902b8ef01a3f101f80006029801f301001c029801b801000504b3010ef96fc7098602ac8bd6fcc8a3ad01dc88c8a892efa16483f2a9c2e18f3c82aaffa887891fb88aaaa7a2970ea590aac0b2b908c9bcfff3b7ef02ede9d5a6bda501e2a89ad38ded01e1cbb4ccfbbf01e0ef9ab4cda94bb888f184cf4b9991c4a9952da1d290cfc914c9bccdafe70f8b9bb09ac306ede9c4bacd048ed8f5effb0293f1d083e57db3d2f68b4b9efec6ed198aaa97cf198085ea950fbbd6addd0593f28f9f0591e4b3c9038bf7d5f901b3fc9bb70183fd9cd33bfedebd23ff9f8b12eda8d508c8fb9b059296dd01dbb29f01dad8c90186edeb2cf9f92c93d71afcaf0ca1a108fee5048b8b02b9ed01a4b301ef0005029b010ef902001c029b01b101010000109d02000f8b6fd9098602aef58dd3e4a9a701de91cea3ebda8364fcaf9bf6e38d3ccacfc3fabbbb1fddf8f2eae8a50eb6aba8c7e9cb08d3e6e591bfad02f1a2a1db958f01e4b8e3d9b8e701e3db8df1be9d01e2fe84d2d69b4c92f6c8bdcd4bf3d9fb94df2dd893f8a4fb14e2a0ab85950f9db1a88ca906f68ae3d7870493d3a29ad10296bdf3b8cf7ecad7b1814bf9ce83e719a8c4d6cd199e93f7df0fcea6d4b7059a8cf1bd0597fcd0fb038fd4c48b01b5d4fc8501859c96d93cc6fed724aacc811384839f08d3a4b10598afb701ddbabd01dcdffb018890a12db08b2c93d71b9ced0cb0830989cf04908102bce701a5f966b72e2be10f8b01ff001c0290019c01020000000f8d6fdb098601deaf87eabcd7d56589e0d3a79c9b3cd2d3cbcadddd1fe293b3e48cc30eb8a08bf3a8cd08d4f9d3f8b1fb02f1d39bfdbba901e4d788a1a19101e3f9a683e28b01e39c90b9c8fd4c9d82e0b5db4bfde281a0d92dde9ba0a09d14e580e08ed30f9fb3e08adf06f780a084f1049499e082f70296e2e993e97edbbbb7c74c83d6ee9119abf2a4db19a1c095d90fd0afcac1059ae598eb0598d4d49d039089c28d01b5ed86e30185adebaf3ccf82a124afb4c71386c69908d4b797059987c101ddd7eb01dcfd9d0188a2a72db68d2c93d71ba0bb0cb1d5098ae90490c702bd9101a68f66b72d2be10f8d01f4001c029001990100060290019d6feb098601e09ad49fc4c4e565f4ec8eaae58b3d92f488ccefed2083e7bbaeaeb30ec7c6a6cfa0dd08de90caafc6eb02f4daee8fecf901e6c9acdfe3e101e5eae79680fb01e58ceef0df8d4cede49ff6cb4ccea2b280a92e8ed5dffaad14fb8488dac30fafc79ffe8f06feac82f3c10498cdcec5a702998a96edb97fe1dbebf74cd49dc0e119c6df95cb19bca285a90fe0f6fb9105a0a7d3db059e94eead0393b1b29d01b7addcd30186bb90df3d8f9ef124d5f8f7139adde908ddcdc7059ec89101dfc2db01dee7ad0189b2d72de69d2c93d71bbdab0cbee50994b90494f702bfe101a7bf01e600060290019d01001c029001870100060290019f6fed098601e0b88de695c2b766829dc5db9e993d9af8909d928f208881fca7d2d10ec9bb89fadfdf08dfa3b996b9b902f58be8b2939301e6e7d1a7cc8b01e688ffa8a4e901e5aafad7d1ef4cf7f0b7eed94cd8aab88ca32e94dd87f5cf14fde4bde4810fb1c9d7fcc506ffa1bfa1ab0499948cadcd0299af8cc8d37ff2bff2bd4cdea6ab8b19ca8ce3d919bfcea3a30fe2fff19b05a0fffb89059eecf1cf0393e6b09f01b7c5e7b10186cce5b53d97a2bb24dae1bd139da0e308dee0ad059fa09b01dfe08901df84cf0189c4dd2dec9f2c93d71bc0f90cc0b70995d30495bd02c08b01a7d566e12d2be10f9f01ed001b0289011085020006028901b5708309866795bda6f092b33df3a4e4908b8520b6a5c6dde19b0edebfced994f508ebf2fc82a69302f9a6a9abb7b101e9b4e3bdc7d901e8d588f1afa301e7f5fcc3c0a54de6f6bf97f34dc782fb8fe12ed7adbfc1c5159c8985ccab0fc7e4bfeb970789add799b9049f9bb4a8ef029cc59bb3f10181ab8cbabf4dcd87bcd919ef82bef319e4b4ece10ff9e2848905a8cbac8305a6b595c50398ad9ab501b9ceddbb01888f88e73defc9e9258fdfbf13b981a108ebaf8f05a6e98901e2a38301e1c6c5018b8b9f2eaeb52c93d71be8d312f69309a2f1049bbf02c3d901a9c701df0006028901b501001c028901ed010006028901bb7089098667bdd1cd81bddd3e8bb0fb80f1eb20c2f589c9cdf50ee49df8dbd1fb08efabc8b6fdfd02fab99892a9ff01ea8fd19580d701e9afd1a89aed01e8d09ff898cb4e859b87809d4de59b8db3cf2ee9c3b7b3ab15a4aaa4e8e50fcdebe7e6b9078c8e8ca2f704a0eeede1e1029db3fcc5bf0181ddb8ce914deba1fbd719f98ba99d19eeb9c6cf0ffffce6a705aad4a28d05a8bd9fab0399cc94bb029390bf870188c486e93e87d4c7259e999113c0ca8f08eee7c105a8f1a701e2fb8d01e29eab018bc1b12ec0bb2c93d71bf3bd12f69309a6bf049d9102c4d701aa8966e12c2be10fbb01e6001c028201e7010006028201c3709109863eabc199c1faf320d3df8daedeed0eebf18689ce8308f3f783d2c8b502fbfd819bc2e701eb88e3b4a1ff01eaa8b1f1aaa501e9c8cf93e3d34eadcbe6e0d54e8dbba5e3b72f81e0d7a0b34f000701fb01d5f5c7e091078fe3fdda9f04a388e582f9029ec7d3b2a70182a0c8e8a94e93c5a4ff1a86c1e1d519fbeabeb71088a0becf05adb5bfc505ab9dacb3039ba08cc3029481a79101898ad9c13ea7e2ef25b1bba913cad5f708f3b2d905abd1cf01e3f0c501e393b3018c89c92ed8c32c93d71c81f512f69309aba7049fa902c5ff01aae166e12b2be10fc30189001c01fb01df01010000000fc97097098620e0aed09acbc70ef1cfb08c8b8908f7afd087a09f02fd8ff082b5b501ebe3d18bdafd01eb82faa895ef01eaa2f2c8bbf94ecbf0aec8ff4eabd3b887a52f93f6cf92991fc6e78dcfe10fdbfcefdbb30792c4b2e3dd04a4dc9ebbeb029fb6b4c3f50182d2f4fbfb4eb1dfe3fd1a90cacbff1a85ef98a5108ebba0ed05afbeb5cf05ada5b699039cbf86c90294f2ec830189bfd7c33ebfedcd25bff4fb13d29ee508f6eb8b05add9ed01e4c8cf01e3eb99018cbfdb2eeac92c93d71c8cdf12f69309aef504a0fb02c6fd01aba366e12a2be10fc90ed70ed10ecb0983038101e701a5694d372321150f0b07050301150fd9010100000fd502280401010101402d080301010102021a2007110c030116050fd3020804200719031501a80e281a080b050e050402b000310101000100
      (by decide) ⟨940, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1867component_01Block12 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1867,1,true⟩,⟨1873,1,true⟩,⟨1877,1,false⟩],1879,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      28 3590 0x10df02000ed76fa309860587e3b592a3cd9702a6b8e9ce9097b901d7f6bcb0e199dd6292f8c4dadd933af1e1f6839ea51eecad99a095fb0e82daaeb1c49508b4e9b5b7a8f302e6f8bcbd8dd101de8788c6b7f901ddac8283f68301dcefd1dfaea74a82adc292d349e480d6d2812cb4cec1a4e51497f592858b0ee6efc0b6f706dda78681d90484e49d9acf028ed9899a917b85ca809f49e9dfccf918cdf599d318c3e9cf810f96b5e0a90587bccae305868bfc870384bdf9d501b0cada9b0181bfa8c73aee9e8923a8c59f12bff3c108b4a8ef0585e5a901d7a1e301d6e7870184bb852c93d72c8dd51abf810c85af08eaab0481e502b4a301a1bd668d2f2be10ed70282001c029801de01000604b301e16fad098602a881b3df94fc8f01d989c88a86ec8b62d5e6cab1d4853b99f0dfeacc831f81aeef93a1dd0e8ca0f8abd59308bac6fbb3e6a502e8ecfebbf7b701df9eaadcdfcf01dec2e697829501de868ce1ec914ab4e3c9cac54a96a287d6872cd2eef8f9c314a5d5ababcd0ef0faa8a8c106e1f1e3e3ef0487c4a2a2a9029091bccef77bd9b2e9d94a9c84f2cf18ded6fbc518d4c4c1870fa0e0fa9f058af5d3b50589c48cb10386c6cbd301b1c2ffbd018297c3f13b96aabf23c0ccd912ccc0c708ba868905899d9f01d8b4b501d7f9b1018595a32cb1e12c8dd51ad1870c8dc908f0ad0484c302b5f501a2ab01ee0006029b01e101001c029b01d101000506cb01c302000eed6fb9098602a9f28cda818ec301daba89a8b4828f63a6849e80afc13bca82c599e9a71f9acabcd0c9b90e97dc84a4cff708c1b79c95fce102eb92b487a9cb01e0d3edaadc8301dff7deadf79101dfbad3cb9cdd4af1a4b8f4814ad2ca8fa7db2cf795eef8e714b695c9d9e90efd87a4fdcd06e7b1edf3a3048aeadbc5950291eee0db8b7cbdfdb5854ad8b1d38318f2e5f18118e8cb96db0fad94e693058f86f7b1058dd49ffd03898494b701b2d3ac99018381b1bd3bc6b9b323ddbc8512dbd09b08c0f5f5058dad9301d9e4b101d9a8fd018681c72cd5ed2c8dd51ae6db0c97b508f7c90487e702b7f101a3af668d2e2be10eed01f9001c029801c20100050f98010ef36fbf098602aaeab997b797dd01db92a9f7cacd9163ce9387e7dd9f3be28bb7f1b7f91fa798a3af9da70e9db9caa18da908c4efacc787ff02eca58eed82d501e1aeced1da9d01e0d29ab9b1cf01e094f6fff5834b8fc4f0c8df4af0de9390c52d89a9a9f8b914beb5d8f0f70f838de3a89306ea91f2fafd048cbdf896cb0292ddb2e1957cf0a2dadb4af6c8839d18fcedabdf18f2cec1c50fb3aedc8d05918fc9af058fdca9e3038aa2f8e901b39bc2c70183b6a8a33bdec0ed23ebf3db12e3988508c4adeb058fb58d01dabcaf01da80e30186b7d92ce7f32c8dd51af1c50c9cab08fb970489b902b8ef01a3f101ef0006029801f301001c029801bb0100050f89010ef96fc5098602abe2e5d4eda0f701dbeacac6e1989363f6a1f1cf8afd3bfa94aac986cb1fb3e68a8df1950ea397909dcadb08c8a7bcf8939d02edb7e9d2dbdf01e289aff8d8b701e1acd6c4ec8d01e0ef9ab4cda94bade5a89dbd4b8ef296f9af2d9bbce4f88b14c6d5e888850f8994a1d2d906ecf1f882d7048e9194e8810293cc84e79f7da2c880b14b94deb3b71986f4e6bd18fcd1ecaf0fb9c8d2870593989bad0591e4b3c9038bc1dd9b01b3e3d8f50183eb9f893bf6c8a723faabb112eadfef08c7e5e10591bd8701db94ad01dad8c90186edeb2cf9f92c8dd51afcaf0ca1a108fee5048b8b02b9ed01a4b301ef0005029b010ef902001c029b01b301010000109f02000f8b6fd7098602aecbeb8d8fbcc501ddf3acb4a4f99964eeceaf8594973cc2af82cff2c11fd9cfbea9ecdf0eb4afe29382f108d2cfee8bb4f702f0effa83e6fd01e499d3edd38501e3bc8ae79bc701e2fe84d2d69b4c88c6cf9bd74be9aea2b3ed2dd1f795f78114dfb695cdaf0f9ba7dcd2ab06f5928799e504938aeadca3029697faf9bd7eb9b7f1b34befa1c48519a58b96d7199adbeced0fcc96b3f50599b291a70597fcd0fb038f9e8ab101b5bc9bff01858a83bb3cbeded524a5d2b31381b7ad08d28dc30597d4f501dd9ca701dcdffb018890a12db08b2c8dd51b9ced0cb0830989cf04908102bce701a5f966b72e2be10f8b01ff001c029b019e010005029b019d02000f8d6fd9098602aef3f9f6f6eaa301de90e1f9acbcef64fbfdfcfcf8e13ccab1fe97e2871fdde9b5f488d90eb6a4a491ecd708d3e2c8f18e8102f1a0edd0afab01e4b7f4a5a7e301e3da9eeb84b101e39c90b9c8fd4c92d1b78da14bf3b4f981bb2dd7fdd4a1c714e2969ad5890f9da9f1b5ed06f687b3c7830493d19ef7b50296bcebd0eb7eca99d3a54bf9a8fee319a8b8aaa1199e87d0bb0fce9f85f3059a8aacd10598d4d49d038fd3819701b5d4a3b901859bd5dd3cc6e19324aabaa51383f9fb08d3a0950598acf301ddb9d101dcfd9d0188a2a72db68d2c8dd51ba0bb0cb1d5098ae90490c702bd9101a68f66d32e2be10f8d01f9001c0293019c0100050293018b02000f9d6fe9098601dffc8ea1e8da9f65e6faecbb9db13d8ac9dad6deb71fffb8f2c5e8a90ec5c8b488bb8708dcf89f9ed6d102f4a88ab4f29b01e6a9f7e2cdd301e5cbbf89cb8101e58ceef0df8d4ce3a7f699f14cc3eaadeeab2e88b1c6f5f714f896c392d90fadbb97d1fd06fdb296b0f3049884c0d0c50298e3f18bdb7fd0a7e2b54cc9e4d4d319c3a1c6f119b8e5edab0fdee495e3059fcc87a1059e94eead0392fab7c701b794df890186a8e7ed3d86f58324d0f9b513988eeb08dcb5a5059dece301dfa4a101dee7ad0189b2d72de69d2c8dd51bbdab0cbee50994b90494f702bfe101a7bf01ea00060293019d01001c0293018a01020000108902000f9f6feb098601e099c3e6f09df565f4aabab381fb3d92ccd69ecdfd2083d2ea9084a30ec7bcf687a4ed08de8afa84afdb02f4d8fe81bac901e6c8989aa2b101e5e9d38db3eb01e5aafad7d1ef4cedb2de8bbb4ccdf184bbf92e8eb885a0bd14faf6c89ab30fafbdacb5bf06fea7c2de910498caf4ebd7029988e1e3897fe189c4a74cd3ec8fb119c6cedabb19bc91d0f90fe0ece7e105a0a4a2cb059eecf1cf0393afaead01b7ace6c30186baba8f3d8ef7c124d5e1a7139ad1b908ddc7f7059ec4e101dfc1cb01df84cf0189c4dd2dec9f2c8dd51bc0f90cc0b70995d30495bd02c08b01a7d566d32d2be10f9f01f7001b028c011088010200000ff102000fb5708109866787b693d8d4a93deaeda5b598ff20b1f08dc0b7e10edcbecbfab0cf08ead8e0e383c902f8f2f5cbd6c301e994fcfec6bb01e8b5afb7b4f901e7f5fcc3c0a54ddca9d4ece94dbcbabd91d32ed0ffb2f4bf159996ffef910fc5d590fc950788b2aacfdb049ed1b3969d029c9eb9a483018199bcf98d4dc2be95bb19ebbfb1e919e0f398d30ff7cbedcb05a7eecf9905a6b595c50397f5c98f01b9b5b8c10187fcc3853de792eb258ad88d13b6ae9308ea94fd05a68ccb01e2849901e1c6c5018b8b9f2eaeb52c8dd51be8d312f3c909a2f1049bbf02c3d901a9c701ea0006028901b501001c028901f001020000000fbb7087098667afc4fdc082873e82f6988ce7d120bebdf49f8bcf0ee29c91f6ee8108ee90f1948ee702fa85d0b1afcd01e9efdea5c4d501e98febc2efb701e8d09ff898cb4dfaca8cc1c74ddacec0fabd2ee392edf49115a1b78f869f0fcbdbcfa6db078b92afd7b504a0a4cfe7d3029d8d8baa8d0181cbe29ee34de0d4c5d519f5c6ecc719eaf6c3bd0ffde5e3c505a9f7a19705a8bd9fab039994adc101b9fdceef0188b1b9eb3dff9aa525998fe313bdf5fd08edccf305a894c501e2dc9701e29eab018bc1b12ec0bb2c8dd51bf3bd12f3c909a6bf049d9102c4d701aa8966d32c2be10fbb01ed001c028201e9010006028201c3708f09863ea38286aca5e920cfa5d2c7fbb70ee9ee99f2959908f2dbdcaaf38f02fbc99ee3d18501eae8e08497cd01ea88bbd292df01e9c8cf93e3d34ea2f5ac87ef4e82e99bb0f52efbace79ea94f000701fb01d3e4a2b4e3078ee7e18cad04a2bea0d49b029ea0ce87c501828ee9a6ab4e88f2b0cd1a82fbbaef19f8a5d1f5108688abbd05acd88ebf05ab9dacb3039ae888d90293dbd9e30188f882f33e9fa49d25acafab13c880b508f297bb05aaf4bd01e3d1bf01e393b3018c89c92ed8c32c8dd51c81f512f3c909aba7049fa902c5ff01aae166d32b2be10fc30189001c01fb01e101000601fb01c97095098620dbf3b9a6cfa50eefcbdfeed2cb08f693ecdbfead02fcdbf9c9aa8f01ebc3c1ab95e701eae2f7ddcd9d01eaa2f2c8bbf94ec195e3dccd4ea0fd9f99df2f8dc0a29dfb48000701f401d9eae0dfa90791c7e6948704a491bda5d1029f8fa08dcf0182c18ecc814ea788e0e71a8d82f5cd1a82a8fcdf108ca2a1b705aee0e0bd05ada5b699039c86ed8b40000701f401acf9d93eb7abd725bae78113cfc89f08f5cfb105acfcb701e4a9bd01e3eb99018cbfdb2eeac92c8dd51c8cdf12f3c909aef504a0fb02c6fd01aba366d32a2be10fc942001c01f401db01010000000fcd709909860ef3b4e3eca69708f8b9a2a7b0c102fdbde0e2baeb01ec80829abfa301eb9f9fe59ef101eadf8a96a1bd4ed5abb3bfe14eb58accb4fb2f99cd9ef3871fc2c0ecd1d30fddef8aa6ad0793b2beeec304a59ea5dbf5029fd981bcab0182e2d28fe54ebb97d6a31a93dd9ce11a8980c3fb1090b3c5b305b091979105aed5bcdd039cf0dad70294cd8f990189d09e9d3ec7b0d325c4b6e513d4cdbb08f7f4d505aeacb301e4e49101e4a5dd018ce3e72ef6cd2c8dd51c93fb12f3c909b1a904a28702c7d101abcf66d3292be10fcd0ed50ed10ecb0983038101e701a5694d372321150f0b07050301150fd7010100000fd50208010102010102231d20020170290739041403010404010101011a050fd30203029c00350101000100
      (by decide) ⟨939, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1867component_01Block13 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1867,1,true⟩,⟨1873,1,false⟩],1875,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1867component_01Block12 (.cons fangEightIntervalAt1867component_01Block11 (.cons fangEightIntervalAt1867component_01Block10 (.nil))))
      25 2541 0xeed6fc5098602abe5efccbbf3d701dbecebb889e5f363f7a599bed19d3bfae38fa5caab1fb48faccac5b50ea3a9f1adc2bb08c8b2ddcec1bd02edbbc9efc0bf01e28bd983db9701e1aefed686ad01dfbad3cb9cdd4baec8abf3dd4b8fd4f2828f2d9bf89aabeb14c6f0e988a50f89a888e3f906ecfaf8adb7048e96c89ba10293ceeefbff7da3eccfd14b95c19697198795dcdd18fcf2d58f0fb9dcf8e705939efdcd058dd49ffd038bc5e4fb01b3e5c5950183eccca93bf7978723fadad112eaf8cf08c7f1810591c3e701db96cd01d9a8fd018681c72cd5ed2cb1e11ae6db0c97b508f7c90487e702b7f101a3af01f00006029b01ed01001c029b01b301000504b301ad02000ef36fcb098602acdefec7e5d1c901dcc5d4a3cac4ad649fd4eda1f0c33c92ffdb94a9f51fc0e7bbf8aeab0ea98c8fcdfde508cbedd69598a302eecf9cdcb2e101e2e784cdba8901e28a84e5e7b301e094f6fff5834bcd81c4be834bae81cccd912dae9ac2d8b514cf97d8bfbb0f8fb3c0f2e706efdd9dbfe9048feb91d9bf0294be9bc7a17dd6bb898f4bb3f09f891991a5b5831986fe9a910fbffbf8b90595a9a893058fdca9e3038ce5cba501b4ae96cb0184a1eeb73c8fb29924899e8f12f2c6d108cbabdf0593cdb901dbef9301da80e30186b7d92ce7f32cb1e11af1c50c9cab08fb970489b902b8ef01a3f101f20006029801f301001c029801ac01000504ab010ef96fd1098602add88dc38fafbb01dd9ebd8f8ba2e764c884c1858fe93cab9ca78389bf1fcdbfcba697a10eaeeeadeeb98f08cfa8cedbef8902efe2efc9a58301e3c2b09798fb01e2e58af5c8b901e0ef9ab4cda94bebbadd88a94bccaea798932dc0bceb84ff14d7bec7f6d10f95bef981d506f2bfc2d29b0491bfdb97dd0295adc892c37e8989c2cd4bd29fa7fb199bb58da9199189df930fc69af88b0597b3d2d90591e4b3c9038e85b1cf01b4f6e8810184d790c53ca7cdab2497e1cd12fa94d308cee6bd0595d78b01dcc7d901dad8c90186edeb2cf9f92cb1e11afcaf0ca1a108fee5048b8b02b9ed01a4b366b72e2be10ef901f6001c029301a501010000109102000f8b6fe3098601dfa8f7d1cdbe9565c193bcaeeddb3cf3f28acfa89d1ff3c7f9afd2830ec09588cfeb8d08d9d9b8aff3bb02f39de88ffbe901e5d4b2f4b5d101e4f69da4ebcb01e2fe84d2d69b4cc6e6a6e79b4ca7b4b6f9992df7a3e48add14f0b3969c930fa7e1a1ae9f06fae6b289b10496bdb7d2b70297fbcdf4a97fa0f4ef874cadacc2d119b9e4969b19afacae990fd8f7f781059dd2d2ab0597fcd0fb0391e4e4cd01b6d0dca30185f6f6ef3cf09ee124c3ac871390fed908d996d7059bf48101ded1ab01dcdffb018890a12db08b2cb1e11b9ced0cb0830989cf04908102bce701a5f901f000060290018b01001c0290019001000604a4018d6fe5098601dfc6c5a08dddd365cece82facdbd3cfbfbcec9c88b1ff7e5a9949fd50ec28b92dad49b08daed8b9ce5dd02f3cf83def79f01e5f2ec8cfff701e594c9ffb6cd01e39c90b9c8fd4cd0f9aefffd4cb1c3aabcef2dfdaf9c99cb14f395bbaec50fa9e589b39906fbdcbeba97049784a5bcc10298a0dce2df7fb1e4acf14cb7bc9af719bd9488fd19b2daefef0fdb82a1c7059eabb5ed0598d4d49d03929a86db01b6e8f7b5018688d7c93cf8a7e724c897f11393c3af08daaaa1059cccc701deeeed01dcfd9d0188a2a72db68d2cb1e11ba0bb0cb1d5098ae90490c702bd9101a68f01e600060294018d01001b029401108d02000504a501fd02000f9d6ff5098601e1b3b2948fd9c366baa2b7d8cbcd3dbcc7ee9bc6fb2099d0a7b98ce50ed1bbe3b19d8b08e48aa283f7ed02f6d8e0d6d2cf01e7e6b5d1d2a701e787afd48edd01e58ceef0df8d4da291f0c68d4d82bac6da9f2eae8add90bb1589a7e4c1d50fba83c9dae907838da1c0c7049bbb948d91029ac9d3d68f0180b8e09bc14d88b9dda719d8939f8d19cdcefd9f0febd4f5f705a3f1d1fd059e94eead0395c497cb01b8aad0c5018796dd993db8f09724eef6c113a7e8df08e3c6f105a290f701e0dafd01dee7ad0189b2d72de69d2cb1e11bbdab0cbee50994b90494f702bfe101a7bf01eb00060291019d01001c029101fc01000606a2019f6ff7098601e1d0ffe2cff98166c7dcfea4abaf3dc4d1b295e6e9209dedd79ddab70ed3b1edbc869908e59df4f0ea8f02f789fca5ce8501e884eeea9ccd01e7a5dcaed9df01e5aafad7d1ef4daca4f8deef4d8cc9ba9df52eb496959fa9158c8a89d4870fbc87b1dfe3078483adf1ad049c8281f79b029aeee2c4c50180c9cfd9ab4d92c9b5cd19dbc391ef19d0fdbef50feddfa0bd05a4cab5bf059eecf1cf0395f9b9d901b8c2ebd70187a8bdf33dc0f99d24f3e2ab13aaadb508e4dabb05a2e9bd01e0f8bf01df84cf0189c4dd2dec9f2cb1e11bc0f90cc0b70995d30495bd02c08b01a7d566b72d2be10f9f01ee001c028c01f9010100000fe302000fb5708d098667dbe186e5c8e53e9dba9dd6c5a320ccb0e4f0b0bd0ee8c4dcb38ab308f1f6849ed38502fba7ac8a9bd701ead3e3f8cdef01e9f3c89392f501e7f5fcc3c0a54e9bf6d2efa54dfbedb186a72ef793fec2e315aac3a29ead0fd2b1aa96a1078e96b68a8f04a28dba8689029e878683970182839a81b94e81f680ef1a80d280a519f5fd91a71084d0f4bf05ac9afc9505a6b595c5039ac3b0f301a7000602850188ebe5d13e99dcdf25a984b913c6a0e708f1b1e905aab7bf01e3bd9501e1c6c5018b8b9f2eaeb52cb1e11be8d312eeb509a2f1049bbf02c3d901a9c766b72c2be10fb543001c028501e2010200000fdd02000fbb709309863eb5d6e9c5a4ed20d988f49e99b30eeea6fad3c5dd08f5b0fce5a9eb02fcbafef78df901ebaf8fc2ace101eacecea2f3fb01e8d09ff898cb4ebaafebb9cb4e9a9a8bd1a92f89b6a6efad15b2ea91d5c30fd8bce2a58f0790f8db9cc104a3e283c4a7029ef6b2ceb90182b5e8baf74ea0a589e11a8ae1d8cb1a8088d6a9108aeff49105aea5a6db05a8bd9fab039be3979d029390bf870189a187df3eb1f7f125b7c7f713cdeee908f4ecc705acc19101e495db01e29eab018bc1b12ec0bb2cb1e11bf3bd12eeb509a6bf049d9102c4d701aa8966b72b2be10fbb01e9001c01fb01dc01020000000fc3709b098620e9feb3b0cffb0ef5ffa2feea9508f9ffc898f2f302fdffedb2fbd101eca8f4a4d5f901ebc8818da08301e9c8cf93e3d34ee2fc8c9cd34ec2d5d9e0812fa1e487aae51fdca6b2c6a70fe0cc82b8f70794d18cdfd904a5fdbaeccf02a08aee88910182f9a6b29f4ec8e3eaf91a98a1a3d31a8dc2dd811093999ea905b188b4e305ab9dacb3039db89fd50295bda9f70189e88ac73ed29c8925caf79f13d881c108f9baef05afa3a901e58be301e393b3018c89c92ed8c32cb1e11c81f513838509aba7049fa902c5ff01aae166b72a2be10fc30ee10ed10ecb0983038101e701a5694d372321150f0b07050301150fd3010101fe002f0101000100
      (by decide) ⟨937, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1867component_01Block14 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1867,1,true⟩,⟨1871,1,true⟩],1909,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      12 2570 0xff702000f8b6ff9098601e1f599bf91e09366d8979cd9c2fd3dcec1919c8ecb20a383d294e9950ed5dedfc3d2db08e6d2b9a8cb9d02f7c6938dc3df01e8aa8c8c80b701e7eac2a08bd301e2df81c8b3c54db8d9aed5bd4da3c0e083f12ebbcf9c808b158fbba480850fbec589aad9078593e1aad7049cd8d48081029b9c93cf9f0180dea098b14d9ef9dbb719dfd39ebd19d8cdb0f10ff2bafd9905a693d4b30597a1f0e50396f2998501b8f9dceb0187d0ddd73dd39ef924fedfaf13b08db108e7a8ff05a4b29901e1bbb301dcc1e5018890a12db08b2cf9f91b9ced0cb0830989cf04908102bce701a5f901ec00060294018b01001c029401f6010005029401f502000f8d6ffb098601e2939393fe8ac566e5e5e696b3ab3dd6d6d6f3ebcd20a7a7a7b6cad30ed7d7d7ded0bd08e7e7e7ebfd8b02f7f7f7f9a9d901e8c8f2cafec101e889a0a89b8549000708b7014dc2fbc3d4eb4dade08db3d72ec1e3dbe68d1592a1d8a2e30fc0cbf3f7af07868b9db6a1049da0aba0c7029bc1d9da990180efa8e3974da998bbc119e38893eb19dc81aed70ff4c8d8ef05a6edc8a54f000608b70197a891e301b9929fad0187e2dba13ddbb58f2583d38913b2d69708e8beb905a58bef01e1d9a526000b08b7012cf9f903001908b7011c028c01f4010005028c01e302000f9d708b098667d2dab1fdb69b3e988384b1d3dd20c9c4d1c4d6c30ee79f99b6becd08f192dc878bfb02fb869ed7d9a901eabfa6c2ef9101e9ff90e9969541000808b401958cebcfdb4dffdaf8b2872ef387da969d15a8d4fab8d30fd182c8dcdf078dc6fe92f104a1dde5a4f7029dee8ab1e90181f7edb9c74dfb8ebc9119feafbedb19f7a19d871085b6b69f05acbce7b54e000608b4019ad7d7d3040006028c0188f2c7f13e9ce6bf25aaf0d913c79cc708f1ea8905aad99f01e3c8b51c000b08b4012cf9f903001908b4011c028c01e2010200000fe10700050edd018d098667e0a8fbbaa6c93ea098ca89b0df20cde8a6e6b8810ee99891d1bcaf08f2a88acabde902fbb883c3bfa301eade8d81ed9b01ea9deef1a5c73b000808b1019faf80cf894e89faa5e1ed2ef99c99fc9f15abbbaedbb10fd389b3a9b5078ebeba9ebb04a2a5bcc5bd029e93d0bce3018288f684ad4e85ad9c9b1a81e4b48919fad59aed1087c491f505ad96dba74e000608b1019b8dd0b1040007049f0184c5bb3ea4fcd525afe4b313c9e5ad08f2ffc305abb2f501e3e6a71b000b08b1012cf9f903001908b1010ef9020021049f01b570a3098620fcf0d0d9e8ab0efecabbfaa3e508ff938aafe2a302ffdbd8e5a0e101edb0f4b6d88901eceff9caceed01e7d6a389c5fb4f90a6e7c8834efad398efcf2fbcfdd7deb515caa1edd9bb0fe9d4c7f4e70798e0cf9de904a8b9fcabbf02a1b0d3b5a10183c4d4bb8f4ef5ffbd891aa7aabf831aa09182cf109edb82a705b4f3d68d05a5d8b8db039fdf80bb018f000704ad01caaae93efef0c725e5dd9113e6868f08ffebc105b38da701e6af8d01e1a7db018b8b9f2eaeb52cf9f91be8d312ebeb09a2f1049bbf02c3d901a9c766a92a2be10fb50ef944001a02a401c901000906b6010c06af01e102000f8d708d098601e4a3c2ebf2a4ef67e1ccf6ee90e13ea0fafac28a8720ce9beaebe0d90ee9afc7eb94d708f2b691c0a68102fbbcdb95b7ab01eae0fffcefe301eaa0e186e6af01e2fd89a0eba34ea0aad4a5a14e8af5d7cce52ef9e6b2c9c715abdd8bad890fd3a290eded078ec9d98f8304a2ac9befb5029e9794d8eb01828ac3cba54e86a8c6e31a828dc2a119fafe9de51087ddc2ad05ad9f968f0597f9e883039b92da8901a9000602890189869e833ea5df8d25b09fbb13ca84a508f38dcb05abbbad01e3e98f01dcdf830188a2a72db68d2db08b1ba0bb0cb1d5098ae90490c702bd9101a68f66a92d2be10f8d43001c028901e00102030006049a019d098668cfc4d8cbb5b13ee2f681fa86b720f0e2b1e4c0a90ef989e88ae38708fbeca4eceed102fecee1cefa9b01ecd9dcd795d301ec98f9d8fbdf3b0008049a01f39ef2b1f14eddd39dd3f52fabc5de9df715c2abaaead90fe3ecca89fd07968eb8f8f304a6ef88c8c502a0c6af93db018394acdab54ed9819cd31a9dd5def11a96bef4f51098dfc6bd05b2f597bf4e0007049a01c6a7d903000702890197b7f33ee7df9d25d7ecab13dee3b508fcc4bb05b18fbd01e5dabf1b000c049a01b08b020019049a011c028901cf010007049a0106029101a3d4e789fb3eeb95b2f185fd20f58b9ad3cca30efb858c8edced08fd8387a2b7db02ff8182b692c901ecf8e8a2bab101ecb7fce39eb5360007049a014efdcdb693bb4ee7fef6b4e72fb1e1d3d8bd15c5958ee2b30fe5f5f19dbf07978784f69104a7b7b693d702a0eca2bb890183a5c9eca74ee3aca7b11aa18ee2bb1a99f6ffe7109aefe6ff05b3cff7d54f0006049a019efce1b3040008029101cb913eefff9f25dce5f913e1afa708fddba905b1e9ff01e5f8d51a000c049a01b08b02001a049a018b010020029101090497019d709f098668ddb487c5ee973eeb9f9e90a8c120f590aea0f6df0efb87b7f7d8f108fd84bb94cef702ff81beb1c4fd01ecf98daee18501ecb8a1e5b1d901e4edc6e4a9934efdd9e4f5d74ee88ba1e5f32fb1e989ad8115c598beb7af0fe5f8ade4ab07978894e7e504a7b88cbea302a0eccfd7bd0183a5deb3b34ee3b8d2851aa192f0d71a99fb8cf3109af2abeb05b3d0e3f9059db9a1f3039efda2af019d0007028901a9e0e53ef0898b25dcebed13e1b2b308fddcdd05b1eaeb01e5f8f901dec8f30189b2d72de69d2db68d1bbdab0cbee50994b90494f702bfe101a7bf3b00060289019d01001c028901cd0100050289010f9f70a1098668eb94ecfaa39d3ef3bfdafcc8ab20f9b9e0b587b50efd82fda3e0bb08fe9bb1c8d3bd02ffb3e5edc6bf01ed989d89d19701ecd7a8fe8fb33e0008028b018889d8c5dd4ef2b8aa85912fb885e8a9eb15c882d2aaa50fe881f88df9079880f0e3b704a880c3d5a102a192c881ff0183b6fde9d14eede58c971aa4ccaedd1a9db3d291109d82f0b905b4abd0934e0006028b019fb3e3a5040006028b018abbf6b73ef8aa9925e1e68f13e3fed108fef3df05b2c5b901e697931c000c028b01b68d020014028b012c010005028b018d01001a028b01cb0101030008028b010fbb02000f9f70b109863fb6929bd8db9b219cae8ec0e0c50f8cf286cbfdab0987de83fab1cd0382ca81a8e5ef01ef93c3c387c701eed28ad597a301e58bcebce0f14fdbebebd7ed4fc683c787e12feaa78db4db15deeeeee9b50ff8e2af91c9079fcfcfcde704acc9afe1f102a3c4f4b9af0184c29dd4a14fc1abb2c71ac0b990ed1ab998e4e110ae9bbc8905ba899483059e91999103a2ebf2b50292eaf1d9018bced0e73fbb81e92689e7bf13f8f9a10988b78f05b8a18901e88b8301dee6910189c4dd2dec9f2de69d1bc0f90cc0b70995d30495bd02c08b01a7d566a92b2be10f9f0f9d0ecf0ecb0983038101e701a5694d372321150f0b07050301150fba0102028300110101000100
      (by decide) ⟨954, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1867component_01Block15 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1867,1,true⟩,⟨1871,1,true⟩],1891,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1867component_01Block14 (.nil))
      18 3579 0x10a102000ef36fd5098602aeaa9586edeeeb01dddad3daaeb7d764e3b1d7cfa4f93cbbd181afc9af1fd68bfacfe3b10eb2e2c3aff2ff08d1d4dbcff89902f0c6f3effdb301e480a1b6f0ab01e3c1ef929d9701dff6a5a396dd4c808b92a5b94beba58689dd2dcced8afcef14dd8ed6b8e10f99cf83d4a506f4afc7bdcb0492cfde8bad0295f980c2f37eabaee49d4be6e8efab19a2a2fab9199badf2dd0fccc994e50599c386f7058f82d9fd038fa89de101b5c0eacf01858db4cb3cc0a3c524a6c8c31381f59d08d2a9d30597e5e501dda1f701d9e2fd0186b7d92ce7f32cd5ed1af1c50c9cab08fb970489b902b8ef01a3f101f30006029801f301001c029801a00100050ae7010ef96fdb098602afa3f5ebd988e101deb3f8c6b8e4a5658bfccec8adcb3cd3fdfbf89bad1fe2ecd39ab2f30eb8c8d4aef49d08d591ffb5dfab02f1dbaabccab901e4dc8adb9da101e49dbfa6a4e54e00080f86019ed8f3df8b4c89eab7b6f72ddf9bdf85ed14e5bb93f7830f9fdecaaccf06f793dbfd810494a5b797e70296e8f8aaf97ede9fb6b74c85acbaa119acb9be8b19a5c1d1f70fd2ed9e8f059bcf8a854d00060f860190c9868301b689f78d0185c382813cd8d2af24b597e91389c9b708d5e7990599f18f01ddfb8526000c0f8601d5ed0200190f86011c0293019901010000108502000f8b6fed098601e0bfe78ad7ea8f6685ddb3b3c7c13d9d84ebd291a720898edcfaa1b90ec9fb87abf7f708dfc9eae794e102f598cea2b1cb01e6efc6c8a48301e6b0afe2bbcf4f00070f83014cfac2988c814ce5bacbbec52e96a7dba0e714fec0ccb1e90fb28d9eb5cd06ffc099bba30499a6c2bd950299b8dfe38b7ff6f1ad854ce0f79b8319cafd898119c3fcefc50fe5d9ba8d05a1f393af4e00060f840194abbee901b7e59cc70186e3eaa33da1deed24e185db13a0c68508e09feb05a0938d01e086af26000c0f8401d5ed0200190f84011c0294018401020000108302000f8d6fef098601e0ddc8d9b0cea96693a185dbf5873da593e9eaacd1208daefabde6cf0ecbf2b7d6a38108e0dea1b3e1e702f5ca8b91a0cd01e78e94a9ddd501e6cef593e8e94f00080f810184dc8df4c74cefd1dbf8a32e9cb7a1f9911581a4e0f19f0fb492b5fddb0780b6f5d0b50499ede096d30299de87db8d018087ec9de34ceb8dded519ceaf9fc719c7ae8fa30fe7e5bd9b05a2ccbf894e00060f810194e18c9f01b7fdcbb10186f5d9b53da9eebb24e5f5bd13a38ce308e1b4ad05a0ec9b01e0a48926000c0f8101d5ed02001a0f8101ed01001a0adf0182010005029401f102000f9d6fff098601e2cbd5cef6eff966ffbe989ee1b73de68bdbac87a120afb0e6da8fff0edbadbaa8fbd108ea81d698ca9702f8d5f28898dd01e98382b5aae501e8c3a09ed2b94900080efe01d6abbcb8f74dc18adfc6932ecdb3d7bbe11597c684eccf0fc4bbf2becb0787ecd6f9c5049ea7cde2c3029c88c79b9d01818fc3a3d34dbcc1fbe519e9c0d3f719e2b88d930ff8c5d68b05a8979cd94e00060efe01988df7cf01b9c0c281018884d2c53deaebab258cf3cd13b7c2d308ead8bd05a6b58b01e291d926000c0efe01d5ed0200190efe011c029401f0010005139401ef02000f9f7081098601e2e9b79dcfd493678d81eac78efd3dee9ad9c4a2cb20b3d1849dd5950edda4ead3a6db08eb968ce5979d02f987aef787df01e9a1d096e4b701e8e1e5cfffd34900080efb01e0c5b2a1bd4dcba1effff12ed3c39e948b159aaa99ac850fc6c18a86d90788e3b38ed7049eeeebbc81029cadef939f0181a0be94b14dc6d8bfb719ecf2eabd19e5e9acf10ffad1d99905a8f0c8b34e00060efb0198c3c58501b9d8f0eb018896c1d73df2faf92591e3af13ba89b108ebecff05a78e9901e2afb326000c0efb01d5ed0200190efb011c028201ee01000606b701b5709709863ec7bfc5cecf9920e2b3c984ce870ef2c5fea580c908f7f6e5afe6df02fda7ccbaccf501ebf2a7c6debd01ebb1e0eef0f13600080efe01d0e2c29fbf4ebba0a4fafb2f96eea7dfd915b8f7fae5d70fdcfa8d9ff30792fda8f79d04a4feb294ab029fc8a6bbb50182db85ecbb4eb6d0a7bd1a929ae2bf1a8b8789fb1091d5fbb305b0c7a9914e00060efe019d9198d704000601fe0189db889d3ecca6d325c7b0e513d693bb08f8ced505aee2b301e4f6911c000c0efe01d5ed0200190efe011c01fe01d70100060cf901050efe019d098620ef94a1cf9dc90ef8ac8fa481e708fbb48995cdf102febc838799fb01ecce90eb8bb301ec8db182f8bf2d00070efe014eefb0a3d9914ed9e5d6a8952fa99cfbe8d715c1a4b8a3f90fe389d3f89d0795e1bdb6d304a6d48ba0e502a0b89ea3bb01838df6bed54ed593f2b31a9cb1a6911a959ae9951097fa84dd05b2d3ac9f4f00060efe019eb280f90400070d800190d5d33ee4d5bd25d6808b13dde7d508fc8c9b05b0eddd01e5cf9f1b000c0efe01d5ed02001a0efe01ed01001b0d8001200efe01109302000ef96fe1098602b09eb980fcfbff01df8de5c4fde3bb65b4e8aafefed53cecbeccffb2b31fefd7d2ffd7ad0ebeb3bcffedc308d8d28afff4f502f2f0d8fffca701e5b8be9897bf01e4f9d9bed2fb01e0d0bcacbdf74cbdbfb2dd954ca8c8bfc6a92df1d99eb7f314edeeb0df9d0fa5f38a92d106f9fa909fdf0495fcbcf9b90297d9cacbe77f91b996e94ca488dabf19b6d89e9519afddcba90fd996b191059ddce5db05918abfd70391eaf09d01b6d3bed30185f8fadf3cf194f124c3f2f71391a3e908d9a7c7059bfe9101ded4db01dabad70186edeb2cf9f92ce7f31afcaf0ca1a108fee5048b8b02b9ed01a4b366a92e2be10ef901fa001b02910110920200050cc7010f8b6ff3098601e19ac0a4f4e59166aefaa886c59f3db5e2feb78ff920968997c7c5a70ecfecf3b7e5a908e38e9287efff02f6afb0d7fad501e7cce9aa929d01e78db981a3d101e2df81c8b3c54d99cde3b0df4d84bdd5e19b2ea8fbbbd0b91586fdf898f70fb8a993f0930782a9fdb2fd049affcb9ecb029aaab9d9950180aac8e2db4cfff8bb9d19d5a893df19cea5909b0fec8a9bd305a483b3f10597a1f0e50395ceebf701b8afbcd901879aa3fd3dbabef324eff2c513a8a9db08e3e4b505a2a2d301e0e0f101dcc1e5018890a12db08b2ce7f31b9ced0cb0830989cf04908102bce701a5f901e800060291018b01001c029101fd0100060291018d6ff5098601e1b8adf6d7acb766bcc3b5f994993dbdf5a0af8c8f209aab90fa98d10ed1e587dab9df08e4a384cfefb902f6e181c5a59301e7ebc3baae8b01e7ac8ade81f701e2fd89a0eba34da3ebe8e4d94d8ed8f4d5fd2eaf8dbeefcf1589e39cca810fbaaf94fac50783a189c3ab049bc785dbcd029acff0dad30180bbcac0bd4d8a938d8b19d8dbd9d919d1d7defd0fee978b8505a4dd83d70597f9e883039684cf8101b8c7f5af0187ac9aab3dc2d1e524f4e4a313aaf1bd08e4f9b305a2fc8501e0fed701dcdf830188a2a72db68d2ce7f31ba0bb0cb1d5098ae90490c702bd9101a68f01e700060291018d01001c029101fb0100060291019d7085098601e3a79b84ebe6e767a98ca58e8be93dff87afeeedbf20bcbadc8fb3a10ee1a6a9efdd8f08edca998feb8902f9ee88aff98301e9e194bc8cfb01e9a198c3f4a701e4edc6e4a9934df5dc9484a94de0b2ebfc8d2ee09dd8e8ff15a08dbfd2d10fcadf9dcdd5078ad9eac69b04a082d9c3dd029cfba8e6c30181c3d8aecd4ddbe89bfb19f3f889a919ececd58d0ffefe869505aaaa8287059db9a1f30399b2e7d101a50007029101bbcd9b3e83e8f5259bf29313bfafcd08eea1a305a8c79501e2ed8701dec8f30189b2d72de69d2ce7f31bbdab0cbee50994b90494f702bfe101a7bf3b00060291019d01001c029101e901010000000f9f7087098601e3c588d6ceae8d67b6d5b380dae33e8799d1e6e9d520c0dcd5c286cb0ee39ebe92b1c508eedf8bd7eac302fa9fd99da3c101e9ffeecca8e901e9bfeaa0d2cd01e58bcebce0f14dfffa99b8a34deace8af0ef2ee6afdc889515a2f2e483db0fcce59ed887078bd0f6d6c904a0ca9480df029da0dfe8810181d4da8caf4de682ede919f7abcfa319f09fa3ef10818af5c705ab83d1ed059e9199910399e8cadb01ac000602850188cdc3c93e8bfbe725a0e3f113c1f7af08efb6a105a9a0c701e38aed01dee6910189c4dd2dec9f2ce7f31bc0f90cc0b70995d30495bd02c08b01a7d566a92d2be10f9f43001c028501e7010100000fd102000fb5709d09863ee0e2c78ebfc720efd28cef9b990ef8c89d8fd29708fbc4f7efe4c102fec1d2cff6eb01ecd1cdfedba301ec90ed9cdfef01e7d6a389c5fb4ef0c4d4f3e14edaf9def5a52fa9f5ffdf8715c1ccf49fc90fe3a7aacaad0795eefc8ac304a6dc979ff502a0bcbcf8ab01838fed93e54ed6a7f2a31a9ce2d0e11a95cc86a5109898beed05b2ddbfcf05a5d8b8db039eb88cc901a0000701fe0192d9c33ee5cbcd25d6c6fb13de8ce508fc9d8b05b0f7ed01e5d2cf01e1a7db018b8b9f2eaeb52ce7f31be8d312ebeb09a2f1049bbf02c3d901a9c766a92b2be10fb542001c01fe01d0010200000fcb02000fbb70a3098620fcb7f98795970efeb0d9f7cfb908ff83cfc7e2ef02ffd6c597f6a501edaddcafaeed01ecece2b2fae101e8b0ba92ed954f8f9ee58fcf4ef9cbbbd3cb2fbcac89bcc915c9fce1b2e70fe9b9ade9c30798d4a0bbcd04a8b2c6d6fb02a1ace1fce50183c2f2ad8b4ef4f7e7ed1aa6fda2cf1a9fe3f2cb109ebf8d8305b4eaaf8105a7e09eb5039fd9b5e70292eaf1d9018ac8bccd3efe84a325e59c9513e5e48b08ffdc8505b3848301e6ac8101e1ffb5018bc1b12ec0bb2ce7f31bf3bd12ebeb09a6bf049d9102c4d701aa8966a92a2be10fbb0ef30ecf0ecb0983038101e701a5694d372321150f0b07050301150fca0102028100210101000100
      (by decide) ⟨945, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1867component_01Block16 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1867,1,true⟩,⟨1871,1,true⟩,⟨1879,1,false⟩],1881,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      27 3312 0xee16fad098602a881a3989ddeeb01d989bbf895e7d762d5e18889f4f93b99edb885f9af1f81ad9195b3b10e8ca093b8a2ff08bac6beeec89902e8eceaa4edb301df9e9e9ee0ab01dee192f1cd9701dde7e087a18f4ab4dfb4f5b94aa0b0fb99dd2cd2ecb9acef14a5d49a88e10ef0f9bde4a506e1f1b3adcb0487c4859bad029091adb2f37bd9abf49d4a9c80dfab18ded5cab918d7f382dd0fa2eba4e5058bceb6f70588eba8ef0386fbede101b1db9acf0182a9a4cb3b9eb3c523c5b8c312cf859d08bb99d30589f5e501d8d1f701d7dbef018595a32cb1e12c93d71ad1870c8dc908f0ad0484c302b5f501a2ab668d2e2be10ee101f7001c029b01d101000506cb01c302000eed6fb9098602a9f1fc85cef5ef01dab9fd8cd3bceb63a5fed79aa7a53bc9ff9adccae31f9ac8dd9e9afd0e97db9edf97f308c1b6df9fc1c502eb929fdfeb9701e0d3e0e2c9af01e096a3dfa4ab01df9c8e99efc34af1a0a0ede54adce19fe1b92cf793ada8a314b694b7c0ed0efd86b9e2e106e7b1bd95cf048aeabea6c90291eed1b2d77cbdf6b9f94ad8adbcaf18f2e4bee518ebfcb6b90fafa0e9a1058fe0a38b058cfaf4a30389b9e1ed01b2ebdb83018393a0cf3bcec98123e2abe712de96f908c28ab7058e86a101da828b01d98ba3018681c72cd5ed2c93d71ae6db0c97b508f7c90487e702b7f101a3af01f20006029801ed01001c029801c20100050f98010ef36fbf098602aaeaa8bca7c1b101db929dd6f2a7b563ce8dbee2c0bb3be2888c87f3bd1fa796c3a2cee30e9db8e4b2d2ad08c4eeefb7fe9b02eca4fabdaa8901e1aec284bdf101e0f0ec968ff501dff6a5a396dd4b8fc0d6e9fb4afaf9b285a72d89a6e7a5fd14beb4c69cf30f838cf7e1ff06ea91c289d1048cbddaec970292dda3b2c97cf09bdce74af6c3eaf118fcebf8fb18f68190a70fb5bbcbbf0591e99995058f82d9fd038ad8dbf301b3b3fb9d0183c89ed13be6d3df23f0e5b912e5dfe708c5c2e905908ebf01dada9501d9e2fd0186b7d92ce7f32c93d71af1c50c9cab08fb970489b902b8ef01a3f101ef0006029801f301001c029801bb0100050f89010ef96fc5098602abe2d4f3808cf301dbeabea19191ff63f69ca6aad9d13bfa90fdb39c971fb3e4a9a782c90ea396aa868ce708c8a6ffd0baf102edb7d59ae8fb01e289a3a6b2b301e1cbb4ccfbbf01e0d0bcacbdf74bade18ce6914b9991c4a9952d9bbaa1a3d714c6d4d4f8f90f8993b5e19d06ecf1c6fdd3048e90f7b1e50293cbf5b2bb7da2c0ffd54b94da99b31986f3b391198085ea950fbbd6addd0593f28f9f05918abfd7038bf7d5f901b3fc9bb70183fd9cd33bfedebd23ff9f8b12eda8d508c8fb9b059296dd01dbb29f01dabad70186edeb2cf9f92c93d71afcaf0ca1a108fee5048b8b02b9ed01a4b301ef0005029b010ef902001c029b01b301010000109f02000f8b6fd7098602aecbda9789efb901ddf39fffedd1dd64eec8dd83a5933cc2abd1b596a51fd9cddbb49dfb0eb4aefb80bc9508d2cfb099f0f302f0efe5b3a5d101e499c78c8ff901e3db8df1be9d01e2df81c8b3c54c88c2aedad34bf3d9fb94df2dd1f4cf9ce514dfb5818d8b0f9ba6efdef706f591d5d9d904938acd82cf029697ebb2917eb9b0e89f4bef9da4f919a589e1d3199e93f7df0fcea6d4b7059a8cf1bd0597a1f0e5038fd4c48b01b5d4fc8501859c96d93cc6fed724aacc811384839f08d3a4b10598afb701ddbabd01dcc1e5018890a12db08b2c93d71b9ced0cb0830989cf04908102bce701a5f901f80006029b018b01001c029b019e010005029b019d02000f8d6fd9098602aef3e8fed288cf01de90d5c3a2cacb64fbf8aa9badc53ccaaeccc3cec31fdde7d2e0af9d0eb6a3bcf1cfd308d3e28af7afe502f1a0d8fd8ff701e4b7e7c28c8f01e3f9a683e28b01e2fd89a0eba34c92cd9684854bfde281a0d92dd7fb8d9c8314e29586818d0f9da984b48106f6878280af0493d18199e90296bcdc87b77eca92c9994bf9a4df8f19a8b6f58519a1c095d90fd0afcac1059ae598eb0597f9e883039089c28d01b5ed86e30185adebaf3ccf82a124afb4c71386c69908d4b797059987c101ddd7eb01dcdf830188a2a72db68d2c93d71ba0bb0cb1d5098ae90490c702bd9101a68f66a92e2be10f8d01f9001c0293019c0100050293018b02000f9d6fe9098601dffc81deca91bb65e6f593dbf0d53d8ac6a5b790b31fffb78dc1b9ad0ec5c7cbfaebc308dcf7e0e3a6f502f4a7f5cbe2a701e6a9eaf1edbf01e5eae79680fb01e4edc6e4a9934ce3a3d0cf954ccea2b280a92e88aefd95f314f895ada19d0fadbaa9dcd106fdb1e4b5df049884a2d3b90298e3e1b1e77fd0a0d0e94cc9e0b0bf19c3a0909519bca285a90fe0f6fb9105a0a7d3db059db9a1f30393b1b29d01b7addcd30186bb90df3d8f9ef124d5f8f7139adde908ddcdc7059ec89101dfc2db01dec8f30189b2d72de69d2c93d71bbdab0cbee50994b90494f702bfe101a7bf01ea00060293019d01001c0293018a01020000108902000f9f6feb098601e099b7a1ff8aa965f4a4e0f3f9873d92c9a0c5c8d12083d184edcacf0ec7bc8debff8108de8abbc0e5e702f4d8e995cccd01e6c88ba7e9d501e688ffa8a4e901e58bcebce0f14cedaeb7f8c74cd8aab88ca32e8eb5bb959114faf5b2959f0fafbcbeb1db06fea790dcb50498cad6ead3029988d2878d7fe182b1e34cd3e7ead519c6cda3c719bfcea3a30fe2fff19b05a0fffb89059e9199910393e6b09f01b7c5e7b10186cce5b53d97a2bb24dae1bd139da0e308dee0ad059fa09b01dfe08901dee6910189c4dd2dec9f2c93d71bc0f90cc0b70995d30495bd02c08b01a7d566e12d2be10f9f01f7001b028c011088010200000ff102000fb5708109866787b0b1fcd5ad3deae9eae4b39b20b1eea5d388c50edcbde2c8d5ab08ead8a1c599cd02f8f2e0c1ddef01e994eff9bfc701e8d588f1afa301e7d6a389c5fb4ddca5a8bfed4dc782fb8fe12ed0fce58cdb159995e891b50fc5d4a1d9c90788b1f885e7049ed194e9f1029c9ea9b1af018199b5dca14dc2b9eac719ebbdf8ed19e4b4ece10ff9e2848905a8cbac8305a5d8b8db0398ad9ab501b9ceddbb01888f88e73defc9e9258fdfbf13b981a108ebaf8f05a6e98901e2a38301e1a7db018b8b9f2eaeb52c93d71be8d312f69309a2f1049bbf02c3d901a9c701ea0006028901b501001c028901f001020000000fbb7087098667afbf99c4eec33e82f2dc8fdbf520bebc8bd7bcab0ee29ba89c8fe508ee90b1ddd6a302fa85bb9f9ce101e9efd19bb48901e9afd1a89aed01e8b0ba92ed954dfac5debc834de59b8db3cf2ee3909f8ab515a1b5f6edbb0fcbdadfd8e7078b91fcf9e904a0a4b1afbf029d8cfbb1a10181cbdaff8f4de0d0998919f5c5b38319eeb9c6cf0ffffce6a705aad4a28d05a7e09eb50399cc94bb0292eaf1d90188c486e93e87d4c7259e999113c0ca8f08eee7c105a8f1a701e2fb8d01e1ffb5018bc1b12ec0bb2c93d71bf3bd12f69309a6bf049d9102c4d701aa8966e12c2be10fbb01ed001c028201e9010006028201c3708f09863ea2fec8c9bced20cfa3e98881b30ee9edafe0dddd08f2db9cd3d1eb02fbc989c6c5f901eae8d2f3a4e101eaa8b1f1aaa501e9a8d8f4cc8d4ea2f0fbe1cb4e8dbba5e3b72efbaa9787ad4f000701fb01d3e3b2ad8f078ee7ae94c104a2be828ca7029ea0be86b901828ee282f74e88ee81e11a82fa80cb19fbeabeb71088a0becf05adb5bfc505aabffbad039ba08cc3029481a79101898ad9c13ea7e2ef25b1bba913cad5f708f3b2d905abd1cf01e3f0c501e2f4ad018c89c92ed8c32c93d71c81f512f69309aba7049fa902c5ff01aae166e12b2be10fc30189001c01fb01e101000601fb01c97095098620dbf1cf8cb5990eefcaf5b4989708f693acec8ec102fcdbe4a484eb01ebc3b49599a301eb82faa895ef01ea82effdf3a74ec191b1dde14eabd3b887a52f8dbdd1858748000701f401d9e9f0acad0791c7b388c304a4919ed1f5029f8f9086ab0182c187a5e54ea784b0a31a8d81bae11a85ef98a5108ebba0ed05afbeb5cf05acc7e187039cbf86c940000701f401bfd7c33ebfedcd25bff4fb13d29ee508f6eb8b05add9ed01e4c8cf01e3cc87018cbfdb2eeac92c93d71c8cdf12f69309aef504a0fb02c6fd01aba366e12a2be10fc942001c01f401db01010000000fcd709909860ef3b3f996bf9308f8b8e2a78ca502fdbdcbb7d9b701ebfff58191cf01ebbfaaccddcb01eabeffaee2e34ed5a780b0c54ebfe3c49f992f99cacd83c31fc2bf8b81bf0fddee99d6c10793b28bd5ef04a59e8780a9029fd8f1b0f70182e2cae7d94ebb93a4cf1a93dbe1c51a8cc7d4991092cd8d8105b0ef84ab05adf7cfc3039da982cd0294ccffdd0189e380ef3ecff4e125c9c68713d7a4d908f990d705af8a8101e583ab01e486c3018ce3e72ef6cd2c93d71c93fb12f69309b1a904a28702c7d101abcf66e1292be10fcd0ed70ecf0ecb0983038101e701a5694d372321150f0b07050301150fd7010100000fd5021904200601203d01011a0403310b0102010112050fd30203029400330101000100
      (by decide) ⟨940, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1867component_01Block17 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1867,1,true⟩,⟨1871,1,true⟩,⟨1877,1,false⟩],1879,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      28 3593 0xed76fa1098605878af0ab88b7c902a690caaaecc7e701d7d8fae3d892c36285c3b8f9c2cd3ae9dbd5afa7fb1ee891c58ccbe50e80e58891ae8b08b3d69ebdceed02e6c7b4e9efcf01dde8dbdaf7a701ddac8283f68301dcd1b9cd8ab949f89ec8fd8d49e480d6d2812caec5c5b1bb149593fcd0d50ee4ecc1e5e906dcb1a9c5c704849dcc9091028eb489b38f7af4e1aec149dfd482a718cac6d68d18c3e9cf810f96b5e0a90587bccae30585b3d4d90384bdf9d501b0cada9b0181bfa8c73aee9e8923a8c59f12bff3c108b4a8ef0585e5a901d7a1e301d6c9d90184bb852c93d72c8dd51abf810c85af08eaab0481e502b4a301a1bd668d2f2be10ed701ff001c029b01e101000506cb01d502000ee16fab098602a7d8f986e29ed101d8ebf2afd0c9d562c8a8acf68a9b3b91e581ad9fdd1efd90abb08ac30e8aaaaafecacd08b9b38098dffb02e8bbd5b2f5a901deffe99aeb9101dec2e697829501dde7e087a18f4aaacddea3db4a96a287d6872ccce1ebe29d14a2f2a5acd30eeef5f9a0df06e0fbb78ef10486fda188f7028feca3cde97bc8beddc74a91f2b89118dba692db18d4c4c1870fa0e0fa9f058af5d3b50588eba8ef0386c6cbd301b1c2ffbd018297c3f13b96aabf23c0ccd912ccc0c708ba868905899d9f01d8b4b501d7dbef018595a32cb1e12c8dd51ad1870c8dc908f0ad0484c302b5f501a2ab668d2e2be10ee101f9001c029801d401000506cb010eed6fb7098602a9c9b18ed5ed9d01da9c9bbdfad8d16398bb84f1f9df3bc1f09cc4afb91f96a8bfdad5e70e95e3eeb4ece908c0a2a8d2f4bf02eae0e2f0fc9501e0b593818fdd01dff7deadf79101df9c8e99efc34ae786ab859f4ad2ca8fa7db2cf183e6cff914b3b0a381b70efb81a29ad306e6bae180bd048aa3a0cd8b0291c9a9bad57cacfbc99b4ace96f8dd18efb2a89f18e8cb96db0fad94e693058f86f7b1058cfaf4a303898494b701b2d3ac99018381b1bd3bc6b9b323ddbc8512dbd09b08c0f5f5058dad9301d9e4b101d98ba3018681c72cd5ed2c8dd51ae6db0c97b508f7c90487e702b7f101a3af01ef0006029801ed01001c029801c501000513a6010ef36fbd098602aac1cd92cfd4c301daf4b0858fe08f63c0c4b0eff1c13bd9f5ea8ff7a71fa2f4c9effbb90e9bc0d08ffdf708c3d9fceffee102ebf3a9cfffcb01e18fe7f4a28301e0d29ab9b1cf01dff6a5a396dd4b85a2d1b6814af0de9390c52d8394e486e714bbcfa1ebe90f8186f6d7cd06e99ab5f9a3048bf6a0af950292b7ecb18b7cdf99ff854aeca9998318f9b8b38118f2cec1c50fb3aedc8d05918fc9af058f82d9fd038aa2f8e901b39bc2c70183b6a8a33bdec0ed23ebf3db12e3988508c4adeb058fb58d01dabcaf01d9e2fd0186b7d92ce7f32c8dd51af1c50c9cab08fb970489b902b8ef01a3f101ef0006029b01f301001c029b01bd01000504b301b702000ef96fc3098602abb9e996c9bbe901dbccc4cca4e7cd63e8cddcede9a33bf1fbb7dbbf951fafc0d485a18b0ea19db1eb8f8508c791d18d898302ed85f0af838101e1eabce7b4a901e1acd6c4ec8d01e0d0bcacbdf74ba3bef7e6e34b8ef296f9af2d95a5e1bdd514c3eea0d69b0f878ccb94c706ebfa8af289048dc9a0919f0293a6afa7c17d91b8b4ef4b8abbb9a91983bebde318fcd1ecaf0fb9c8d2870593989bad05918abfd7038bc1dd9b01b3e3d8f50183eb9f893bf6c8a723faabb112eadfef08c7e5e10591bd8701db94ad01dabad70186edeb2cf9f92c8dd51afcaf0ca1a108fee5048b8b02b9ed01a4b301f200050298010ef902001c029801b60100060cf1018b6fd5098602aea2bda2b6f1db01ddd582a1e3fe8764e0e9e0e7d0c93cba8ca0be96df1fd5a4f2c592810eb2b3d6fcc2af08d1b8cde4a7e902f0bdc4cc8da301e3fabbc0eb9b01e3bc8ae79bc701e2df81c8b3c54bfe93eaf9894be9aea2b3ed2dcbd8d9e29f14dccb9d95b10f999dc8cbb506f49989dcbb0492c29fb7bd0295f1f88ae37ea893d6ad4be4f29a9b19a1d0de89199adbeced0fcc96b3f50599b291a70597a1f0e5038f9e8ab101b5bc9bff01858a83bb3cbeded524a5d2b31381b7ad08d28dc30597d4f501dd9ca701dcc1e5018890a12db08b2c8dd51b9ced0cb0830989cf04908102bce701a5f901ee0006029b018b01001c029b01a101010000109f02000f8d6fd7098602aecac6ceb4e9bd01ddf2b3e495d5f164ee97c4e6f8bf3cc28e8fd7aed91fd9bea0cc9ec70eb4a7f7c5c88908d2cb94c3ab9f02f0eeb1c18eb501e498d7e79bfd01e3da9eeb84b101e2fd89a0eba34c889da2b3ff4bf3b4f981bb2dd1deae9f9914dfaaf28e970f9b9fba8ab306f58ea684dd049388ca82eb029696e3dcf57eb8f392fb4beef8a4fd19a4fdb6ff199e87d0bb0fce9f85f3059a8aacd10597f9e883038fd3819701b5d4a3b901859bd5dd3cc6e19324aabaa51383f9fb08d3a0950598acf301ddb9d101dcdf830188a2a72db68d2c8dd51ba0bb0cb1d5098ae90490c702bd9101a68f66a92e2be10f8d01ff001c0293019e0100050293018d02000f9d6fe7098601dfddbff7a394c165d985e4e1b7ef3d829d89a0eea91ffb89918582f70ec3c9fc8df5d908dbdfcabbc6cf02f3f598e997c501e68aba9aa28d01e5cbbf89cb8101e4edc6e4a9934cd8e8de8baf4cc3eaadeeab2e828bd286e914f5a899d4c70fabaec682a306fcb888c6ed0497bb9edddb0298bdc0ee857fbeeef7eb4cbfa8fb8d19bfe2feaf19b8e5edab0fdee495e3059fcc87a1059db9a1f30392fab7c701b794df890186a8e7ed3d86f58324d0f9b513988eeb08dcb5a5059dece301dfa4a101dec8f30189b2d72de69d2c8dd51bbdab0cbee50994b90494f702bfe101a7bf01ea00060293019d01001c0293018c01020000108b02000f9f6fe9098601dffaf1b9d4ecab65e6b3c8e0dfe53d8a9ef8ba86a31fffa2bf8c8fbd0ec5be9cd6fbb308dcf2919aca8502f4a685de98d701e6a8d6c0d2ef01e5e9d38db3eb01e58bcebce0f14ce2f295c6a54ccdf184bbf92e8891a6c3e314f887eecdad0fadb0b7c1a106fdada4ef8f049881c9a9890298e2acc0977fcfceb4b94cc9af85ef19c38fd7a519bc91d0f90fe0ece7e105a0a4a2cb059e9199910393afaead01b7ace6c30186baba8f3d8ef7c124d5e1a7139ad1b908ddc7f7059ec4e101dfc1cb01dee6910189c4dd2dec9f2c8dd51bc0f90cc0b70995d30495bd02c08b01a7d566d32d2be10f9f01f7001b028c01108a020005028c01f302000fb56fff098666f9ab94d996f73de2b3bfcf8de120adb9b9da99bf0edabd82faba9108e9be9bafefd702f8bfb3e5a59d01e8f58de6eba501e8b5afb7b4f901e7d6a389c5fb4dd1d9f7ceb74dbcbabd91d32ecacfc7e2a11596a494fe8f0fc3c597f68b0787b6dcaa85049e879de683029bf7ccc7dd018187e8cf934db7f1fca519e7fba9b719e0f398d30ff7cbedcb05a7eecf9905a5d8b8db0397f5c98f01b9b5b8c10187fcc3853de792eb258ad88d13b6ae9308ea94fd05a68ccb01e2849901e1a7db018b8b9f2eaeb52c8dd51be8d312f3c909a2f1049bbf02c3d901a9c701e30006028c01b501001c028c01f2010200000fed02000fbb7085098667a1b4c0d78ed93dfab98d9ad5cf20ba85c3efbf910ee099e4d5cb9f08ecf5efccf9f902f9d1fac4a8d301e9cfe2d9fdcb01e98febc2efb701e8b0ba92ed954deff69dff994ddacec0fabd2edce0c5998f159ec393e8c10fc9caecb385078a96b1a2eb049fda9dc88d029ce68fbe930181ba8784fd4dd6849ccb19f281b49919eaf6c3bd0ffde5e3c505a9f7a19705a7e09eb5039994adc10292eaf1d90188b1b9eb3dff9aa525998fe313bdf5fd08edccf305a894c501e2dc9701e1ffb5018bc1b12ec0bb2c8dd51bf3bd12f3c909a6bf049d9102c4d701aa8966d32c2be10fbb01f0001c028201ec01020000000fc3708d09863e9ac0c9ffb5b720caeafc8bf1a90ee7eae6f9e28708f1c08ac987d102fb95ae98ad9b01eac8d3f3c0d301ea88bbd292df01e9a8d8f4cc8d4e989bfbeaf14e82e99bb0f52ef4f7978cf756000701fb01d1d2b2aefd078deba2c3f304a1f3c7f5c5029df9be86db0181fd84f7b54dfe9cc7d319ffb497f119f8a5d1f5108688abbd05acd88ebf05aabffbad039ae888d90293dbd9e30188f882f33e9fa49d25acafab13c880b508f297bb05aaf4bd01e3d1bf01e2f4ad018c89c92ed8c32c8dd51c81f512f3c909aba7049fa902c5ff01aae166d32b2be10fc30189001c01fb01e301000601fb01c97093098620d7b786a196fb0eedc7c8d4f39508f4f7dee691f302fca7f4f7b0d101eba3a8e6d2f901eae2f7ddcd9d01ea82effdf3a74eb6b8a29bd34ea0fd9f99df2f878894c3e548000701f401d7d886ebf70790caf7bcd904a3c6c7d7cf029ee880fd910182afa3ad9f4e9caee7f91a89baa2d31a82a8fcdf108ca2a1b705aee0e0bd05acc7e187039c86ed8b40000701f401acf9d93eb7abd725bae78113cfc89f08f5cfb105acfcb701e4a9bd01e3cc87018cbfdb2eeac92c8dd51c8cdf12f3c909aef504a0fb02c6fd01aba366d32a2be10fc942001c01f401dd01010000000fcd709709860ef1b089e6fec908f79ceca498df02fd89cee1b2f501ebdfe1b3b4bd01eb9f9fe59ef101eabeffaee2e34ecacb9191bf4eb58accb4fb2f9393bdbdd91fbe99b59e8d0fdbdbe9e9f30792b5b08d9d04a4d39ceeab029fb1d8a1b50182d0e2a6bb4eb0bafdbd1a9093d4bf1a8980c3fb1090b3c5b305b091979105adf7cfc3039cf0dad70294a7a8870189d09e9d3ec7b0d325c4b6e513d4cdbb08f7f4d505aeacb301e4e49101e486c3018ce3e72ef6cd2c8dd51c93fb12f3c909b1a904a28702c7d101abcf66d3292be10fcd0ed50ecf0ecb0983038101e701a5694d372321150f0b07050301150fd9010100000fd702010205010203028200070101011f1e03110c01017129040201330a20041e050fd302031700350101000100
      (by decide) ⟨939, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1867component_01Block18 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1867,1,true⟩,⟨1871,1,true⟩,⟨1873,1,false⟩],1875,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 4082 0x10e902000ed560d017d1058582b2d5c9a18f02a598aea6f2e0c101d780e69cc38b8561ddba8cfbcaeb3ad1d687e3e08d1edbc5baf7a6930dfb88a6b69cfd08b09ecaa0c4cb02e5b4ee8aec9901dd8e86e7e58101dcd1c5f8bbc501dcb3b1f4d2db49da82a2ccab49c5ecd2e9972c9cb4c7facd148cf4fde6a30edee6eda8ef06d9d1d4cce10482caccae87028dc5c6bcd97ac2c2f8d749c1c1e28118c0c0cbab18b9e6a4970f909beaaf0585b3f8e50584dbddbb03839f95a301b082c3ed01818ab1e13ad696cf239a8dc912b8abd708b0f0f90583ddaf01d6c9e501d6acbb0184a8ff2c8dd52c81d11abbb312eeb508e99104819f02b3f901dbfb66d348f7302be10ed50284001c02a301e801000506de01e702000ed76f9d09860585daaf96cae2b502a5c0acdbdc95bb01d79e8fdceea0e761eae49ec9b1e93ad9d5df92b7bf1edfddd6b4a9a10dfcfc84af878f08b1b0e982d18902e5e5cdd69b8301ddac9aeefefb01dcefd1dfaea701dcd1b9cd8ab949e488faaaa949cff0caba8d2ca2b8c9b2ff148fd3f2e8d10ee0e898bbd506dac6d0f89b048390e3e1dd028deaa888c37ad39deccd49cbc58dfb18c3ecafa918bd91938d0f92a3f49505868bfc870585b3d4d90383d3fdd101b09ac4df01819bff9b3ade96f5239ef49312baedcd08b283a30584b59501d6e78701d6c9d90184bb852c93d72c81d11abf810c85af08eaab0481e502b4a301a1bd01fa000602a001d701001c02a001e601000606d601e16fa709860589929ddbd2a8f302a788a4e3eb9e9d01d8b0df9ec68dd162adb6f6ceb4df3b81d493fbecb91ef4d6dfe5b8e70e86beda8b99e908b78c82ed8fbf02e7d9abcf859501dec2ff9380dd01de868ce1ec9101dde7e087a18f4a96aab1809f4a8284a0cedb2cc0ccd0ccf9149daebbf4b70eeaeef099d306df8fbed1bd0485efd8e48b028fa29083d57ba6e4b09b49fdd5e9dd18d4c7a39f18cde7bddb0f9ccca5930589c48cb10588eba8ef0385dc87b701b192c9990181f482bd3b8698b323b6f58512c7b79b08b7def50587ec9301d7f9b101d7dbef018595a32cb1e12c81d11ad1870c8dc908f0ad0484c302b5f501a2ab668d2f2be10ee101fd001c029b01d901000506ce01cb02000eed6fb3098602a8f89ba0e3dbf901d9e0d8a0c9909d62fdb3e0a19ed33bb1d2a093f8e51f8de884d3cbbb0e91f58de096d508bdf9bbb9dab302e9fde9939e9101dff7f7be9cb901dfbad3cb9cdd01df9c8e99efc34ad2d2bfb4934abe9beeb49f2ce4e4d99fa514ade7fa82cb0ef6f6f38ab706e4cda8d699048994e59a8f0290fed9cad17c8b85e7df4ab9e9f1b918e8cdfb9318e1e8d79f0fa8fcdff7058dd49ffd058cfaf4a3038898f9cb01b2a2cec50182ddd3993bb69a9723d3dcc112d6c2df08beccf1058bfaf701d9a8fd01d98ba3018681c72cd5ed2c81d11ae6db0c97b508f7c90487e702b7f101a3af01f20006029b01ed01001c029b01ca0102000010c302000ef36fb9098602a9f096bf9ffae701dab8d4e1cad1c363a5b2958ad3cd3bc9d1a69ffefb1f9ab0d78ad4e50e97d0a7cad58b08c1b097dfffed02eb9087f5aacf01e0d2b3d3eaa701e094f6fff58301dff6a5a396dd4af0e6c6ce8d4adca7d5a7812cf6f0ddc8bb14b684d989d50efcfaf4c2e906e7ac9dd8c7048ae7abb5910291ecfeae8f7cbd96c3c14ad7f3f5a718f2d1a78d18ebe9a4810faf94fda9058fdca9e3058f82d9fd0389b7b2d501b2ead19b018392bbc73bce9b8923e2909f12de88c108c283ef058e82a901da80e301d9e2fd0186b7d92ce7f32c81d11af1c50c9cab08fb970489b902b8ef01a3f166a92e2be10ef301ff001c029801c201000504b3010ef96fbf098602aae891dddc99d501db90d1a2cc92e963cdb0c9f488c73be1d0acac85911fa6f9a9c1de8f0e9dabc1b593c108c4e6f486a5a702eca2a6d7b78d01e1acefe9b89501e0ef9ab4cda901e0d0bcacbdf74b8efacde8874afab3bc99e32d88fce1f1d114bea1b890df0f82fef5fb9b06ea8b92daf5048cb9f1d0930292dba391cd7cefa79fa34af5fdf99518fcd4d38718f5e9f0e30fb5ad9adb0591e4b3c905918abfd7038ad5ebdf01b3b2d3f10183c7a3f53be69bfb23f0c3fd12e5cea308c5baed059089db01dad8c901dabad70186edeb2cf9f92c81d11afcaf0ca1a108fee5048b8b02b9ed01a4b301ef0005029b010ef902001c029b01bb0101000010a702000f8b6fd1098602add083b990f69f01dd98c6e5d0d6db64c5abe8b0a7b53ca9cdbed097d31fccd3a0e6fa8d0eaebd8ef4cee308cf8b88f995d502efd982fddcc701e3bca4aaa1df01e2fe84d2d69b01e2df81c8b3c54be9b6e3b5f54bd4d6f0f2892dbfa0eeed9314d6f7d5a5fd0f958afaa4b106f2a7f1e1ff0491b1c4a1990295a691bc877e85d9b2c94bd09c84df199aded6f51993ebd7890fc7f5f2f10597fcd0fb0597a1f0e5038eb196fd01b58adbf30184e5dcff3cae9ed1249bdf9712fc9fc908cfdfe705969ff101dcdffb01dcc1e5018890a12db08b2c81d11b9ced0cb0830989cf04908102bce701a5f901f800060298018b01001c029801a601000512d3010f8d6fd3098602adf881edfaab9901ddb5f0a5fbecbd64d2d5f9fe8eb33cb1cd95feef851fd0ebbca3fd9b0eb0b0ecedb8f508d09da7dba29302f089e2c98bb101e3dab8b1bbd901e39c90b9c8fd01e2fd89a0eba34bf3bdbb93f34bdedae8c2ff2dc5a4f0a5c514d9d6caa8ab0f978ca5b79706f39cee8db90491f7dbd4ef0295caf387f17e96b4a6bf4bda9fb0d9199e8abaf3199796c5ff0fc9fdfcd70598d4d49d0597f9e883038ee5ffab01b5a2dce50184f7aab93cb69ef724a0c5e112fee1bf08d0f2910596f7d701dcfd9d01dcdf830188a2a72db68d2c81d11ba0bb0cb1d5098ae90490c702bd9101a68f66b72e2be10f8d01f6001c029001a30100060290019d6fe3098601dfa0bca8d59acd65bda786ecc6a33cf1cad0f4aa951ff2ad988c968b0ebfcedcb48a8508d9af9dec868302f38fdfa4828101e5cbd8eb8ba901e58ceef0df8d01e4edc6e4a9934cc3f2f983e34caefaa5caaf2df5c4fbe8d514efcdf2bb9b0fa796fecdc706fac4d0e9890496a996f29f0297f0ffe6c17f9c8bc5ef4caaba90a919b8e8dae319b1edbdaf0fdabecb87059e94eead059db9a1f303928cc29b01b6e2e3f501868496893cf6a1a724c6fab11392f0ef08da84e1059cb68701dee7ad01dec8f30189b2d72de69d2c81d11bbdab0cbee50994b90494f702bfe101a7bf01e600060290019d01001c029001910100060290019f6fe5098601dfbde5e980b0af65cad198baada13cf9caa8a381c71ff6c5b3c999990ec1c2baacf49708dac1bcce92c102f3c0beefb0eb01e5e9ecf2a5a301e5aafad7d1ef01e58bcebce0f14ccdf9d0e1e14cb8fe9d9ba52dfbc8fda18714f2ace7bdc90fa998a9e0ad06fbb9cd94c30496efaea5f5029895e1b2ab7face6b9e54cb4bdbca319bc94bee119b598aca50fdcc6d4ed059eecf1cf059e9199910392c1aac901b6fae4e7018695e3c33cfea1cd24cbe0fb1395b2e508db978b059d8ded01df84cf01dee6910189c4dd2dec9f2c81d11bc0f90cc0b70995d30495bd02c08b01a7d566b72d2be10f9f01ed001b028901108f01010000000fb56ffb098666dda0da929a8b3dd1c6e9a4c2ed20a4cfe1e8bbb30ed6bbc3de83dd08e78a8f859beb02f7d8daacb3f901e8b5c9c1c2e101e7f5fcc3c0a501e7d6a389c5fb4dbcc395ebcb4da7a9c195b72ebdf58d8dad1590c0eed7c30fbfa784af8f0785c0a4f2c1049cf3afdea7029baa92f4b90180e4ceb4f74da2e29fe119e0f68acb19d9eff0b70ff39fc0cf05a6b595c505a5d8b8db039786a6c301b982eecd0187d7b7c13dd6a4ef2580c9a913b187f708e7e0d905a4d3cf01e1c6c501e1a7db018b8b9f2eaeb52c81d11be8d312eeb509a2f1049bbf02c3d901a9c701e70006028c01b501001c028c01f7010100000ff102000fbb7081098667859f8efbcf853de9c5efb0c98320b198b49fc4dd0edc96ddc8c29308eac0ebabc1a502f8eaf98ec0b701e99085d790cf01e8d09ff898cb01e8b0ba92ed954ddad79d85c54dc5b5a888992ed08191b6c31598ddcddecd0fc5ab85e7c107889f99f4ef049ec5f5f9a9029c98b7d7f7018196df90d94dc0eca3cf19eaf9b6c519e3f0bd990ff9b7de8105a8bd9fab05a7e09eb50398a4dfcd01b9caf1a301888c9fef3deea5e1258efd8713b8cdd908eb97d705a6db8101e29eab01e1ffb5018bc1b12ec0bb2c81d11bf3bd12eeb509a6bf049d9102c4d701aa8966b72c2be10fbb01f0001c028501f0010005028501e902000fc3708909863e89c4cceba6cb20c1f9a293d1950ee3e5d5abeadb08ef89e6b3f39d02faadf7bbfbdf01ea88d5f3f8b701e9c8cf93e3d301e9a8d8f4cc8d4e82f1fbfdbd4dedc586cbf12ee89197988b530007028501cdb0b2b2d9078bf38ba2d704a0ded3c881029dabbe879f0181d9cae0b14de8f9d3b719f8a8c6bd19f19bf8f11081d8859905ab9dacb305aabffbad0399f88185029390bf870188d2d5d73e8ea6f925a297af13c2d5b108efe0ff05a9ba9901e393b301e2f4ad018c89c92ed8c32c81d11c81f512eeb509aba7049fa902c5ff01aae101820006028501c301001c028501e8010005028501e302000fc9708f09863ea1c3d2f7ace120cec1f4cadabf0ee9c0ef96a99108f2c0c2da98d702fbc0969e889d01eae39289c6a501eaa2f2c8bbf901ea82effdf3a74ea1868397b74e8bd0edbed32efa9d9bc1a153000701fe01d3b4b3eb8b078ed280a58504a2b199e383029e99e2eadd01828bdbbc934e8783d7a51a82abf2b719fb9cc5d31087f0a2cb05ada5b69905acc7e187039b96ba8f40000701fe0187be853ea6a7eb25b0cb8d13ca9b9308f397fd05abc1cb01e3eb9901e3cc87018cbfdb2eeac92c81d11c8cdf12eeb509aef504a0fb02c6fd01aba366b72b2be10fc942001c01fe01e201000501fe01df02000fcd7093098620d6f2abc4e0db0eeda8ab87fdb508f4e5809eb1d302fca1d5b4e5f101eb9fba97fa9901eadf8a96a1bd01eabeffaee2e34eb593b2d3b34e9fd8dce0bf2f86a59eb2854c000701fe01d7b78a90d70790bbf8fbf904a3bdc8caaf029ee3a682b10182ad91a3ff4e9b8aaf991a8983bab31a81f2a3bf108c80b69705aed5bcdd05adf7cfc3039c808aeb40000701fe01aad8f93eb6a8b725ba98a113cf9eff08f5bcd105acf19701e4a5dd01e486c3018ce3e72ef6cd2c81d11c93fb12eeb509b1a904a28702c7d101abcf3b000601fe01cd01001c01fe01de010200000fdd02000fcf7095098620db8ac781e3e90eef9c8980e7c708f5f79f80be9102fcd2b58094db01ebbdce9f949301eafd95fd949f01eadd87879ac14ebf9a8ab1b14ea9dcd4b1b52f8ca99feab71fb5ce89d7a90fd9b8b5a3bd0791b0f5a7b304a483dffe85029f8887ce9b0182bdec97f54ea58ddb931a8caf9eb11a859d92b5108e88bffd05afadbfff05aecfc6e1039cb4f3990293dbf8db0189bca6b33ebea8dd25befeeb13d1e0f508f6cefb05adc8fd01e4c2ff01e4a3e1018cf5ed2efccf2c81d11c97c912eeb509b2c304a2cd02c7fb01abe566b72a2be10fcf0ed10ecf0ecb0983038101e701a5694d372321150f0b07050301150fdc0102028100390101000100
      (by decide) ⟨937, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1867component_01Block19 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1867,1,true⟩,⟨1871,1,false⟩],1873,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1867component_01Block18 (.cons fangEightIntervalAt1867component_01Block17 (.cons fangEightIntervalAt1867component_01Block16 (.cons fangEightIntervalAt1867component_01Block15 (.nil)))))
      28 2610 0x10b702000eed6fc3098602abbcf2d8aca18901dbcee5968fb1ed63e9d0f2e48b833bf2ca91d5d3b51fafe9f0eff4eb0ea1b090b2efa508c79cf09ec2e302ed89d08a96a101e1ece5c9e9c901e1aefed686ad01df9c8e99efc34ba4a1edf8c34b8fd4f2828f2d95e18ee1f514c4899dfdfb0f87a0afcba706ec8389ffa9048dced2e5ff0293a9998ae17d92dcedcf4b8b9e8ec91983dfafc318fcf2d58f0fb9dcf8e705939efdcd058cfaf4a3038bc5e4fb01b3e5c5950183eccca93bf7978723fadad112eaf8cf08c7f1810591c3e701db96cd01d98ba3018681c72cd5ed2cb1e11ae6db0c97b508f7c90487e702b7f101a3af01f30006029b01ed01001c029b01b601000506c601af02000ef36fc9098602acb5f18cdee1d701dca7c1efdf8bf36491fb849fcb9d3c8ae3b5dfe0ab1fbcc0a29fefb50ea791c9dff8bb08cad7ac9ffbbd02ee9d8edffebf01e2c884d5c99701e28a84e5e7b301dff6a5a396dd4bc2d6f1eddd4bae81cccd912da880f7c1eb14ccaefc92a50f8daafd95f906eee4fedbb7048fa2ff9da1029498b6b9ff7dc5a4b1d14ba9c98497198dedd6dd1986fe9a910fbffbf8b90595a9a893058f82d9fd038ce5cba501b4ae96cb0184a1eeb73c8fb29924899e8f12f2c6d108cbabdf0593cdb901dbef9301d9e2fd0186b7d92ce7f32cb1e11af1c50c9cab08fb970489b902b8ef01a3f101f20006029801f301001c029801ae01020000000ef96fcf098602adaeefc191a2a501dd809ec9aee5f964baa595db8bb73ca2fcd9e9eda11fc996d3cfe9ff0eacf3838d81d108ce91e8a1b49702efb0cdb5e6dd01e3a3a3e1a8e501e2e58af5c8b901e0d0bcacbdf74be18bf5e2f74bccaea798932dbaa0e0a1e114d4d4daa6cf0f93b5cae0cb06f1c6f3b7c50490f7abd4c3029587d3e99d7df7ebf5d34bc7f3f9e51997fbfdf7199189df930fc69af88b0597b3d2d905918abfd7038e85b1cf01b4f6e8810184d790c53ca7cdab2497e1cd12fa94d308cee6bd0595d78b01dcc7d901dabad70186edeb2cf9f92cb1e11afcaf0ca1a108fee5048b8b02b9ed01a4b366a92e2be10ef901fc001c029301a701010000109302000f8b6fe1098601df8ab4d69df48b65b3a3ca8dcc853cebc8c68894831fef99e7dfd9dd0ebe97af949d9308d8c19ca5dea502f2eb89b79fb701e5b58184c7cf01e4f69da4ebcb01e2df81c8b3c54cbcab81c2c54ca7b4b6f9992df1809ac1c314edc5f4e3cd0fa5d5b3c0c106f9ecd1cbef0495f4b0faa90297d5abf6f77f8fc2c1d94ca2f4dacf19b6a6f3c519afacae990fd8f7f781059dd2d2ab0597a1f0e50391e4e4cd01b6d0dca30185f6f6ef3cf09ee124c3ac871390fed908d996d7059bf48101ded1ab01dcc1e5018890a12db08b2cb1e11b9ced0cb0830989cf04908102bce701a5f901f000060293018b01001c0293019201020000109102000f8d6fe3098601dfa7fe9ee3928d65c0dca5a1b6e33cf3d0fce0edd51ff3b6cdc582cb0ec08d97cdf5c508d9d4dafbc6c302f39c9ea997c101e5d3b688bce901e594c9ffb6cd01e2fd89a0eba34cc6bcd894a34cb1c3aabcef2df78ae88c9514f0a7e9bfdb0fa7d8f8848706fae2cdeac90496bb958cdf0297fab5dc817fa0afd8af4cad8381e919b9d6aba319b2daefef0fdb82a1c7059eabb5ed0597f9e88303929a86db01b6e8f7b5018688d7c93cf8a7e724c897f11393c3af08daaaa1059cccc701deeeed01dcdf830188a2a72db68d2cb1e11ba0bb0cb1d5098ae90490c702bd9101a68f01f000060294018d01001b0294011090020005029401ff02000f9d6ff3098601e194cae38d829d66aca1fec08cd33db494b2a6bae520959cfbefc9bb0ecfbbdb9bb8d508e2f0d0aa88b302f6a5c5b8d89101e7c6dea7e6b901e787afd48edd01e4edc6e4a9934d97ca8da2934d82bac6da9f2ea7dfd4e1a51586b78fa0cb0fb7f59ca0b7078292afe099049af1b6a08f029aa38484d10180a7998ddf4cfdf5bbb919d4d1e99319cdcefd9f0febd4f5f705a3f1d1fd059db9a1f30395c497cb01b8aad0c5018796dd993db8f09724eef6c113a7e8df08e3c6f105a290f701e0dafd01dec8f30189b2d72de69d2cb1e11bbdab0cbee50994b90494f702bfe101a7bf01eb00060294019d01001c029401fe010005029401fd02000f9f6ff5098601e1b294abd2a09f66b9dad9d3f7b13dbc9ce8ff94b72099b9e1d4f2a90ed1b1c3d5918708e4848efff0d102f6d6daaad09b01e7e593abdbd301e7a5dcaed9df01e58bcebce0f14da1dbe3f3f14d8cc9ba9df52eadeaa2abf715899983fcd90fb9f8e0e3fd078388abfef3049bb89ab2c5029ac88de9db0180b886a4b54d8883e2d319d881a0f119d0fdbef50feddfa0bd05a4cab5bf059e9199910395f9b9d901b8c2ebd70187a8bdf33dc0f99d24f3e2ab13aaadb508e4dabb05a2e9bd01e0f8bf01dee6910189c4dd2dec9f2cb1e11bc0f90cc0b70995d30495bd02c08b01a7d566a92d2be10f9f01f2001c028c01fc010005028c01e502000fb5708b098667cdcac4ae8dbb3e94f9c2ceeebd20c7f6c1afb3e30ee6c1c0cfddad08f0dac0afeb9b02faf3c08ff98901eab3dad6e4f101e9f3c89392f501e7d6a389c5fb4e919e9cf6fb4dfbedb186a72ef0def7e0fd15a7ce87f1f30fd09fd2caff078d9a82d0d104a1c2e7fd97029ddff9c1c90181f1b79de74df7a191f119fd8b85fb19f5fd91a71084d0f4bf05ac9afc9505a5d8b8db039ac3b0f301a1000602850188ebe5d13e99dcdf25a984b913c6a0e708f1b1e905aab7bf01e3bd9501e1a7db018b8b9f2eaeb52cb1e11be8d312ebeb09a2f1049bbf02c3d901a9c766a92c2be10fb543001c028501e4010005028501df02000fbb709109863ead92e6d8fbb320d4ccf2dfaead0eeca2f9fce6c308f494fcb1a3f502fc86fee5e1a701eb8ef9e2c4bf01eacecea2f3fb01e8b0ba92ed954eafd3a0ec954e9a9a8bd1a92f82fee0c0f315aff3e6869d0fd6aaa095d1078ffbf7acdf04a39794b4b9029ecf96f0e70182a3fee1e94e95cc87bf1a8799ad951a8088d6a9108aeff49105aea5a6db05a7e09eb5039be3979d0292eaf1d90189a187df3eb1f7f125b7c7f713cdeee908f4ecc705acc19101e495db01e1ffb5018bc1b12ec0bb2cb1e11bf3bd12ebeb09a6bf049d9102c4d701aa8966a92b2be10fbb01e3001c01fe01de01000501fe01d702000fc37099098620e5c089f4d1e50ef3fa9be3c88b08f8e2f788c4ed02fdcbd2adc1cf01ec88cdf299a701ebc8818da08301e9a8d8f4cc8d4ed899fbb38d4ec2d5d9e0812f9ba996ebbb1fd7fbb7f2b90fdeb8b2a3e90793d3e8a7c704a5b2a4fe91029fe3be858f0182e7b3bcc14ebe85a4a71a94d78c8d1a8dc2dd811093999ea905b188b4e305aabffbad039db89fd50295bda9f70189e88ac73ed29c8925caf79f13d881c108f9baef05afa3a901e58be301e2f4ad018c89c92ed8c32cb1e11c81f513838509aba7049fa902c5ff01aae166a92a2be10fc30ee10ecf0ecb0983038101e701a5694d372321150f0b07050301150fd6010200000fd10201020176040620051a01011c0101010210050fcf0204040220011d021406047f23011f011d0c080d01010116050fcd020502b100350101000100
      (by decide) ⟨936, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1867component_01Block20 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1867,1,false⟩],1869,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1867component_01Block19 (.cons fangEightIntervalAt1867component_01Block13 (.cons fangEightIntervalAt1867component_01Block8 (.cons fangEightIntervalAt1867component_01Block7 (.cons fangEightIntervalAt1867component_01Block6 (.cons fangEightIntervalAt1867component_01Block5 (.nil)))))))
      26 2032 0x109902000ef36fdb098602afa6a1dae0c4c901deb5d4ba82c3ad658ce0c8f5c1c33cd4b9f8c6c0f51fe38c88a4f7ab0eb8d6f890e4e508d59ac88a89a302f1de9883ade101e4ddeceded8901e3c1ef929d9701e0d29ab9b1cf4c9fa4a4cf834beba58689dd2ddfc8fcafb514e5cfdbb8bb0f9fedd48fe706f79ac992e90494a9c5bebf0296eb8c82a17edf9cde8f4c85f7d28919acd2c683199badf2dd0fccc994e50599c386f705918fc9af038fa89de101b5c0eacf01858db4cb3cc0a3c524a6c8c31381f59d08d2a9d30597e5e501dda1f701dabcaf0186b7d92ce7f32cd5ed1af1c50c9cab08fb970489b902b8ef01a3f101f30006029801f301001c029801980100050edf010ef96fe1098602b0a0b4bce2a8bb01df8f9df9aebfe765b5bc94a0e2e93cecf0f2c6eebf1feff1ff86d2a10ebebfb9e08e8f08d8d9a2d3a28902f2f38bc6b68301e5b9fbead1fb01e49dbfa6a4e501e1acd6c4ec8d4cbdfece9ba94c89eab7b6f72df1ff95a9ff14edffcfc1d10fa5ffdcb8d506f9ffefeb9b0495fff6a6dd0297dbb1e3c37f92a2a1cd4ca4c7e0fb19b6eda0a919a5c1d1f70fd2ed9e8f059bcf8a850593989bad0390c9868301b689f78d0185c382813cd8d2af24b597e91389c9b708d5e7990599f18f01ddfb8501db94ad0186edeb2cf9f92cd5ed1afcaf0ca1a108fee5048b8b02b9ed01a4b366d32e2be10ef901f6001b02910110910200060291018b6ff3098601e19bfab7b2b59566afcef6a2c6db3db695e0c7f79d2096a3e3abe3830ecff8fece8a8d08e395b2aeecbb02f6b1e68fcee901e7cea8e180d101e6b0afe2bbcf01e3bc8ae79bc74d9a8dcb809b4ce5bacbbec52ea9a1e099dd15878fabdd930fb8b5f5b39f0782afe3f4b1049b8388dfb7029aaca387a90180abb2ec874d80b88dd119d5bdaf9b19c3fcefc50fe5d9ba8d05a1f393af0599b291a70394abbee901b7e59cc70186e3eaa33da1deed24e185db13a0c68508e09feb05a0938d01e086af01dd9ca7018890a12db08b2cd5ed1b9ced0cb0830989cf04908102bce701a5f901e700060291018b01001c029101fd0100060291018d6ff5098601e1b9e8a1ebded366bd988fb0fcbd3dbea8899db18b209ac5e0a1d6d50ed1f194bded9b08e4aaa5f1f4dd02f6e3b7a5fc9f01e7ed838accf701e6cef593e8e901e3da9eeb84b14da4abd8eefd4cefd1dbf8a32eafb3e8c2cb1589f4d2b5c50fbabbf896990783a6f0e797049bcac3d7c1029ad1daa7df0180bcb4d7f14d8ad2e7f719d8f0f7fd19c7ae8fa30fe7e5bd9b05a2ccbf89059a8aacd10394e18c9f01b7fdcbb10186f5d9b53da9eebb24e5f5bd13a38ce308e1b4ad05a0ec9b01e0a48901ddb9d10188a2a72db68d2cd5ed1ba0bb0cb1d5098ae90490c702bd9101a68f01e700060291018d01001c029101fb0100060291019d7085098601e3a8d6f5b6aac367a9e1d8a4aacd3dffbacec8fffb20bcd5c7d0f3e50ee1b2c3bc868b08edd1c28ab6ed02f9f0c0d8e7cf01e9e2d5d7afa701e8c3a09ed2b901e5cbbf89cb814df69cc7e58d4dc18adfc6932ee0c4ab89bb15a09f87f8d50fcaec8eade9078adfd7fdc704a0869b9891029cfd94ab8f0181c4c3b6c14ddca8baa719f48dbe8d19e2b88d930ff8c5d68b05a8979cd9059fcc87a103988df7cf01b9c0c281018884d2c53deaebab258cf3cd13b7c2d308ead8bd05a6b58b01e291d901dfa4a10189b2d72de69d2cd5ed1bbdab0cbee50994b90494f702bfe101a7bf01e700060291019d01001c029101e901010000000f9f7087098601e3c6c4dfefd48167b7aaf1b2e0af3e87ccf79eb9e920c0f7c4c6e7b70ee3aad9abe99908eee6b5cdbf8f02faa291ef958501ea81b080fbcd01e8e1e5cfffd301e5e9d38db3eb4e80bad5d3ef4dcba1effff12ee6d6b3b2a915a384aed1870fccf29190e3078bd6e4f0ad04a0cdd6909b029da2cbcbc50181d5c5a2ab4de6c394cd19f7c186ef19e5e9acf10ffad1d99905a8f0c8b305a0a4a2cb0398c3c58501b9d8f0eb018896c1d73df2faf92591e3af13ba89b108ebecff05a78e9901e2afb301dfc1cb0189c4dd2dec9f2cd5ed1bc0f90cc0b70995d30495bd02c08b01a7d566d32d2be10f9f01f5001c028501e7010100000fd102000fb5709d09863ee196b6cab6a320efeda2d7dfbd0ef8d4c9f9abb308fbccacaf9a8502fec48ee588d701ecd391cac2ef01ebb1e0eef0f101e8b5afb7b4f94ef185ee96a54ebba0a4fafb2faa9d8ef3e315c1ded89dad0fe3b4afd1a10795f4f2df8f04a6dfdeb98902a0beabb097018390d9c4b94ed6e8f5ef1a9cf8a7a51a8b8789fb1091d5fbb305b0c7a99105a7eecf99039d9198d701a0000601fe0189db889d3ecca6d325c7b0e513d693bb08f8ced505aee2b301e4f69101e28499018b8b9f2eaeb52cd5ed1be8d312f3c909a2f1049bbf02c3d901a9c766d32b2be10fb543001c01fe01d0010200000fcb02000fbb70a3098620fcd399b9bab30efebd8bc8d4dd08ff8b86f8b2eb02ffd982a890f901edafa0c7a7e101ec8db182f8bf01e98febc2efb74f8fe097e2cb4ed9e5d6a8952fbcd3a7eead15ca8ecca6c30fe9c6b7fa8f0798da99b7c104a8b68fa1a702a1aed191b90183c3df87f74ef5b984e11aa79381cb1a959ae9951097fa84dd05b2d3ac9f05a9f7a197039eb280f90293dbd9e3018a90d5d33ee4d5bd25d6808b13dde7d508fc8c9b05b0eddd01e5cf9f01e2dc97018bc1b12ec0bb2cd5ed1bf3bd12f3c909a6bf049d9102c4d701aa8966d32a2be10fbb0eed0ed50ecb0983038101e701a5694d372321150f0b07050301150fca0102028100310101000100
      (by decide) ⟨934, rfl⟩ (by decide +kernel)
end

theorem fangEightIntervalAt1867component_01_closed : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1867,1,false⟩],1869,4⟩ : Box).ClosedBelow (10 ^ 21) :=
  fangEightIntervalAt1867component_01Block20

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1.H2 := by
  change rawFangClosedBelow [(3, 1, true), (5, 1, true), (7, 1, true), (11, 1, true), (1867, 1, false)] 1869 4 (10 ^ 21)
  exact box_closedBelow_iff_raw.mp fangEightIntervalAt1867component_01_closed
