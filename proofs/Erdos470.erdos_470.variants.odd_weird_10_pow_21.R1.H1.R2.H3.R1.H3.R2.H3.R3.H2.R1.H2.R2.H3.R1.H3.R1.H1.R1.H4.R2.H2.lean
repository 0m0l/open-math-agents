import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H3_R1_H1_R1_H4_R2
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
  private theorem rankEight1155Head1367component_01Block0 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,1,false⟩,⟨1583,1,false⟩],1585,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      11 633 0x2926010101000501c9010101000502e6010101000503fd0101010010059a010ce302000cbd2cbd098603c2cbd2f59f028eadb1dff9018dced0f5a740afb0b5a926cfd09fff0ceff08ad50af0a8be9909b2aaf1b103d08dbfb30390e3d0bb0296bba68501abe1c7875ce98cd72a98bff919a8a6af0da1a6b107a4dc9d03cef399019aa6b301859fbb70cab725c3bd2599af16c28b0a9e8506b6ab03b4d77e000601a301b120851f0cbd06001a01a301e201000501a301df02000cc12cc10986028f8488a3ad018dfc84aaf340c481fc9d26dc8197ab0cf480b2b90af3e6eecd09b5acadc503d1a2a4ef0391e48f97029794c9a901ac98cfd35d86ede32aa683ad19b0b59b0da5c6c507a787a103d087cd019ad7ef0185ca9770eec325cfc12599af16c9a70aa1a906b6ab03b5e3770006019d01c520851e0cc106001a019d01de010005019d01d902000cc72cc70986018ec091bba540e2fca6cb26eecacaad0cfa98ee8f0af984b79b09b9eec7e303d381bd890393a4eda102989abe9f01aceb9cc55db3bfb52abaa8bb19bccbbd0dabf6e307aac7e703d1e69b019ba28901868aa171a4d525e1c72599af16d4910aa69f6b0005019d01b5010006019d01e320851d0cc706001a019d01d8010200000cd702000cc92cc90986018ed6eb968b40eda58a8526f4e386830cfca182810afae3cfb509bbafa5ed03d3cbefe70393e58ccf0298c78ff101ad86e0eb5dc2affb2ac18a9519c0d2f30dae86ed07abdda903d2b0b5019bbae701869fcf71b6db25e7c92599af16d7df0aa7f106b6ab03b7fb01e0a375bd3eed20851d0cc90caf0ad70983038101e701a5694d372321150f0b07050301130cd6010200000107008101a600110101000100
      (by decide) ⟨792, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1367component_01Block1 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,1,true⟩,⟨1579,1,false⟩],1581,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      14 845 0xcf70203000501e001050601e30100050601dd0100050601db020103000606d801190782010caf2cab098607d490a2dcf703bdc1c9fbd9028ba7acb0cf018c82a9c4913fd2c1b69f2697f486f90cdda6d7d30ae0cfe4af09a7e5deeb03caeff6e5038da1f4f90293a9c7a301aaa0e8fd5be397e129dbd0cf1983e3c90d8e95d7079cc5cf03c9d7af0198c7e5018489f96fcc8d2599af258dab16a8e90a92c706b6ab03b0ed0180000501a9013deb2085200caf07001a01a901f5010100000ce702000cbd2cb9098603c1b9f4c0db028dd5f98d9d018da0ea8d83409ac7c08d26c391a6bb0cebdb8ce90aece694bd09b2aaf1b103cef7b1bf0390e3d0bb0295e19dd901abe1c7875ccb89f32a8aed9d19a08eab0d9d81b507a4dc9d03cdddbd0199f4bf01859fbb70cab725c3bd258dab16c28b0a9e8506b6ab03b4d70183000601a301b120851f0cbd06001a01a301e601000501a301e302000cc12cbd0986028eacb3cca1018dce8eeaff40af92b0d126cfbe9d970cefea89dd0af0a3b4c109b5acadc503d08be6eb0391e48f970296baa48d01ac98cfd35ce8e1af2a98aca119a89ac70da1a09907a787a103cef1c1019aa5eb0185ca9770eec325cfc1258dab16c9a70aa1a906b6ab03b5e377000601a301c520851e0cc106001a01a301e201000502c401dd02000cc72cc30986028fae8baae7018e9285f7f940ce82d9b726e281cfa10cf680c58b0af5bfa4c709b9eec7e303d1eab6ed0393a4eda10297bfeddb01aceb9cc55d95a4c92aaccae719b4acf10da7ceaf07aac7e703d0cfc7019aefed01868aa171a4d525e1c7258dab16d4910aa69f71000501a101b501000601a101e320851e0cc706001a01a101dc01020000010700810cdb02000cc92cc50986018ea8d8a6f740d8a891d926e8988acf0cf88883c50af79df4c909bbafa5ed03d2b4d1c30393e58ccf0297ecb0f501ad86e0eb5da490a72ab3aaa919b8b2ff0da9dde107abdda903d199c9019b88c301869fcf71b6db25e7c9258dab16d7df0aa7f106b6ab03b7fb01e0a375bd3eed20851d0cc90cab0ad70983038101e701a5694d372321150f0b07050301130cda010200000cd70201010101100f01570601010110100d0410050cd5020a01020310200d02100e08020206010110050cd3020501d400190101000100
      (by decide) ⟨790, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1367component_01Block2 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,1,true⟩,⟨1571,1,false⟩],1573,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      18 1201 0xd8502080201011814010101010184030203020118160c03050816050d83020300000cff2400050601f10100050601ed0100050601e50201030005079f010101000508bc010101000509d3010101002009e50109010101180b081d131b0216010f010405011213000709b2010d8302000cab2c9f098607ccd99fa7cb03ba91a5c0c50289a3fcf3c3018afabbaa9d3f94e0e4d325f2eda2e50cd0f9e0f70ad69884a309a4e4a2d703c7b2d6e1038ca1b69d02919eb48701a9e9e0b15b8a91ad29b393c318ebbef50d81b9ab079a9acb03c69ba30197b3e10183df9d6fa881258dab24f5a316a1cd0a8fa306b6ab03afe10184000601b301d72085200cab06001901b3010d82010204000703ff01ff02000caf2ca3098607cf94d2eecf03bba0d49b810289f9ffa9e7018ba7c2d8f93fa99ea8b725ff9298a10cd586888b0ad9d383c709a7e5deeb03c8c6abed038da1f4f90291f780db01aaa0e8fd5ba7d5c929c0c9e718f3c5f10d85d5af079cc5cf03c7aec70197e4ed018489f96fcc8d2599af24f5a316a8e90a92c706b6ab03b0ed0183000501a6013deb2085200caf07001a01a601fe01020000000cbd2cb1098603bf96b7d7d3028ca787e7e5018cc59cbcbb3ff0f5d5d526aa93b3b30ce3b191910ae5e1c18509b2aaf1b103cccb95d70390e3d0bb0294ad8d8101abe1c7875c8f84ab29efc7e5198fdea30d94b7bd07a4dc9d03cbb285019990d701859fbb70cab725c3bd24f5a316c28b0a9e8506b6ab03b4d70180000601a601b120851f0cbd06001a01a601ef01010000000cc12cb5098603c0a5e6b28f028cfd8a9e89018cf2a3eb974085b399b926b6b8a8ef0ce7bdb8a50ae99cc0a909b5acadc503cddeeae30391e48f97029585d9d501ac98cfd35cacc8c729fcfe891997e59f0d98d3c107a787a103ccc5a90199c1e30185ca9770eec325cfc124f5a316c9a70aa1a906b6ab03b5e30180000601a701c520851f0cc106001a01a701eb01010000010700810ce502000cc72cbb0986028dfe8defbf018db5eef1a140a48fbf8f26c8efd9890cedcff3830aeeb4ff9f09b9eec7e303cfbcaab50393a4eda102968accd301aceb9cc55cd8eef12a918fbf19a3efd90d9efdc707aac7e703cea29f019a8bb501868aa171a4d525e1c724f5a316d4910aa69f7b000501a301b501000601a301e320851e0cc706001a01a301e401000501a301e302000cc92cbd0986028ea98f8ad1018dccb2c8cf40aeaea18126cf8293e70cefd686cd0af092bef109bbafa5ed03d08694fb0393e58ccf0296b6f2fd01ad86e0eb5ce7d0ff2a97ead119a7f3970da18bc907abdda903ceebf1019aa3fb01869fcf71b6db25e7c924f5a316d7df0aa7f106b6ab03b7fb770005019d013eed20851e0cc907001a019d01e2010005019d01df02000ccd2cc10986018df9b9f7ab40c2ebe4e526dba789a30cf3e2ade10af3cdbe9509beb0e28103d199ea870394e5cbab02978fbfd101adbde9b75d85959b2aa5a0f519affa930da5a7cd07ae88ad03cfff95019ad5870186caab71dae725f3cd24f5a316defb0aab9506b6ab03b98701e0a375bd3f8120851d0ccd0ca30ad70983038101e701a5694d372321150f0b07050301130cde010200000cd9020902011010101007011601010302040810050201b200210101000100
      (by decide) ⟨786, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1367component_01Block3 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,1,false⟩],1573,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1367component_01Block0 (.cons rankEight1155Head1367component_01Block1 (.nil)))
      16 314 0xcf70200050601e90100050601e30100050601dd0100050601db0100052401d7020103001001011329010501e701091015018808022009110701040412050211000b2d01d1020100000ccb0202030201020718180b0a6309080403111c020116010216050221000b01d1010cc12ccf0986018f9cdfcac9418d88c4e72787ebc2f10d82cec0fb0b8092f9f709b5acadc503d5b0fdfd0391e48f970299d0cbcb01ac98cfd35df099992ad5f49719cd92c10db4ccdf07a787a103d494f7019c86fd0185ca9770eec325cfc125c3bd16c9a70aa1a906b6ab03b5e301e0a375bd3ec520851d0cc10cbd0ad70983038101e701a5694d372321150f0b07050301130ccf0101000026010301010101010c0d130401090e01150318181801160000001a02030301010c1c3203010101180b0d16031201c600200101000100
      (by decide) ⟨786, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1367component_01Block4 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,1,true⟩,⟨1567,1,true⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      19 1300 0xd9102000ca32c93098607c5a784d2bf03b6e399b1910287a1f5d0d70189f3a59e893ed7a899a725cdfec2b10cc4d4ebbb0acbe786b7099ee1aaaf03c3f7d7bd038aa0b8e5028f94ce8b01a8fbcf995ab1c4d9298af0d718d3aa810cf4e59f0795c4c303c2e1b70196a0bd018389e56edfe924f5a324e99f1693950a88db06b6ab03adc90184000601ac01af2085200ca306001a01ac019001020000000cab2c9b098607ca9c9e95e703b98199ace90288cdc2b4bf018acd96cca13f8095f48f25e6c0ac890ccceae4830ad2dae49f09a4e4a2d703c69ea1b5038ca1b69d0290c5add301a9e9e0b15aecb9f129a5d4bf18e3b2d90cfd9ac7079a9acb03c5879f019782b50183df9d6fa881258dab24e99f16a1cd0a8fa306b6ab03afe10186000601d601d72085200cab06001a01d6018701010000340c18020103010301220a1e0c0000002417010e3403020117012004080202011026000a0898010caf2c9f098607ccd6eaf7bb03ba9099aad50289a3a8e6b3018afa8fa3ad3f94cce1c325f2e1a0f50cd0f5e0a70ad694d39309a7e5deeb03c7b1c6b1038da1f4f902919dddb701aaa0e8fd5b89f4bd29b386b318ebb7850d81b59b079cc5cf03c69a930197b3b1018489f96fcc8d2599af24e99f16a8e90a92c706b6ab03b0ed0180000501a6013deb2085200caf07001901a6010d8302000601a601bd2cad098603be84d9a38f028bcfcf9589018c97b5d4973fdc8ce0b9269dd4b9ef0cdf9c93a50ae29f97a909b2aaf1b103cbb587e30390e3d0bb0293d384d501abe1c7875bf181c729e1f5891987c69f0d9092c107a4dc9d03ca9ca90198dee301859fbb70cab725c3bd24e99f16c28b0a9e8506b6ab03b4d779000601a601b120851f0cbd06001a01a601f301000601a601c12cb1098603bf93d9a0fb028ca5b5c6fd018cc4aeaba33ff0c3cded26a9f5aedb0ce3a78fc90ae5d9869d09b5acadc503ccc8acdf0391e48f970294abb4b901ac98cfd35c8ebc9329efa6fd198fcacb0d94ad9507a787a103cbaf9d01998fdf0185ca9770eec325cfc124e99f16c9a70aa1a906b6ab03b5e379000601a601c520851f0cc106001a01a601ef01000601a601c72cb7098603c0ea999ddd028da68f91eb018d87e3adf5408f95f1fb26bca6ddfd0ce9b7c9ff0aeaefeccb09b9eec7e303cea5a4990393a4eda10295affc8f01aceb9cc55cbad4852a83b1eb199bd18d0d9ad59307aac7e703cd8bcb0199d99901868aa171a4d525e1c724e99f16d4910aa69f73000501a001b501000601a001e320851f0cc706001a01a001e901000601a001c92cb90986028dd182aae5018d9e9fd9bb4099b1a8d526c2b798b30cebbd88910aeccce48509bbafa5ed03ceeef6d70393e58ccf0295dc948101ad86e0eb5cc9b1ab2a8a8ae5199fd3a30d9ce2bd07abdda903cdd5850199f1d701869fcf71b6db25e7c924e99f16d7df0aa7f106b6ab03b7fb73000501a0013eed20851e0cc907001a01a001e701010000000ccd2cbd0986028ea6e8dcd9018dcb98b0c740ade8968926ced88d9f0cefc884b50af086d2f909beb0e28103d0829bd30394e5cbab0296b4c3e501adbde9b75ce6ebf72a97bcd919a7d7cf0da0fd9107ae88ad03cee7f9019aa2d30186caab71dae725f3cd24e99f16defb0aab9506b6ab03b98701e0a375bd3f8120851e0ccd0c9f0ad70983038101e701a5694d372321150f0b07050301130ce3010100000cdd020e01110e021b010101011c0203090202030112050cdb0203101010070801090402100901080e050400000107008101d600210101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1367component_01Block5 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,2,false⟩,⟨1567,1,false⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      20 101 0xd93020005060189020100000d85020502040101022b196730260307010e050200000cf51d00050601f10100050601eb0100050601e90100050601e50100050601df020100000cdd0210011f2d030d04072801140a01010e050cdb02031c00250101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1367component_01Block6 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,1,false⟩,⟨1567,1,false⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1367component_01Block5 (.cons rankEight1155Head1367component_01Block4 (.nil)))
      21 82 0xd91020005060189020100000d8502010118111c030c0201020202020a0e0113021b0114050200000cf52300050601f10100050601eb0100050601e90100050601e5020100000cdf02010900270101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1367component_01Block7 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,1,true⟩,⟨1559,1,true⟩],1561,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      24 1731 0xd9f02000c9f2c8709860a9aa2cca6e707bdf79eadc303b3b699b7cd0285a0c2bafb0188ecbb98e53e9a83d18b25a99be3ed0cb8b3f6cf0ac1b9b9db099bdfee9b03c0bde8c903899ffa89028d8bbedf01a8c4c6cd59d994f528e2dafb18bb9cfd0ce895a3079399bf03bfa8db01958dc90182df896ebbdd24e99f24d197168bf90a85b706b6ab03acbd018a000601b2019b2085210c9f06001a01b2019e01000609be01a32c8b09860a9dcdb3f4cb07c0b09dc4b703b4c4bbfc990285f5f0e48f01899996c0d13eaead91df25b5b4d7b90cbcbc9d930ac4f187ef099ee1aaaf03c1d0ada5038aa0b8e5028de3b4e301a8fbcf9959f6bca128f0848f18c39c890cecad970795c4c303c0baef0195bea5018389e56edfe924f5a324d1971693950a88db06b6ab03adc90185000601af01af2085210ca306001a01af0199010100000d9102000cab2c93098607c5a29bf29f03b6e18185b10287a0cdb6b70189f2cd90a93ed780938725cde6bed10cc4ccea9b0acbe0a49709a4e4a2d703c3f5b6dd038ca1b69d028f93a0eb01a9e9e0b15ab18af9298ad6b718d39aa10cf4dcff079a9acb03c2df9701969fdd0183df9d6fa881258dab24d19716a1cd0a8fa306b6ab03afe10189000601af01d72085200cab06001a01af0190010200000d8d02000caf2c97098607c7db9b899303b7efa3c9fd0287f5fbdfcb018a9fa8b8953eeba9d3db25d9ffb29d0cc8d590df0acf97f2ab09a7e5deeb03c587fbb9038da1f4f9028feb96ef01aaa0e8fd5aceb2a52997ffcb18db99ad0cf8f4f3079cc5cf03c3f1ab0196d0b9018489f96fcc8d2599af24d19716a8e90a92c706b6ab03b0ed0189000501af013deb2085200caf07001901af010d8c02000502dc01fd02000cbd2ca5098607d0a2d899a903bbe19cba87028aa0ddefd1018bbbe883cf3fb2baf6812684d6c6e70cd6f297cd0adb9ac3f109b2aaf1b103c988ebfb0390e3d0bb02929ef3fd01abe1c7875bb4fbff29c6cfd118f796970d87c8c907a4dc9d03c7f0f10197fafb01859fbb70cab725c3bd24d19716c28b0a9e8506b6ab03b4d70183000601ad01b12085200cbd06001a01ad01fc01020000010700810cf902000cc12ca9098603bcefbefed3028af68c98e5018be8c3abbb3fc6e4b6d52690efbab30cdafabe910aded2928509b5acadc503ca9bb0d70391e48f970292f6ea8101ac98cfd35bd2a3ab29d3f8e518ff95a30d8be0bd07a787a103c983850198abd70185ca9770eec325cfc124d19716c9a70aa1a906b6ab03b5e30187000601a901c520851f0cc106001a01a901f801000501a901f302000cc72caf098603bec4f2e5c5028bf691d6c3018cabcca79d3fe5a2d7d326a394e7e50ce186f7f70ae3e5c7a309b9eec7e303cbf797e10393a4eda10293fadb8701aceb9cc55bfe9ead29e7f6c3198b93f50d9284ab07aac7e703cadea30198f4e101868aa171a4d525e1c724d19716d4910aa69f77000501a901b501000601a901e320851f0cc706001a01a901f2010200000cf102000cc92cb1098603bf8c8487eb028ca0e8eb8d018cc1f9fb933fefb7b7fd26a9a1a1cb0ce38b8b990ae5c1aead09bbafa5ed03ccc0ba8f0393e58ccf0294a6d68901ad86e0eb5c8cf28329eecb8d198f93bb0d9490a507abdda903cba7ad01998d8f01869fcf71b6db25e7c924d19716d7df0aa7f106b6ab03b7fb0183000501a0013eed20851f0cc907001a01a001f001020000000ccd2cb50986028cf69794a1018ceed5a2ff4083e0f8d126b5ba95970ce793b1dd0ae8f8fcc109beb0e28103cdd2feeb0394e5cbab0294fecc8d01adbde9b75caa99af29fbf4a1199792c70d98a89907ae88ad03ccb9c10199bdeb0186caab71dae725f3cd24d19716defb0aab9506b6ab03b9877a000601ce018120851e0ccd06001a01ce01eb010100000e01020800060101011809093102181b0c02010406160000001a01010302025c05170612010c0a02011022000a02bb010cd32cbb0986018db1de9ee140a29f99cf26c7dfc2c90ced9febc30aee8cb1df09c2f2fc9f03cfaee5f50396a6a9b5029682bd9301ae90b6a95cd694b12a8ff1ff19a391990d9ecc8707b1c8f303ce94df019a86f501878ab57290f92685d324d19716e9e50ab08b06b6ab03bad96e0006019a019f20851d0cd306001a019a01e5010005019a010cd52cbd0986018dc88bf2d740acb3f9f926cdebfcaf0cefa3fee50aefe898e909c4b3daa903cff888a30396e6c8e30296aeb89501aeabfacf5ce4e8872a96c6c919a790df0da0d88107b2deb503cedde9019a9fa301879fe372a2ff268bd524d19716edb30ab1dd06b6ab03bb9f01e0a375bd3fa920851d0cd50c970ad70983038101e701a5694d372321150f0b07050301130ce30101019700290101000100
      (by decide) ⟨780, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1367component_01Block8 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,1,true⟩,⟨1559,1,false⟩],1561,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1367component_01Block7 (.nil))
      23 88 0xd9f02000506019b010005060191020100000d8d0700050601fd0100050601f90100050601f30100050601f10100050601ed020100000ce702230d044201021b1508030a0102040e050200000ce502011f002b0101000100
      (by decide) ⟨780, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1367component_01Block9 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,1,false⟩,⟨1559,1,false⟩],1561,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1367component_01Block8 (.nil))
      23 93 0xda102000506019b010005060193020100000d8d0700050601ff0100050601f90100050601f30100050601f10100050601ed020100000ce7021107071115030185040501011818090c01010212050200000ce5020124002b0101000100
      (by decide) ⟨780, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1367component_01Block10 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,1,true⟩,⟨1553,1,true⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      24 1983 0xc972bf909860a8ecce1d6c907b5afe19dad03afc4a0c7c30282f5e0aaf50187cffbcdab3dd2f2aee524fec4cfa30caa96efe10ab5b6e8950995dcf5f303bcbcf88703879efcd1028ad7e1d101a7d6b5b558f2cb9b28b48af5189fa0930cd9c1cd078ec3b703bba9950193e387018289d16df3c524d19724bf9115fdc109feef06b6ab03aaa50187000501b2013cf32085210c9707001a01b201af01000604b1019f2c8109860a959f8cb0c107ba9fab9b8503b1dfd9baeb02849fe8f08d0188a98696933dfbb1acfd2596eab4cb0cb2a3bc990abca2d3ad099bdfee9b03bee0f18f03899ffa89028c86f78901a8c4c6cd59acfd8328ced08d18af96bb0ce1eda5079399bf03bdccad0194c48f0182df896ebbdd24e99f24bf91168bf90a85b706b6ab03acbd0185000601d3019b2085210c9f06001a01d301a5010100001b0201151a01180809020203300f020215000604a5011601000704c3010da102000ca32c8509860a98c8a1ddbd07bcd79099f103b2edb5f4bf0284f4ed92d90188d5cbbac73e8fd0ec8925a2fda79f0cb6a9e2b50abfd8c8f9099ee1aaaf03bff2edd3038aa0b8e5028cdec1e501a8fbcf9959ca95f728dbf2d918b791cf0ce683910795c4c303beddf90194f4d3018389e56edfe924f5a324bf911693950a88db06b6ab03adc9018a000601ac01af2085210ca306001a01ac01a001020000000cab2c8d098607c1c6da97c903b588eee7e702869ef5d7f10189aed683af3eb88feaa125bba38cc70cbeb6aeed0ac6c4b49109a4e4a2d703c296e6db038ca1b69d028e8dd79d01a9e9e0b15a84c7df28f6b7f118c787f70ceeaee9079a9acb03c181910195d5db0183df9d6fa881258dab24bf9116a1cd0a8fa306b6ab03afe10186000601ac01d72085200cab06001a01ac019701010000000caf2c91098607c3febf96b503b696cba1bb0286f3f9fabd0189db9ba7e33eccafa9ad25c7b5ff9b0cc2bcd5890ac9faa9dd09a7e5deeb03c3a8e39f038da1f4f9028ee5a1f901aaa0e8fd5aa1e0d32983dabd18cf838b0cf2c4d5079cc5cf03c292dd0196869f018489f96fcc8d2599af24bf9116a8e90a92c706b6ab03b0ed0186000501e4013deb2085200caf07001a01e4019301000503be010202020323250903050900060101011817010f04020101021a000000060201020217171b1402072605150202101f000b01da01bd2c9f098607ccc1e0d2af03ba86ceeba102899dc8f3c7018af78de7993f939dc69725f1f890c10cd0d2daeb0ad5f785a709b2aaf1b103c7a7d78d0390e3d0bb029197e7bb01abe1c7875b87f7e929b293c718eaf2910d81918f07a4dc9d03c690a70197b08d01859fbb70cab725c3bd24bf9116c28b0a9e8506b6ab03b4d77f000601da01b12085200cbd06001901da010d830101000003012224110104030101171603050a040501120000000102180101131c140401063d05010e2b000a07f6010cc12ca3098607cef9c5d19b03bb94aba4f50289f2cd9693018ba3d38bcd3fa7bd85a325fe8b83950cd4d981870ad9acfaf309b5acadc503c8b9d3d10391e48f970291efb29701ac98cfd35ba590dd29bfb69318f2eda50d85a6fb07a787a103c7a1f30197e0d10185ca9770eec325cfc124bf9116c9a70aa1a906b6ab03b5e30180000601ad01c52085200cc106001a01ad01ff010103000606bd010cf902000cc72ca9098603bce8f5fbb3028af293ca85018be6bb829b3fc5eca3f52690a7af930cdae2bab10adebdeba509b9eec7e303ca94ceb70393a4eda10292f2e2a101aceb9cc55bd0f68b29d3aa8518fee6830d8bc7dd07aac7e703c8fca50198a9b701868aa171a4d525e1c724bf9116d4910aa69f78000501a901b501000601a901e320851f0cc706001a01a901f801000501a901f702000cc92cab098603bdafe4989d028b9cd5dbab018bfcddd4b53fcffc83bb2696b0e8bd0cdce5cdbf0ae098e68b09bbafa5ed03caddccd90393e58ccf02939ec7cf01ad86e0eb5bdfc2c529d9fbab1982e3cd0d8dd2d307abdda903c9c58b0198c1d901869fcf71b6db25e7c924bf9116d7df0aa7f106b6ab03b7fb7d000501a9013eed20851f0cc907001a01a901f601000501a901f302000ccd2caf098603bebdc0d1f1028bf1d9fdf7018ca9a2f8e93fe49bc2c726a2c3db910ce0ebf3db0ae3cedbd709beb0e28103cbefc99d0394e5cbab0293f692ab01adbde9b75bfcdbb929e79df7198adee10d91e8bf07ae88ad03cad6d70198f29d0186caab71dae725f3cd24bf9116defb0aab9506b6ab03b9877d0006019f018120851f0ccd06001a019f01f2010005019f01ed02000cd32cb50986028cf1a0b1e9018cec8aefb74082cae19926b4e0878f0ce6f5ad850ae8dfcc8909c2f2fc9f03cdcac4830396a6a9b50294f9c2b53d0006019f01a1a1f129fb91e91694dad90bcdf2c705ffa78f130006019f01bb837290f92685d324bf9116e9e50ab08b06b6ab03bad9170006019f019f20851d0cd306001a019f01ec010200000ceb02000cd52cb70986028d9be2c38f018d82adc1d1408cdac0df26bae9c0b90ce8f8c0930aeabac6ef09c4b3daa903ce93c2a50396e6c8e30295a5a7e301a783e8c351ae8ec72a81e38f16989b9f0bcfddc10680a0b90384dcd50199d3a572a2ff268bd524bf9116edb30ab1dd06b6ab03bb9f01e0a375bd3fa920851d0cd50c910ad70983038101e701a5694d372321150f0b07050301130cea010200000107008101a8002b0101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1367component_01Block11 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,1,true⟩,⟨1553,1,false⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1367component_01Block10 (.nil))
      25 152 0xdb10200050601a70100051d01a3020a0201021b0b237a2f0c06080c050da1020300000d99180005060195020100000d850247011815032a0e00050101010f08011d07060102030116050200000d81020302050101150318181302031c0d0614020412050200000cfb020c3d031f0a070a0f08050cf9020300000cf73f00050601f30100050601ed020100000ceb020109002f0101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1367component_01Block12 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,1,false⟩,⟨1553,1,false⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1367component_01Block11 (.nil))
      25 154 0xdb10200050601a70100051d01a3020f0a071701450205220a18010c050da1020300000d99180005060195020100000d8502060203301812010201022504070904040501010114050200000d81021502030f49201d030801050101010e050200000cfb02131f2a050e04010102031c120101180110050cf9020300000cf95400050601f50100050601ed020100000ceb020109002f0101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1367component_01Block13 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,1,true⟩,⟨1549,1,true⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      28 2245 0xf04010201012f0118080b042a041101040201010101160000001403010130180a090102012e02150203102b000b0a9001912bef09860a86a5eca69307afa4a4e09f03ace1f9b7b10281a195d4b70186e0ceb2a93da0a3d18724e095b0d10ca087909b0aacf0829709919adbd503b9d080dd0385de9ec70288fce6eb01a783e8c358a9ccf92892f4b7188baca10ccf8aff078b82f103b8bd970192e9dd0181c9c76dbdb324bf9124b38d15f2d709f9f906b6ab03a8d30185000601b501d52085210c9106001a01b501bb01000506fb01b502000c972bf509860a8ba1fa88e507b2f6e286b903aeb5fe82f70282a0b281e10187a3a0a5bf3dbec8ee9124f2abdbd70ca68ec99d0ab1ff9a810995dcf5f303bbaab3ab03879efcd10289ffebcd01a7d6b5b558d5a3ef28a6e1e11897a1870cd5a9d9078ec3b703ba97810193b2ab018289d16df3c524d19724b38d15fdc109feef06b6ab03aaa50189000501b5013cf32085210c9707001a01b501b401000506f501ab02000c9f2bfd09860a91f28cb6fd07b7e4deb9b103b0d0d9bcff0283ca82be990187fc8dbf873de6fabfc9258ac9bfdf0cae98bff50ab8e8e4b9099bdfee9b03bdcdcc9303899ffa89028baec7a501a8c4c6cd598fc2b728c19e9918a7928f0cddd2d1079399bf03bcb9b9019493930182df896ebbdd24e99f24b38d168bf90a85b706b6ab03acbd0189000601b2019b2085210c9f06001a01b201aa01000602e501a32c8109860a959a95ce8907ba9bdcd2ed03b1de879a8302849eeadcb50188a8c48beb3dfb93a8a52596d8b1e30cb29dbba10abc9dc9d5099ee1aaaf03bedf98c7038aa0b8e5028c85f59101a8fbcf9959acd1db28cebcb518af8ad30ce1e78d0795c4c303bdcad50194c3c7018389e56edfe924f5a324b38d1693950a88db06b6ab03adc90185000601b301af2085210ca306001a01b301a501010000010700810d9d02000cab2c89098607bf89d985e503b3f8e2d48b0285c8bb98ed018981b1a5b33ea3c4f9dd25aef695eb0cbaa7b1f90ac387948d09a4e4a2d703c182b1af038ca1b69d028db4d0e901a9e9e0b159e6f0a328e8f8ed18befbdb0cea9085079a9acb03bfed8d0195a4af0183df9d6fa881258dab24b38d16a1cd0a8fa306b6ab03afe1018d000601ac01d72085200cab06001a01ac019c0100050c84010caf2c8d098607c1c0d79fa103b58690b18f02869da3b7890189ade7f2973eb7dde2b925bb8587ef0cbeacada50ac6bbf9a909a7e5deeb03c293fde3038da1f4f9028e8bfed501aaa0e8fd5a83ffc728f6978918c6f49f0ceea4c1079cc5cf03c0fea90195d4e3018489f96fcc8d2599af24b38d16a8e90a92c706b6ab03b0ed0180000501af013deb2085200caf07001a01af0197010100000d8902000cbd2c9b098607ca8190f8b303b8f4f0b6dd0288c690a0eb018ac9a6fef53efeb4d0fb25e5b996fd0cccbddcff0ad2b4dbcb09b2aaf1b103c691c9990390e3d0bb0290bddf8f01abe1c7875ae9f58529a4c0eb18e2da8d0cfcec9307a4dc9d03c4facb0196fe9901859fbb70cab725c3bd24b38d16c28b0a9e8506b6ab03b4d70189000601e001b12085200cbd06001a01e00188010200000d17010e09010c09333f0404011815030d0404041400000005010201010118013b086419480d060302011230000a08fc010cc12c9f098607ccb88f91ef03ba829e93e102899af8bf87018af5ddcbd93f92cdb9d725f1c889810cd0c2d8ab0ad5e9c0e709b5acadc503c7a395cd0391e48f970291958cfb01ac98cfd35b8784a929b1df8718ead2d10d8180cf07a787a103c68be70197aecd0185ca9770eec325cfc124b38d16c9a70aa1a906b6ab03b5e30180000601a601c52085200cc106001901a6010d8302000601a601c72ca5098603bbd6a2dfa7028a9a94ecb1018bb8afbeef3fb0f2d6e12683deb4870cd6ca91ad0adaf8d8d109b9eec7e303c8fdc89b0393a4eda102929891dd01aceb9cc55bb2db9f29c5ccb118f6c7b70d879fa907aac7e703c7e5d10197f79b01868aa171a4d525e1c724b38d16d4910aa69f73000501a601b501000601a601e320851f0cc706001a01a601fd01000601a601c92ca7098603bc9cf9cde9028ac4c8fbbf018bcecae5a13fbaff8b8f2689e5ed890cd8cccf830adcd38b9f09bbafa5ed03c9c6aeb50393e58ccf0292c3e8d301ad86e0eb5bc1a2f129cc9bbf18fac3d90d89a9c707abdda903c8ae9f01988fb501869fcf71b6db25e7c924b38d16d7df0aa7f106b6ab03b7fb79000501a6013eed20851f0cc907001a01a601fb01010000000ccd2cab098603bdaaa7aaed028b99b199db018bfb81b2853fcf97f3eb2695f4df8d0cdcd1caaf0ae087f0bb09beb0e28103cad7fae90394e5cbab02939b96bf01adbde9b75bdeb29529d9b9db1982bc9d0d8dbe8307ae88ad03c9bfbb0198bfe90186caab71dae725f3cd24b38d16defb0aab9506b6ab03b98701800006019f018120851f0ccd06001a019f01f7010100000cf102000cd32cb10986028c98cdc785018cbdd3a59b3fedbd90f526a88b8a930ce2d983b10ae59788a509c2f2fc9f03ccb2adb70396a6a9b502949e9ba1430006019f01a1a1f129eda7851694dad90bcdf2c705fdaa93130006019f0188b77290f92685d324b38d16e9e50ab08b06b6ab03bad9170006019f019f20851d0cd306001a019f01f0010005019f01ef02000cd52cb30986028cc381d693018cd3eecbcd3ff7c9c5a326ae92c3950ce4dbc1870ae6f1baf309c4b3daa903ccfb93d10396e6c8e30294c9f2973d0006019901ae8ec729f3f69316989b9f0bcfddc105fea395130006019901a0d172a2ff268bd524b38d16edb30ab1dd06b6ab03bb9f170006019901a920851d0cd506001a019901ee010200000ce902000cdb2cb90986018d96c0bee34095eee2ad26c0a8ee9b0ceae2fa890aec80d2dd09c8f5f4c703ced5c69f0398a7a6ed0295ccf6f901a6ccdff751d4d4c92a87e3bd16a2dcf10bd59eaf06818e9b0383dcc10199e99f72d991269ddb24b38d16f89d0ab6d306b6ab03bcf101e0a375bd3fc720851c0cdb0c8d0ad70983038101e701a5694d372321150f0b07050301130ce80102019c00350101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1367component_01Block14 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,1,true⟩,⟨1549,1,false⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1367component_01Block13 (.nil))
      29 122 0xdbd021002010302191811150306181602190110050200000db51a00050601ab0100050601a701000506019d010005060199010005060189020100000d850206070d3a1a0c0f08190c010c0c050200000cff1b00050601fd0100050601f90100050601f10100050601ef020100000ce902010900370101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1367component_01Block15 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,1,false⟩,⟨1549,1,false⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1367component_01Block14 (.nil))
      29 134 0xdbd02160118073b010401011205011d0c050310050200000db51a00050601ab0100050601a701000506019d010005060199010005060189020100000d8502150402021b15031f090302010101390202041a00070101011a050200000cff0800050601fd0100050601f90100050601f30100050601f1020100000ceb02010900370101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1367component_01Block16 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,1,true⟩,⟨1543,1,true⟩],1553,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      27 2285 0xdc302000c912be909860a81a88ca2d907abd0cda1fd03ab8daee0f30280a1cfa0c501869de6bbdb3d81f4b2b524cdf984d30c99fdd6f10aa7df91e509919adbd503b7f585f70385de9ec70287f9b6e101a783e8c357fde7cb27ff80c517ffb3c30cc8ea9d078b82f103b6e2e50192a0f70181c9c76dbdb324bf9124a18715f2d709f9f906b6ab03a8d3018a000601e001d52085210c9106001a01e001c20102000004030101151611020a0e01040232011910000000090c0405030c094502250c0c07010203102a000b039601972bef09860a86a1ded48f07afa1a3a48b03ace0ca9c850281a0acc4830186e097a9dd3da08acd9324e086aea50ca0828fb70aacebe4e30995dcf5f303b9cecca103879efcd10288fbfac701a7d6b5b558a9a8ed2892e483188ba2b50ccf85eb078ec3b703b8bbe30192e9a1018289d16df3c524d19724a18715fdc109feef06b6ab03aaa50185000501b2013cf32085210c9707001a01b201bb01000604f2019f2bf709860a8ceeccc0d707b48ceba6f303aefa99c09d0282c9a8f3ab0187b8d8bcb53dc8a89bbb24f89890bd0ca88885bf0ab3d1fe8b099bdfee9b03bbf0d4d903899ffa89028aa9ffcf01a8c4c6cd58e3aac528ad93ab189b8bcd0cd7aad3079399bf03badd8b0193c9d90182df896ebbdd24e99f24a187168bf90a85b706b6ab03acbd0185000601e4019b2085210c9f06001a01e401b101010000102c02020414160119180c05010301010101120000001e18172a01020101010b0e16020c05030203122e000b01dc01a32bfb09860a909583b6fb07b6c2cfa8a703b0878192a902839de78aff0187e4f985e13ddcb782cf2584a181c90cac8b80c30ab7858adf099ee1aaaf03bd81d8f5038aa0b8e5028b81829301a8fbcf995980abb128baaaff18a380990cdbbd870795c4c303bbeddf0193f9f5018389e56edfe924f5a324a1871693950a88db06b6ab03adc90185000601dc01af2085210ca306001a01dc01ad0101000004570405020117100408100201030e000000080201030b0f44021a10030518010e26000a0da0010cab2c8309860a96e1f1a3c307bbae97ab8f03b2a0d0b6c10284c6e3baa70188bdba98b93e84d4d0f7259cb2e3e10cb490f6cb0abdeba48709a4e4a2d703bfa3e1ad038ca1b69d028caf879b01a9e9e0b159baad8928d4daa718b2e9b10ce3e1ef079a9acb03be8f870194daad0183df9d6fa881258dab24a18716a1cd0a8fa306b6ab03afe10186000601ac01d72085210cab06001a01ac01a301000601ac01af2c87098607bde3fbacc303b3adb888cd02859ba1d1fb0188e9dae1e53e98e3b88b25a8bbd4ed0cb893f1cf0ac19eb0db09a7e5deeb03c0b4e5c9038da1f4f9028d8689df01aaa0e8fd59d7adf528e1f1fb18baddfd0ce7f4a3079cc5cf03bf9fdb01958ac9018489f96fcc8d2599af24a18716a8e90a92c706b6ab03b0ed7f000501ac013deb2085200caf07001a01ac019f01000606e101bd2c95098607c6a099b1b903b79aa2e7f70287c2fba4e1018a84cce2bf3edf97a19125d2dae0d70cc69ea09d0acd919d8109b2aaf1b103c4b0b4ab0390e3d0bb028fb6d2cd01abe1c7875abcf0ef299084e118d6b6870cf6b4d907a4dc9d03c39a810196b3ab01859fbb70cab725c3bd24a18716c28b0a9e8506b6ab03b4d77f000601af01b12085200cbd06001a01af018f010100000d8b02000cc12c99098607c8d5fdb2ed03b8a78aba83028897b9bcb5018ab0edabeb3ef3a688a525dee3d1e30ccaa19ba10ad0c4a9d509b5acadc503c5c1b8c70391e48f9702908dd59101ac98cfd35ad9f1db299d9cb518deaad30cfac78d07a787a103c4aad50196e3c70185ca9770eec325cfc124a18716c9a70aa1a906b6ab03b5e30189000601b301c52085200cc106001a01b3018a01000901b3018502000cc72c9f098607cca6d3b4fb03b9faa5f59502899696dff3018af39e99ed3f91bca38325f0f0fbb50cd0a5d3e70ad5d0fcd309b9eec7e303c79afef10393a4eda102919098f701aceb9cc55b85b2fd29b0fff318ea99c50d80e2db07aac7e703c683d30197abf101868aa171a4d525e1c724a18716d4910aa69f7d000501ad01b501000601ad01e32085200cc706001a01ad018401000801ad010d8302000cc92ca1098603bac0d9de9b0289c0b5ebdd018b89aebec33f9bc3d6cd25f6f5b3fb0cd2a791a90ad7aac2fd09bbafa5ed03c7e3c0ff0393e58ccf0291bbda9901ad86e0eb5b93f3b329b7cbdd18ee93eb0d82ebf507abdda903c6cbfd0197c3ff01869fcf71b6db25e7c924a18716d7df0aa7f106b6ab03b7fb7e000501a6013eed20851f0cc907001901a6010d820102000001070081000ccd2ca5098603bbcdc1b0a7028a94f483b1018bb5cf87ef3fafd2bde12682fea5870cd6aa8cad0adaddcfd109beb0e28103c8f4c59b0394e5cbab029292dcdd4b000501a20150fadbef29c4e3b1168a99870bc8b1d905f7c58714000501a20197f49b71dae725f3cd24a18716defb0aab9506b6ab03b98718000601a2018120851e0ccd06001a01a201fd01000601a201d32cab098603bda0dcebb9028b93d1a6ef018bf7fff5f13fcde8d8bf26958bced90cdcaec4f30adfeaa2cf09c2f2fc9f03cace8bc50396a6a9b5029395a0c33f0006019c01a1a1f129d8c6ef1694dad90bcdf2c705faaed9130006019c01bcc57290f92685d324a18716e9e50ab08b06b6ab03bad9170006019c019f20851e0cd306001a019c01f7010006019c01d52cad0986028bbdf0b2d9018c8e909ac73fd7f08c89269b90879f0cdeb082b50ae1c3e8f909c4b3daa903cb96cdd30396e6c8e30293c0e1e5390006019c01ae8ec729df92d916989b9f0bcfddc105fba79f130005019c0198d4d372a2ff268bd524a18716edb30ab1dd06b6ab03bb9f180006019c01a920851d0cd506001a019c01f5010005019c010cdb2cb30986028cbccdd697018cd0c188c93ff686a6e726ad9db0f10ce4b4bafb0ae6d0bbf709c8f5f4c703ccf093fd0398a7a6ed0294c3a5cb01a5fa938551d4d4c929f2f69716a2dcf10bd59eaf05fe90f103829ca301999cfd72d991269ddb24a18716f89d0ab6d306b6ab03bcf101e0a375bd3fc720851d0cdb0c870ad70983038101e701a5694d372321150f0b07050301130cef0101019900330101000100
      (by decide) ⟨776, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1367component_01Block17 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,1,true⟩,⟨1543,1,false⟩],1545,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1367component_01Block16 (.nil))
      31 341 0xdc90200050601c50100051c01bd0209021f30171207100104010217020e1100052401b30100053e01af021b060201181719120a00050101010625020312010204160a00051a01a5022103150f0c18110414071d0706010202010112050200000da11b000506019101000506018d010005060185020100000d830700050601ff0100050601f90100050601f7020100000cf1020109003101010a01b9010c8d2be5098609fe81d5acb507a99ae9a0c903aa80c78ee701ffcd9188f10185f1c5f2af3cede5cba124c1f093c70c95fadbed0aa4ac8591098e999fc103b6e481db0384dddfeb0287a2b49d01a6ccdff757e0e6df27f1e8f117f7bef70cc4d7e90788d7ed03b5d2910191f0db01819eeb6d99a724b38d24a18715ebbb09f6d506b6ab03a7c701e0a375bd3cc12085210c8d0c870ad70983038101e701a5694d372321150f0b07050301130dc7010101af00090101000100
      (by decide) ⟨772, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1367component_01Block18 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,1,false⟩,⟨1543,1,false⟩],1545,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1367component_01Block17 (.nil))
      31 165 0xdc90200050601c50100052201bd02080d020112061008181106010d0b1107090c0301141700052401b30100054201af02110405010e3b110104010117011701060704020202021800061e01a5021906010a0d0118180e0501010101011008210404070116050200000da11f000506019101000506018d010005060185020100000d830700050601ff0100050601f90100050601f7020100000cf1020109003b0101000100
      (by decide) ⟨772, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1367component_01Block19 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,1,true⟩,⟨1531,1,true⟩],1571,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      22 1926 0xe04061503181701110411071b0d0b0f0005058d0101014906060602010101141802020d01080201011415000b039501a32bef09860a868adf88df07af90b4d39b03acd8f582f502819bdfe8930186dde2f9cd3d9efeb7a324dfb2a1950c9fe68b870aacd48cf3099ee1aaaf03b9c6d9d1038aa0b8e50288f79c9701a8fbcf9958a7dedd28928893188aeba50ccee8fb0795c4c303b8b3f30192e6d1018389e56edfe924f5a323fcfb1693950a88db06b6ab03adc90185000601b501af2085210ca306001a01b501bb010005069b01b302000cab2bf709860a8cd183f28707b3f793f5e303aef0abfbad0282c3b3fd9b0187b5cbfec53dc6f3ffab24f7abffcd0ca7e3ffef0ab3b3c3fb09a4e4a2d703bbe6c1a9038ca1b69d028aa3f3ff01a9e9e0b158e1a6d528ac9d9b189ac4dd0cd785c3079a9acb03bad2fb0193c6a90183df9d6fa881258dab23fcfb16a1cd0a8fa306b6ab03afe10189000601e001d72085210cab06001a01e001b2010200001a01010119171e0d0103010122150b04010212000000021a18111b02010112140a0216010e2a000b01e001af2bfb09860a8ff496a6db07b6aac3c78703affc87b7c90283979e87df0187e1c0c1813ddaeee3af2583a8eee90cabe2faa30ab6e39fbf09a7e5deeb03bcf6b595038da1f4f9028afa9ff301aaa0e8fd58fe8ad128b9a7df18a2b1b90cdb93e7079cc5cf03bbe2bf0193f695018489f96fcc8d2599af23fcfb16a8e90a92c706b6ab03b0ed0185000501da013deb2085210caf07001a01da01ad01010000041b150315036c0207330704010702041016000508e5010316040e22130301013016010101100f000b078f01bd2c89098607bedeaaa3c503b3e587caab0285bcd1accd0188fb98a9d33ea0dcc1bd25ad9df48b0cb9dfa6d90ac2ca9fed09b2aaf1b103c0ee8acf0390e3d0bb028da8b9c901abe1c78759e2e8c328e78ccd18bdedfb0ce9c5e507a4dc9d03bfd8ed01959dcf01859fbb70cab725c3bd23fcfb16c28b0a9e8506b6ab03b4d77f000601ac01b12085200cbd06001a01ac019d01000608e101c12c8d098607c191d9f4e903b4f0e386c7028690bbb7910189a78cec8f3eb4d7a5c125b99ae3a70cbddea18d0ac5f9fbb109b5acadc503c1fdfebb0391e48f97028dfee5bd01ac98cfd359ffccbf28f4979118c5dad70cedd48907a787a103c0e8b10195cdbb0185ca9770eec325cfc123fcfb16c9a70aa1a906b6ab03b5e37f000601ab01c52085200cc106001a01ab0199010100000d9302000cc72c93098607c4dee1aedf03b6c2aca0f102878e9ac6f70189e8fbcfe93ed2cfbbc725cb968a910cc3dcd8db0acb81c4d709b9eec7e303c3d5ec9d0393a4eda1028f80a7ab4f000601ab01d495ed2987e6f715ffd7b50bc2f0eb05eeea9113000601ab01959d71a4d525e1c723fcfb16d4910aa69f11000501ab01b501000601ab01e320851f0cc706001a01ab019201000501ab019102000cc92c95098607c5f8b997b103b78899feff0287b88fcc990189fef5f1873edcccedc925d194c1df0cc5dc95f50accd9b2b909bbafa5ed03c49de6930393e58ccf028fabbda549000601ab01e182c3298eac99168397fb0bc4dbe505efe1df13000601ab01ad9371b6db25e7c923fcfb16d7df0aa7f106b6ab03b7fb17000501ab013eed20851f0cc907001a01ab0190010200000d8d02000ccd2c99098607c8abe8e8d503b893f5bb9b02888bf9d6dd018aaaeab3c33ef0c7d1cd25dd91b0fb0cc9db90a90ad0898dfd09beb0e28103c5add9ff0394e5cbab029081e9994f000501d80150fadbef299bb6dd168a99870bc8b1d905f1d0fb14000501d80196dcff71dae725f3cd23fcfb16defb0aab9506b6ab03b98718000601d8018120851f0ccd06001a01d8018c0102000013030126073303180f04081101010102100000001a02021c0005010101032c0118130102012d0216020101011811000b01dc01d32c9f098603b9e5bed5c5028989d8e6c3018aecd9979d3f8ebfe7d325ef8cd7e50ccfd9c7f70ad590d7a309c2f2fc9f03c785c7e10396a6a9b5029183ab873f000601dc01a1a1f129af86c31694dad90bcdf2c705f4b7e513000601dc01a4e17290f92685d323fcfb16e9e50ab08b06b6ab03bad917000601dc019f20851e0cd306001a01dc01850101000015060301020206133014010317150102010c0503010416000000020302040202010202193f090a50040101600c0b01011636000a02c5010cd52ca1098603baabacb3d30289b3cdebe5018b82d3b8bb3f98bd99d525f58b8fb30cd1d985910ad6e8c58509c4b3daa903c7cdc1d70396e6c8e30291aec181400006019c01ae8ec729b5cbe516989b9f0bcfddc105f5afb3130005019c0197bcd772a2ff268bd523fcfb16edb30ab1dd06b6ab03bb9f180006019c01a920851e0cd5060019019c010d83020005019c010cdb2ca70986028ab1acfbcb018bc4c29c953fb6b5afdb268786b69d0cd7d7bcdf0adbf08eab09c8f5f4c703c9a5afb90398a7a6ed0292b082ef01a4d4f9a151d4d4c929c99bcb16a2dcf10bd59eaf05f8969d02ff9be7019884b972d991269ddb23fcfb16f89d0ab6d306b6ab03bcf101e0a375bd3fc720851d0cdb0bfb0ad70983038101e701a5694d372321150f0b07050301130cfd0101019900270101000100
      (by decide) ⟨785, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1367component_01Block20 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,1,true⟩,⟨1531,2,false⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      32 198 0xde10217010502020261161306120403010e050ddf020300000dd91b00050601d30100050601cb0100050601c30100051801bd02310501081007113d0b010a0d00051a01b30100053001af02291c1d110402011619010d0c0c0f000516019f021e0a14020501010101171502100c0e11000530019b01000506019301000506019101000506018d020100000d87021901302e010115031401020509040417000618010d85021e0102030e1e042f191302060907020410050200000cff02011c003d0101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1367component_01Block21 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,2,false⟩,⟨1531,1,false⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      32 222 0xde10215041f4114011b03010201190c050ddf020300000dd91900050601d30100050601cd0100050601c30100051e01bd020102040202030a1f0403100375410f01101300052201b50100053e01af020c050711071825040302010117090f01090806021600061c019f021504010101243104030201111e010a0202040715000734019b01000506019501000506019101000506018d020100000d87020202020117014103020112070c0c0907060101011c00051c010d8502010201010101010d060511061108582018170a1014050200000cff020120003d0101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1367component_01Block22 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,1,false⟩],1533,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1367component_01Block18 (.cons rankEight1155Head1367component_01Block15 (.cons rankEight1155Head1367component_01Block12 (.cons rankEight1155Head1367component_01Block9 (.cons rankEight1155Head1367component_01Block6 (.cons rankEight1155Head1367component_01Block3 (.cons rankEight1155Head1367component_01Block2 (.nil))))))))
      30 125 0xd85020b0a07183013021b0d040202010101080807010114050d83020300000d8102400701382201020d0d0111040218010110050cff3600052b01f10100050601ed0100052501e70216034c030709010302010118160101140201010114050ce5020300000ce52000050601e1020100000cdb02010900390101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1367component_01Block23 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,1,true⟩,⟨1523,1,true⟩],1543,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 2709 0xc872bcb098615ccb7ddc6a509e8c7f0abcb0799bd9f97b703a2eda5b99901fba7fcef8f0183d1f295d13beb85acdf23f3b6b4b90bfbe7bc930a8e9ff2ef0989d785a303afb5a6a503839d81e10282ece3e301a5fa938556a4a1a1279c8f8f17c489890ca9e097078597a703aea5ef018fb7a50180dee16ce39524a18723e4f315e0d109f1df06b6ab03a5f5018d000601b801a32085220c8706001a01b801e901000604a5018d2bd1098615d797d6e3d709edb9a7b8f9079d87f2a19d03a4bde2bdd301fca587f1e5018493b4f2bb3c88e9bfd52485a5d9b30c81e1f3910a93a48b85098e999fc103b18c83d70384dddfeb0283edcf8101a6ccdff756cf9aab27afd1e517cfe4a30caff1bd0788d7ed03affc85018ffed701819eeb6d99a724b38d23e4f315ebbb09f6d506b6ab03a7c7018b000601bb01c12085220c8d06001a01bb01e1010005049f01dd02000c912bd5098615deacfcf7a309f0daa1c1ed079fb9d4a7e103a5c8e0c0cf01fcf8b9f3c90184bf8c85d73c9cd6f6f924919ac7af0c85de97e50a96d1c5e909919adbd503b29b97a30385de9ec70284c3c19501a783e8c356ebeb8727bcd3c917d7cbdf0cb3fd81078b82f103b18ae90190aea30181c9c76dbdb324bf9123e4f315f2d709f9f906b6ab03a8d3018f000601b201d52085220c9106001a01b201dc0100060cda01972bdb098609f5cbd8cf9b07a384a7b1c703a7999dc58901fdf5c4f69f018580cee2c13cbabb89ef24a389eca90c8bd8cee30a9bd5ddff0995dcf5f303b3f1f4d503879efcd10285c4acb301a7d6b5b55796e49127d0969f17e3a6f90cba8ea7078ec3b703b2e0ff0190f5d5018289d16df3c524d19723e4f315fdc109feef06b6ab03aaa50185000501b2013cf32085210c9707001a01b201d501000605d2019f2be3098609fc8dcce18307a7e7ebbecf03a9af99cb8101ff9ca8f9e70185d7fd88f93ce295f8b724baf3c8a10c93d1988b0aa2b0d3c7099bdfee9b03b6909bed03899ffa890286f090db01a8c4c6cd57d085c927ea99e717f2f5f10cc2a5af079399bf03b4fec70191d4ed0182df896ebbdd24e99f23e4f3168bf90a85b706b6ab03acbd0185000601b5019b2085210c9f06001a01b501cb0100050de801c702000ca32be7098609ffaec6e9f707aa99cdc59303aaba97cdfd01ffefdafbcb018683d49c953cf683afdb24c6e8b69d0c97cdbcdf0aa5de8eab099ee1aaaf03b79fafb9038aa0b8e50287c682ef01a8fbcf9957ecd6a527f79bcb17faddad0cc6b0f30795c4c303b68dab019284b9018389e56edfe924f5a323e4f31693950a88db06b6ab03adc90189000601b501af2085210ca306001a01b501c6010005079601bd02000cab2bef09860a85f0bafbdf07aefd91d29b03acd093d3f5028196beff930186db82c2cd3d9dde9ea324ded292950c9fc686870aacb983f309a4e4a2d703b9bdd6d1038ca1b69d0288f1e79701a9e9e0b158a5f7dd28919f93188aaca50ccec7fb079a9acb03b8aaf30192e3d10183df9d6fa881258dab23e4f316a1cd0a8fa306b6ab03afe10189000601b601d72085210cab06001a01b601bc010203000604b201000caf2bf309860a8991b584d307b1aef3d8df03addb91d6f10281e9f180f7018786d9d5e93db1cbd5c724eac780910ca3c2aadb0aafe6bed709a7e5deeb03baccea9d038da1f4f90289c7d9ab01aaa0e8fd58c2c8b9289ea0f7189293e10cd2d3bf079cc5cf03b9b9d70193939d018489f96fcc8d2599af23e4f316a8e90a92c706b6ab03b0ed0187000501ac013deb2085210caf07001a01ac01b701000606fe01bd2c81098607b9dd8aefcd03b1c1cae1a302848de0879501889fcad98b3df78ad7852594a081830cb1b5ab810abbc5ccb509b2aaf1b103bec1eee70390e3d0bb028bf4a8f101abe1c78759a6e2fb28cbe79518adbdf30ce0fbed07a4dc9d03bdadb50194b9e701859fbb70cab725c3bd23e4f316c28b0a9e8506b6ab03b4d77f000601d001b12085200cbd06001a01d001a7010100000e0a18103206210a110903010c0000001106180118280305030e1d0e0b020e24000a0ac0010cc12c85098607bc8eecf69103b2ccc8e49f0284e19288f90188cba1eca73e8af88ea925a094eeff0cb5b1cfd50abef3879909b5acadc503bfd182b30391e48f97028cca9b8546000601af01adcfeb28d8e8f915f595e30bbdaffd05e88eff13000501af0194e9b370eec325cfc123e4f316c9a70aa1a906b6ab03b5e318000601af01c520851f0cc106001a01af01a301010000010700810d9d02000cc72c8b098607bfd9bffff703b49d85e8d90285de9d8bcf01898ce4c9913ea8dca19f25b28493f90cbbac86d30ac3f79faf09b9eec7e303c1a7dfe50393a4eda1028dcb86a353000601ab01d495ed28ecabcf15ffd7b50bc2f0eb05eaf3f913000601ab01b0e571a4d525e1c723e4f316d4910aa69f11000501ab01b501000601ab01e320851f0cc706001a01ab019c010200000d9b02000cc92c8d098607c0f2b1839903b4e2c4ea97028687f68cc10189a2d092df3eb2d2fcf125b7fecaf70cbdaa98fd0ac5cdfce109bbafa5ed03c1efa9cb0393e58ccf028df5ffad4f000601a801e182c328f2ecc1168397fb0bc4dbe505ebeaf713000601a801c8cb71b6db25e7c923e4f316d7df0aa7f106b6ab03b7fb17000501a8013eed20851f0cc907001a01a8019a01000506b7010ccd2c91098607c3a49389dd03b5edc2ed930286dba88ea50189cea7a5fb3ec6c0b49525c3f3b8f30cc1a6bdd10ac8fbb7c509beb0e28103c2febd970394e5cbab028ecbf1c146000501a80150fadbef28ffeea5168a99870bc8b1d905edd8f314000501a80195f89771dae725f3cd23e4f316defb0aab9506b6ab03b98718000601a8018120851f0ccd06001a01a8019501000601a801d32c97098607c6eee693c303b7bdfff1cd0287d8b390fb018a8fea82e53ee4a4c78b25d5e2dded0cc7a0f4cf0acdffcfdb09c2f2fc9f03c4d59ac90396a6a9b5028fccdcdf45000601a201a1a1f12993b0fb1694dad90bcdf2c705f0bded13000601a201bfc97290f92685d323e4f316e9e50ab08b06b6ab03bad917000601a2019f20851f0cd306001a01a2018f01010000000cd52c99098603b883bef38b0288828c91ed018aa5d5ccb33eee9ba2dd25dbdd94eb0cc99f86f90acfd6ad8d09c4b3daa903c59ce4af0396e6c8e3028ff7d5e946000601a501ae8ec72999f1ed16989b9f0bcfddc105f1b4eb13000501a50196d7af72a2ff268bd523e4f316edb30ab1dd06b6ab03bb9f18000601a501a920851e0cd506001a01a5018d010100000d8702000cdb2c9f098603b9d3fbf7c50288ff9794c3018ae798a99d3f8bffb5d325edccb9e50ccf99bdf70ad4dac5a309c8f5f4c703c6f3c1e10398a7a6ed0290f8c187490005019f0151d4d4c929adb4c316a2dcf10bd59eaf05f499e5140005019f01979ee172d991269ddb23e4f316f89d0f0007019f01bcf101e0a375bd3fc720851e0cdb0e001901a0010d86010200000cfd02000ce52ca90986028acfd498fd018bd4b299a33fbdd0ffed268bb0ccdb0cd99099c90add8c989d09d0b9caf903c9d9b2df039ae8c3d30292cf9eb901a3e6e8895294f3f729cdf8fd16b49fcf0bdeb59105f8ecdb02fd9bbf019895df73b3af26bbe523e4f3178aa30de29307949703bfcf01f9ef0182f13ff920851d0ce50bf30ad70983038101e701a5694d372321150f0b07050301130cfc010201a4003f0101000100
      (by decide) ⟨771, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1367component_01Block24 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,1,true⟩,⟨1523,2,false⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 136 0xdfb0200050601eb0100050601e30100050601dd0100050601d70100050601cd0100050601c70100050601bd0100050601b90100050601a90100052201a5020407111b0a0d100201010201010118160101180114050200000d9d1d000506019b01000506019701000506019101000506018f020100000d87020100000cfd02010f00450101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1367component_01Block25 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,2,false⟩,⟨1523,1,false⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 134 0xdfb0200050601eb0100050601e30100050601df0100050601d70100050601cd0100050601c70100050601bf0100050601b90100050601a90100052001a502150416073d02040301010101180d1c04020212050200000d9d1b000506019b01000506019701000506019101000506018f020100000d89020100000cfd02010f00450101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1367component_01Block26 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,1,true⟩,⟨1511,1,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 2867 0xe8b02000bfb2bb3098615a1a9beaffd09d4fbcaf2f3078b8dea8fff039ca998fbd101f7b2a8ca970181cb8f94c93af3ccdae723abe19cf10be3f5defb09fa88aff70980d2d0e703a8d88ffd03809bc5cd01fee889cb01a4d4f9a154f8839926cdea9717958cc10c9192df06fe969b03a7caf7018d98fd7fdecd6bf6f123fcfb23c0e715cafd09e7f306b6ab03a2d1018f000501bf013be72085220bfb07001901bf010e8a02000908d701fb02000c872bbf098615b6d3d9b9d109ded4cbc8df07929bf3939b039fc6eec2f501f9aac2a8930182cd90b9cd3baed8f7a323cf9be1950befdecb870a8486ccf30989d785a303ac8299d103839d81e10280e7dc9701a5fa938555cd9edd26f4c89317acaba50c9da8fb078597a703aaf3f3018ea6d10180dee16ce39524a18723c0e715e0d109f1df06b6ab03a5f5018f000601bb01a32085220c8706001a01bb01fa01000501bb01f302000c8d2bc5098615c1a8e6febb09e3c18bf3d50795e2f7d4e903a195d9a6c701faa6cf979101838e918c8f3bcc9f85c123e0f983a70bf5d3818d0a8985dbb1098e999fc103add79ebb0384dddfeb0281e7c5bd01a6ccdff755f7ecbf2787f79117b7fad70ca3b4890788d7ed03acc8b1018eedbb01819eeb6d99a724b38d23c0e715ebbb09f6d506b6ab03a7c7018f000601bb01c12085220c8d06001a01bb01f201000504a801ed02000c912bc9098615c8b6f081d709e6dee1baf9079892a5ab9d03a29fcb93d301faf9ad8be50183b9bc98bb3bdff8b9d523ece1efb30bf9cba5910a8cafe58509919adbd503aee5a1d70385de9ec70282bce18101a783e8c35694a0ab2794ebe517bfdaa30ca7bbbd078b82f103add685018f9cd70181c9c76dbdb324bf9123c0e715f2d709f9f906b6ab03a8d3018f000601b801d52085220c9106001a01b801ec01000605db01972bcf098615d38bfdc6c109ebcba1e5ef079bd9a9eceb03a3eeb5f7a501fbf5b9fae30183fabceafd3bfdbec7f323febf91c50bffbfdb970a91aef3c30995dcf5f303b0baa6c103879efcd10283bccaa701a7d6b5b556beee8d27a89ae317cba9d50cadc6cb078ec3b703afaac3018fe3c1018289d16df3c524d19723c0e715fdc109feef06b6ab03aaa5018b000501b5013cf32085220c9707001a01b501e501000505d501db02000c9f2bd7098609f286ccf4b707a0b88599d303a68299d1bd01fd9af5e48b0184d19383d53ca4f1b09b249690e9dd0c87b0a39f0a988386eb099bdfee9b03b2d6acf903899ffa890284e781af01a8c4c6cd56f7d5e527c2848b17dae8ed0cb5d5b3079399bf03b1c5eb0190c1f90182df896ebbdd24e99f23c0e7168bf90a85b706b6ab03acbd0189000601b5019b2085210c9f06001a01b501da01000505d101d702000ca32bdb098609f5a4a2bbdb07a2e7b2f08703a78c8bbec901fdedd3d8df0184fcbe90813cb8cae4af24a1f9d5e90c8ba8c7a30a9bad90bf099ee1aaaf03b3e4b095038aa0b8e50285bc9cf301a8fbcf99579489d127cef8df17e2c8b90cb9dce70795c4c303b2d3bf0190f195018389e56edfe924f5a323c0e71693950a88db06b6ab03adc90189000601b901af2085210ca306001a01b901d60100080af0010dcd02000cab2be3098609fbdfcdcaa307a7c68e9cef03a99fef98e101ff938fc2870185d394a8d93cdffdccd724b9cbae810c93998fab0aa281a3e709a4e4a2d703b680b6cd038ca1b69d0286e6d3fb01a9e9e0b157ccf1a927e8e28717f287d10cc1ebcf079a9acb03b4eee70191cfcd0183df9d6fa881258dab23c0e716a1cd0a8fa306b6ab03afe1018a000601b201d72085210cab06001a01b201cc010006048e01af2be7098609fefda391c707a9f5bbf3a303aaa9e185ed01ffe5edb6db0185febfb5853cf3d780eb24c5b49a8d0c9791b3af0aa5abadbb09a7e5deeb03b78eb9e9038da1f4f90287bbefbf01aaa0e8fd57e9a59527f5d6db17f9e79d0cc5f383079cc5cf03b5fcbb0191fee9018489f96fcc8d2599af23c0e716a8e90a92c706b6ab03b0ed0185000501b1013deb2085210caf07001a01b101c701000505ad01b702000cbd2bf509860a8aa58ecb8507b29b9be1d903ae8cafc3d7028287b68f8101879696a09f3db8cff7b124eee394b70ca4f6b1bd0ab0fecfa109b2aaf1b103baffc58b0390e3d0bb0289e68fed4f000601ab0193f6bf28a2ef8115ee94d70bb9da8905e0b4b713000601ab01a48b70cab725c3bd23c0e716c28b0a9e8506b6ab03b4d717000601ab01b12085200cbd06001a01ab01b601000505a801b302000cc12bf9098607b4cac9b88d03af96a1b0e30282da9483d50187c1c1accb3dcca9abc524facc80c30ca8eed5c10ab4a8d8f509b5acadc503bc8dc8a70391e48f97028abbabb149000601a801adcfeb28afe3d515f595e30bbdaffd05e2a0c313000501a80193d3a770eec325cfc123c0e716c9a70f000701a801b5e302000601a801c520851f0cc106001a01a801b2010005099f010cc72bff098607b891cdf9db03b0e58c94b50283d6a0f2d3018882c1ff8d3de9efb9e3258ca9a2d50caee38bc70ab9a7e7b309b9eec7e303bde2cd910393a4eda1028bbb94d746000601a801d495ed28c392d315ffd7b50bc2f0eb05e582d513000601a8019a9171a4d525e1c723c0e716d4910e000801a801b501e0a375bd3ee320851f0cc70d001a01a901ab01000605ae01c92c81098607b9a9a4e4f503b1aa858afb0283ffcfecfd01889897c5a33df3dc93ed25929dd8db0cb0df9dc90abafcec9d09bbafa5ed03bea9cedf0393e58ccf028be5e2b945000601ac01e182c328c9ccfd168397fb0bc4dbe505e5f8db13000601ac01b1df71b6db25e7c923c0e716d7df0e000701ac01b7fb02000601ac013eed20851f0cc907001a01ac01a901000505a801a502000ccd2c85098607bbd8d2bba903b2b3f6f8870284d2ade1d10188c3c2d1cf3e87b5c881259e86c4e70cb4d7c1cd0abea6f5f109beb0e28103bfb7d1fb0394e5cbab028cbafdfd49000501ac0150fadbef28d6c1d1168a99870bc8b1d905e7e4e714000501ac0194e0fb71dae725f3cd23c0e716defb0f000701ac01b98702000701ac018120851f0ccd06001a01ac01a4010200000d9f02000cd32c8b098607bf9fd6fcf703b482e1dbd90285cebad0cf018984c3a4913ea4fbd69f25afe3e6f90cbacbf7d30ac3a684af09c2f2fc9f03c18cd6e50396a6a9b5028dbae7a34f000601ad01a1a1f128e9f0cf1694dad90bcdf2c705eac6f913000601ad01a7e57290f92685d323c0e716e9e50e000701ad01bad902000701ad019f20851f0cd306001a01ad019e0102000001070081000cd52c8d098607c0b7ade89103b4c7dad29f0285f7e9caf901899a98eaa73eaee8b0a925b5d89cff0cbcc889d50ac4fb899909c4b3daa903c1d3d8b30396e6c8e3028de5b58550000601a301ae8ec728f0aaf916989b9f0bcfddc105ebbcff13000501a30195bfb372a2ff268bd523c0e716edb30f000701a301bb9f02000701a301a920851f0cd506001a01a3019b01010000000cdb2c93098603b696c5b5f10286f3f6b9f70189db99bce93eccaebec725c7b5bf910cc2bcbfdb0ac9fa97d709c8f5f4c703c3a8dd9d0398a7a6ed028ee59eab46000501a60151d4d4c92983d9f716a2dcf10bd59eaf05ee9f9114000601a601869d72d991269ddb23c0e716f89d0e000701a601bcf102000701a601c720851e0cdb06001a01a60195010100000d8b02000ce52c9d098603b8efa286cf0288c2e19dc9018ac7c59bd73efdce80f925e4fbcdaf0ccca999e50ad2a3afe909d0b9caf903c68be5a3039ae8c3d30290baa39501a2c1cea55294f3f729a3fdc916b49fcf0bdeb59105f2edaf02fa9b830196fca373b3af26bbe523c0e7178aa30de293078cfb03bfcf01f7f30181ed3ff920851e0ce50be70ad70983038101e701a5694d372321150f0b07050301130d8a010201a900450101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1367component_01Block27 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,1,true⟩,⟨1511,2,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 114 0xe8b0200050601fb0100050601f30100050601ef0100050601e70100050601dd0100050601d70100050601cd0100050601c90100050601b90100050601b30100050601ad0100050601ab0100050601a501000506019f01000506019d010005060197020100000d8d02010900450101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1367component_01Block28 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,2,true⟩,⟨1511,1,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 114 0xe8d0200050601fb0100050601f30100050601ef0100050601e70100050601dd0100050601d70100050601cd0100050601c90100050601b90100050601b30100050601ad0100050601ab0100050601a701000506019f01000506019d010005060197020100000d8d02010900450101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1367component_01Block29 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,1,true⟩,⟨1499,1,true⟩],1567,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 2284 0xc9f2bcb098615cb98dcde8509e7ffcd87eb0799889ef4d703a2d599d7f901fb99c2ceaf0183caa8feb13be7cce7ff23f1ae8b990bfb8faeb30a8dd5ba8f099bdfee9b03af9cbe8503899ffa890282ddf28301a8c4c6cd569fa6812799eeaf17c2dbe90ca985b7079399bf03ae8d8f018faf850182df896ebbdd24e99f239cdb168bf90a85b706b6ab03acbd018d000601b5019b2085220c9f06001a01b501eb010005049401e702000ca32bcf098609eb99fe8dbf079bb5989afb03a3ddffaf9501fbebccb5f30183f5a883ed3bfb92998323fd8af5b50bff83d1e70a90fc92d3099ee1aaaf03b0a9b0f1038aa0b8e50283b2b6f701a8fbcf9956bbbcfd27a6d5f317cab3c50cad88db0795c4c303af99d3018fddf1018389e56edfe924f5a3239cdb1693950a88db06b6ab03adc90189000601b101af2085210ca306001a01b101e601000508c301dd02000cab2bd7098609f1cee098e707a08f8ae7c303a5efcaddcd01fd8fe084fb0184cba68ee53ca29cfb8b2494c4c9ed0c86ec98cf0a97c9c3db09a4e4a2d703b2c396c9038ca1b69d0284dbc0df4f000601ae01a0a4b927c0a4fb15cecfe10ba997bf05d2a9ed13000601ae01bbc96fa881258dab239cdb16a1cd0e000701ae01afe101e0a375bd3dd72085200cab0e001a01ae01dc01000602e001af2bdb098609f4e9919ebb07a2bc848de703a6f8b0b4e901fde1e9ecbf0184f6a594a13cb5e2ac8f24a0a1b4890c8ae0bc830a9af09c9f09a7e5deeb03b3d089b5038da1f4f90285b085d34b000501b1014fb9fde527cd8cbf15d5d0ed0bacedb305d4948914000501b10190eab56fcc8d2599af239cdb16a8e90f000701b101b0ed01f5f775bd3deb2085200caf0e001a01b201d70100050a9601c702000cbd2be909860a8085bcf2a107aad9acd3e503aad794a68b0280818c96ed01868ce1e7b33cfa9597dd24c9a6a7eb0c98b7b7f90aa6b7d28d09b2aaf1b103b7bd9baf0390e3d0bb0287d7f6e94f000601af0193f6bf27f9f6ed15ee94d70bb9da8905dac7eb13000601af018eaf70cab725c3bd239cdb16c28b0e000701af01b4d702000701af01b12085200cbd06001a01af01c60100060a9001c12bed09860a839fedf7f507ad86a5fa8903abdff9fda70280d395feb10186b7e0ecef3d8ddac8e124d58392870c9cabdbad0aa9deaad109b5acadc503b8ca8e9b0391e48f970288acbbdd4b000601d301adcfeb2886deb115f595e30bbdaffd05dcb28713000501d30192bd9b70eec325cfc1239cdb16c9a70f000701d301b5e302000701d301c52085200cc106001a01d301c101010000241c14260101010101023f07030101011000000018080418481d0e02010119010c26000b04b901c72bf3098607b0c9dbf3bf03adad92c0910281cea4d9d70186f89fb5893dab82d2a724e6ceb1b10ca29a90bb0aaed8afb709b9eec7e303ba9dbabd0393a4eda10289aba38b45000601b001d495ed2899f9d715ffd7b50bc2f0eb05df91b113000601b00183bd71a4d525e1c7239cdb16d4910e000801b001b501000701b001e320851f0cc706001a01b001bb01010000010700810db902000cc92bf5098607b1e098c6d103adf1c5abdf0281f7a9cdb901878ddef7e73db4e5aae924ecbce6bf0ca494a2950ab0abdbd909bbafa5ed03bae3f3f30393e58ccf0289d5c5c553000601ac01e182c328a0adb9168397fb0bc4dbe505e086bf13000601ac019af371b6db25e7c9239cdb16d7df0e000701ac01b7fb02000601ac013eed20851f0cc907001a01ac01b8010200000db502000ccd2bf9098607b48d91ecf503aefaab82fb0282c9b3b4fd0187b8ddfda33dc8aadbed24f899d0db0ca888c5c90ab3d2b49d09beb0e28103bbf0e6df0394e5cbab028aaa8ab94f000501dd0150fadbef28ad94fd168a99870bc8b1d905e1f0db14000501dd0193c9df71dae725f3cd239cdb16defb0f000701dd01b98702000701dd018120851f0ccd06001a01dd01b401020000030102010112070c181b04022e1301040516000505d50122090102021101061829030201011805130c0b021415000b05d301d32bff098607b7d0c7e6ab03b0c7c3c5e50283c4c290a30187f99cc5bd3de5d2e5b32589e4f0850cadf6fad70ab8ccb98309c2f2fc9f03bdc493810396a6a9b5028ba8f1e745000601a901a1a1f128c0b0a31694dad90bcdf2c705e4d08513000601a90190817290f92685d3239cdb16e9e50e000701a901bad902000701a9019f20851f0cd306001a01a901ad01000505c1010cd52c81098607b8e784b9bd03b18bf6b1b30283edc7848501888edc889b3defb5bdf5258fd3a5930caff18cb10aba9fe5a509c4b3daa903be8accb70396e6c8e3028bd394a146000601ac01ae8ec728c6e48516989b9f0bcfddc105e5c59313000601ac01a7b772a2ff268bd5239cdb16edb30e000701ac01bb9f02000701ac01a920851f0cd506001a01ac01ab010100000da502000cdb2c87098607bcaabab2f303b2d98ef49d0284e8d5dfab0188cf9ad0b53e8cddc7bb25a19ec4bd0cb5dfc1bf0abf99ea8b09c8f5f4c703bfddf8d90398a7a6ed028cd1fbcf4f000501a30151d4d4c928d9ffab16a2dcf10bd59eaf05e8a4bd14000501a30194edd972d991269ddb239cdb16f89d0f000701a301bcf102000701a301c720851f0cdb06001a01a301a401020000000ce52c91098603b5af8d8ea30286b5eea2950189bad89e8b3ebdcb828525bec6ce830cbfc29a810ac7bac7b509d0b9caf903c2be97e7039ae8c3d3028ea5a7f146000501c9015294f3f728fa829516b49fcf0bdeb59105ecee8314000501c90195e2e773b3af26bbe5239cdb178aa30f000701c901bfcf02000601c9013ff920851e0ce507001a01c90199010100000c12120618270404011d0f01090f01010101120000001701180b05082b03020c2405090203010203122e000a019e010cf92ca50986018b91d3b9b73f9fa5f79925f996e18f0cd387cb850ad7fc828909dfc0f7dd03c7fed683039feafd9f0291cc80b501a19cb4c15395b2d329ba87e916d7a58b0bf0e2d505f6818f02f79ac70197cd837d88ed26f7f9239cdb17aeaf0de2930785df03c58b01f5f70180e940dd23911c0cf90bdb0ad70983038101e701a5694d372321150f0b07050301130d850101019400330101000100
      (by decide) ⟨783, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1367component_01Block30 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,1,true⟩,⟨1499,2,true⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 207 0xe8d020100000e850800051d01ff0201020106019e150403160c0e0d04081100067f01f70100050601ed0100050601e70100050601dd0100050601d90100050601c70100050601c30100053f01bd021d050101183c02030201010101310c03020202010102161900053701bb021702032f0117070f0101012a0611070110050db9020300000db51c00051c01af021603141d1815072a01010214020110000528010dad0200050601a501000506019b020100000d87020618011811020e08040101192c050e05021900450101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1367component_01Block31 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,2,true⟩,⟨1499,1,true⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 208 0xe8d020100000e850800052001ff0203040358010601181102020c0803010101021400067701f70100050601ed0100050601e90100050601df0100050601d90100050601c90100050601c30100053301bd02150432010b11060b0301010101301009101300053501bb02151f370b3611010402010a050db9020300000db51600052001af021901012011240401020201013a0a0101030112050200000dad1b00050601a701000506019b020100000d8702040621102306030201180117010b0601010203011405021f00450101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1367component_01Block32 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,1,false⟩,⟨1499,1,false⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1367component_01Block29 (.cons rankEight1155Head1367component_01Block30 (.cons rankEight1155Head1367component_01Block31 (.nil))))
      19 1335 0x9300140200e0a081011070303070301060101101100173201bb020100000ea9020f0204160518180f0205010a0d13070c0c0112050200000e9d0222000f0af3010eb902000be72b93098614e8b8f6969d09bb8e9eb8d306f892fcdcdf0393da8a92f101f29cb9a4f77ef0b6b1e939d681b9c722cd9abc910bc4b3bedb09dfb7e2d708f1cba483039fe7f69d02fb998c8101f9beadab01a2c1cea55394e4b925e6c4f716d78fe10bf0d7bf06f2bf87039eddd7018a9f9d7e89816ac2b523c0e7239cdb15a6f109d7bf06b6ab039d95018e000601e201832085220be706001a01e201b8010200000501043203090f750317141606020e0000000f14151c130512030201300c0a010126000c068e010bf32b9f098614fdcdb9eee109c4ddb1c9cf06ff99e8cfcb0396f4bb98c501f492d6dbc37ff1b3c29d3a90d1ccd322f0b0fae50bd090a8f709e9abeca308facfd8bf03a38ecee102fe9ac89501fbbbfc8701a3e6e88953e9a9ad268cfbc316ee96f50bfce1ab06f9c09303a283a3018babe17f89956baed923e4f3239cdb15bcc509e1ab06b6ab03a0b9018a000601b701bf2085220bf306001a01b701a701000501b7010bfb2ba70986158bdb91d4b909cb9293d4f70783f3db9c9303998686c6fd01f5b6eaaacb0180c7b1cd953ab7dcaedb2387eacf9d0bd7f8efdf09eff99dab0980d2d0e703a5a8b4b903809bc5cd01fce585ef01a4d4f9a154a1d7a526a6cacb16fdc6ad0c84e7f306fe969b03a49cab018c89b97fdecd6bf6f123fcfb239cdb15cafd09e7f306b6ab03a2d1018b000501b8013be72085220bfb07001a01b8019b0100050695010c872bb3098615a0efd5acfd09d4e1a6e5f3078afac78eff039ca0b7ccd101f7ad87e1970181c8aeddc93af2acc1e723ab818df10be3d5d9fb09f9eda6f70989d785a303a8cf8cfd03839d81e101fee2d4cb01a5fa938554f69c9926cd81971794cdc10c90f1df078597a703a7c1f7018d95fd0180dee16ce39524a187239cdb15e0d109f1df06b6ab03a5f5018c000601bb01a32085220c8706001a01bb018b010100000e8302000c8d2bb9098615abb9f7999f09d9c8f0aeb1078ebdfd88b5039dedd08fbb01f8a896bcbd018288eda5e33b8fd4cbad23bcccad9b0be9c48f8909fee7abdd098e999fc103aaa2b99f0384dddfeb01ffe1bbf901a6ccdff755a0bed326e09cbd17a0918b0c96f6d50788d7ed03a994dd018ddc9f01819eeb6d99a724b38d239cdb15ebbb09f6d506b6ab03a7c70195000601e601c12085220c8d06001901e6010e820102000018191812060c05020203082f0406040410000000040203042c0201020c0a61140d3e0201102b000a02fb010c912bbd098615b2c0e38c8b09dce3a1b4850790eaf6aed9039ef6b5e6d701f8faa0a4810182b3ecab9f3ba399fcb123c8a997b70bedb8b2bd0a828e84a109919adbd503abafac8b0385de9ec70280b680ed01a783e8c355bcd5cf26ed848117a7e8e70c9af9f9078b82f103aaa1a1018e8b8b0181c9c76dbdb324bf91239cdb15f2d709f9f906b6ab03a8d3018c000601bc01d52085220c9106001a01bc01fd0101000001070081000c972bc3098615bd8b84f8ad09e1caeafcc30794aeaca88f03a0c3cea9c101f9f5aeffa70182f4aaf3b93bc0c285f723d9f4b6e10bf3a6e7cb0a878889870995dcf5f303ad82d8ad03879efcd10281b4e89b01a7d6b5b555e6f88927809fa717b3acb10ca0feef078ec3b703abf487018ed1ad018289d16df3c524d197239cdb15fdc109feef06b6ab03aaa501e0a375bd3cf32085220c970bdb0ad70983038101e701a5694d372321150f0b07050301130df5010101bf00230101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1367component_01Block33 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,1,true⟩,⟨1493,1,true⟩],1561,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 2331 0xc9f2bc5098615c09183a6cb09e2fc8d91c50795b0abe29903a0fed9db9701fa98e983c1018386f3fbdf3bc8fac3f123defcdbf70bf4fef3fd0a88bed3e1099bdfee9b03adbfc6cb03899ffa890281d9aaad53000601b701d398b52785e3c115b9ccbd0b9e95e305c9fbf713000501b7018ee5cb6ebbdd24e99f238ad5168bf90f000701b701acbd02000601b7019b2085210c9f06001a01b701f301000504c801ef02000ca32bc9098615c794a0d19f09e694ebf6b10797dc8af0b503a286f9a7bb01faeac8e4bd0183b1dcfde33bdcb5f3ad23ead3c59b0bf8f197890a8be3d3dd099ee1aaaf03aecbf19f038aa0b8e50282adc3f955000501b1014eecf1e12792c4bd15c0cdc90ba1ebd705cbe59b14000601b101949f6edfe924f5a3238ad51693950e000701b101adc901f4f975bd3daf2085210ca30e001a01b201ee01000504c301e502000cab2bd1098609ecc6a9c089079cb3c98ced03a497b8c08301fc8e88a6b5018487af81eb3c83acd2a524828197e30c80d5dda10a92add3d509a4e4a2d703b0e4c6c7038ca1b69d0283d5f7914f000601df01a0a4b927ac86b515cecfe10ba997bf05cfb7e313000501df018ff1c76fa881258dab238ad516a1cd0f000701df01afe102000701df01d72085200cab06001a01df01e401020000182402711202171907120a00000002020202020102020117140401602e02181303020a0c0102182c000b0cdb01af2bd5098609efdf88a4f5079edfa89b8903a59fd88ca701fcdfe887b10184b29883ef3c96e881e1248dd881870c84c880ad0a95d2d3d109a7e5deeb03b1f0f19b038da1f4f90284aa90dd4b000501b2014fb9fde527b8e7b115d5d0ed0bacedb305d1a18714000501b20190a09b6fcc8d2599af238ad516a8e90f000701b201b0ed02000601b2013deb2085200caf07001a01b201df0100050ccf01cf02000cbd2be3098609faf5d485ef07a6f8b58ceb03a8fcc6d7a501fefdf79ae30185c887cafd3cdaf7e7f324b6c7f1c50c9297fb970aa19493c309b2aaf1b103b5dc86c10390e3d0bb0286d0eaa74f000601b20193f6bf27e5bae315ee94d70bb9da8905d7d1c513000601b201c3c170cab725c3bd238ad516c28b0e000701b201b4d702000701b201b12085200cbd06001a01b201ce01000501b201cb02000cc12be7098609fe8eb2eadb07a9a4949b8703aa84e6a3c901ffcfd6fbdf0185f2f0cd813ceeb397af24c29edae90c968a9ea30aa4b993bf09b5acadc503b6e8b1950391e48f970287a583f34f000601b201adcfeb27f29bdf15f595e30bbdaffd05d9bae913000501b20191f29570eec325cfc1238ad516c9a70f000701b201b5e302000701b201c52085200cc106001a01b201ca01000501b201c302000cc72bed09860a82f3c181fd07ace5e2f0b103abd195d5ff0280caa6cd990186b38e90873d8bcc9ec924d3e0f8df0c9bf5d2f50aa9b0d3b909b9eec7e303b8baf1930393a4eda10288a3aaa54f000601b201d495ed2885ad9915ffd7b50bc2f0eb05dc98df13000601b201b89371a4d525e1c7238ad516d4910e000801b201b501000701b201e32085200cc706001a01b201c201000501b201c102000cc92bef09860a84bff0b4b307adfbd2b7bf03ac95a5bc910280f396bdd70186c8c2d1893d95a9f6a724d9ccadb10c9deee4bb0aab8393b709bbafa5ed03b98186bd0393e58ccf0288cdb78b4f000601ac01e182c3288bddd7168397fb0bc4dbe505dd8db113000601ac01cfbd71b6db25e7c9238ad516d7df0e000701ac01b7fb02000601ac013eed2085200cc907001a01ac01c001000508a701bd02000ccd2bf3098607b0a7b1c5db03ad9dc588b50281c4f69ed30186f3abd38d3da8e5a5e324e5a396d50ca1e187c70aaea893b309beb0e28103ba8db1910394e5cbab0289a1d0d749000501a90150fadbef2898bed3168a99870bc8b1d905def6d514000501a90192fe9171dae725f3cd238ad516defb0f000701a901b98702000701a9018120851f0ccd06001a01a901bc01020000000cd32bf9098607b3e9809b8503aee9f4baeb0282bfc5f08d0187b3c996933dc5feacfd24f6e5b4cb0ca7ccbc990ab39fd3ad09c2f2fc9f03bbdff18f0396a6a9b5028a9ff7894c000601a901a1a1f128abd08d1694dad90bcdf2c705e1d4cb13000601a901c48f7290f92685d3238ad516e9e50e000701a901bad902000701a9019f20851f0cd306001a01a901b501010000000cd52bfb098607b4feefe29303afae84a0fd0282e8b5e0cb0187c8fdd7953dcfdc84db24fcd0e99d0ca9c5cddf0ab4f293ab09c4b3daa903bca686b90396e6c8e3028aca83ef4c000601b001ae8ec728b280cb16989b9f0bcfddc105e2c99d13000501b00193dbb972a2ff268bd5238ad516edb30f000701b001bb9f02000701b001a920851f0cd506001a01b001b301010000010700810dad02000cdb2c81098607b8c0beb7bd03b0fab3d3b30283e385b2850188899b9a9b3decf58bf5258e9387930cafb182b10ab9e9d3a509c8f5f4c703bdf8c6b70398a7a6ed028bc8aaa153000501d90151d4d4c928c5928516a2dcf10bd59eaf05e5a79314000501d90194a1b772d991269ddb238ad516f89d0f000701d901bcf102000701d901c720851f0cdb06001a01d901ac010200001b02020101161d26010402031203180214061200000010021d000602f4011e0a201303140617011003030201160f000a0382010ce52c8b098603b3cf82d28d0285afb4e4bb0188f4a1dfa53e9dc9c2cb25abac8ead0cb98eda8f0ac286939b09d0b9caf903c0d7b189039ae8c3d3028d9aea9f40000501a0015294f3f728e584bb16b49fcf0bdeb59105e9eead14000501a0019596897cc8e326bbe5238ad5178aa30f000701a001bfcf02000601a0013ff922ff1e0ce507001a01a001a1010100000d8d02000cf92c9f09860288c893c9a7018acaaee9b93efef2aff725e5de9ce10cccca89cb0ad2bf938709dfc0f7dd03c69586ad039feafd9f0290bfea9b01a0c9e7cf5395b2d329a4e9a716d7a58b0bf0e2d505f2fce102f5daa90196ffad7cc8e326f7f9238ad517aeaf0de29307829103c58b01f4f90180a740dd22ff1d0cf90bd50ad70983038101e701a5694d372321150f0b07050301130d8c010200000d87020c02010101201804010101110e01010b01b8000501010116050d85020f01010b0401101d02010c0413020404030112050d8302051e00390101000100
      (by decide) ⟨780, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1367component_01Block34 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,1,true⟩,⟨1493,2,true⟩],1545,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 153 0xe0100050188010e870200050601ff0100050601f50100050601f10100050601e70100052001e1025424030203010101010e1b04020e0801021300074a01d10100050601cb0100050601c50100050601c30100050601bd0100050601b70100050601b50100050601ad0100052001a30221023129010102021801040d060103090c0112050200000d8d020100000d8702012300450101000100
      (by decide) ⟨772, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1367component_01Block35 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,2,true⟩,⟨1493,1,true⟩],1545,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 153 0xe8d020005060189020100000e810700050601f50100050601f10100050601e70100052001e102010104030101010107114719410616470d101400064a01d10100050601cb0100050601c50100050601c30100050601bd0100050601b70100050601b50100050601ad0100052001a3021b01010205440b010104040318170a07080112050200000d8f020100000d8702012300450101000100
      (by decide) ⟨772, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1367component_01Block36 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,1,true⟩,⟨1493,1,false⟩],1495,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1367component_01Block33 (.cons rankEight1155Head1367component_01Block34 (.nil)))
      19 1499 0xed702010101191106017419020a2618020e050ed5020300000ec31b00050601b10100050601a7020100000e95020501012e2a030101010101180f02070c0104040414051e00170ca30122022e250d140310040508040c010e0f00070691010ed502000bdb2b81098614c8da90d1b709acd7c1df9906edc8daf0bd038ef2c0cab301efab8d93857daefad99b38fe899cf52298b8de930bb2e89fb109d0c9d4a508e8c6efc7039aedf1b702f897cfed01f6c1f7a101a19cb4c15295fd8b25acf38516b4c5830bdec8dd06ebbdfb0399e5a50188ccb77d88ed69d691239cdb238ad515919d09cdd306b6ab0399f1018e000501b9013ac72085220bdb07001a01b901d401000501b901c302000be72b8d098614dde3e8d1b309b6a1de8ddd06f4cbf89b9103928b9faf9f01f1a0acb5f97eafb5dfa739b8bbaba922bbbd99ff0bbebf88d509dab8d49908f1cba483039e92f1b302fb998c8101f8bec48501a2c1cea552ea96d725d395f916cbc0af0beaccb106f2bf87039d89990189d8b37e89816ac2b523c0e7238ad515a6f109d7bf06b6ab039d95018d000601b901832085220be706001a01b901c201000501b901b102000bf32b99098614f2edc0d1af09bfebfabca106fbcf95c5e50395a3fe948b01f395cbd8ed7faff0e5b339f2edb9dd22dec1d5eb0bca95f1f909e4a7d48d08facfd8bf03a1b7f1af02fe9ac89501fabb90e901a3e6e88953beb0a325f9b8ed16e2bbdb0bf6d08506f9c09303a0ad8d018ae4af7f89956baed923e4f3238ad515bcc509e1ab06b6ab03a0b9018d000601ba01bf2085220bf306001a01ba01b0010200000ea502000bfb2ba109861580f3fba6d709c69db885f90780a6d3e29d0397b4bdacd301f4b98b9ae5018085c2e9bb3a99e498d522f5efa8b30bd1fab89109eaf1d4850980d2d0e703a3d0c6d703809bc5cd01fbe3c48101a4d4f9a153f6c1ab2692fae516f1e3a30bfed2bd06fe969b03a2c585018bc1d77fdecd6bf6f123fcfb238ad515cafd09e7f306b6ab03a2d10194000501e6013be72085220bfb07001a01e601a401020000222901081206090602020231010e0b14000514011402190a2713010202150b0b070f07011011000a05ed010c872bad09861595fdd3a6d309cfe7d4b4bd0787a9f18cf1039acd9c91bf01f6aeaabdd9018185fdefc73ad496a7892398f3e49f0bddd1a1b509f4e0d3f90989d785a303a6f5c6d303839d81e101fde090e501a5fa938554cadaf726b99dd91788decf0c8ad691078597a703a5e8f9018ccdd30180dee16ce39524a187238ad515e0d109f1df06b6ab03a5f5018c000601b801a32085220c8706001a01b8019301010000000c8d2bb3098615a0c2bfa6d109d4cce2cbdf078aebbfe29b039c99cbc3f501f7a8fa8f930181c69bb2cd3af1afaea323aab682950be3bcd68709f9d893f3098e999fc103a8c886d10384dddfeb01fedeb79701a6ccdff754f4e7dd26ccaf9317949ca50c90d7fb0788d7ed03a7baf3018d93d101819eeb6d99a724b38d238ad515ebbb09f6d506b6ab03a7c70192000601bb01c12085220c8d06001a01bb018b010100000e8702000c912bb7098615a7c5dcd1a509d7e5c1b0cb078d979ef0b7039da1eb909901f7fad9f08f0181f184b4d13b84eadddf23b68cebb90be7aef99309fcfd93ef09919adbd503a9d4b1a50385de9ec701ffb2d0e301a783e8c35590f0a126d9908f179bf0890c94d997078b82f103a8c6ef018dc2a50181c9c76dbdb324bf91238ad515f2d709f9f906b6ab03a8d30195000601bb01d52085220c9106001901bb010e86010200000dff02000c972bbd098615b28ac8d1a309dccacfc7ed0790d8edc5e1039eee9ac2cf01f8f5a9c1c90182b1a1f7d73ba283e4f923c7cf89af0bed9aade50a81f4d3e90995dcf5f303aba6f1a303879efcd10280b0f79501a7d6b5b555bafd8726eca1c917a7addf0c9adb81078ec3b703aa98e9018e88a3018289d16df3c524d197238ad515fdc109feef06b6ab03aaa501e0a375bd3cf32085220c970bd50ad70983038101e701a5694d372321150f0b07050301130dfe010201bf00230101000100
      (by decide) ⟨747, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1367component_01Block37 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,1,false⟩],1495,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1367component_01Block32 (.cons rankEight1155Head1367component_01Block22 (.cons rankEight1155Head1367component_01Block21 (.cons rankEight1155Head1367component_01Block20 (.cons rankEight1155Head1367component_01Block19 (.cons rankEight1155Head1367component_01Block25 (.cons rankEight1155Head1367component_01Block24 (.cons rankEight1155Head1367component_01Block23 (.cons rankEight1155Head1367component_01Block26 (.cons rankEight1155Head1367component_01Block27 (.cons rankEight1155Head1367component_01Block28 (.nil))))))))))))
      22 1225 0xa0a010e97020104000801bf01f32bab098615938daca9c509cec09fe4ab0786af8ee397039a95b5a1b901f68cece0ef0180f4b8fbf13acc99f2bf23948fc4d90bdc8596f309f3b49ccf08facfd8bf03a6bc89c502fe9ac89501fdbdd2c301a3e6e88954bf9bc126b480ef1785cda90c8983f706f9c09303a5afcf018cbac57f89956baed923e4f323c0e715bcc509e1ab06b6ab03a0b9018a000601bf01bf2085220bf30be708001701bf010e9502000d01bf010bfb2bbf098615b6f7eb8bc109dee58290ef0792a7f983eb039fccabb0a501f9ade6e9e30182ceecdbfd3bafbd86f323cfd7eac50beff2ce970a8497c2c30980d2d0e703ac87ebc103809bc5cd0280eb8da701a4d4f9a155ceaf8d26f589e317acd2d50c9dbdcb06fe969b03aaf9c3018ea8c17fdecd6bf6f123fcfb23e4f315cafd09e7f306b6ab03a2d1018b000501dd013be72085220bfb0bf309001801dd01f9010103000c07b801310e30180f040d02010402020201010210110007079b010ddf02000c872bd3098615dafab5cedd09ef94de9893079ea8e79a9f03a586f4ddb101fcd0f99eb70184aab3a8a93c93a2fb87248bc896d10c83edb29b0a95868c970989d785a303b1d7aedd03839d81e102849ae8eb01a5fa938556dea2f927b6beb717d3f2a10cb284ff078597a703b0c797019097dd0180dee16ce39524a18723fcfb15e0d109f1df06b6ab03a5f50190000601b801a32085220c8706001a01b801de01000505db010c8d2bd9098615e5e1cbfcbf09f489b9e79107a1f5eed49503a6d8bdf7db01fdced8ae9d0184eca28c833cb19b918d249dc3bdbb0c89ebe9e90a9a8dd5bd098e999fc103b3af9cbf0384dddfeb02859caad901a6ccdff75789b8f327ca8e9d17dfd5ab0cb89ab50788d7ed03b29ebd0190dfbf01819eeb6d99a724b38d23fcfb15ebbb09f6d506b6ab03a7c7018c000601b901c12085220c8d06001a01b901d701010000010700810dd302000c912bdd098609f7accc9be507a4a99ea5b903a7e499b3f701fea2c2b8e101859896cebf3cc595f59124a9c0acd70c8deae49d0a9dbdb18109919adbd503b4bf90ab0385de9ec70285f2d6cd01a783e8c357a69cef27d798e117e7c2870cbca8d9078b82f103b3ae8101918fab0181c9c76dbdb324bf9123fcfb15f2d709f9f906b6ab03a8d30193000601b501d52085210c9106001a01b501d201000501b501cb02000c972be3098609fca1a7eae307a7f6a5dfaf03a9b5e2cea101ffa0a1c8c70185da85b2993ce38e8b9724bbbbd3c10c93e99beb0aa2c4faa70995dcf5f303b696fe8d03879efcd10286f498bb01a7d6b5b557d1b2e927eae8c717f3a5910cc2be8f078ec3b703b585a70191d78d018289d16df3c524d19723fcfb15fdc109feef06b6ab03aaa50189000501b5013cf32085210c9707001a01b501ca010200000dc102000c9f2beb09860a82e7ccd48b07acdd8581f703abcd99c6d90280c7f5ddcf0186b1eeb7913d8b83d39f24d3b5b1f90c9be790d30aa9a4b1af099bdfee9b03b8b6e5e503899ffa890288a0f0a301a8c4c6cd588afae12884fdcf1882fec90ccadad7079399bf03b7a4af0192b6e50182df896ebbdd24e99f23fcfb168bf90a85b706b6ab03acbd01e0a375bd3d9b2085210c9f0bfb0ad70983038101e701a5694d372321150f0b07050301130dc0010201b8002b0101000100
      (by decide) ⟨747, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1367component_01Block38 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,1,true⟩,⟨1489,1,true⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 2671 0xe8d02000c912bb3098615a09eadd4e109d4bcac83cf078adfb9f1cb039c948ed6c501f7a5d5cdc30181c4bf909d3af0cb9ed323a9f9f8e50be3a8d2f709f9c79ea309919adbd503a8c2b4e10385de9ec701fedb868701a783e8c354f3d7ad26cbedc31793f4f50c90c3ab078b82f103a7b5a3018d91e10181c9c76dbdb324bf9122fed115f2d70187000701b701a8d302000601b701d52085220c9106001a01b7018c010200000e8502000c972bb9098615aadfcb8cc709d99fe7fa89078e9feeaeed039ddff7fe8301f89ffb98b5018284c6cfeb3b8ddaa4a523bbb695e30be99287a109febd85d50995dcf5f303aa94acc703879efcd101ffd981915b000601b4019fe5dd26def8b515abcaa50b96e9fb05c4b5e313000501b4018dd7c76df3c524d19722fed115fdc10f000701b401aaa502000501b4013cf32085210c9707001901b4010e84020006049c019f2bc1098615b8e19d81cf09dfcf8d98810792f5df80c5039fefd9ddab01f9c382d1cd0182d9fba4d33bb4c3d6bd23d2dbe78b0bf0f3f7d90a8584e4ed099bdfee9b03acaca1cf03899ffa89028180fac951000601b701d398b526f8b1cd15b9ccbd0b9e95e305c8878b13000601b701b4cf6ebbdd24e99f22fed1168bf90e000701b701acbd02000601b7019b2085210c9f06001a01b701f9010005049601f502000ca32bc5098615bfe285fc9309e2e6dfe6fd0795a0d7a9b103a0f7caccff01fa94c6ae99018384d5cf873bc7f8afc923deaecfdf0bf4e4eff50a88a8d4b9099ee1aaaf03adb89c93038aa0b8e50281d4f7a555000501b1014eecf1e127858e9915c0cdc90ba1ebd705c9efdf14000501b1018ee3936edfe924f5a322fed11693950f000701b101adc901f4a575bd3daf2085210ca30e001a01b101f401000506ef01eb02000cab2bcd098609e9968584f50799f6c7fb8903a387acaca701fbb7cde7b10183da8aa3ef3beee1e1e123f5d4a1870bfcc6e0ad0a8ef0b3d109a4e4a2d703afd0919b038ca1b69d0282fcf0dd4f000601ae01a0a4b9279ec7b115cecfe10ba997bf05cdc18713000601ae01c09b6fa881258dab22fed116a1cd0e000701ae01afe102000601ae01d72085200cab06001a01ae01ea01000602df01af2bd1098609ecadd7d3f1079ca1c0a3f503a48f9d9bfb01fc8991c3fd018484e4cea33c8296baed2481a789db0c80b7d8c90a9294a39d09a7e5deeb03b0dc8bdf038da1f4f90283d0edb94b000501b1014fb9fde527aba3fd15d5d0ed0bacedb305cfa9db14000501b1018feedf6fcc8d2599af22fed116a8e90f000701b101b0ed02000501b1013deb2085200caf07001a01b101e501000502df01d502000cbd2bdf098609f7c0b8e8a307a4b7e5b2ef03a7eae8a2e101fea6bec88701859aa0e2d93cc68ef2d724aa88f8810c8e82fdab0a9dd1e9e709b2aaf1b103b4c5f8cd0390e3d0bb0285f6e1fb4f000601ae0193f6bf27d7e88715ee94d70bb9da8905d5d88113000601ae0191cd70cab725c3bd22fed116c28b0e000701ae01b4d702000601ae01b12085200cbd06001a01ae01d4010006049001c12be3098609fad88bb79f07a6e2dddbdb03a8f2d992b501fef882a4d30185c4fb8d8d3cd9c3cbe324b5dbe0d50c91f3f5c70aa0f5d9b309b5acadc503b5d1f3910391e48f970286caded74b000601b101adcfeb27e4c4d315f595e30bbdaffd05d7c0d513000501b10191c09170eec325cfc122fed116c9a70f000701b101b5e302000601b101c52085200cc106001a01b101cf010005089001c902000cc72be9098609ffbbc7add907aaa39298fd03aabec2b9f301fff2a7efc501868582ccdb3cf6d2d1b524c797fdd30c97dda9f10aa5ebc0e509b9eec7e303b7a3eaf70393a4eda10287c8d9e14f000601b101d495ed27f7cfc515ffd7b50bc2f0eb05da9dd313000601b10185f771a4d525e1c722fed116d4910e000801b101b501000601b101e32085200cc706001a01b101c8010200000dc702000cc92beb09860a8187b0d59707abb8ceadb303ab82baf1dd02809b89ddeb01869aafe1f53d80acfdfb24cd81b1fd0c99d5e5ff0aa7bdb8cb09bbafa5ed03b7e9e8990393e58ccf0287f2d88f55000601a801e182c327fdfdeb168397fb0bc4dbe505db91fd13000601a8019d9971b6db25e7c922fed116d7df0e000701a801b7fb02000501a8013eed2085200cc907001a01a801c6010006048601cd2bef098607ade3c6d69f03ac8aabe1b10280eccdbab70186c58a8ca93d93e1d78724d8d49ad10c9dc6de9b0aaae1a89709beb0e28103b8f5e2dd0394e5cbab0288c6d4eb45000501af0150fadbef288adab7168a99870bc8b1d905dcfad114000501af0192cbdd71dae725f3cd22fed116defb0f000701af01b98702000601af018120851f0ccd06001a01af01c1010103000701af01bb02000cd32bf5098607b1a3fb93c103add69588ef0281e6f385a901878591cbf73db0f0dcd924ea90b7cf0ca3b092c50aafd78fc909c2f2fc9f03bac7dac30396a6a9b50289c4cff549000601af01a1a1f1289de5a91694dad90bcdf2c705dfd7cf13000601af0191c37290f92685d322fed116e9e50e000701af01bad902000601af019f20851f0cd306001a01af01ba01020000010700810db902000cd52bf7098607b2b9b7a7f703ae9a8dc0d902828fd4f3cf01879abee1913dbacb899f24eff9ebf90ca5a8ced30ab1a987af09c4b3daa903bb8dd7e50396e6c8e30289eecea353000601a801ae8ec728a493cf16989b9f0bcfddc105e0cbf913000601a801a8e572a2ff268bd522fed116edb30e000701a801bb9f02000601a801a920851f0cd506001a01a801b801000602d301db2bfd098607b5f9ebe59903afe5f6e897028389fabec10187dac6a0df3dd7da8ef12581b688f70cab9282fd0ab69eeee109c8f5f4c703bcdfcfcb0398a7a6ed028aecc9ad45000501ab0151d4d4c928b79ec116a2dcf10bd59eaf05e3a8f714000501ab0193eecb7c9e87269ddb22fed116f89d0f000701ab01bcf102000601ab01c722f31f0cdb06001a01ab01b101000503dd01a702000ce52c87098607bbe598cba703b2b9d0ffa90284d5e3e5ff0188c5a88ae13e889dedcf259ec58ec90cb4ecafc30abeb8c5df09d0b9caf903bfbdc1f5039ae8c3d3028cbec193490005019c015294f3f728d785ff16b49fcf0bdeb59105e7eec9140005019c0194e2f57c9e8726bbe522fed1178aa30f0007019c01bfcf020005019c013ff922f31f0ce507001a019c01a601020000000cf92c9b09860287edb6b4fb018a9aebdee53ee9a5ab8b25d8e399ed0cc8a188cf0aceebf3db09dfc0f7dd03c4f9a6c9039feafd9f028fe2b0df40000601960195b2d32996d4fb16d7a58b0bf0e2d505f0f9ed13000501960196cbc97c9e8726f7f922fed117aeaf0f0007019601c58b020006019601dd22f31d0cf906001a0196019101010000000cff2ca10986018adaf39eb33f86b4b0dd25ea9fb6eb0cce8abcf90ad3e1db8d09e48391fb03c6cb9eaf03a1abdba90290e0abe901a092df8353bbf8d529a9dfed16e1e6dd0bf6a3c305f3d6eb02f4da95019791af7c9e872789ff22fed117b9990de29306ffdd03c6dd01f4a57ffb40fb22f31c0cff0bd10ad70983038101e701a5694d372321150f0b07050301130d8b010100000d87020d020b080b051a010202111004050303010112050201b300450101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1367component_01Block39 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,1,true⟩,⟨1489,2,true⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 114 0xe01000560010e850200050601fb0100050601f50100050601eb0100050601e70100050601d50100050601d10100050601c90100050601c70100050601c30100050601bb0100050601b90100050601b30100050601a901000506019301000506018d020100000d8902010900450101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1367component_01Block40 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,2,true⟩,⟨1489,1,true⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 133 0xe01000573010e850200050601fb0100050601f70100050601eb0100050601e70100050601d50100050601d10100050601cb0100050601c70100050601c30100051f01bd020710191701060e120701011918190e050dbb020300000db91a00050601b30100050601a901000506019301000506018d020100000d8902010900450101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1367component_01Block41 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,1,true⟩,⟨1489,1,false⟩],1491,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1367component_01Block38 (.cons rankEight1155Head1367component_01Block39 (.nil)))
      17 1240 0xee50200050601dd0100050601c90100050601b70100050601ad01000506019b020100000e930208001f0aad010ee502000bd52af7098614b79287a6e509a4d9d4e38b06e7dbad8cf7038c9df1cbd901eddedde0cf7cc3f4949138cdb4e69f21fb9fd6f90ba98ac7d309c8ad94af08e484d5a903988f86e502f6d6f1e301f4efb7a301a0c9e7cf51cfe7e1258d80cf16a1b3c90bd4c5d706e7fdb5039787af0187d7e57cc8e3699fff238ad522fed11586b309c8dd06b6ab03989f018e000601b901a92085220bd506001a01b901e401000501b901db02000bdb2afd098614c1d3a4decb09a9bd90d9c506eb9be1ca99038de9daf39701eed983abc17d83fbd3df38eac3ebf1228cdbf3f70baef3fbfd09cda2fbe108e8c6efc70399e0fecb02f897cfed01f5edb2ad01a19cb4c151f9e68f25a08bc116aceda70bdac5b906ebbdfb0398d8e101889dcb7d88ed69d691239cdb22fed115919d09cdd306b6ab0399f1018d000501b9013ac72085220bdb07001a01b901da01000502f601c902000be72b89098614d6d5dfce9709b38488c6b906f29ccac4dd039181adc29301f0cdcec1a57e848ad2fb39a4e1f79522afd4adf30bbac6e4d109d78ecac508f1cba483039d84ee9702fb998c8101f7e9a8c101a2c1cea552cde2eb25c6a1a516c3e0e30be6c4fd06f2bf87039bfbc50189a9977e89816ac2b523c0e722fed115a6f109d7bf06b6ab039d95018d000601bd01832085220be706001a01bd01c801020000010700810eb702000bf32b95098614ebd89abde309bccb80b3ad06f99db3bfa103949980918f01f2c299d7897f8499d29739df8082b922d2cce7ef0bc699cda509e0fa99a908facfd8bf03a0a8dde302fe9ac89501f9e59ed501a3e6e88953a1dfc725ecb78916dad49f0bf2c4c106f9c093039f9ea9018ab4e37f89956baed923e4f322fed115bcc509e1ab06b6ab03a0b90197000601b901bf2085220bf306001a01b901b6010200000eab02000bfb2b9d098614f9d9ecb2eb09c2faa5d1a506fdf3a490f90396a8e1f0b701f3e5a190a17fd9cea6ff3a85e9b4d122e9f2b9970bcdfbbddd09e7c1f8c10980d2d0e703a2c0d2eb03809bc5cd01fb8d988d01a4d4f9a153d9ddaf2685f0a116e9f6c70bfac49906fe969b03a1b5c1018b91eb7fdecd6bf6f123fcfb22fed115cafd09e7f306b6ab03a2d10193000501b8013be72085220bfb07001a01b801aa01020000000c872ba90986158edca7a2b709ccc19dbe990784f48d8bbd0399c0b4bfb301f5d9eca6850180d9dda69b3ac087bff5238ceaf3930bd9cea6b109f1adc7a50989d785a303a5e4c2b703839d81e101fd898ea101a5fa938554adda8b26ac86851780ea830c86c3dd078597a703a4d8a5018c9db70180dee16ce39524a18722fed115e0d109f1df06b6ab03a5f501e0a375bd3ca32085220c87019e001a01b8019901000501b8010c8d2baf098615999dc4da9d09d1a4d9b4d30788b4c1c8df039b8c9de6f101f6d491f0f7018199e4e5e93add96c5c7239ea790910bdfb7dadb09f6a3aed7098e999fc103a7b6ba9d0384dddfeb01fe8789ab01a6ccdff754d7d8b926bf90f7178ca3e10c8cc3bf0788d7ed03a6a9d7018ce39d01819eeb6d99a724b38d22fed115ebbb0de29306ffdd03a7c701f4a575bd3cc12085220c8d0bd10ad70983038101e701a5694d372321150f0b07050301130e91010101b5001f0101000100
      (by decide) ⟨745, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1367component_01Block42 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,1,true⟩,⟨1487,1,true⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 2260 0x1104030101133510030332080904010f00070cdf0119040128080c180603021906100119011011000b0cdb01a32bc3098615bc88f8d1cd09e18fd9dfa3079482fdc5ef03a0aff39fe101f9e9c593870182ee91f7d93bbdd9cdd723d89c95810bf2dedcab0a86cb94e7099ee1aaaf03aceeb1cd038aa0b8e50281a8d0fb51000501ae014eecf1e126feb38715c0cdc90ba1ebd705c8f58114000501ae018ecacd6edfe924f5a322f8cf1693950f000701ae01adc902000601ae01af2085210ca306001a01ae01f701010000000cab2bcb098609e7bdf2e7ab0798d887b29703a2bfa6a2b901fb8cb0c7ef0183c3b7f4f13be4bca9bf23efbde5d90bfabfa1f30a8d91e3cf09a4e4a2d703af85f6c5038ca1b69d0282d0adc352000601b101a0a4b92797e7ef15cecfe10ba997bf05ccc5d913000601b101a7c56fa881258dab22f8cf16a1cd0e000701b101afe102000601b101d72085200cab06001a01b101ed01000505c501e902000caf2bcf098609ead4ffabaf079b82cca8ab03a3c6ffe3e501fbdde6a2a30183ee8af3bd3bf7edd7b323fb8ece850bfeafc4d70a90b58b8309a7e5deeb03b091d981038da1f4f90283a49be74f000501b1014fb9fde527a4c2a315d5d0ed0bacedb305ceae8514000501b1018fd6816fcc8d2599af22f8cf16a8e90f000701b101b0ed02000501b1013deb2085200caf07001a01b101e80100050de201d702000cbd2bdd098609f5e5eb99bd07a397bdc5f103a7a1f988bf01fdfae29ed9018583adaec73cbbdab88924a3e9bb9f0c8bf8beb50a9bf0d4f909b2aaf1b103b3faf1d30390e3d0bb0285c9dde54f000601b50193f6bf27d0fed915ee94d70bb9da8905d4db9f13000501b50190f8d370cab725c3bd22f8cf16c28b0f000701b501b4d702000601b501b12085200cbd06001a01b501d6010009049401d302000cc12be1098609f8fcf7ddc107a5c282bc8503a8a9d2c9eb01fecc97f98d0185ae80ad933ccf8be5fd24afbaa3cb0c8fe8e1990a9f93fcad09b5acadc503b586d48f0391e48f9702869dcc894f000601ae01adcfeb27ddd98d15f595e30bbdaffd05d6c3cb13000601ae01a78f70eec325cfc122f8cf16c9a70e000701ae01b5e302000601ae01c52085200cc106001a01ae01d2010006048e01c72be7098609fddfcac3c707a981e9eda303a9f598ebed01ffc6a8c0db0185edfceb853cec95eaeb24c0f3c08d0c95d195af0aa488f7bb09b9eec7e303b6d8a7e90393a4eda102879bb1bf4b000601b101d495ed27f0e0db15ffd7b50bc2f0eb05d9a08d13000501b10191ece971a4d525e1c722f8cf16d4910f000801b101b501000601b101e32085200cc706001a01b101cb01000505dc01c902000cc92be9098609ffab90e5c907aa978ca8ad03aab985ccc301ffef83adf5018683a6aaab3cf5eec1e524c6dbf4a30c97c9a6e10aa5dacb9509bbafa5ed03b79e99870393e58ccf0287c5a8d14f000601af01e182c327f78df5168397fb0bc4dbe505da94a313000601af01848771b6db25e7c922f8cf16d7df0e000701af01b7fb02000501af013eed2085200cc907001a01af01c801020000010700810dc502000ccd2bed098607acc1d19ec103abc0df8def0280c0b988a90186adf9a8f73d899fefd924d2acdccf0c9bb9c9c50aa8fdf2c909beb0e28103b8a9fbc30394e5cbab02889996f553000501a80150fadbef2883e8a9168a99870bc8b1d905dbfccf14000601a801b2c371dae725f3cd22f8cf16defb0e000701a801b98702000601a8018120851f0ccd06001a01a801c401000604a701d32bf3098607b081b8cfdf03ad8ca5aff10281bac9cff70186edf5e6e93da6a9f4c724e3e5f9910ca1a1fddb0aadf2edd709c2f2fc9f03b9fbcf9d0396a6a9b5028996fcab45000601d401a1a1f12896eff71694dad90bcdf2c705ded99113000501d40192f89d7290f92685d322f8cf16e9e50f000701d401bad902000601d4019f22ed1f0cd306001a01d401bd01010000011b0f0728010402020b23030c070301010112000000182f1e0f010101040c2d0b020c28000a06d4010cd52bf5098607b196db8ae903add09290c70281e3a4bd910187839fa68f3db082cbc124e9ceada70ca39a8f8d0aafc4c1b109c4b3daa903bac1c0bb0396e6c8e30289c0f3bd46000601ab01ae8ec7289d9d9116989b9f0bcfddc105dfcda713000601ab018fbb72a2ff268bd522f8cf16edb30e000701ab01bb9f02000601ab01a922ed1f0cd506001a01ab01bb01000502d301b502000cdb2bfb098607b4d6c2bc8703af9bd8b2c90282ddb584df0187c39be4813dcd8cd0af24fb87c9e90ca982c3a30ab4b9bcbf09c8f5f4c703bc9394950398a7a6ed028abed8f349000501a80151d4d4c928b0a4df16a2dcf10bd59eaf05e2a9e914000501a80193d5957c88d9269ddb22f8cf16f89d0f000701a801bcf102000601a801c722ed1f0cdb06001a01a801b401020000000ce52c85098607bac0eee3b903b1eef895f70284a8fba6e10188adeba0bf3dfdc88391259891ced70cb2db9a9d0abcd1df8109d0b9caf903bef0caab039ae8c3d3028c90accd4c0005019f015294f3f728d086e116b49fcf0bdeb59105e6eed7140005019f0194c9ab7c88d926bbe522f8cf178aa30f0007019f01bfcf020005019f013ff922ed1f0ce507001a019f01a9010100000d9502000cf92c9909860287c087eae5018a838a99bb3edebee8d525d2a5d8b30cc68cc8910acd82a48509dfc0f7dd03c4abb6d7039feafd9f028fb3d48143000601990195b2d3298fcae516d7a58b0bf0e2d505eff8b3130006019901b1d77c88d926f7f922f8cf17aeaf0e0007019901c58b020006019901dd22ed1d0cf906001a019901940100050199018f02000cff2c9f0986018ac386d7ad3efbc8edc325e3def4f50ccbf4fca70ad1f79f9309e48391fb03c5fd8ab103a1abdba90290b1b9b7019ff79add53bbf8d529a2d2b316e1e6dd0bf6a3c305f2d4f502f49a8b0196f7b17c88d92789ff22f8cf17b9990de29306fec303c6dd01f3fb7fe540fb22ed1c0cff0bcf0ad70983038101e701a5694d372321150f0b07050301130d8e010200000d89021101010110100317010101031b020b07010112050201b000390101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1367component_01Block43 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,1,true⟩,⟨1487,2,true⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 155 0xe91020100000e890800050601fd0100052201f9026e010202020315031817011818110501011102061600064c01ef0100050601e90100050601d90100050601d30100050601cd0100050601cb0100050601c50100050601bf0100052201bd0215024d0905030304300906020e000701010114050200000db50800050601ab01000506019501000506018f020100000d8b02010900450101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1367component_01Block44 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,1,true⟩,⟨1487,1,true⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1367component_01Block42 (.nil))
      23 1894 0xeef02000bd12af1098621f586db8ea914acd0e9eeff099ff698ecd106e49af8cfd5038ad288a49b01ece4b895dd7c83ecd4c338b0a5e0cd21e9e3b9fb0ba3a193a909c3b7acfd08e18399950396bd8eff02f5d6b38701f3f1bc9901a092df8351a5e9b324f9f5dd1695f9eb0bcec5f506e5d2b10395b5fd018791ff7c9e8768fbf322fed122f8cf14ff9709c5b906b6ab0397930194000601b601952085230bd106001a01b601ee0100050ab5010bd52af5098614b3d0b8d1bb09a38da5b0d506e6c5bdc5e9038bd9e1e5c701edb5edf0917caebfd38f38c3d78ec121f5b4a2a70ba791b68d09c6dad4b108e484d5a90397c8f1bb02f6d6f1e301f4c5aabd01a0c9e7cf51c1e3bf2586d091169dc9d70bd2c58906e7fdb50396c1b10187c0bb7cc8e3699fff238ad522f8cf1586b309c8dd06b6ab03989f018a000601b901a92085220bd506001a01b901e7010005068901df02000bdb2afb098614be8feee59509a7eff896db06ea85a4f787038da5a887c901eeaffeb7df7ceebc918138e0e193af2286edbee90bacf9eaa309cbcfcfbf08e8c6efc703999ac59502f897cfed01f5c38ff301a19cb4c151ebdad12599d7df16a981b90bd8c3e706ebbdfb039892bf018886957d88ed69d691239cdb22f8cf15919d09cdd306b6ab0399f1018d000501e4013ac72085220bdb07001a01e401de01020000230d070518180a080103010130020c0502010201140000000303020b200409040c5d1a4a0c2a000a0bc9010be72b87098614d38edb8cc909b1b59de2e706f184f3d9c30390bcb4cbcd01f0a49fc6fb7deeb58ce5399af59d8b22a9dff7ed0bb8cad2cf09d5b9c5db08f1cba483039cbdecc902fb998c8101f7bedadf01a2c1cea552bfc8f525bfe6fb16bff0fd0be4c1a306f2bf87039bb4db018991c97e89816ac2b523c0e722f8cf15a6f109d7bf06b6ab039d95018a000601b601832085220be706001a01b601cb01000601b601f32b93098614e88dc7b3fd09bafac3aef306f884c2bbff0393d3c18fd101f298c0d6977eeeae88c939d589a6e722ccd2b0f10bc49bbafb09dfa3bbf708facfd8bf039fe193fd02fe9ac89501f9baa5cb01a3e6e8895393b79925e5f69716d6e0c10bf0bedf06f9c093039ed6f7018a9cfd7f89956baed923e4f322f8cf15bcc509e1ab06b6ab03a0b90189000601b601bf2085220bf306001a01b601b901010000000bfb2b9b098614f68ce4f8f509c1a8dcb6fb06fcd9cca8a70395e2f492a901f3bbac8aff7fc3d485e139fbec82cf22e3f481c90bcbfc80c309e5ea8adf0980d2d0e703a1f8d8f503809bc5cd01fae2829301a4d4f9a153cbabb125ffaaff16e680990bf8bd8706fe969b03a0eddf018af9f57fdecd6bf6f123fcfb22f8cf15cafd09e7f306b6ab03a2d101e0a375bd3be72085220bfb019c001a01bb01ad01000504ae019d02000c872ba70986158b8bd1a0a909caee8283870783d99b8ae30398fa80d6ad01f5afcd9a9b0180c3cd81c53ab6808cab2386e6bacd0bd7cce8ef09efd480fb0989d785a303a59c80a903839d81e101fcddccff01a5fa9385549f99d526a5ba9b16fcefdd0c84bac3078597a703a48ffb018c85a90180dee16ce39524a18722f8cf15e0d10186000701bb01a5f502000601bb01a32085220c8706001a01bb019c010200000e9502000c8d2bad09861595cb87b48309cfd0d4e98d07879982bc81039ac5c6f8af01f6a9dde1e9018183c9bfb73ad38a919923989fd78f0bddb59d8509f4c8fc89098e999fc103a6edd4830384dddfeb01fddbb2b501a6ccdff754c990e726b8c1e91788a7bf0c8ab9a10788d7ed03a5e189018ccb8301819eeb6d99a724b38d22f8cf15ebbb018c000701b801a7c702000601b801c12085220c8d06001a01b8019401000504aa010c912bb10986159ccad696bf09d2e7e1ad910789c3c7b295039bcda0b9db01f6fb93bc9d0181ae9cbe833ae6bbbf8d23a3f0bfbb0be1a5bfe909f7eca3bd09919adbd503a7f9b6bf0385de9ec701feafa0d901a783e8c354e58af326c59c9d178ff7ab0c8eb8b5078b82f103a6ecbd018cf9bf0181c9c76dbdb324bf9122f8cf15f2d70183000701b701a8d302000601b701d52085220c9106001a01b7018f010100000e8702000c972bb7098615a78a8caa9909d7cab49397078d83aee3b3039d98e6dbdd01f7f5a483eb0181ee98fbf53b83c5c3fb23b5a9dbfd0be78df3ff09fce19ecb0995dcf5f303a9cb8a9903879efcd101ffad868f5b000601bb019fe5dd26d8a3eb15abcaa50b96e9fb05c3bbfd13000501bb018dbf996df3c524d19722f8cf15fdc10f000701bb01aaa502000501bb013cf32085210c9707001901bb010e8601020000010700810dfd02000c9f2bbf098615b589a9ef9109ddf8cd9b9f0791d8b8cfdb039fa899deb501f9988fb8d30182c3bef98d3baaa89fe323cccbacd50beeeeb9c70a83a7edb3099bdfee9b03abe2cf9103899ffa890280d4e2d7019ff79add4ed398b526f1d8d315b9ccbd0b9e95e305c78cd502f49a8b018e9c916ebbdd24e99f22f8cf168bf90de29306fec303acbd01f3fb75bd3d9b2085210c9f0bcf0ad70983038101e701a5694d372321150f0b07050301130dfc010201bf002b0101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1367component_01Block45 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,2,true⟩,⟨1487,1,true⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 165 0xe91020100000e890800053301ff02150f010b3b02040502141c190c050dfd020300000df902021b1616130204210b07050a06040e2800054801ef0100050601e90100050601d90100050601d30100050601cd0100050601cb0100050601c50100050601bf0100051e01bd020405010514182503010402012b02100c10050200000db51900050601ab01000506019501000506018f020100000d8b02010900450101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1367component_01Block46 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,1,false⟩,⟨1487,1,false⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1367component_01Block44 (.cons rankEight1155Head1367component_01Block43 (.cons rankEight1155Head1367component_01Block45 (.nil))))
      19 105 0x1562011802031b0835040718070f010109070302041213001760019701002260010eef0200050601e90100050601df0100051e01cd0205080201010d0c176d1f020e1e09160110050200000ebb1900050601af01000506019f020100000e9502010900230101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1367component_01Block47 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,1,true⟩,⟨1483,1,true⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 2376 0x2020219140202270301030101120f200404120000002102110815240a020219180c0207010101011229000b0e8c01a32bbf098615b4d6ddfcc109dde1cdcfef0791c7c9feeb039fa0c4c5a501f993c2dce30182c18ac8fd3ba99c89f323cbf79fc50beed2b5970a839095c3099ee1aaaf03abdadcc1038aa0b8e50280d084a751000501b1014eecf1e126f0fce315c0cdc90ba1ebd705c6ffc514000601b10199c16edfe924f5a322eccb1693950e000701b101adc902000601b101af2085210ca306001a01b101fd01000502df01f302000cab2bc7098609e48dceac9707969b86a0b303a1af9a8edd01fab5f688eb0183969396f53bcff1b8fb23e390eefd0bf6b0a4ff0a89d4c3cb09a4e4a2d703adf1c199038ca1b69d0281f7a78f4f000601ae01a0a4b9278aa8eb15cecfe10ba997bf05cacefd13000501ae018ef6996fa881258dab22eccb16a1cd0f000701ae01afe102000601ae01d72085200cab06001a01ae01f201000602df01af2bcb098609e7a3cedaab0798c4e4b19703a2b6c4f3b901fb878fdeef0183c0d7bdf13be39c90bf23eeddd6d90bfa9f9cf30a8cf6dacf09a7e5deeb03aefcf3c5038da1f4f90282caf8c34b000501b1014fb9fde52796feef15d5d0ed0bacedb305ccb6d914000501b1018fa4c56fcc8d2599af22eccb16a8e90f000701b101b0ed02000501b1013deb2085200caf07001a01b101ed01000502df01dd02000cbd2bd9098609f2b0cffbf107a0d6edebf503a6909ad3fb01fda3a9cbfd0184d5c6c6a33ca6f1c2ed2497aac1db0c87e3c0c90a98aeab9d09b2aaf1b103b2e4e3df0390e3d0bb0284efd5b94f000601ae0193f6bf27c3abfd15ee94d70bb9da8905d2e1db13000601ae01c6df70cab725c3bd22eccb16c28b0e000701ae01b4d702000601ae01b12085200cbd06001a01ae01dc010006049001c12bdd098609f5c6d0aa8507a380cbfcd903a797c5b8d701fdf4c3a2810185808aed9f3cba9c9ab124a2f7a9b70c8bd2b8bd0a9bd0c2a109b5acadc503b3f0968b0391e48f970285c3a6ed4b000601b101adcfeb27d0828115f595e30bbdaffd05d4c9b713000501b10190f58b70eec325cfc122eccb16c9a70f000701b101b5e302000601b101c52085200cc106001a01b101d7010005049001d102000cc72be3098609faa7d0efa307a6bf9995ef03a8e2c5cfe101feeea9e3870185bff1a7d93cd79c9dd724b4aac5810c91b8ecab0aa0c3e4e709b9eec7e303b5c1a1cd0393a4eda10286c0e0fb4f000601b101d495ed27e3838715ffd7b50bc2f0eb05d7a58113000601b101bacd71a4d525e1c722eccb16d4910e000801b101b501000601b101e32085200cc706001a01b101d0010005048a01cf02000cc92be5098609fbf2d186ad07a7d4889ea103a9a69b828f01ff96f6ce890185d593bb973ce0f1c9b924ba90f8ef0c93b0a8a50aa294f0a909bbafa5ed03b686fae30393e58ccf0286eac9d54f000601ae01e182c327e9ae89168397fb0bc4dbe505d898ef13000501ae0191d1e371b6db25e7c922eccb16d7df0f000701ae01b7fb02000501ae013eed2085200cc907001a01ae01ce010006078b01cd2be9098609ff88d1b4c107a9fde6af8503aaadc5e6eb01ffe890a48d0185ffd7e2933cf49ca0fd24c5dde0cb0c979fa0990aa5b787ad09beb0e28103b792ad8f0394e5cbab0287be9b894b000501ab0150fadbef27f6848d168a99870bc8b1d905da80cb14000601ab01808f71dae725f3cd22eccb16defb0e000701ab01b98702000601ab018122e1200ccd06001a01ab01c901000504b201c302000cd32bef098607adbcb3c89b03abf8c5fdf50280e1f6e5930186bfbe9ccd3d919ca4a324d790fc950c9d85d4870aaaaaa9f309c2f2fc9f03b8e3b8d10396a6a9b50288bbd59749000601ab01a1a1f1288985931694dad90bcdf2c705dcdc9513000601ab01c5d17bddfd2685d322eccb16e9e50e000701ab01bad902000601ab019f22e11f0cd306001a01ab01c2010200000dc102000cd52bf1098607aed1a2d0cd03acbc9bb0a302818ac3d0950186d4e0b08b3d9af1d08524dcf7b0830c9efd90810aabfbb5b509c4b3daa903b9a991e70396e6c8e30288e5bdf14f000601dc01ae8ec7288fb09516989b9f0bcfddc105ddd08313000501dc0192dce77bddfd268bd522eccb16edb30f000701dc01bb9f02000601dc01a922e11f0cd506001a01dc01c0010200000102160315167a02011817041004010110000000060302010112040318290302011924020203030101011630000a06a8010cdb2bf7098607b28fefe9e303ae879bc7ad028284aa919b018794c6eac53db7f1d3ab24eeaacbcd0ca4e3c3ef0ab0eed7fb09c8f5f4c703bafa9da90398a7a6ed0289e2f7ff46000501ab0151d4d4c928a2b19b16a2dcf10bd59eaf05e0abcd14000501ab0193a2a97bddfd269ddb22eccb16f89d0f000701ab01bcf102000601ab01c722e11f0cdb06001a01ab01b9010100000daf02000ce52c81098607b7f89b93dd03b0d9c6c3930283cfaaa8a50187fef1cbfb3de89cae95258baacef30caeb8efd10ab98491c509d0b9caf903bdd6db97039ae8c3d3028bb483c14f0005019c015294f3f728c288a516b49fcf0bdeb59105e4eef3140005019c019496977bddfd26bbe522eccb178aa30f0007019c01bfcf020005019c013ff922e11f0ce507001a019c01ae01020000000cf92c9509860286e5aad6b90189d3c78ee73ec8f1e3e925c5aad5bf0cc1e3c7950ac9af84d909dfc0f7dd03c38fd6f3039feafd9f028ed69ac5400006019c0195b2d32981b6b9070009019c01edf5bf030005019c0195fdf37bddfd26f7f922eccb17aeaf0f0007019c01c58b020006019c01dd22e11d0cf906001a019c0199010005019c010cff2c9b09860287df9197bf018a93adc9a13ee5f1e78f25d6ddf1890cc7c9fb830acea2a79f09e48391fb03c4e0e2b503a1abdba9028fd3d4d33a0006019601bbf8d52994b7bf070009019601f0d189030006019601c3b57bddfd2789ff22eccb17b9990e0007019601c6dd02000501960140fb22e11d0cff07001a019601930100050196010d832c9f0986018abdf1f09d3ef99cbed325e2aad8e50ccbb8f2f70ad1c4bea309e784ce8f03c5ec94e103a2ac9a850290a7a687019fc0929153d5d28129a18dc314a6b5c10ad189df05f2b8e502f399f70196f1e17bddfd27968322eccb17c0b50de29306fc8f03c7e901f3a77fb9418f22e11c0d830bcb0ad70983038101e701a5694d372321150f0b07050301130d8f0101019300390101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1367component_01Block48 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,1,true⟩,⟨1483,2,true⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 149 0xe9702000506018f020100000e830700051e01ff02040205020612181847010b06020202021200064e01f50100050601ef0100050601dd0100050601d90100050601d30100050601cf0100050601cb0100050601c50100050601c10100051e01bb021512211102020f0c1601010d0602030110050200000daf19000506019b010005060195020100000d9102010900450101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1367component_01Block49 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,1,true⟩,⟨1483,1,true⟩],1485,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1367component_01Block47 (.nil))
      25 2079 0x1070081000bcf2aeb098621e3c7d6989314a291b3dba5099b93c686cb06e0db919eb7038986c2829901ebeaa7ce8f7bc3f096d138939bdbdf21d8aa9db90b9db8df9309bec2b1ef08dfc2bb8b0394ebbba502f59693d901f2f3d6e3019ff79add50fbf2a124e6ee8f168ac2890bc8c79706e4bcef0393e4ef0186cca57c88d968e9ed22f8cf22eccb14fbc909c3e706b6ab0396cd0195000601bf018b2085230bcf06001a01bf01f7010005098b01f502000bd12aed098621e9b081c28d14a5d080f4bb099cdec69dd506e1f080a6e90389ca97b4c701ec92f4b9917bd992aa8f389cf187c121de90d1a70b9fb09b8d09c093bdb108e18399950395b194bb02f5d6b38701f39dbfbd01a092df835189eabf24ed9991168ea8d70bcac68906e5d2b10394aab10186e3bb7c9e8768fbf322fed122eccb14ff9709c5b906b6ab0397930193000601bf01952085230bd106001a01bf01f401000501bf01ef02000bd52af1098621f580d8968114accd9ba6e7099ff4c6cbe906e499deb7cd038ad1c299a301ece48e8f957c83d6d18b38b09bdf8521e9ddb9830ba39f938109c3b5d4b508e484d5a90396bcc6e702f6d6f1e301f3f190f101a0c9e7cf51a5dafb24f9ef951695f5f30bcec3ed06e7fdb50395b5b5018791e77cc8e3699fff238ad522eccb1586b309c8dd06b6ab03989f0193000601b901a92085230bd506001a01b901ee01000501b901e502000bdb2af7098614b78982f2a909a4d5c7918706e7d8abd0e3038c9cc2b0ad01edddf4d09b7cc3bd8bc538cd9be2ab21fb90d4cd0ba985c6ef09c8a8f6fb08e8c6efc703988dd2a902f897cfed01f4eecaff01a19cb4c151cfc3d5258cf09b16a1a9dd0bd4c0c306ebbdfb039785fb0187d7a97d88ed69d691239cdb22eccb15919d09cdd306b6ab0399f1018d000501e8013ac72085220bdb07001a01e801e4010005068f0105040101193b040202021b0908010102100804140000000304090d1b0f1405031d1803120201011028000a0bc8010be72b83098614cc80d289ad09ae97c89bc306eed5c6838f038fb2c2dec101efd1c1d2a77dc38a80b939879be8f7229df78be10bb4d2aecb09d28fbc8708f1cba483039bafe9ad02fb998c8101f6e9bf9b01a2c1cea552a3958925b2f2a716b891b10be0b9ef06f2bf87039aa7870188e2ad7e89816ac2b523c0e722eccb15a6f109d7bf06b6ab039d95018a000601b601832085220be706001a01b601d101000601b601f32b8f098614e0f8a1a0b109b7d9c9a5ff06f5d2e0b5bb0392c8c38cd501f1c58ed4b37ec2d6f5ad39c19befc322c0ddc2f50bc09f96a709dbf6819308facfd8bf039ed280b102fe9ac89501f8e4b3b701a3e6e88952f6e6bd25d8f4b316cef9850becb39b06f9c093039dc8930189edb17f89956baed923e4f322eccb15bcc509e1ab06b6ab03a0b901e0a375bd3bbf2085220bf30195001a01b601bf01010000000bfb2b97098614eef2d6858909be85ca82a706faa69cd7830394d798d68d01f2e7c280bb7f97dfc3a539e7f19ecb22d7f792ad0bc7fd868f09e2baaf9b0980d2d0e703a0e8e58903809bc5cd01fa8bd69f01a4d4f9a153aec7b525f2a0bb16de93bd0bf4aee306fe969b039fde9b018aca897fdecd6bf6f123fcfb22eccb15cafd0187000701bb01a2d102000501bb013be72085220bfb07001a01bb01b3010100000ea302000c872ba309861583eaa59c8d09c7c7cb8ce30781a3b789af0397ed9984a101f4db8f82c7018097acb8993aa1f1a59722faddc9c10bd3c9edeb09eca0f4a70989d785a303a48afc8d03839d81e101fc86cabb01a5fa9385548298e92698a2c716f4fb910c80a88f078597a703a2ffa7018bd58d0180dee16ce39524a18722eccb15e0d1018c000701bb01a5f502000601bb01a32085220c8706001a01bb01a201000501bb019b02000c8d2ba90986158ea68ce7cf09cca8cbd2810784e284a2c50399b8999bab01f5d4f5c3cd0180d792f2d33abef1a8bd238c90e58b0bd9b0a1d909f19496ed098e999fc103a5dc87cf0384dddfeb01fd8484c901a6ccdff754ac81c326aba3cd1780aefb0c86a4e50788d7ed03a4cfed018c9acf01819eeb6d99a724b38d22eccb15ebbb0186000701bb01a7c702000601bb01c12085220c8d06001a01bb019a01000501bb019502000c912bad09861595a3a799fb09cfbecc809507878be2b3a9039abfc4808701f6a68f99d1018181d799cf3ad29c80812397ddcce70bdd9f99cd09f4b6adf109919adbd503a6e7b9fb0385de9ec701fdd7d5fd01a783e8c354c7f1ff26b7f9d11787fc970c8aa2c9078b82f103a5daf1018cc8fb0181c9c76dbdb324bf9122eccb15f2d70186000701b701a8d302000601b701d52085220c9106001a01b7019401000501b7018d02000c972bb30986159fdf8ee5bd09d49fccc5b3078acaafccbf039c8ac4979101f79ff5dad70181c1bdd4893aef9c83a723a990e8b10be385cdbb09f9a9d0b70995dcf5f303a8b8c5bd03879efcd101fed5908b55000601b7019fe5dd26cafad715abcaa50b96e9fb05c1c8b113000601b7018ebd6df3c524d19722eccb15fdc10e000701b701aaa501f3a775bd3cf32085210c970e001a01b7018c010200000e8302000c9f2bbb098615add9c3ca9509dacbcda1db078f9debee87039e9999e0c901f8c2a986df018296c6a2813b95f1b2af23c0aab7e90beae3bda309ffedfebf099bdfee9b03aacfaa9503899ffa8901fffcb2f3019fc092914ed398b526e4a6df15b9ccbd0b9e95e305c597e902f399f7018deb956ebbdd24e99f22eccb168bf90de29306fc8f03acbd01f3a77fb93d9b2085210c9f0bcb0ad70983038101e701a5694d372321150f0b07050301130e82010201ba002f0101000100
      (by decide) ⟨742, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1367component_01Block50 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,2,true⟩,⟨1483,1,true⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 144 0xe9702000506018f020100000e850700051a01ff021830171206120403020c09020c0f00054c01f50100050601ef0100050601df0100050601d90100050601d30100050601cf0100050601cb0100050601c50100050601c30100051c01bb0218010204104a37090404030201020e050200000db117000506019b010005060195020100000d9102010900450101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1367component_01Block51 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,1,false⟩,⟨1483,1,false⟩],1485,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1367component_01Block49 (.cons rankEight1155Head1367component_01Block48 (.cons rankEight1155Head1367component_01Block50 (.nil))))
      21 113 0xd6a01f101000d6a01010305021817010a0e581207320e0d031011001768019d01002668010ef90200050601f70100050601ef0100050601e70100051c01d302271515190602050218180c0104080e050200000ec11700050601b50100050601a5020100000e9b02010900270101000100
      (by decide) ⟨742, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1367component_01Block52 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,1,true⟩,⟨1481,1,true⟩],1579,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      27 2253 0xcab2bc5098609e2b5bc8ecd0794fcc5d7c103a0e79484ef01fa8ad8e9a90182ffc0e7f73bc5cc80d923dcfab3cf0bf4a8e6c50a87f5f3c909a4e4a2d703ada7a6c3038ca1b69d0281cae3f54d000601b501a0a4b92783c9a915cecfe10ba997bf05c9d3cf13000501b5018eddc36fa881258dab22e6c916a1cd0f000701b501afe102000601b501d72085200cab06001a01b501f501000907d201f102000caf2bc9098609e5caf6b1e90797a5f0b5cd03a1eea7bba301fadbe4bd950183a9fde38b3bd8f3ad8523e8c59b830bf89789810a8b97c2b509a7e5deeb03aeb2c0e7038da1f4f902829ea6f14f000501e0014fb9fde527909d9515d5d0ed0bacedb305cbbb8314000501e0018f8be76fcc8d2599af22e6c916a8e90f000701e001b0ed02000501e0013deb2085200caf07001a01e001f001020000020202021207052b0c050201011b180c060401021400000002020c2528030201011e10020116022c000d038f01bd2bd7098609f0d682ad8b079fb6c5fef703a5c7abb9d901fcf7cda2cf0184bed392913c9cbd889f24918b84f90c85d981d30a96cd96af09b2aaf1b103b299dce50390e3d0bb0284c2d1a34b000601b10193f6bf27bcc2cf15ee94d70bb9da8905d1e4f913000601b101ade570cab725c3bd22e6c916c28b0e000701b101b4d702000601b101b12085200cbd06001a01b101df01000508f601db02000cc12bdb098609f3ebbcd0a707a1dff0dd8303a6cebef08d01fdc8d8f6bb0184e9908da53cafe4b4cb249cd5ecad0c89c7a48f0a99eee59b09b5acadc503b3a4f7890391e48f97028596949f4f000601de01adcfeb27c996bb15f595e30bbdaffd05d3ccad13000501de0190dc8970eec325cfc122e6c916c9a70f000701de01b5e302000601de01c52085200cc106001a01de01da01000504c10104051107180513050e0203181815020101120000001f040117190604140406030319191824000d04c501c72be1098609f8cbd4859107a59df0ea9503a8999c81db01fec2aab49d0185a8ebc6833cccdfb78d24ae8687bb0c8facd7e90a9ee19bbd09b9eec7e303b4f5debf0393a4eda1028693b8d94b000601ae01d495ed27dc949d15ffd7b50bc2f0eb05d6a7bb13000601ae01a1bf71a4d525e1c722e6c916d4910e000801ae01b501000601ae01e322db200cc706001a01ae01d301000604bf01c92be3098609fa96b196df07a6b2c6999b03a8dce5dcf501feeaf09e930185be8a83cd3cd6b38da324b3ebbb950c91a3e9870aa0b282f309bbafa5ed03b5bbabd10393e58ccf0286bd9a974b000601b501e182c327e2be93168397fb0bc4dbe505d79b9513000601b501b8d171b6db25e7c922e6c916d7df0e000701b501b7fb02000501b5013eed22db200cc907001a01b501d101010000010700810dcd02000ccd2be7098609fdabebb9fb07a8dbf0f7a703a9e3f993a901ffbbfbf1ff0185e8c6fee13ce9dab9cf24bfb6a2c90c95928bc30aa3d3d1df09beb0e28103b6c6c5f50394e5cbab028790dd9359000501dc0150fadbef27ef91ff168a99870bc8b1d905d982c914000501dc0191e6f571dae725f3cd22e6c916defb0f000701dc01b98702000601dc018122db200ccd06001a01dc01cc0102000003010301010411031827040101031718010c07010104160000000b0e03191009181601191003051503011030000a08fe010cd32bed098607ac99f184b903abaed6a4f70280b5cdafe10186a8a2b7bf3d86d5bc9124d0e6bdd70c9af7bf9d0aa8c6888109c2f2fc9f03b897adab0396a6a9b502888e81cd46000601a801a1a1f128828fe11694dad90bcdf2c705dbddd713000601a801acab7bc8cf2685d322e6c916e9e50e000701a801bad902000601a8019f22db1f0cd306001a01a801c501000603fb01d52bef098607adaec6b3bf03abf2a080910280de9399d70186bdc0f5893d90a992a724d6cbf1b10c9ceed0bb0aaa96efb709c4b3daa903b8dcfabd0396e6c8e30288b7e38b45000601ab01ae8ec72888b9d716989b9f0bcfddc105dcd1b113000501ab0192c3bd7bc8cf268bd522e6c916edb30f000701ab01bb9f02000601ab01a922db1f0cd506001a01ab01c3010100000dbd02000cdb2bf5098607b0ecc6c0d103adbcfd91df0281d7e4d7b90186fd9cade73dada494e924e7fc8cbf0ca2d484950aaf89a5d909c8f5f4c703baade1f30398a7a6ed0289b587c54f000501a80151d4d4c9289bb7b916a2dcf10bd59eaf05dfacbf14000601a80188f37bc8cf269ddb22e6c916f89d0e000701a801bcf102000601a801c722db1f0cdb06001a01a801bc01020000000ce52bff098607b6d3f1abef03b08eedd9e10283a2c1e9870187e7b4e1d93dddc6c3d72584f78f810caca7daab0ab79daae709d0b9caf903bd89e3cd039ae8c3d3028b85eefb4c000501a2015294f3f728bb898716b49fcf0bdeb59105e3ef8114000501a20193fccd7bc8cf26bbe522e6c9178aa30f000701a201bfcf02000501a2013ff922db1f0ce507001a01a201b101000601a201f92c93098603b5b2cee9e50286b7fc8ca30189bbe5c9bd3ebe8ba1b325beed94850cbfcf86d70ac7c5b58309dfc0f7dd03c2c1e781039feafd9f028ea7bde73f0006019c0195b2d328faaca3070009019c01ecf485030005019c0195e4817bc8cf26f7f922e6c917aeaf0f0007019c01c58b020006019c01dd22db1e0cf906001a019c019b010005019c010cff2c9909860287b1cdca850189fbc1829b3edb86a3f525d09daf930cc5b4bab10accb7eba509e48391fb03c492ceb703a1abdba9028fa4e2a13a0006019601bbf8d5298daa85070009019601efcf93030006019601a9b77bc8cf2789ff22e6c917b9990e0007019601c6dd02000501960140fb22db1d0cff07001a019601950100050196010d832c9d0986018aa5fdfdaf3eeeadd0a125dbe896c70cc9a2dced0acfd9ba9109e784ce8f03c59de8db03a2ac9a85028ff8a59d019fa4cdeb53d5d2812999fdf114a2f4fb0acf9ee505f1b6c702f2d9ed0196d7db7bc8cf27968322e6c917c0b50de29306faf503c7e901f2fd7fa3418f22db1c0d830bc90ad70983038101e701a5694d372321150f0b07050301130d910101019300330101000100
      (by decide) ⟨789, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1367component_01Block53 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,1,true⟩,⟨1481,2,true⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 173 0xe99020005060191010005060187020100000e810700050601f70100053301f3022633050302010110200c0b020c050df1020300000de10218011b3013021a100605110201030e2800051a01db0100051a01d5020e1e12181701082a120201020c0f00051e01d30100050601cd0100051801c7021e1d0118301c110612040a050200000dc51300050601bd0100050601b301000506019d010005060197020100000d9302010900450101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1367component_01Block54 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,1,true⟩,⟨1481,1,true⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1367component_01Block52 (.nil))
      28 2393 0xbcb2ae5098621d28ed49aa51497d5cc8fe30996b2c5c1ad06dd9cc485a10387bbc1eb8f01eaf0c18d897b8489dc9737f69bd8b921c6f781ef0b97d2aba509b9cf8fa908dcc0fef703939aafe302f495d4fd01f1f69cd5019fc0929150d289c724d3ed8915ff8e9f0bc2cac106e291eb039294a9018686e37bddfd68c5e122eccb22e6c914f4ad09c0c306b6ab0395c10191000501bc0139f72085230bcb07001901bc010f8102000604bc01cf2ae9098621dddda9f0e1149ed1ccaa870999c7ffe4c906dfc5eee3ad0388c2d5a1c301ebc1cce0f57baec6d7ab3889c384e521d2c1e9a30b9bc0cde109bcf0de9508dfc2bb8b0394a5ca8702f59693d901f2c9dfd1019ff79add50edf59b24e0c0f51686da930bc6c7cd06e4bcef03939f950186b5877c88d968e9ed22f8cf22e6c914fbc909c3e706b6ab0396cd018f000601c0018b2085230bcf06001a01c001fb01000a01c001d12aeb098621e3c4d4dbff14a28fccb799099b92dcf69706e0dac492b30389869efcdd01ebea92caeb7bc3e594f5389396dafb21d8a79cfd0b9db7deff09bec1c5cb08e18399950394eb979902f5d6b38701f2f3c18f01a092df8350fbeb8524e6eaeb168ac08d0bc8c69306e5d2b10393e4cb0186cc997c9e8768fbf322fed122e6c914ff9709c5b906b6ab039793018f000601c001952085230bd106001a01c001f7010103000707d5010bd52aef098621ef93aab2bb14a98bccd1bd099ea89799b306e383eef0bf038a8db2b39101ecbb9e9ed77beea2908938a6be87a721e3f284b10ba1a681bb09c1e394b708e484d5a90395f6b1bd02f6d6f1e301f3c7848b01a0c9e7cf5197d6d924f3bed716928c810bccc39f06e7fdb50394efb70186fabd7cc8e3699fff238ad522e6c91586b309c8dd06b6ab03989f0190000601b601a92085230bd506001a01b601f101000507d1010bdb2af5098614b3c5ccf8f309a388aece9d06e6c1eefdd1038bd88fc4df01edb4efdcb97cadfdc8e738c3b989e921f5a29fbf0ba78bb59509c6d5cad908e8c6efc70397c798f302f897cfed01f4c4a8c501a19cb4c151c1b8972586bcb9169dbdef0bd2bef106ebbdfb0396bfd90187bff37d88ed69d691239cdb22e6c915919d09cdd306b6ab0399f1018a000501d3013ac72085220bdb07001a01d301e70101000073040c0b0213052704020101011602181603170009038c01d502000be72b81098614c8b9cdc7df09acc8ddb7f106edbdef97f5038eedc9e7fb01efa892d7fd7dadb4baa338fdaf8eed229882d5db0bb2d69cc909d0bab79d08f1cba483039ae8e7df02fb998c8101f6bef1b901a2c1cea55294fb9325acb7fd16b4a1cb0bdeb69506f2bf870399e09d0188cadf7e89816ac2b523c0e722e6c915a6f109d7bf06b6ab039d9501e0a375bd3b832085220be70199001a01b901d4010200000ec302000bf32b8d098614ddadce96cb09b6898ca1c506f4b9efb299039283848b9701f19bb5d3c17eacebabdf39b7a593f122bae38bf70bbea183fd09da9fa3e108facfd8bf039e8ab6cb02fe9ac89501f8b9baad01a3e6e88952e8be8f25d2b3c116cb85a70beaadb906f9c093039d80e10189d5cb7f89956baed923e4f322e6c915bcc5018a000701d301a0b902000601d301bf2085220bf306001a01d301c2010200001f030116110802270301030131090c010201121800070a82010eb702000bfb2b95098614eba5cecb9309bcb480e7fd06f98cc4eeb1039491aaf7ff01f2bdccfb997f81e5a28739ddf3ecc922d1f8dadf0bc5fdc8f509e0e2c1b90980d2d0e703a0a0eb9303809bc5cd01f9e0c0a501a4d4f9a153a095b725ebdb9916da9d8f0bf2a7d106fe969b039f96b9018ab2937fdecd6bf6f123fcfb22e6c915cafd0185000701bc01a2d102000501bc013be72085220bfb07001a01bc01b60102000001070081000c872ba10986158099cf99ff09c5f4afd1d1078088c588d50397a6e59b9b01f4b0eff6dd0180819c93c33a97e9f1cd22f4d990fb0bd1c8b0a909eac7adfd0989d785a303a3c2b9ff03839d81e101fbdb899901a5fa938553f3d8b32691d6dd16f180eb0bfe9ef5078597a703a2b6fd018bbcff0180dee16ce39524a18722e6c915e0d1018d000701b801a5f502000601b801a32085220c8706001a01b801a501000601b8018d2ba70986158ad3cfc1b509cad4c786bb0783c6c595e70398f1c2ace901f5aac1b4bf0180c0f7cca13ab4e4f48f238689ac890bd7ade48309efb9e49f098e999fc103a593a1b50384dddfeb01fcd8add301a6ccdff7549db9f126a4d4bf16fcb2d90c849ac70788d7ed03a4879f018c82b501819eeb6d99a724b38d22e6c915ebbb0182000701b401a7c702000601b401c12085220c8d06001a01b4019d01000601b401912bab09861591cfcfdbd909cdea81a9d70785efeff3f30399f8d5e39d01f5fbcd88ab0180ebb4c7b53ac88ca0bb2391d493bd0bdb9c86bf09f2dbb38b09919adbd503a69ebbd90385de9ec701fdabf0cf51000501b4014df99fdb26b1a8ab15a188d30b91a98d05bdf3bd14000601b401b0d96dbdb324bf9122e6c915f2d70e000701b401a8d301f2fd75bd3cd52085210c910e001a01b4019701000601b401972bb10986159c89d0838f09d2ca98dec10789adf08185039bc3b2f4eb01f6f59ec68d0181ab9080933ae587a2fd23a384aecb0be181ba9909f7cde9ad0995dcf5f303a7efa38f03879efcd101fea9958951000601b4019fe5dd26c4a68d15abcaa50b96e9fb05c0cecb13000501b4018cf68f6df3c524d19722e6c915fdc10f000701b401aaa502000501b4013cf32085210c9707001a01b4018f01000601b4019f2bb9098615aa81d0b7d709d8f58da4f9078e80c5bd9d039dd1d9e1d301f897b5ede501828089f6bb3b8bd5fbd523ba99fdb30be8ddff9109fe918785099bdfee9b03aa85d7d703899ffa8901ffd09b8151000601b401d398b526ddcde515b9ccbd0b9e95e305c49db313000501b4018dd2d76ebbdd24e99f22e6c9168bf90f000701b401acbd02000601b4019b2085210c9f06001901b4010e8502000501b4010ca32bbd098615b0fdd0d1fb09dc8ac7c8950790a9f09ba9039ed8ed988701f8e8c1c1d10182aac6f1cf3b9efda88123c5e4e4e70beccca1cd0a81b2d5f1099ee1aaaf03ab90f1fb038aa0b8e50280a3ddfd019fa4cdeb4eecf1e126eaa1d115c0cdc90ba1ebd705c684e702f2d9ed018e80fb6edfe924f5a322e6c91693950de29306faf503adc901f2fd7fa33daf2085210ca30bc90ad70983038101e701a5694d372321150f0b07050301130dff010101b100370101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1367component_01Block55 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,2,true⟩,⟨1481,1,true⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 186 0xe99020005060191010005060187020100000e810700050601f70100053501f302130710081e1f0602020118080d1c0e050df1020300000de1021409031f112f0108250c020204082900061c01dd0100051c01d50204012f01175d15060f03071809100e1100052801d30100050601cd0100052201c7021b0202191719060b050101131a0309020203010814050200000dc51d00050601bd0100050601b301000506019d010005060197020100000d9302010900450101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1367component_01Block56 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,1,true⟩,⟨1481,1,false⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1367component_01Block54 (.cons rankEight1155Head1367component_01Block53 (.nil)))
      21 112 0xf830200050601fd0100050601f90100050601f30100050601e90100052301d702120b1f18181302020117100602011201020412050ed51800052301c50100052301b9021a03050c0e0c0c2b022a021003030204030112050eb7020300000ea7020100000e9f02012600270101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1367component_01Block57 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,1,false⟩],1483,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1367component_01Block51 (.cons rankEight1155Head1367component_01Block46 (.cons rankEight1155Head1367component_01Block37 (.cons rankEight1155Head1367component_01Block36 (.cons rankEight1155Head1367component_01Block35 (.cons rankEight1155Head1367component_01Block41 (.cons rankEight1155Head1367component_01Block40 (.nil))))))))
      21 137 0xee70200050601dd0100050601cb0100051d01b9023210082502021f0a200501010c050eb71200054d01ad01000506019b010005470193020103002063010ed7021506070c06102015010101300d020402030112050ed5020300000ec31f00050601b30100050601a7020100000e950204020202192e02130201240512100e05021900230101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1367component_01Block58 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,1,true⟩,⟨1471,1,true⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 2411 0xe8f02000ca32bb30986159ec08dfd9d09d3d7a9a1d3078a95afa9df039bf2b8b5f101f791bbb9f70181b9f4bce93aebe3bec723a788bf910be2adbfdb09f8df97d7099ee1aaaf03a89fdd9d038aa0b8e501fec69eab56000501b7014eecf1e126c8d9f715c0cdc90ba1ebd705c19f9114000601b701869d6edfe924f5a322c8bf1693950e000701b701adc902000601b701af2085210ca306001a01b7018e010200000e8502000cab2bbb098615acac88c19509d9fce0fadb078ee482eb87039dfef5d3c901f8b2c6cbdf01828ea4fd813b9290e7af23be8a8ae90bea83aea309ff9ce3bf09a4e4a2d703aab4a195038ca1b69d01ffec93f35b000601b401a0a4b926e1ebdf15cecfe10ba997bf05c4eae913000501b4018de2956fa881258dab22c8bf16a1cd0f000701b401afe102000601b401d72085210cab06001901b4010e84020006049301af2bbf098615b3a285e39109dd8fbce79f07918baccbdb039f8594a2b501f9838c94d30182b8bd9d8d3ba5a7bbe323c9caf0d50bedeea5c70a82bbc9b309a7e5deeb03abbec391038da1f4f90280bf8ed751000501ae014fb9fde526eeb4d315d5d0ed0bacedb305c6d0d514000501ae018e90916fcc8d2599af22c8bf16a8e90f000701ae01b0ed02000501ae013deb2085210caf07001a01ae01ff01000608fc01bd2bcd098609e890fea38d079994fede8103a2daffb6af01fb9cffd3e90183cc928db73be8b6e39923f1edd58f0bfba4c7850a8de7ae8909b2aaf1b103afa2ba830390e3d0bb0282e1bcb54b000601b10193f6bf279ab3e915ee94d70b000508fc01ccf58f03000601b101b18370cab725c3bd22c8bf16c28b0e000701b101b4d702000601b101b122bd200cbd06001a01b101ed01000504c101e902000cc12bd1098609eba3da8fd1079bbca8bed503a3e19e859b01fbedc59cdd0183f6aaadc33bfbcdb7cd23fdaebafb0bff8fbea90a918693fd09b5acadc503b0acdbff0391e48f970283b4b7994f000601ae01adcfeb27a6fcdd15f595e30bbdaffd05cedafb13000501ae018fdeff7adde925cfc122c8bf16c9a70f000701ae01b5e302000601ae01c522bd200cc106001a01ae01e80100060aa101c72bd7098609efffe3f2b7079ef7a78fd303a5aacbfbbd01fce6adca8b0184b5ceddd53c98afb69b248ecfd3dd0c84eff19f0a95f4aceb09b9eec7e303b1fc8ef90393a4eda10284b0efaf4b000601e201d495ed27b9ea8b15ffd7b50bc2f0eb05d1b3dd13000601e201a3f97adde925e1c722c8bf16d4910e000801e201b501000601e201e322bd200cc706001a01e201e10100050a9401010330160e0303020101010b0e150c060405011400000020020206123c0403041c10050c08020127000e038d01c92bd9098609f1c991e8d907a08afbfffd03a5eddba2f301fd8ed0aec50184cadaeddb3ca1fae0b52494b086d30c86e5acf10a97c3dfe509bbafa5ed03b2c19ff70393e58ccf0284daace14b000601b101e182c327c08ec5168397fb0bc4dbe505d2a6d313000601b101baf77adde925e7c922c8bf16d7df0e000701b101b7fb02000501b1013eed22bd200cc907001a01b101df01000504bb01db02000ccd2bdd098609f4dbedd59d07a2b2a5e0d103a6f3f9f1df01fddf95f7b90184f4f38de73cb591b4e9249ff0ecbf0c8ad0a4950a9ae2c5d909beb0e28103b3cbc1f30394e5cbab0285ada7c54f000501dc0150fadbef27ccd7b9168a99870bc8b1d905d48cbf14000501dc0190e8f37adde925f3cd22c8bf16defb0f000701dc01b98702000601dc018122bd200ccd06001a01dc01da010200001b0405182219010a01190f0918010e000000041126250101010101181502010c07040101122a000a09a6010cd32be3098609f9b7f7b88307a5eda4b1cf03a8bda7e88101fed7fea4e70185b497bdf93cd1f3b3b724b19285a10c90b0d78b0a9fd0dec709c2f2fc9f03b59af4ed0396a6a9b50286a9dfdb4c000601ae01a1a1f127dfc4e71694dad90bcdf2c705d6e5a113000601ae01aded7adde92685d322c8bf16e9e50e000701ae01bad902000601ae019f22bd200cd306001a01ae01d301010000000cd52be5098609fb81a5aea507a780f9a1f903a980b78fb701ff80a189a10185c9a3cdff3cdbbeddd124b6f2b8970c92a692dd0aa1a091c109c4b3daa903b5e085eb0396e6c8e30286d39d8d52000601ab01ae8ec727e5e9a107000901ab01d7d89703000501ab0191c4eb7adde9268bd522c8bf16edb30f000701ab01bb9f02000601ab01a922bd200cd506001a01ab01d1010100000dcb02000cdb2beb098607aabbf7f2f703aac9e585d901fff989b6cf018688c7fe913cf8a0dc9f24c893d0f90c9886c5d30aa68eaaaf09c8f5f4c703b7afb8e50398a7a6ed0287cfd5a34f000501ab0151d4d4c927f8d6cf08000901ab01dab0f903000601ab0189e57adde9269ddb22c8bf16f89d0e000701ab01bcf102000601ab01c722bd1f0cdb06001a01ab01ca01000503f401bf02000ce52bf5098607b09ea0a4c903ad99b1cae70281c2b7acf10186f284ceaf3da899afa124e4f5cfc70ca1d1efed0aae9ba99109d0b9caf903ba898ddb039ae8c3d302899f889d019e9af8ad5294f3f728988cf156000901a101deefc703000501a10192fcdb7adde926bbe522c8bf178aa30f000701a101bfcf02000501a1013ff922bd1f0ce507001a01a101be01020000000cf92c89098603b2b8cad5830284d59399b50188c4fdeeeb3e888ad5a5259eb9cce30cb4e8c4a10abeb5a6d509dfc0f7dd03bfbcb7c7039feafd9f028cbdee917a84ec9f4a000501a801d6f9b503000901a801e7ece303000501a80194e2c77adde926f7f922c8bf17aeaf0f000701a801c58b02000601a801dd22bd1e0cf906001a01a801a9010103000602c6010da302000cff2c8f098603b481f8cba50285cdfbc6e3018984a29efd3ea4ecd3f325afdae5c50cbac8f7970ac3a3bfc309e48391fb03c18beac103a1abdba9028dbaa6a77abdb4a9480005019e01e9e6e3030009019e01eac5c5030006019e01a7c17adde92789ff22c8bf17b9990e0007019e01c6dd020005019e0140fb22bd1e0cff07001a019e01a2010200000d9f02000d832c93098602869ec18fd70189aebabf893eb883a8a725bb9bcbb10cbeb3eebb0ac6c2a5b709e784ce8f03c2968cbd03a2ac9a85028e8da18b7ae38f8549eab89528f6afd71491b29d0ac6888305ecabb102f099bb0195d5bd7adde927968322c8bf17c0b50de29306f4f303c7e901f1ab7eb5418f22bd1d0d830bbf0ad70983038101e701a5694d372321150f0b07050301130d9e010200000107008101a700370101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1367component_01Block59 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,1,true⟩,⟨1471,2,true⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 222 0xea9021201020501193c091b0b0a03090303020501010114050200000ea10206010105011206190c0979013115030110050e9f020300000e95390005060191010005060185020100000e810700050601ef0100050601eb0100050601e30100051e01e10209010802020330180711240b0a070108101300052401db0100052401d50215060202020101052c2309020131110212000501010116050200000dd30800050601cb0100050601c10100050601ab020100000da502130c0203182c19021911040101011102020412050da3020300000da102012600450101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1367component_01Block60 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,1,true⟩,⟨1471,1,true⟩],1473,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1367component_01Block58 (.nil))
      28 2434 0xf9702000bc92ad9098621afa2d396f11482e1cbc0f7098cf296d7d906d6a0c3eafd0384a687c7f301e8fd9e91c57a84d2eadb37bca5d3b521a496cbd30b8c87c3f109afeaa2e508db80a0ed038ff8e0f702f3d5b5cf01effbd3e1019fa4cdeb4ffec6cb24adf1c515e8aac30bb6d39d06e0fca9038ef3e50184fbf77bc8cf68b3db22e6c922c8bf14f0df09bef106b6ab0394fb0194000601bc01ed2085230bc906001a01bc019601000607c001cb2adb098621b584fbc8c314869cca91f5098ebbc4cdfb06d7b498dba70384e996efa901e9a5c0f5ff7a99defae137c5f0fdcf21a9f6fec90b8dfcffc309b1b9d5df08dcc0fef70390bdf1f502f495d4fd01f0a59193019fc09291508cb0b124b495ff15ec8d990bb8d08706e291eb038fb8df018592f57bddfd68c5e122eccb22c8bf14f4ad09c0c306b6ab0395c1018f000501c30139f72085230bcb07001a01c30193010103000604c1010f8d02000bcf2adf098621c0c9ccabe7148d92c7b3f10991cea0babf06d9dbc2bbfb0385efb5be9501e9f686bef37ac3f79aed37d987d28321b5b7e4b50b91e7f6e709b4d8bbd308dfc2bb8b0391c893f102f59693d901f0f88bf7019ff79add50a883fd24c0def315f3d2c50bbcc9db06e4bcef0390c2d30185c0f17c88d968e9ed22f8cf22c8bf14fbc909c3e706b6ab0396cd01e0a375bd3a8b2085230bcf01a0001a01bf018c01000501bf018902000bd12ae1098621c6abf4ddb91490cdc684ef099397ceb0e106daef97aca50386b2c4e5cb01ea9ea9a3ad7ad983aaf337e2d2fc9d21bb9897ab0b93ddb2b909b6a7eecd08e183999503928da4ef02f5d6b38701f1a1c9a901a092df8350b5ede324c783ad15f7b59b0bbec6c506e5d2b1039187cd0185d7ef7c9e8768fbf322fed122c8bf14ff97018a000701bf01979302000601bf01952085230bd106001a01bf0188010200000f8302000bd52ae5098621d1f0c5c0dd1497c3c3a6eb0996aaaa9da506dd96c18cf90387b8e3b4b701eaeeeeeca17b839bcaff37f5e9d0d121c6d8fd970b97c8a9dd09b9c6d4c108e484d5a9039397c6eb02f6d6f1e301f1f4c48d01a0c9e7cf50d1c1af24d3cca115fefac70bc2c09906e7fdb5039291c1018685eb7cc8e3699fff238ad522c8bf1586b30190000701c301989f02000601c301a92085230bd506001901c3010f8201020000010700810ef902000bdb2aeb098621e397bed5d314a1f4bf99e5099b86b4808b06e0d1bfddf703898291aad901ebe7d799cf7bc2bffb913892cbcf9f21d7fa95f90b9da8dcd309beb4edaf08e8c6efc70394e6f9e502f897cfed01f2f0fca301a19cb4c150fafee124e6b9cf168aa2c90bc8b6d706ebbdfb0393e0af0186cae57d88ed69d691239cdb22c8bf15919d0195000701b60199f102000501b6013ac72085230bdb07001a01b601f801000504a8010be72af7098614b6d6b6ffd909a4bec7c5d706e7c7bcfff3038c94ed979d01edd9a7f4ab7cc188dbb538cc8fccbb21fabcc7bd0ba8e9c2bf09c8919f8b08f1cba483039885dfd902fb998c8101f4e9eccf01a2c1cea551cdf9c5258c94ab16a0f2cd0bd4a3d306f2bf870396fe8b0187d4d97e89816ac2b523c0e722c8bf15a6f10181000701b9019d9502000601b901832085220be706001a01b901e501000504a901d302000bf32b83098614cbb8aee5cd09adf6db8ba306eebdbaa1ef038fa7c983e101efcaf8cf877dbfd1bbd93985d3c9d7229cfef9810bb4aaa8ab09d1edd0e708facfd8bf039ba4c5cd02fe9ac89501f6e2dcfb01a3e6e88952a0f4a925b1ef8716b7c2d10be090cf06f9c093039a9be70188decd7f89956baed923e4f322c8bf15bcc50184000701b901a0b902000601b901bf2085220bf306001a01b901d201000507d401c702000bfb2b8b098614d9a4a9a9c509b49c92e4ab06f38c8de3970391b486a1b901f0ec83e0ef7e9481fbf139ac80f2bf22b480c4d90bbc8096f309d8ab9ccf0980d2d0e7039db989c503809bc5cd01f888d2c301a4d4f9a152d89bc125cb80ef16c6cda90be883f706fe969b039cafcf0189bac57fdecd6bf6f123fcfb22c8bf15cafd0184000701b701a2d101f1ab75bd3be72085220bfb0e001a01b701c601000507d2010c872b97098614ee86a18fb909bdd4a6a9f706fa828b85930394c6e28dfd01f2ddd4bbcb7f92cadc9539e5c4efdb22d6c2f69d0bc7c0fcdf09e287ceab0989d785a303a0d7efb903839d81e101fa81c2ef01a5fa938553ab96a525f0dbcb16dd9dad0bf3f0f3078597a7039fcdab018ac4b90180dee16ce39524a18722c8bf15e0d10182000701b601a5f502000601b601a32085220c8706001a01b601b5010100000ead02000c8d2b9d098614f8b79d82b309c2b0b08cdd06fdbd89d69103969090849f01f3d6bce8f97fd1ef8ca73a82a6eea922e7e48eff0bcda1afd509e6f5e799098e999fc103a2a7a2b30384dddfeb01fafdfb855a000601db01dfc6af2683c8f9159a87c70b8dd39905b7aeff13000601db0189b36d99a724b38d22c8bf15ebbb0e000701db01a7c702000601db01c12085210c8d06001a01db01ac0102000015041a020118081013052b1901040e0000000b0f011815062434190202010c24000a04c4010c912ba1098614ffad9aa4af09c5c38bf9a106ffe4b3b6e5039796aed38b01f4a782b1ed7ffc87acb33a95bdc2dd22f3a4f4eb0bd18ca6f909ea94cd8d09919adbd503a3b1c4af0385de9ec701fbd0f5e951000501d3014df99fdb269091ed15a188d30b91a98d05b994eb14000601d301b7af6dbdb324bf9122c8bf15f2d70e000701d301a8d302000601d301d52085210c9106001a01d301a7010100001a0330050d0401012e0101080405010301010101141a000702f3010e9f02000c972ba709861589de9697a909ca9f95dc8707839fb287e30398dfdcc9ad01f59feadf9b0180bbabdcc53ab29fc1ab2384c68dcd0bd6ecd9ef09ef82e5fb0995dcf5f303a580f7a903879efcd101fccdadff56000601b7019fe5dd26a2ff9b15abcaa50b96e9fb05bbedcd13000501b7018bfca96df3c524d19722c8bf15fdc10f000701b701aaa502000501b7013cf32085210c9707001a01b7019e010200000e9502000c9f2baf09861597ca90dba109d0c4cdb58f0787ee85c98b039aec99e78501f6c0f5f18301818fdc9cdd3ad8ccea93239bc7d9a50bdec2c8b709f5c0b1e3099bdfee9b03a795bba103899ffa8901fdf3a3c7019e9af8ad4ed398b526bc918315b9ccbd0b9e95e305bfb9a502f099bb018cd8a16ebbdd24e99f22c8bf168bf90de29306f4f303acbd01f1ab7eb53d9b2085210c9f0bbf0ad70983038101e701a5694d372321150f0b07050301130e94010201ba00350101000100
      (by decide) ⟨736, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1367component_01Block61 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,2,true⟩,⟨1471,1,true⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 205 0xea1020f0301061913270304041b1015040202030112050e9f020300000e951f0005060191010005060187020100000e810700050601ef0100050601eb0100050601e30100051e01e10218010258060a111a0d01030201010101101300051801dd0100051801d502481c080906011c1913010a050200000dd31300050601cb0100050601c10100050601ab0100052101a50213020207200c2302043303011302030110050da3020300000da1020100000d9f020b0c021209451b14100903010c050d9d02033500430101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1367component_01Block62 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,2,false⟩,⟨1471,1,false⟩],1473,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1367component_01Block61 (.nil))
      24 140 0xf9902000506019501000527018f020f0101190f081914010101011817011001030201010116050f8d020300000f8b020100000f852800051d01fb02013a2c020111120b020118010c050ef9020300000ee71800050601d50100050601c90100050601b70100050601af020100000ea9020301020226090217015e1a260f1201011005021b002d0101000100
      (by decide) ⟨736, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1367component_01Block63 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,1,false⟩,⟨1471,1,false⟩],1473,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1367component_01Block62 (.cons rankEight1155Head1367component_01Block60 (.cons rankEight1155Head1367component_01Block59 (.nil))))
      24 89 0xf9902000506019501000506018d01000506018b020100000f830700051d01fb021c4c0e1c190a0208020201010c050ef9020300000ee71800050601d50100050601c90100050601b7020100000eaf020109002d0101000100
      (by decide) ⟨736, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1367component_01Block64 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,1,true⟩,⟨1459,1,true⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      31 2504 0xca32ba709861588a9bdfdf909c9cd84f3b70782e394d4d30398c4aca6bd01f58fb4978b0180b2deb0d53aaeaaf39b238299dedd0bd688ca9f09eeae99eb099ee1aaaf03a4e4ddf9038aa0b8e501fcbcb8af53000501b7014eecf1e126a0b78b15c0cdc90c000501b701bbbedd03000501b7018bf2f96edfe924f5a322a4b31693950f000701b701adc902000601b701af2299210ca306001a01b701a1010100000e9702000cab2baf0986159686fea19109cfebf3c99f0787acffb5db039aced198b501f6af978ed3018186b6e38d3ad4b095e3239983a6d50bddd6b7c709f4e583b309a4e4a2d703a6f78191038ca1b69d01fde180d75b000601b401a0a4b926b9aed315cecfe10b000501b401bf86d503000601b401ce916fa881258dab22a4b316a1cd0e000701b401afe102000601b401d72299210cab06001a01b40196010006049701af2bb30986159cf5deb2dd09d2fbaaf4930789d1f4e69f039bd3e3d1b101f6ff88cab70181b0a2fca93ae7b2e78723a4b88ad10be1bdae9b09f880b89709a7e5deeb03a88092dd038da1f4f901feb3a4eb51000501ae014fb9fde526c5eab715d5d0ed0c000501ae01c0ead103000501ae018cfbdd6fcc8d2599af22a4b316a8e90f000701ae01b0ed02000501ae013deb2299210caf07001901ae010e910200060b8301bd2bc1098609ddf1accaa90791d38fd08d039fa5e498e301f996d5dbd50182c2ddd4cb3ba9fc83c523ccb0e8c30beee5cdc10a83a0b0f509b2aaf1b103abe090a70390e3d0bb0280d3a3b14b000601b50193f6bf26f1bbd515ee94d70b000501b501c788c303000601b5019ba779ddd525c3bd22a4b316c28b0e000701b501b4d702000601b501b12299200cbd06001a01b501ff01000902e301fb02000cc12bc5098609e180e3f59d0793f88580d103a0aaf6d1df01f9e6c797b90182ecc9ede73bbcfed4e923d7e5ccbf0bf2ccc4950a86bbe5d909b5acadc503ace9a1f30391e48f970281a5c7c54f000601ae01adcfeb26fdf7b907000901ae01c8ecbf03000501ae018ec8f379ddd525cfc122a4b316c9a70f000701ae01b5e302000601ae01c52299200cc106001a01ae01fa01000602e301c72bcb098609e5d7f6f5cb0797afb589b703a1f2d2a79901fadeb1b18f0183abac93d13bd9c2cedf23e8f4e2b90bf8a6f6930a8ba4f4ef09b9eec7e303aeb6fca50393a4eda10282a0fde34b000601b501d495ed2790d18f07000901b501cbc2b903000601b5018da579ddd525e1c722a4b316d4910e000801b501b501000601b501e32299200cc706001a01b501f301010300070cb501f102000cc92bcd098609e79fd2cb850798c1efe1d903a2b59bc3d701fb86aa8f810183c0a2a09f3be383f7b123eecf94b70bfa9ab1bd0a8cf2cfa109bbafa5ed03aefbc58b0393e58ccf0282ca8fed4f000601ae01e182c32796ef8107000901ae01ccb4b703000601ae01a48b79ddd525e7c922a4b316d7df0e000701ae01b7fb02000501ae013eed2299200cc907001a01ae01f0010006049001cd2bd1098609eaaf89f5f9079ae6e5929d03a3baadfcd301fbd69bcae50183ea8eb9bb3bf686c8d523fa83f8b30bfe81a8910a908e848509beb0e28103b084d6d70394e5cbab02839cb4814b000501b10150fadbef27a3aae508000901b101ce98b303000501b1018fd1d779ddd525f3cd22a4b316defb0f000701b101b98702000601b101812299200ccd06001a01b101eb01000508ae01e502000cd32bd7098609ef869cf6a7079e9e959b8303a58289d28d01fcce85e4bb0184a8f0dfa53c92cac2cb248b938ead0c83dbda8f0a94f7939b09c2f2fc9f03b1d2b1890396a6a9b5028497ea9f4f000601b101a1a1f127b684bb07000901b101d0eead03000601b101968979ddd52685d322a4b316e9e50e000701b101bad902000601b1019f2299200cd306001a01b101e4010200000de302000cd52bd9098609f0cdf8cbe1079fb0cff3a503a5c4d2eecb01fcf5fec2ad0184bde6ebf33c9c8beb9d2490edc0ab0c85cf95b90a96c4edcd09c4b3daa903b296f9ef0396e6c8e30284c0fca9019cf5dec951ae8ec727bca2ad62000901ad01d1e0ab03000601ad01acef79ddd5268bd522a4b316edb30e000701ad01bb9f02000601ad01a92299200cd506001a01ad01e20100050898010cdb2bdf098609f5a58bcc8f07a2e7fffc8b03a78caec48501fdede8dc830184fcc991dd3cb8cfe59324a1fcd6a50c8ba9c7b70a9badfce309c8f5f4c703b3e4d4a10398a7a6ed0285bcb2c776ecf48950000501a701cefc8303000901a701d4b6a503000501a70190f1a179ddd5269ddb22a4b316f89d0f000701a701bcf102000601a701c72299200cdb06001a01a701db01000602fe01e52be9098607a8c4a5b5b503a9d99cd2bb01ffb5c4b1bd0185e597d0e33ce896b0ad24bec0d09b0c94eaf0890aa3b2c0dd09d0b9caf903b6bbc09f039ae8c3d302878a8cf977cab4b7499dac9127ee91bd51000901d701d8f09b03000501d70191e39f79ddd526bbe522a4b3178aa30f000701d701bfcf02000501d7013ff922991f0ce507001a01d701cf01010000040b020203010111051a300f091818011000000040032f061401130102020101011805181301122c000a059b010cf92bfd098607b3fcf0a88903aef2f8efa70282c4fbdcb10187b6b4ceef3dc7a3c6e124f7c8c4870ca7edc1ad0ab3bbc8d109dfc0f7dd03bbe9989b039feafd9f028aa5c1dd7985b5934a000501a101acbcb103000901a101e1e48703000501a10193c79b79ddd526f7f922a4b317aeaf0f000701a101c58b02000601a101dd22991f0cf906001a01a101b901010000000cff2c83098603b0bad4c4e10283bce5f6870187f596f4d93de3e7c0d72588d7da810cadc7f3ab0ab8a4d7e709e48391fb03bdb6f2cd03a1abdba9028ba0f7fb79bdc2954a000501a401bf968703000901a401e4ba8103000601a4018bcd79ddd52789ff22a4b317b9990e000701a401c6dd02000501a40140fb22991e0cff07001a01a401b3010100000daf02000d832c87098603b1bfe6fddd02848cd7b1eb01889f838df53df6ea91fb25948cbdfd0cb1aee9ff0abbc08ccb09e784ce8f03bec0849903a2ac9a85028bf39c8f79e2f5c14d000501a801cbd1eb03000901a801e69dfd03000601a801b99979ddd527968322a4b317c0b50e000701a801c7e902000601a8018f22991e0d8306001a01a801ae01020000010700810dad02000d852c89098603b282b09a9b0284b4d08fdd0188b3f99ac33e80abbacd2599e6effb0cb3a2a5a90abd8de6fd09e8c5ac9903bf84ccff03a2ecb9b3028c9cae9979f5cf97499dac9128d1efdd13fcaef90abb86a705e78ffb02ed98ff0194cfff79ddd5279c8522a4b317c4830de29306edd703c8af01efaf7db1419922991e0d850bb30ad70983038101e701a5694d372321150f0b07050301130dac010201ab003b0101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1367component_01Block65 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,1,true⟩,⟨1459,1,true⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1367component_01Block64 (.nil))
      28 2325 0xfa902000bcb2acf0986219292f7cce713f1a4fafaf10984f9c3c3bf06d0b6fea8fb0381d396c19501e7b1f3f3f3799a9285ed378bf0f783218790c7b50b82b097e709a7d390d308dcc0fef7038d9bdaf102f495d4fd01eeaa9cf7019fc092914fb8defd248e93f315d5a5c50bacd6db06e291eb038c97d3018487f17bddfd68c5e122eccb22a4b314f4ad018b000701bc0195c102000501bc0139f72085230bcb07001a01bc01a80100050cd3010bcf2ad30986219dcbc2bfbb13f893db8cbd098888faeeb306d2dbf3d9bf0382d8a8fa9101e881e5afd779c3fe9f89379ef3c8a72192c5abb10b86978ebb09aaeec5b708dfc2bb8b038ea4ecbd02f59693d901eefcc18b019ff79add4fd495d9249acfd715dce3810bb0cc9f06e4bcef038da0b70184b5bd7c88d968e9ed22f8cf22a4b314fbc90187000701ec0196cd02000601ec018b2085230bcf06001a01ec01a10101000005180c080426030403061b0f0c010a0210000000070c182903023202070b0201012600090f9f01010700810000000bd12ad5098621a3a7e7f8e513fbcb8b95a30989d0d6c3ed06d3eeaeb1e103839af296cf01e8a9de8dc979d8f4abd737a8b4f0f921989fddaf0b888ac9e509acbc9fe908e1839995038ee9b5a302f5d6b38701efa5d39501a092df834fe1f18724a0edc915e0c1df0bb2c78106e5d2b1038de4e90184cca37c9e8768fbf322fed122a4b314ff97018e000701bc01979302000601bc01952085230bd106001a01bc019d01010000000bd52ad9098621aee0b2ebb91482b9eba6ef098ce08deee106d693a3e2a50384a084cfcb01e8f9cfc9ad7a82e0c4f337bbb7c29d21a3d4c1ab0b8bf1c0b909afd7d4cd08e484d5a9038ff2c6ef02f6d6f1e301eff7f7a901a0c9e7cf4ffda7e324ada9ad15e7ff9b0bb6bcc506e7fdb5038eedcd0184f9ef7cc8e3699fff238ad522a4b31586b3018d000701db01989f02000601db01a92085230bd506001a01db01970100050c8b01021b2e02040e030101012e01010b06040102011414000701f3010f8d02000bdb2adf098621bff5a397b7148cdffbc1a10991b7a0ef8f06d9cad3eb8b0385e7e0a58501e9f1b9e3837ac1c2eadd37d7fbbc9321b4e3d7a50b91cbf2b709b4c0e3e308e8c6efc70391c0a1a102f897cfed01f0f3adc701a19cb4c150a6b9ed24c0838315f39bb50bbcaceb06ebbdfb0390bae30185bea17d88ed69d691239cdb22a4b315919d018b000701ec0199f102000501ec013ac72085230bdb07001901ec010f8c0102000018020e0a181809060405150315020307060403010101160000001901010101010c24030c1309042f020c0c011233000a0bce010be72aeb098614a1ac9bf685099ae5c6efeb06e0b9b3fcd70388f797cff901ebe18e96af7bbf87b6b1389183afff21d78283990b9d80d6b309be93828f08f1cba4830394dbd68502fb998c8101f2ea9a8301a2c1cea550f8de8124e5b6af1689d3e90bc88db706f2bf870393d58f0186c7857e89816ac2b523c0e722a4b315a6f10181000704a8019d9501efaf75bd3b832085220be70e001a01b901f901000505db01e702000bf32af7098614b5f8bcaae909a493ecf0c706e7a8948ea3038c86cefaed01edd0e2c9db7cbccc828538ca8ba3eb21f9a0af8d0ba8b5baaf09c7e5a0bb08facfd8bf0397f78ae902fe9ac89501f4e186bf01a3e6e88951cb8295258ae9db16a08c9d0bd3ee8306f9c0930396efbb0187cfe97f89956baed923e4f322a4b315bcc50de29307949703a0b901f9ef7db13bbf2085220bf30199001a01b901e601000501b901db02000bfb2aff098614c3d5fcce8109aab2dbc6af06ebf1feefab038e90f3ece501eef0c5c1a37d90a4b4bd38f090c6b3229089f7850bb083a7d709ce9c8a830980d2d0e7039a89ae8103809bc5cd01f685cee701a4d4f9a15281efcd25a3e1a316af87950bdbd98b06fe969b039981830188ab817fdecd6bf6f123fcfb22a4b315cafd0de2930798ff03a2d101fb977db13be72085220bfb0199001a01b601da010200000ec902000c872b8b098614d8a29d82e509b3e181c78b06f2e0df80f70391a0ab97d901f0e099f4cf7e8de9809139a998ba9f22b2a8a2f90bbbb88bd309d7eea8af0989d785a3039da4e2e503839d81e101f7fcbba35a000601b301b980ad25c994cf158fc5f50b8892ab05af82f913000601b301b3e56ce39524a18722a4b315e0d10e000701b301a5f502000601b301a32085210c8706001a01b301c801000602e9018d2b91098614e2c8ad9d9709b8b894c7b906f6988f89dd0392e886ed9301f1d8848ea57ecccba5fb39c5dcb49522c3b7b8f30bc192bdd109dcd7b7c5098e999fc1039ef2bd970384dddfeb01f8f7f1c150000601b601dfc6af25dbeea5159a87c70b8dd39905b1d8f313000501b60189f8976d99a724b38d22a4b315ebbb0f000701b601a7c702000601b601c12085210c8d06001a01b601bf010100000ebb02000c912b95098614e9b78daee309bbc7cbf2ad06f8bd84baa10393ed99a68f01f2a7f5ca897ef6b7bf9739d8df85b922ceec9cef0bc4f9b4a509dff2eca909919adbd5039ffbcee30385de9ec701f9ca95d55a000501b3014df99fdb25e8aa8915a188d30c000501b301b3bcef03000601b301a5e36dbdb324bf9122a4b315f2d70e000701b301a8d302000601b301d52085210c9106001a01b301ba0100050380010c972b9b098614f3dd9dc99509c09edef2db06fbf4b4c3870395b4f4fbc901f39fdfe3df7fb599e58139f5a2ffaf22dffbb2e90bcad3e6a309e4dbfbbf0995dcf5f303a1c9a99503879efcd101fac5cbf351000601cd019fe5dd25fb83df15abcaa50b000501cd01b692e903000501cd018aea956df3c524d19722a4b315fdc10f000701cd01aaa502000501cd013cf32085210c9707001a01cd01b10101000004012e027d2b0115030c030405010e14000701bc010ea702000c9f2ba309861581baddecad09c6bdcdc8c30780be9fa48f0397bf99edc101f4bfc2dba7018088f297b93a9ba8a1f722f6e4fae10bd2a1d3cb09eb92e587099bdfee9b03a3dbccad03899ffa8901fbea949b019cf5dec94ed398b52693fba715b9ccbd0abb86a705b9dae102ed98ff018bc5ad6ebbdd24e99f22a4b3168bf90de29306edd703acbd01efaf7db13d9b2299210c9f0bb30ad70983038101e701a5694d372321150f0b07050301130ea6010201b500310101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1367component_01Block66 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,1,true⟩,⟨1459,2,true⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 201 0xeb30200052501a902070e010101180a3902010101111e010c0902010114050ea7020300000ea3200005060199010005060193020100000e810700050601fb0100050601f50100052701f30221031813051404070408020101012e01010b0802030116050df1020300000ded2200050601e70100050601e30100050601dd0100050601d10100051a01bb02052a2d0203281104040501020c050200000db51500050601b1020100000daf02100c34300201160c080709030505010210050dad02031e00430101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1367component_01Block67 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,2,true⟩,⟨1459,1,true⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 218 0xeb30200052101a902100506540203011f080d030d0405020110050ea7020300000ea31c0005060199010005060193020100000e810700052501fd0219010f091008180d0202020101010101073e030114050dfb1a00052301f50100052301f3020f0b01010c0c1818150101010a0d1217080112050df1020300000ded1e00050601e70100050601e30100050601dd0100050601d10100051801bb020e0e5d1a012001020a040a050200000db51300050601b1020100000daf0215020201012e13150404010101250406011912050dad02032000430101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1367component_01Block68 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,1,true⟩,⟨1459,1,false⟩],1461,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1367component_01Block65 (.cons rankEight1155Head1367component_01Block66 (.nil)))
      27 504 0xfbf0200050601ad0100050601ab0100050601a301000520019f021d020219023f02010102010115041015040812050200000f99020100000f8f0202060204190211137e030101010a0e0f210112050f8d020300000efb02540f161502020105050f0a050200000ee95000050601db0100050601cb0100050601c1020100000ebb020109002701010c0381010bbf2ac3098620efe996f4eb13dcd8dac68d08fbcb9dc2e306c9c89e97af02fec3df96a101e5c29fc0c7789ccdba9936d2e9839720e4f29bc10af6fbb3eb099e80f2a708d3bccabb038a80a68d02f19498e901ecb3b0bb019e9af8ad4ee6bae923e8e0c715beed910ba0f68f06db90df0388fda70182ff8d7adde967d9bd22c8bf22a4b314ded909b6d706edd703929d0190000601bc01bb2085230bbf06001a01bc01bd01000501bc010bc92acd0986218cb6d293bd13ededcaf28b0983b1e7ee8506cfa4c3d0d9038190cda4d701e789fb968179859bf99f3782afceb12181b695b70b80bcdcbd09a685b6a108db80a0ed038cd7928b02f3d5b5cf01ee818aed019fa4cdeb4fab83cf2487f68115d1c6e70baadbf906e0fca9038bd3a10183f18b7bc8cf68b3db22e6c922a4b314f0df0de29306edd70394fb01efaf75bd39ed2085230bc90bb30ad70983038101e701a5694d372321150f0b07050301130fab010101b9000b0101000100
      (by decide) ⟨730, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1367component_01Block69 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,1,false⟩,⟨1459,1,false⟩],1461,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1367component_01Block68 (.cons rankEight1155Head1367component_01Block67 (.nil)))
      27 141 0xfbf0200050601ad0100050601ab0100050601a30100051e019f0215041e010a022416013109010304070110050200000f99020100000f8f020201010e0b151b0d040301031818020f0202020214050f8d020300000efb0211015e0c0e080d020a010d020c050200000ee95200050601dd0100050601cb0100050601c1020100000ebb02010900330101000100
      (by decide) ⟨730, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1367component_01Block70 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,1,true⟩,⟨1453,1,true⟩],1581,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      27 2225 0xe9b02000caf2bad09861591dfcadac309cdf1a1facd0785f598f3c10399fb8ba8ef01f5fd86e5a90180ec95ebf73ac8b8bcd92391eed7cf0bdba4f2c509f2e2efc909a7e5deeb03a6a0fac3038da1f4f901fdadaff556000501b5014fb9fde526b1c5a915d5d0ed0c000501b501bdf7cf03000501b5018cb1c3799dcb2599af2292ad16a8e90f000701b501b0ed02000501b5013deb2287210caf07001a01b5019a0102030006038c010e8902000cbd2bbb098609d8e1c3ddf7078df2988993039dcb96c9fd01f893c0dfcb0181fe83b8953b8aded3db23b9d2b29d0be8c690df09fdfcf2ab09b2aaf1b103a9fefbb90390e3d0bb01ffcc96ef50000601ae0193f6bf26dcffcb07000901ae01c4929d03000601ae01d0b9799dcb25c3bd2292ad16c28b0e000701ae01b4d702000601ae01b12287200cbd06001a01ae018801000605e901c12bbf098609dbefa8e883079095f3a1cf039ecfe2f88101f8e38894e70182a7d9cdf93b9dd7a3b723c58195a10becab878b0a8196cec709b5acadc503ab87c4ed0391e48f9702809e8fdb4b000601dd01adcfeb26e9b4e707000901dd01c5f5a103000501dd018dfded799dcb25cfc12292ad16c9a70f000701dd01b5e302000601dd01c52287200cc106001901dd010e8301010000083b022215061502010d0b010c000000018747030301010116031701070c01040110280005010106089c010000000cc72bc5098609e0c480b7950793cbbc86a903a096d5bd8701f9dab3a4d10182e69aeecf3bba8c9b8123d687a9e70bf282b8cd0a85fd98f109b9eec7e303acd4b2fb0393a4eda102819984fd4f000601ae01d495ed26fc84d107000901ae01c8c9e703000601ae01c1fb799dcb25e1c72292ad16d4910e000801ae01b501000601ae01e32287200cc706001a01ae01fb0100050b94010cc92bc7098609e28af2fc9b0794dda9d2c703a0d8fbd48901fa8296ff9f0182fb85f9c13bc3c8c2ef23dbdedba90bf3f4f3e30a87ca86ff09bbafa5ed03ad98d7d50393e58ccf0281c281b3019ca391d750e182c327829f9f59000901b001c9bba903000501b0018ed8d5799dcb25e7c92292ad16d7df0f000701b001b7fb02000501b0013eed2287200cc907001a01b001f901000502dd01f502000ccd2bcb098609e598d886a707978184eb8303a1ddc8828d01fad1deb4bb0183a4dc8fa53bd6c192cb23e78dbead0bf7d9ea8f0a8ae3e39b09beb0e28103aea1a1890394e5cbab028293fa9f75abfdb153000501ad018ed4bb03000901ad01cb9ead03000601ad018689799dcb25f3cd2292ad16defb0e000701ad01b98702000601ad01812287200ccd06001a01ad01f401000602dd01d32bd1098609e9edafd5b9079ab6cdcfdd03a3a4bac79301fbc989c4a50183e39daffb3bf2f68a9523f893d2f30bfdb19bd10a8fcaadc509c2f2fc9f03afee8f970396a6a9b502838eefc175e3ecef4f000501b001a1a4a503000901b001cdf2f303000601b001ca97799dcb2685d32292ad16e9e50e000701b001bad902000601b0019f2287200cd306001a01b001ed010100000deb02000cd52bd3098609ebb4a29abf079bc8bb9bfb03a3e6e0de9501fbf0ed9ef30183f888baed3bfcb2b28323fdeb84b50bffa3d6e70a91979bd309c4b3daa903b0b2b3f10396e6c8e30283b7ebf775f6bcd959000501ad01a7bef303000901ad01cee4b503000501ad018fe0f1799dcb268bd52292ad16edb30f000701ad01bb9f02000601ad01a92287200cd506001a01ad01ea01000602db01db2bd9098609f088f9e9d1079efe8480d503a5add3a39b01fce898aedd0184b6c9dbc33c98e7a9cd248ef198fb0c84fb88a90a95fde5fd09c8f5f4c703b1ffa1ff0398a7a6ed0284b2e19976aeac974f000501ae01ba8edd03000901ae01d1b8fb03000501ae0190a4ff799dcb269ddb2292ad16f89d0f000701ae01bcf102000601ae01c72287200cdb06001a01ae01e301010000010700810dd902000ce52be3098607a4d7a7fdeb03a7f99296a501feaf8af3e301859ee191fd3cc894f0f324aba690c50c8eb7b0970a9dfe8cc309d0b9caf903b4d4d9c1039ae8c3d30285ffcfa7778bbba948f6e68f27d993e35f000901a701d5f0c503000501a7019196c1799dcb26bbe52292ad178aa30f000701a701bfcf02000501a7013ff922871f0ce507001a01a701d801020000000cf92bf7098607b089eff89703ad908ffcb90281bceffdef0186ef8ffef13da6efffbf24e48fffd90ca1affff30aadfed9cf09dfc0f7dd03b9ffc8c5039feafd9f028999abc378c5d9cd50000501d701979def03000901d701dedfd903000501d70192f9c5799dcb26f7f92292ad17aeaf0f000701d701c58b02000601d701dd22871f0cf906001a01d701c101010000660904010101010b4a03030103011008011304011603160000001303010201011216063002301103020101011232000a03ea010cff2bfd098603aed782c1bf0282b49b8dd90187add19fc73dc3a4f78924f596949f0ca787b1b50ab2e5a3f909e48391fb03bbccb6d303a1abdba9028a94a0e578fdc98b44000501a101a9edd903000901a101e1b49f03000601a101bdd3799dcb2789ff2292ad17b9990e000701a101c6dd02000501a10140fb22871e0cff07001a01a101bb01000601a101832c81098603afdbceefc3028383e2c2f50187d7a7b5ab3dd69dc6e52580c4f7a30caaeca7e10ab5ff809509e784ce8f03bcd5808703a2ac9a85028ae699d179a2e8df43000501a101b6a2f503000901a101e397a303000501a10193eb87799dcb2796832292ad17c0b50f000701a101c7e902000601a1018f22871e0d8306001a01a101b701000501a1010d852c83098603b09df586c50283abc69dc30187ec92c09d3ddfd9eed325869ca8e50cacdee2f70ab7cbeea309e8c5ac9903bd99a4e103a2ecb9b3028b8f968779b5b8c948f6e68f28bcbdc313f1eda70ab5c5b905e488e502ebd8e1019481e1799dcb279c852292ad17c4830de29306ea8903c8af01eeb17cef419922871e0d850bad0ad70983038101e701a5694d372321150f0b07050301130db50101019e00330101000100
      (by decide) ⟨790, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1367component_01Block71 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,1,true⟩,⟨1453,1,true⟩],1473,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1367component_01Block70 (.nil))
      35 2734 0xfb702000bc92ac7098620fb80d1d1e313e3b3cacad508fed1d0b99b06cbe6c3c3c702ffc5f0938901e690a9d89f78c5c0c0c136e5b4cbef20f085faa90afad7a8e309a192ffff08db80a0ed038b86aad502f3d5b5cf01ed83e6b3019fa4cdeb4f81a29123f4f89f15c694f90ba4e0a706e0fca9038a82ff0183abd57bc8cf68b3db22e6c92292ad14f0df09bef106ea890394fb0194000601bc01ed2085230bc906001a01bc01b601000604ba01cb2ac909862180d9f5cef913e6e993afaf098098c2fea106ccf8b18fe503808896aa8b01e6b88db2ed78daabcbb336eef0f3dd20f5ddabeb0afcc9e3f909a2dfee8d08dcc0fef7038bcacfaf02f495d4fd01edace2e9019fc092914f8ef6a323fb92ed15c9f1db0ba6da8506e291eb038ac78d0183c2af7bddfd68c5e122eccb2292ad14f4ad09c0c306ea890395c1018f000501bf0139f72085230bcb07001a01bf01b3010100000fad02000bcf2acd0986218c8cbdc9a513edd4a4f8e30983a6a888ad06cf9c8ca8a103818ce2d88f01e787d4e889798481e1973781e9c3b921818c8eef0b80aedaa509a5f9caa908dfc2bb8b038cd398e302f59693d901edfedbd5019ff79add4faa9ec72487c88915d1ab9f0baacdc106e4bcef038bcfa90183efe37c88d968e9ed22f8cf2292ad14fbc909c3e706ea890396cd0199000601bf018b2085230bcf06001a01bf01ac01000511a801a902000bd12acf09862191e5e1c6bb13f189edddbd0984ed9acdb306d0adf9f4bf0381cf88ef9101e7afb8c2d77998ecec89378ba5eba72186e3c0b10b82a195bb09a7c6b8b708e1839995038d97bdbd02f5d6b38701eea7d88b01a092df834fb7f2d9248de2d715d588810bacc79f06e5d2b1038c93b7018486bd7c9e8768fbf322fed12292ad14ff9709c5b906ea890397930193000601bc01952085230bd106001a01bc01a801020000000bd52ad30986219d98a9c0e713f7f4ffa6f10987faffd7bf06d2d1d58cfb0382d3d59d9501e7fefff7f379c2c381ed379e9ebb83219292a3b50b86868be709aae094d308e484d5a9038ea086f102f6d6f1e301eef9d0f701a0c9e7cf4fd39afd249a97f315dcc1c50bb0badb06e7fdb5038d9bd30184b3f17cc8e3699fff238ad52292ad1586b309c8dd06ea8903989f0196000601bc01a92085230bd506001a01bc01a101000601bc01db2ad9098621aea495b8a9148295d9d4ff098ccfd7a6d106d6879df1d503849ac7e29b01e8f6ab87dd7a8184a2c337bad3b2cd21a398b7fb0b8bddbda909afc6defd08e8c6efc7038fecf4ff02f897cfed01eff4c69901a19cb4c14ffc97b324ace7dd15e7d7eb0bb6a7f506ebbdfb038ee7fd0184f7ff7d88ed69d691239cdb2292ad15919d0186000701bc0199f102000501bc013ac72085230bdb07001a01bc019701000508d2010be72ae5098621d0bbeda7ad1496d78eb19b0995f986c4f506dcf2afbb890387a8aceca701eae581a7b17afe86e3ef37f3bda1e121c5a4e1870b978ca0ad09b993f3d108f1cba483039386d19b02fb998c8101f1eab0dd01a2c1cea550ce909f24d287b115fe84b70bc282a906f2bf87039280d10186809b7e89816ac2b523c0e72292ad15a6f10187000702f2019d9501eeb175bd3b832085230be70e001901b9010f8302000508c901f102000bf32af1098614ab98c38db7099fa2b5e39906e3ddc184bd038ab691f6b301ecd3d7c7857bfb89a59b38aca790f521e7b18a930ba2bb83b109c2e188a508facfd8bf0396a0adb702fe9ac89501f3e09ba101a3e6e88951a0898b24f7a7851694b1830bcddcdd06f9c093039599a5018788b77f89956baed923e4f32292ad15bcc50de29307949703a0b901f9ef7cef3bbf2085220bf30199001a01b901f001000501b901e502000bfb2af9098614b8eee6a09f09a5bdfff7b106e8a4f7b5b5038cbfaad2bb01edf2e6b1bd7cceb5d0e338d298b0ad21fe8ed09b0baa84f08909c994c0dd0980d2d0e70398b1c09f03809bc5cd01f5848cf901a4d4f9a151d6d9d3259091bd16a3a48b0bd5c3d506fe969b0397a9dd0187e39f7fdecd6bf6f123fcfb2292ad15cafd0184000701b601a2d102000501b6013be72085220bfb07001a01b601e4010005078d01d302000c872b85098614cdb09afcbb09aee7af95d506ef9088fee9038fcd8fdcc701efe1bcd1917dcbb8928f398b829fc122a09af9a70bb5b3d38d09d2e1d5b10989d785a3039bcb9cbb03839d81e101f6f9f7bd54000601b701b980ad25b5b191158fc5f50b000501b701ac99a703000501b70188ebbb6ce39524a1872292ad15e0d10f000701b701a5f502000601b701a32085210c8706001a01b701d2010203000801b7018d2b8b098614d7d0f5aac909b3bc86e4e706f2c5d1e3c303919482a1cd01f0d8e7e0fb7e89f9b2e539a7b7978b22b1a18ded0bbb8b84cf09d7c89fdb098e999fc1039d988ac90384dddfeb01f7f4ecdf50000601b701dfc6af25c880fb159a87c70b000501b701aeeded03000601b701afc96d99a724b38d2292ad15ebbb0e000701b701a7c702000601b701c12085210c8d06001a01b701c90101000001070081000c912b8f098614debc86f3fd09b6c9ebeef306f4e9acfbff039298cecfd101f1a8af96977eb3cfc8c939baafe6e722bccff0f10bbeeffafb09dae1fbf709919adbd5039ea0d3fd0385de9ec701f8c6e5cb5b000501b3014df99fdb25d4b69715a188d30c000501b301b0d0f103000501b30189dcfd6dbdb324bf912292ad15f2d70f000701b301a8d302000601b301d52287210c9106001a01b301c301000505ff010c972b95098614e8dce1a28b09bb9ec3be8506f89ef5e0d90393dfc194d701f29fdaa6817ef290e99f39d6e4deb122cdd685b70bc4c7acbd09dfc8c6a10995dcf5f3039fedc28b03879efcd101f9c1daed51000601b6019fe5dd25e7868115abcaa50b000501b601b3a5b703000601b601a18b6df3c524d1972292ad15fdc10e000701b601aaa502000501b6013cf32287210c9707001a01b601bb010100000eb102000c9f2b9d098614f6b384b4f309c1ba8dd29d06fce6ac91d10395e8d9f0df01f3bee990b97fc5bd94e739fcd5fde922e4b3cbbf0bcc91999509e5fbfed9099bdfee9b03a1fed4f303899ffa8901fae5ccc55a000601b601d398b525fff0b915b9ccbd0b000501b601b6ebbf03000501b6018afbf36ebbdd24e99f2292ad168bf90f000701b601acbd02000601b6019b2287210c9f06001a01b601b0010200000eab02000ca32ba1098614fd9e95fea709c4c7f2dca906ff8a87aa8d0396eda69ee301f48eb0c5d57fef93aacb3a8fcecdc522efe2aec30bcff68fc109e995daf5099ee1aaaf03a3879ea7038aa0b8e501fbb7c5b15a000501e0014eecf1e1268ca5d515c0cdc90c000501e001b8cec303000501e0018ba9a76edfe924f5a32292ad1693950f000701e001adc902000601e001af2287210ca306001a01e001aa010200000f2e03081c060301010d1f03010e0b0110000000071f13062a2d02050e01020201010e28000a01bb010cab2ba90986158af4b9918f09cae3bcf0c10783d1bddb850398f6befaeb01f5adbfb08d0180c2bfd6933ab5bfecfd2386bff4cb0bd7bffc9909efc993ad09a4e4a2d703a598b18f038ca1b69d01fcdbb789019ca391d74fa0a4b926a5908d15cecfe10ab5c5b905bc94cb02ebd8e1018c848f799dcb258dab2292ad16a1cd0de29306ea8903afe101eeb17cef3dd72287210cab0bad0ad70983038101e701a5694d372321150f0b07050301130e9f010101b1003d0101000100
      (by decide) ⟨736, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1367component_01Block72 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,1,true⟩,⟨1453,2,true⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 184 0xebd0200050601b10100050601ad0100052201a1021302020201070524180906020103023c0206020414050200000e9d020100000e8b02018d441e010e0a081108050e89020300000e853700051c01fd02080a0303012b63020c01040202040e1100054201fb0100050601f70100050601ef0100050601ed0100050601e50100050601d90100050601c30100051e01bd0217010101010906220c0c13023305130110050200000db9020100000db702012100430101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1367component_01Block73 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,2,true⟩,⟨1453,1,true⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 197 0xebd0200050601b30100050601ad0100052001a1020402010102011e39020431010a070502010112050200000e9d020100000e8b02130d131d2f010a1f050111030301010110050e89020300000e853c00052401fd0204051a060f03180d0402021b160101090b0101010101161900054201fb0100050601f70100050601ef0100050601ed0100050601e50100050601d90100050601c30100051e01bd02172c1d0a03040601281104040202030110050200000db9020100000db702012100430101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1367component_01Block74 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,1,true⟩,⟨1453,1,false⟩],1455,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1367component_01Block71 (.cons rankEight1155Head1367component_01Block72 (.nil)))
      29 504 0xfe10200052101cb021a03061702121c080f02010b250c0c0110050fc9020300000fb91c00050601b50100050601ad0100050601ab0100050601a3010005060199020100000f850700050601f30100050601e70100050601d50100050601cb020100000ec5020109002a01010c039f0101070081000bb32ab1098620bcaac5f0f113bde6a9f6f708edc5e4c1d906bfa28dfcfd02f9eccc95f301e2dae0f3c576e0a6c8db35fd9d95b520b1c4d9d30ae5ec9df1098fc5c4e508cab895ff03859796f702ee92dcd501e9c18de1019cf5dec94deb84cb23b0d3c5159d98c30b8fa59d06d48fd3038495e50181b1f779ddd566ed9922a4b32292ad14c98509aceb06edd7038ef901efaf75bd38ff2085230bb301a1001a01d501df0101000014050518182c01013013040201010e14000701c4010fc902000bbf2abd098620dec29ddff513d2a7ded39308f6ef93dffd06c68d9fc6b102fcfab19fff01e4c9b7939977dda98a8736b68784c920d3d182df0af19b80f5099992d9b908d3bccabb0388b0f39302f19498e901ebb6f8a5019e9af8ad4ebcfdb723d5f39915b3c58f0b9affd106db90df0387aeb90182ba937adde967d9bd22c8bf2292ad14ded909b6d706ea8903929d01eeb175bd39bb2085230bbf0bad0ad70983038101e701a5694d372321150f0b07050301130fc8010201bd000b0101000100
      (by decide) ⟨727, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1367component_01Block75 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,1,false⟩,⟨1453,1,false⟩],1455,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1367component_01Block74 (.cons rankEight1155Head1367component_01Block73 (.nil)))
      29 109 0xfe10200051f01cb021601010e0a22233201020e0503010e050fc9020300000fb91a00050601b50100050601af0100050601ab0100050601a3010005060199020100000f850700050601f30100050601e70100050601d50100050601cb020100000ec502010900370101000100
      (by decide) ⟨727, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1367component_01Block76 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,1,true⟩,⟨1451,1,true⟩],1561,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 2667 0xc9f2b9b098614f2db91a2b509bfe3cdd5bb06fbc985e0e70395a199f1e901f393f5f7bf7faf80e9a139f2bac78f22dea391890bca8bdb8309e49f879f099bdfee9b03a1b582b503899ffa8901fab9b4d352000601b301d398b525f997bf15b9ccbd0b000501b301b5f18903000501b3018ae3b56ebbdd24e99f228cab168bf90f000701b301acbd02000601b3019b2281210c9f06001a01b301b301000601b301a32b9f098614f9c588d3e109c2f0ecd4cf06fdecadc6cb0396a5cef1c501f3e3afaac37fd8cfd39d3a85afebd322e9cff3e50bcdeffbf709e7b89ba3099ee1aaaf03a2bdb3e1038aa0b8e501fb8b9f8750000501b4014eecf1e12685cac315c0cdc90c000501b401b7d3e503000601b40190e16edfe924f5a3228cab1693950e000701b401adc902000601b401af2281210ca306001a01b401ad01000602ec01ab2ba70986158798f7b6b909c98baad2f70782b2fd92930398aeb8f0fd01f582a290cb0180abeda7953aab9ab4db2380a9b99d0bd5b8bddf09edeac3ab09a4e4a2d703a4ce96b9038ca1b69d01fcaef3ef51000601b801a0a4b9269eb0cb15cecf0a000602ec01bb999d03000501b8018bebb979889d258dab228cab16a1cd0f000701b801afe102000601b801d72281210cab06001a01b801a301000805ca01000caf2bab0986158e82eee7e509cc98c9d28b0784d6a4f7f70399b2edf0d901f5d1dbc3cf0180d5bc91913abe8fd99f238bd69bf90bd99cded309f183d7af09a7e5deeb03a5d6c7e5038da1f4f901fd80dea353000501b4014fb9fde526aae3cf15d5d0ed0c000501b401bcfbf903000501b4018c98e579889d2599af228cab16a8e90f000701b401b0ed02000501b4013deb2281210caf07001a01b4019d01000511f8010cbd2bb9098615a5f5d0d4bf09d786f68f91078cd1f09c95039d82a7afdb01f7e7e4b69d0181e79084833b80aa998d23b3b2f5bb0be6bbd1e909fc9bddbd09b2aaf1b103a9b3f4bf0390e3d0bb01ff9f92d952000601b10193f6bf26d6969d07000901b101c395bb03000601b101b7bf79889d25c3bd228cab16c28b0e000701b101b4d702000601b101b12281210cbd06001a01b1018b010100000e8702000cc12bbd098609da94958ea5078ef59881f9039e86dcafb701f8b79de9a1018290deedff3b939fbdd123bedfd8970bea9ff2dd09ffb4f1c109b5acadc503aabca5eb0391e48f9701fff0fd8d019c87cdb150adcfeb26e2c9a162000901ad01c4f89703000501ad018de4eb79889d25cfc1228cab16c9a70f000701ad01b5e302000601ad01c52281200cc106001901ad010e8602000605ee01c72bc3098609dee883cd830792aa93dacf039fcdabef8101f9aeb3f5e70182cf958cf93bafcfb4b723cfe2eca10beff6a48b0a849acfc709b9eec7e303ac88efed0393a4eda10280ebdcdb74dfc1b54f000501b401f595e703000901b401c7cca103000601b401a8ed79889d25e1c7228cab16d4910e000801b401b501000601b401e32281200cc706001a01b401ff010009038d01fd02000cc92bc5098609e0aed38ccd0793bbe7cdc103a08fc6aeef01f9d690cfa90182e3fcc1f73bb98a86d923d5b99dcf0bf1e8b4c50a85e799c909bbafa5ed03accd88c30393e58ccf028194d1f574f28dfb48e9f9b926fbafa95b000901d901c8bdcf03000601d901bfc379889d25e7c9228cab16d7df0e000701d901b7fb02000501d9013eed2281200cc907001a01d901fc01020000110d1719171801130513010703130e0000001c030329010701280303380d020102011028000a0c8d010ccd2bc9098609e3bbf28be10795df8fb3a503a193fbaecb01faa5ca82ad01838dcbabf33bcbffab9d23e0e680ab0bf5ccd5b90a8980adcd09beb0e28103add5b9ef0394e5cbab0281e6bca97597a78750000501b40187e2ad03000901b401caa0ab03000501b4018eecef79889d25f3cd228cab16defb0f000701b401b98702000601b401812281200ccd06001a01b401f701000905b801f102000cd32bcf098609e88fe0cabf0799948b8bfb03a2dacaee9501fb9ce08ef30183cc81caed3be8afa28323f1e994b50bfba386e70a8de68bd309c2f2fc9f03afa283f10396a6a9b50282e19bf775cf8cd953000501ad019aaef303000901ad01ccf4b503000601ad01b0f179889d2685d3228cab16e9e50e000701ad01bad902000601ad019f2281200cd306001a01ad01f001000602dd01d52bd1098609e9d6b08a89079aa5defeed03a39ce5ae8301fbc4bce8b50183e0e8ffeb3bf1e9f4a523f7bfc5e30bfd9597a10a8fb2d5d509c4b3daa903afe69cc70396e6c8e302838a919175e1d99f4f000501b001a0c8b503000901b001cde5e303000501b0018fc7c779889d268bd5228cab16edb30f000701b001bb9f02000601b001a92281200cd506001a01b001ed010100000de702000cdb2bd7098609eeaa9ec8e7079ddadad7c303a4e3b4edcd01fcbbd2f4fb01849f9f9ee53c8e99eb8b2488c2d9ed0c82ebc8cf0a9498b3db09c8f5f4c703b1b2e6c90398a7a6ed028484f0df7699bef159000501a701b394fb03000901a701d0b9ed03000601a7018bc979889d269ddb228cab16f89d0e000701a701bcf102000601a701c72281200cdb06001a01a701e601000505a7010ce52be1098607a3b2fe95fd03a7aeb9acf301fe82a2b4c5018587a4a7db3cbdbf86b524a4f2d0d30c8ca69af10a9c97a5e509d0b9caf903b487e1f7039ae8c3d30285d1bae176f6bdcf48e9f9b927d294c552000901ae01d4f0d303000501ae0190fcf779889d26bbe5228cab178aa30f000701ae01bfcf02000501ae013ff922811f0ce507001a01ae01db010103000702d801c502000cf92bf5098607aee3c592f103acc4c2abbf02818fc1b3d90186d7aeb9c73d9c89bd8924ddd2be9f0c9f9bbfb50aac9589f909dfc0f7dd03b9b1d8d3039feafd9f0288eacee578b0bb8b4d000501aa019093d903000901aa01ddde9f03000501aa0192dfd379889d26f7f9228cab17aeaf0f000701aa01c58b02000601aa01dd22811f0cf906001a01aa01c4010200000dbf02000cff2bfb098607b298c0ebc703ae8b91eb89028286d7c09f018795e4d8c13db8b9b3ef24eed5d2a90ca4f1f0e30ab0fae7ff09e48391fb03bafea2d503a1abdba90289e5aeb378e8a0dd53000501a801a2e09f03000901a801e0b2a903000601a801a3d579889d2789ff228cab17b9990e000701a801c6dd02000501a80140fb22811f0cff07001a01a801be01020000010700810dbb02000d832bff098603af8fc6eae50282d690f3a30187bfb3c2bd3dcbaed8b324fa82b5850ca8d691d70ab493fc8309e784ce8f03bc86d48103a2ac9a85028ab798e7798db9e951000501a101af93a303000901a101e2958503000601a101d18179889d279683228cab17c0b50e000701a101c7e902000601a1018f22811e0d8306001a01a101ba01020000000d852c81098603afd1e1aad30282fdedcce50187d49af7bb3dd4e9aad524ffd8e6b30caac8a2910ab5e0c68509e8c5ac9903bccaecd703a2ecb9b3028ae08e8179a086af48e9f9b928b5ace513eeace10ab3dabf05e386b302eb98d70193e7d779889d279c85228cab17c4830de29306e8ef03c8af01ee877cd9419922811e0d850bab0ad70983038101e701a5694d372321150f0b07050301130db7010101a4003f0101000100
      (by decide) ⟨780, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1367component_01Block77 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,1,true⟩,⟨1451,1,true⟩],1455,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1367component_01Block76 (.nil))
      30 2650 0xbb32aaf098620b6cea0b7c713baaef9ee9108ebfe88ec9f06be8fd3a4db02f9aa82f9b501e2b2e895d376cbb0bc8d35f3dbece320abeaa7d50ae3f8e2c7098df7eab308cab895ff0384d2ce9102ee92dcd501e997fbd7019cf5dec94ddda99d23aab5d31599b9e50b8daabb06d48fd30383d1b301819b9179ddd566ed9922a4b3228cab14c98509aceb06edd7038ef901efaf75bd38ff2085230bb3019d001a01db01e30101000013051814042d020111150504010e040103010118000a01db01cd02000bbf2abb098620d8dff5aea313ceece0829508f5a5e5e9db06c4f9cad68702fcb7a1f8c901e4a194aedf77c89cfa8136acbbdaaf20cdf0cfe90aefa5c5a30997c3a6bf08d3bccabb0387ebe29502f19498e901eb8dbaf3019e9af8ad4eaf93d123cfcedf15afe2b90b9982e706db90df0386e9bf0182a3957adde967d9bd22c8bf228cab14ded909b6d706e8ef03929d0193000601db01bb2085230bbf06001a01db010510df01192c0f0301020101020101010c1a0701010f0a01141500070dd4010fbb02000bc92ac5098620f599a6e6c513dff5cabdc308fd86f3a7cd06cad1ee94c102ff82a6b7ef01e5e7e3eea978b0a282f736dbe0f5d920eaa0c6cf0af8e097c5099fc298c908db80a0ed038ac0ddc302f3d5b5cf01ecda84f5019fa4cdeb4ef3aca723eecea915c2aeff0ba2e1e106e0fca90389bdc9018394c37bc8cf68b3db22e6c9228cab14f0df09bef106e8ef0394fb0194000601bf01ed2085230bc906001a01bf01ba010200000fb702000bcb2ac7098620faf1caa4ff13e3aac6969908fecdc2e79706cbe3c287b302ffc4c0f7dd01e68fc0c7eb78c589b7f536e59bc7fb20eff6f7fd0afad2a7ff09a18ee2cb08dcc0fef7038b84f69902f495d4fd01ed82fa8f019fc092914f80fe8523f4e7eb15c68b8d0ba4db9306e291eb038a81cb0183ab997bddfd68c5e122eccb228cab14f4ad09c0c306e8ef0395c10199000501bc0139f72085230bcb07001a01bc01b601000602fb01cf2acb09862186a291a1f313ea94bdc7c50981dae1e6ab06ce86e9ed970380c8f5f7b901e6def9faef78eed8a1f136f890ecbf20fba3dad90afeb6c8f309a4a7f6cf08dfc2bb8b038c8da7c502f59693d901edd4e4c3019ff79add4f9ca1c124819aef15cdc3a90ba8cdf706e4bcef038b89cf0183d8c57c88d968e9ed22f8cf228cab14fbc909c3e706e8ef0396cd018f000601bf018b2085230bcf06001a01bf01af010100000fad02000bd12acd0986218bfab4e0ad13edc9b9a09b0983a1b1a5f506cf98bde08903818b90b7a701e786d6d4b17983bfd6ef3781cbbee12180fa8c870b80a8d9ad09a5f4c0d108e1839995038cd1c09b02f5d6b38701edfdd9dd01a092df834fa9f39f2487b4b115d19fb70baac7a906e5d2b1038bcdd10183ef9b7c9e8768fbf322fed1228cab14ff9709c5b906e8ef0397930199000601bc01952085230bd106001a01bc01ac01000605ed01d52ad109862197aafbdda113f4b3b0d1c70986aed0a58906d1bbe5c5ed03828fc5b78301e7d69087b579ad8ec0eb3794c0e3a5218ca6eee30b848cfaa109a98dd4d508e484d5a9038dd9f1c702f6d6f1e301eecfc49101a0c9e7cf4fc596db2493e7b515d8d7d30baeba8d06e7fdb5038cd5d501849cc77cc8e3699fff238ad5228cab1586b309c8dd06e8ef03989f018f000601bc01a92085230bd506001a01bc01a501000601bc01db2ad7098621a8b3e698cf13fed2a3dbc9098b82bee3e706d4f0e19ec30383d694f6cd01e8cda693fb79ebc4dfe537b0f0da8b219daa82ed0b89e3abcf09adf3b2db08e8c6efc7038fa6bbc902f897cfed01efcaa3df01a19cb4c14fee8bf524a6b3fb15e3ebfd0bb4a6a306ebbdfb038ea1db0184e0c97d88ed69d691239cdb228cab15919d0186000704ab0199f101ee8775bd3ac72085230bdb0e001a01bc019b01010000000be72ae3098621cac5bb8fab14939089efcd0994aa9be1a306dbdad8cfef0386e3b3f5e101eabbd2ad877ae8b19dd937e9d0c7d721bfb0ab810b95908eab09b7beeee708f1cba4830392bfcfcd02fb998c8101f1bfe2fb01a2c1cea550bff6a924cbcd8715fa94d10bbffecf06f2bf870391b9e70185e8cd7e89816ac2b523c0e7228cab15a6f10de293078cfb039d9501f7f37cd93b832085230be701a2001901b9010f8702000504e001f502000bf32aef098614a7cdf083d1099dd1f8dedf06e2c4d0819b0389f0d2f4f501eca9fec6937be59ddbcd38a2b0b5a321e1b6d3950ba0bcf18709c18aaaf308facfd8bf0395d8e3d102fe9ac89501f3b5a29701a3e6e8895191e0dd24f0e6931690bda50bcbd6fb06f9c0930394d1f30186f0d17f89956baed923e4f3228cab15bcc50de29307949703a0b901f9ef7cd93bbf2085220bf30199001a01b601f401000504dd010bfb2af7098614b5a1dee6a909a3ecb6dd8706e78b9fcce3038bf9bcf4ad01edc8f1ac9b7cb8bbafc538c89afeab21f89098cd0ba885b2ef09c7bcd2fb0980d2d0e70397e9c6a903809bc5cd01f4d8f6ff01a4d4f9a151c8a7d52589cc9b169faddd0bd3bcc306fe969b0396e1fb0187cba97fdecd6bf6f123fcfb228cab15cafd0181000701f101a2d102000501f1013be72085220bfb07001a01f101e7010100001a17010e06041811020202013009020101020202020416000000030419181d0b030101010101181501010f06020101011636000705dd01010700810000000c872b83098614c9dfc4faad09ad9493dac306edf596fe8f038f86dbf3c101efb79dc5a77db5a7edb93980faebf7229a96c0e10bb3b295cb09d1888f870989d785a3039b82daad03839d81e101f6ceb69b58000601b601b980ad25aee5a7158fc5f50b000501b601aba0e103000501b60188d3ad6ce39524a187228cab15e0d10f000701b601a5f502000601b601a32085210c8706001a01b601d501000502e901cd02000c8d2b89098614d3feb884af09b1e88299a106f1aa92d6e50390cdabb38b01f0aeb3d1ed7df3de8cb3399daae2dd22ab99d4eb0bb988c6f909d5eded8d098e999fc1039ccfa4af0384dddfeb01f7c995e954000601b301dfc6af25c1b1ed159a87c70b000501b301adf4eb03000601b30197af6d99a724b38d228cab15ebbb0e000701b301a7c702000601b301c12281210c8d06001a01b301cc01000502e9010c912b8d098614dae8afb5db09b4f5a198b506f3cdbabcc90391d1e0b2e701f0fded84f17e9dacf6af39b0a087a122b6c6b7c70bbcece7ed09d987819109919adbd5039dd7d5db0385de9ec701f89b809d51000501b6014df99fdb25cde4f115a188d30c000501b601afd7c703000501b60189c4db6dbdb324bf91228cab15f2d70f000701b601a8d302000601b601d52281210c9106001a01b601c7010100000ebf02000c972b93098614e587a2bfdd09b9c98fd79306f782b6959f039398aff2b101f1f58391b77edbe395a939cccffe8722c7c9cbd10bc2c3999b09ddecdf970995dcf5f3039fa49fdd03879efcd101f995dfeb019c87cdb14e9fe5dd25e0b1b715abcaa50ab3dabf05b2abd102eb98d7018a88dd6df3c524d197228cab15fdc10de29306e8ef03aaa501ee877cd93cf32281210c970bab0ad70983038101e701a5694d372321150f0b07050301130ebe010201b900390101000100
      (by decide) ⟨727, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1367component_01Block78 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,1,true⟩,⟨1451,2,true⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 168 0xec10200050601b50100050601af0100050601a501000506019f01000506018d010005060189020100000e810700053501ff0226140d2a030201013903070203010e050dfd1400054701f9022001180c057a0301010b2c060b010e050200000df11700050601ef0100050601e90100050601dd0100051f01c702150f0c070518121902091211130d0e050dc5020300000dbf1a00050601bb020100000db902010900430101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1367component_01Block79 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,2,true⟩,⟨1451,1,true⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 199 0xec10200050601b50100050601af0100050601a501000506019f01000506018d010005060189020100000e810700055201ff0218030a10201701300b02040203030e050dfd1400053301f902110401011009182508010101390701030101010214050200000df3022c130205021107180c0702040c050df12e00053301ef0100050601e90100050601dd0100052701c7021102020330230204020101020118040409041702010216050dc5020300000dbf2200050601bb020100000db902010900430101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1367component_01Block80 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,1,true⟩,⟨1451,1,false⟩],1453,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1367component_01Block77 (.cons rankEight1155Head1367component_01Block78 (.nil)))
      30 347 0xff10200050601e50100053401cf020c0502021b41070c1e05010f02080e050fcd1400051501bd023802121d2802160305020a050fbb020300000fb91600050601b10100050601af0100050601a701000506019d020100000f890700050601f50100050601e90100051e01d702210c01010c0d1618180101181114090310050200000ecf020100000ec9020121003201010601c3010fef02000bad2aa9098620a5c5b5fc9913b09086e48f08e7aa9aadc106badad7cc8502f7e3b3b9eb01e1bbd2898d768cfa9d9335d7abf5fd209ae793cb0adea2b1990989928cad08c5f5fbe1038386848f02ecd1fecb01e89d9c89019ca391d74db4b4832397e98d158ea5bb0b87bea506d0cf8d038285ad0180d78f799dcb66b7872292ad228cab14be9b09a7f506ea89038da701eeb175bd38e12085230bad0bab0ad70983038101e701a5694d372321150f0b07050301130fee010201bd00050101000100
      (by decide) ⟨726, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1367component_01Block81 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,1,false⟩,⟨1451,1,false⟩],1453,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1367component_01Block80 (.cons rankEight1155Head1367component_01Block79 (.nil)))
      30 153 0xff10200050601e50100053701cf02070403160911181302191a190c050fcd1200051a01bd0202020302011d1401880131061501030e050fbb020300000fb91b00050601b10100050601af0100050601a701000506019d020100000f890700050601f70100050601e90100052001d702150601080f310b020406190a0e090701060212050200000ecf020100000ec902012300390101000100
      (by decide) ⟨726, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1367component_01Block82 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,1,true⟩,⟨1447,1,true⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 2560 0xeb502000ca32b9b098614f292edfed509bfc2e0c59b06fbb0f9ffc7039596a0978901f38dacf49f7fabc8a4c139f0f2a7ef22ddaafea90bc9e3d4e309e3fd9bff099ee1aaaf03a1a9ded5038aa0b8e501fab2d2b355000501b3014eecf1e125f8949f15c0cdc90c000501b301b5dea903000501b3018adfd578ddc124f5a32280a71693950f000701b301adc902000601b301af21f5210ca306001a01b301b401000605d101ab2ba3098614ffe1f4818d09c5db8697e306fff5fc80af03979eacdda101f4abe7d1c77ffec8c9993a96cfc49722f3fcc2c10bd1a9c0eb09eaada3a709a4e4a2d703a3b9e18d038ca1b69d01fbd5edbb50000601b701a0a4b92690f1c715cecfe10b000501b701b9a2c103000601b701ba8d78ddc1258dab2280a716a1cd0e000701b701afe102000601b701d721f5210cab06001a01b701a901000502ee01a502000caf2ba709861586c9b782a909c8e7998187078298bd80e30398a2b380ad01f4fb85809b0180a888dbc53aa9be92ab22ffa5a4cd0bd58cb6ef09edc5a6fb09a7e5deeb03a4c1e2a9038da1f4f901fca7baff019bd0c4e54fb9fde5269da09b62000901b701bb84cd03000501b7018be7a978ddc12599af2280a716a8e90f000701b701b0ed02000501b7013deb21f5210caf07001a01b701a40100080e8701000cbd2bb50986159eb3e1c6cb09d3d1daf1c5078a91a0c299039bf0c8fb9701f790abe3c10181b9a99bdf3aebc1a3f123a6f3fbf70be2a6d3fd09f8d9b3e109b2aaf1b103a89de6cb0390e3d0bb01fec58aad73d9cac357000501b001c8c3c103000901b001c19bf703000601b00185cb78ddc125c3bd2280a716c28b0e000701b001b4d702000601b001b121f5210cbd06001a01b0019101000502dd018d02000cc12bb9098609d6ddeddae9078cb3e1c2cd039cf4cf9ea301f7dfc992950181e2e9ae8b3afeaff28523b29cde830be689ca8109fbf1b7b509b5acadc503a9a5e7e70391e48f9701ff96d7f173fed6bf53000501ad01d4f29503000901ad01c2fe8303000601ad01b2e778ddc125cfc12280a716c9a70e000701ad01b5e302000601ad01c521f5200cc106001a01ad018c01000605ec01c72bbf098609dbb089f8df078fe7c3839b039ebad8d2f501f8d6b598930182a189c9cd3b9ad5e7a323c399f1950bebddfb870a80d5bcf309b9eec7e303aaf1e9d10393a4eda10280918c9774b6a8b94f000501b001e7b89303000901b001c5d19503000501b0018df6d178ddc125e1c72280a716d4910f000801b001b501000601b001e321f5200cc706001a01b00185010100000e8302000cc92bc1098609dcf693adb10790f8e3c3b5039efcdbe4bb01f8fe83efbd0182b5e9d2e33ba48d8ead23c8eea29b0bedcfb6890a82a1bedd09bbafa5ed03abb5ea9f0393e58ccf0280b9f2f974c8eeb759000501db01edcfbd03000901db01c6c29b03000601db018d9f78ddc125e7c92280a716d7df0e000701db01b7fb02000501db013eed21f5200cc907001901db010e82010200003f092a010301011815030306090201020101120000001408031d18240902191d0f0201020e2b000a0cba010ccd2bc5098609e082a696d507939ba4c3e903a080e287c701f9cda19e910182dfa9e58f3bb6fbdcc123d49784a70bf1b2ac8d0a85b9c2b109beb0e28103acbdebbb0394e5cbab02818bc0bd74edfab348d0a08d26f9fe9158000901b401c8a4a703000601b401babb78ddc125f3cd2280a716defb0e000701b401b98702000601b4018121f5200ccd06001a01b401fd010103000706e801f702000cd32bcb098609e4d4c2b4cb0796cf8684b703a1c6ebbc9901fac48da48f01839dca80d13bd3a1d1df23e59497b90bf786dd930a8a9dc7ef09c2f2fc9f03ae89eda50396a6a9b5028285f4e375a5ccad53000501ad018cc48f03000901ad01caf7b903000501ad018efea578ddc12685d32280a716e9e50f000701ad01bad902000601ad019f21f5200cd306001a01ad01f601000602dd01d52bcd098609e69acbe99d0797e0a6c4d103a288eecddf01faebdbfbb90183b2aa89e73bdcd8f8e923eae8c8bf0bf8f898950a8be9c9d909c4b3daa903aecdedf30396e6c8e30282aedbc575b892ab4f000501b00192dbb903000901b001cbe8bf03000601b00194f378ddc1268bd52280a716edb30e000701b001bb9f02000601b001a921f5200cd506001a01b001f301000502dd01ed02000cdb2bd3098609eaece88793079b9488859f03a3cef882b101fbe2c881b70183f0caa5a93bf8feee8723fbe5dbd10bfeccc99b0a90cdcf9709c8f5f4c703b099efdd0398a7a6ed0283a98feb75efe4a553000501ad01a5a1b703000901ad01cebbd103000501ad018fd8dd78ddc1269ddb2280a716f89d0f000701ad01bcf102000601ad01c721f5200cdb06001a01ad01ec0100050485010ce52bdd098609f2cb978ead07a0eaaac6a103a69987da8f01fda8d1b6890184d8aad3973ca893b1b924988bd0ef0c8883f0a50a98c9d8a909d0b9caf903b2edf2e3039ae8c3d30284f591d576ccc29b48d0a08d27c4968958000901aa01d2f0ef03000501aa0190c9e378ddc126bbe52280a7178aa30f000701aa01bfcf02000501aa013ff921f5200ce507001a01aa01e1010005059a01cb02000cf92bf1098607ac96efc8a503abada789cb0280b4e49fad0186a7ebaef33d86bcb89d24d0d7bbab0c9af2beb90aa8c1eacd09dfc0f7dd03b895f8ef039feafd9f02888d95a97885fe874d000501ae0181ffad03000901ae01dbdbab03000601ae01abef78ddc126f7f92280a717aeaf0e000701ae01c58b02000601ae01dd21f51f0cf906001a01ae01ca01020000010700810dc502000cff2bf7098607afcad188f303acf3b0be9d0281abd0a5ab0186e68bcab53da2e2adbb24e1d4cebd0ca0c6efbf0aada5f08b09e48391fb03b9e1fad903a1abdba9028987c9cf78bdd08157000501a10194c5ab03000901a101deaebd03000501a10192efd978ddc12789ff2280a717b9990f000701a101c6dd02000501a10140fb21f51f0cff07001a01a101c401020000000d832bfb098603adf7b6e1a90281faedd3ff01878fcbdce13db5d0fbcf24ecfdb0c90ca4a9e5c30ab0bdf3df09e784ce8f03bae9fbf503a2ac9a850289d9979378e2dbfd4a000501a101a0f3ff03000901a101e090c903000601a1019cf578ddc12796832280a717c0b50e000701a101c7e902000601a1018f21f51e0d8306001a01a101bf01010000000d852bfd098603aeb9b9f2ef0282a2bcaba90187a4abe5f73dbf88a2d924f2d1e1cf0ca69ba0c50ab289f5c909e8c5ac9903bbadfcc303a2ecb9b3028a81fdf578f5a1fb48d0a08d28a78ba913e7abd50ab084cb05e181cf02ea98c30193b3c378ddc1279c852280a717c4830de29306e6bb03c8af01edb37cad419921f51e0d850ba70ad70983038101e701a5694d372321150f0b07050301130dbd010100000da5020f04020220050c101d1201010c050da30212012e030a010202010c110101010302040812050da1020501d2003f0101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1367component_01Block83 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,1,true⟩,⟨1447,1,true⟩],1455,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1367component_01Block82 (.nil))
      33 2771 0xf04010103141704012e010114021a1910000814f0010feb02000bb32aab098620ab95d5c4f313b3c099dcc508e8eed1c1ab06bbeaddf49702f8a4f0c0b901e1e2f6d9ef76a1c4a2f135e0d99bbf20a0b5c3d90ae091ebf3098adcb5cf08cab895ff0383c9bcc502ee92dcd501e8c5d7c3019cf5dec94dc1f2c1239df9ef1591fca90b89b4f770000501bf0182c8cf0180edc579ddd566ed9922a4b32280a714c98509aceb06edd7038ef901efaf75bd38ff2085230bb32b001a01bf01ea01000508f901d502000bbf2ab7098620cd9ba4caff13c7f6e2e09908f29389fd9706c2d2a0f5b302fbb183a9dd01e3d0cee5eb779e84d9f53699a585fb20c2afe9fd0aebbacdff0994a4c0cb08d3bccabb0386e1c09902f19498e901eabac08f019e9af8ad4e93c08523c385eb15a89d8d0b9589936f000501c00185dfcb0181f5997adde967d9bd22c8bf2280a714ded909b6d706e6bb03929d1f000601c001bb2085230bbf06001a01c001d4010203000804bb01c92ac1098620e9cad1908913d8f9caa39f08f9f1b984b106c8a8c3b6b502fdfb9381bb01e596d89abd7885e587e336c8b9c9ad20ded5df9b0af4f1f589099ca0c9dd08db80a0ed0389b5c39f02f3d5b5cf01ec86c1f9019fa4cdeb4ed7c0d323e1fabd15bae38b0b9ee4d56b000601bf01b2dd0182e69f7bc8cf68b3db22e6c92280a714f0df09bef106e6bb0394fb1e000601bf01ed2085230bc906001a01bf01c101000504bb01bf02000bcb2ac3098620efa0f3d18b13dcadabe3ed08fbb7c2b98306c9b9e3f6cf02febd96938101e5bea6f1e7789ac590f936d1f0f0b720e4aa90a10af6e3b08b099deccbc708dcc0fef70389f9c3ed02f495d4fd01ecafa8db019fc092914ee58dc923e891e715bebdf10ba0ddaf6f000501bc0188f6c70182fced7bddfd68c5e122eccb2280a714f4ad09c0c306e6bb0395c11f000501bc0139f72085230bcb07001a01bc01be01000607b901cf2ac7098620facdb8d38f13e394eee58908fec3d5a2a706cbdca4f78302ffc19cb68d01e68dc4a0bb78c485a3a536e4dfbecb20efd2f2ad0afac6a68f09a184cf9b08dfc2bb8b038b81c58902f59693d901ed80f69f019ff79add4f80a7b523f4c0bb15c5f3bd0ba4cee36b000501c00189fe9b0183aa897c88d968e9ed22f8cf2280a714fbc909c3e706e6bb0396cd1f000601c0018b2085230bcf06001a01c001b70100090bd6010bd12ac909862180a3db949113e6c8d0a5d7098089ded6f906ccedc5b79d0380839fc7d301e6b592f7e578d8e5acbb36ee96e5d520f5a7a3b30afcb7e19109a2d0d18508e1839995038bc5c5d702f5d6b38701eda9dd8101a092df834f8df4ab23fad7e515c9cea30ba6c7bd6c000501bf018ac2850183c0d77c9e8768fbf322fed12280a714ff9709c5b906e6bb0397931f000601bf01952085230bd106001a01bf01b3010100000fad02000bd52acd0986218bd0a0969513edb093a6f3098395f1c09d06cf9086b7d1038187a5eadf01e784b0a6b97982a5bee7378185b3e92180d085bf0b809ad79509a5e8d4d908e484d5a9038ccdc6f302f6d6f1e301edfbaac501a0c9e7cf4fa98e97248786b915d183ef0baab8f175000501bf018bc9d90183edf37cc8e3699fff238ad52280a71586b309c8dd06e6bb03989f1f000601bf01a92085230bd506001a01bf01ac01000501bf01a302000bdb2ad30986219cd387d99b13f7cbb7e8dd0987e88dde9306d2c3e7f89f0382cdaf9fb101e7fb9cacb779c0c5daa9379daba9872191cd98d10b85ef889b09aaccda9708e8c6efc7038e99c8dd02f897cfed01eef5deeb01a19cb4c14fd1f4f92499ccb715dc94a10bb0a2ff06cd8ec7038d95970184b1dd7d88ed69d691239cdb2280a715919d09cdd306e6bb0399f101edb375bd3ac72085230bdb019f001a01bf01a2010200000f8f02000be72adf098621bed8d6dfa7148c8280ecb109918cc699ff06d9abaaf9bb0385d9c288d501e9e8f4b8b37abd8691ad37d5f793c321b3c7bef50b9197eaa709b494e59308f1cba4830391b1ccb102fb998c8101f0eac7b701a2c1cea550a3c2bd24bed8b315f2b5850bbbf79b06f2bf870390ac930185b9b17e89816ac2b523c0e72280a715a6f10de293078cfb039d9501f7f37cad3b832085230be701a5001901b6010f8e01020000000bf32aeb098614a0b8c9f085099ab0fed5eb06e092edfad70388e5d4f1f901ebd6ccc4af7bb9c6c8b1388ec2fdff21d5c1e5990b9cc0ccb309bddcf08f08facfd8bf0394c9d08502fe9ac89501f2dfb08301a3e6e88950f5908124e3e4af1688d5e90bc7cbb706f9c0930393c38f0186c1857f89956baed923e4f32280a715bcc50188000701b601a0b902000601b601bf2085220bf306001a01b601fb010100000eef02000bfb2af3098614ae87cff2bd09a0c9a4a8b306e4d7effbbf038aede1b89101ecf587a1d77c8cc6ed8938b4a09aa721ec93a9b10ba486b8bb09c48cf7b70980d2d0e70396d9d2bd03809bc5cd01f482cb8b5a000501b6014cebf4a924fcc1d714fac2d10c000501b601a489b103000501b601879bbd6bf6f123fcfb2280a715cafd0f000701b601a2d102000501b6013be72085210bfb07001a01b601ee010200000edd02000c872aff098614c2be98f69109a9eddce49f06ebbfb2fcdb038df9f4a1b501eee2dfadd37d8987a48d38ecec84e3228e8dcfd50bafaf9ac709cdd582b30989d785a30399f1d69103839d81e101f5f7b3d75a000601b701b980ad25a1cdd3158fc5f50b000501b701a9afd503000601b701a3916ce39524a1872280a715e0d10e000701b701a5f502000601b701a321f5210c8706001a01b701dc010203000801b7018d2b85098614ccd9bdb7fb09aebff9829506eef394bda9038fbffdd68701efd9cbb3d17dc7a7bfcf398991fa81229f8ae2e70bb583cbcd09d2b987f1098e999fc1039bbdd7fb0384dddfeb01f6f1e7fd50000601b701dfc6af25b493d1159a87c70b000501b701ac82e703000501b70188e6fb6d99a724b38d2280a715ebbb0f000701b701a7c702000601b701c121f5210c8d06001a01b701d30101000001070081000c912b89098614d3c180b99709b1cc8bebb906f195d5bddd0390c483f99301f0a8e8e2a57df0e7d1fb399c80c89522aab3c4f30bb8e6c1d109d5d18bc509919adbd5039cc5d9970385de9ec701f7c3b5c15b000501df014df99fdb25c0c2a515a188d30c000501df01ade4f303000601df0194976dbdb324bf912280a715f2d70e000701df01a8d302000601df01d521f5210c9106001a01df01cd0101000004020111010860170112030201010e000000121e0e02021c000501010110132202021007000a02ed010c972b8f098614dddca4fb8109b69ea889af06f4c9b6feab03928a8dade501f19fd4e8a37eaf87edbd39b8a6bdb322bbb0d8850bbebaf2d709dab591830995dcf5f3039e91db8103879efcd101f8bde9e751000601b3019fe5dd25d388a315abcaa50b000501b301b0b88503000501b30189d8816df3c524d1972280a715fdc10f000701b301aaa502000501b3013cf321f5210c9707001a01b301c501000501b3010c9f2b97098614ebabaafdb909bcb6cddbf706f98eb8ff9303949299f3fd01f2be8fc5cb7f8288929539de83d9db22d2829c9d0bc680dedf09e0e598ab099bdfee9b03a0a1ddb903899ffa8901f9e184ef019bd0c4e54ed398b525ebe5cb15b9ccbd0ab084cb05b3fc9d02ea98c3018ab2b96ebbdd24e99f2280a7168bf90de29306e6bb03acbd01edb37cad3d9b21f5210c9f0ba70ad70983038101e701a5694d372321150f0b07050301130eb9010101b0003d0101000100
      (by decide) ⟨727, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1367component_01Block84 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,1,true⟩,⟨1447,2,true⟩],1561,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 128 0xebb0200050601b50100050601ab0100050601a501000506019301000506018f010005060187020100000e850700051a01ff0207030a1c30180c02151a0b010c050200000df71500050601f50100050601ef0100050601e30100050601cb0100050601c50100050601c10100050601bf020100000da702010900430101000100
      (by decide) ⟨780, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1367component_01Block85 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,1,true⟩,⟨1447,2,false⟩],1449,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1367component_01Block84 (.nil))
      33 180 0xffd0200054401f90201040101240504020f1b060118260801010112050ff71800052101ed02170402072f012903020101181105020902040202020416050feb020300000fd72200050601c30100050601c10100050601b90100050601b50100050601af0100050601a5020100000f910700050601fd0100050601f10100050601df0100050601d50100050601cf020100000ec70245031818180b0d181106010207060202010201021405021f003f0101000100
      (by decide) ⟨724, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1367component_01Block86 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,2,true⟩,⟨1447,1,true⟩],1561,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 149 0xebb0200050601b70100050601ab0100050601a501000506019301000506018f010005060187020100000e850700053501ff0204020b262401040202020118170a0b0510050200000df90203291a05110601101f0118010c050df7020300000df53000050601ef0100050601e30100050601cd0100050601c50100050601c10100050601bf020100000da702010900430101000100
      (by decide) ⟨780, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1367component_01Block87 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,2,false⟩,⟨1447,1,false⟩],1449,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1367component_01Block86 (.nil))
      33 177 0xffd0200054501f9020b0a0202031611092d02191105020d040202020214050ff71a00052001ed02020300050101012e01840706190a0806020e07010114050feb020300000fd71900050601c30100050601c10100050601b90100050601b50100050601af0100050601a5020100000f910700050601fd0100050601f10100050601df0100050601d50100050601cf020100000ec70202300111010264070b050118170103161005021b003f0101000100
      (by decide) ⟨724, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1367component_01Block88 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,1,true⟩,⟨1439,1,true⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 2719 0xca32b93098614e3aeb8d4bd09b8e6c8a6b306f6ba92f1bf0392f7c2e29101f1e1a887d77ed1b9c78939c7f7a0a722c4e193b10bc1cb86bb09dd879db7099ee1aaaf039f82b4bd038aa0b8e501f981b98b019ae2b3cd4eecf1e125dda7d75f000901b901b1f3b103000501b90189fdbd78888924f5a321e89f1693950f000701b901adc902000601b901af21dd210ca306001a01b901c101000902eb01b702000cab2b9b098614f0f3ed96b509befabda1bb06fafbf9dce70394fe94b5e901f2fef2d3bf7fa3ff8da139edb9e38f22dba2d5890bc98bc78309e3b2e39f09a4e4a2d703a190f6b5038ca1b69d01faa3e0d371e1dabd489cedb525f5f3bf60000901b201b5b58903000501b2018ad7b5788889258dab21e89f16a1cd0f000701b201afe102000601b201d721dd210cab06001a01b201b601000602ec01af2b9f098614f7d6c7b7b109c284b7deff06fd9ced92bb039681bd9fd501f3cdd7f9b37fcda1f0ad3a809b84c322e6c3b5f50bccebe7a709e6c8c69309a7e5deeb03a29897b1038da1f4f901faf4f4b77286cc9954000501ba018299b303000901ba01b795f503000501ba018b84b17888892599af21e89f16a8e90f000701ba01b0ed02000501ba013deb21dd210caf07001a01ba01b101010000010700810e9f02000cbd2bad0986158fb083aae309cce7a4b6ad078590818ea10399cd8c928f01f5e1babe890180dddbcb973ac1efb9b9238df688ef0bd9fcd8a509f1d4e0a909b2aaf1b103a5f1cae30390e3d0bb01fd90f9d57387da9b63000501b301ad9e8903000901b301bda8ef03000601b301a1e378888925c3bd21e89f16c28b0e000701b301b4d702000601b301b121dd210cbd06001a01b3019e01000609cd01c12bb10986159692ddcbdf09cff19ef3f10787b0f4c3f5039ad0b4fbfb01f6b09fe3fd018186feaea33ad4d0daed239996e9db0bdddcf8c909f4eac39d09b5acadc503a6f8ebdf0391e48f9701fde28db973accbf755000501ad01b9c3fd03000901ad01bf89db03000501ad018ccedf78888925cfc121e89f16c9a70f000701ad01b5e302000601ad01c521dd210cc106001a01ad019901000601ad01c72bb7098609d4c096d097078ae2a1d4b3039c95b29add01f7a6b7dceb0181c4f2c2f53af0e2ccfb23aa87fafd0be3ada8ff09f9cb97cb09b9eec7e303a8c3dd990393a4eda101fedbeb8f73e3f6c14f000501ad01cbfceb03000901ad01c1dafd03000601ad01929978888925e1c721e89f16d4910e000801ad01b501000601ad01e321dd200cc706001a01ad01910100050aeb010cc92bb9098609d68593eef9078bf2dbaf9d039cd786cfd301f7cdeaafe50181d9c3f4bb3afa939dd523afd8abb30be59db99109fb96898509bbafa5ed03a987add70393e58ccf01ff84b58173f6afaf50000501b001d28fe503000901b001c2cbb303000601b001a8d778888925e7c921e89f16d7df0e000701b001b7fb02000501b0013eed21dd200cc907001a01b0018f010100000e8b02000ccd2bbd098609d98f8eacbd078e93cee4f1039ddaafb9bf01f89ccfd5d9018282e6d7c73b8cf4bf8923baf98c9f0be8fdd9b509feabebf909beb0e28103aa8eced30394e5cbab01ffd5c8e5749ba18b59000501b001deb5d903000901b001c4ac9f03000501b0018dd5d378888925f3cd21e89f16defb0f000701b001b98702000601b0018121dd200ccd06001a01b0018a01000501b0018302000cd32bc3098609ddde8688e30791c4fbf5af039f9facd8a101f992e7cec70182c0daec993ba986b19723cbea9dc10beece89eb0a838cc0a709c2f2fc9f03abd9c08d0396a6a9b50280cfa6bb74d2cbd553000501b001f0eec703000901b001c6fdc103000601b001998d7888892685d321e89f16e9e50e000701b001bad902000601b0019f21dd200cd306001a01b00182010200000e8102000cd52bc5098609dfa383a7c50792d5b5d099039fe1818d9701f9ba9aa1c10182d5ac9ddf3bb2b781f123d1bacdf70bf0be99fd0a84d7b1e109c4b3daa903ac9d90cb0396e6c8e30280f7f0ad74e584c3489cedb526f781c161000901b001c7edf703000601b001afcb788889268bd521e89f16edb30e000701b001bb9f02000601b001a921dd200cd506001901b0010e80010200000df902000cdb2bcb098609e3f1fb83eb079686e2e0d703a1a5feabf901fab0b29aaf018393a0b2b13bcec8f3ff23e2abdf990bf68ecab30a89b8868f09c8f5f4c703ade882850398a7a6ed0281f1ce83759caf8d5a000501ad0189baaf03000901ad01cabf9903000501ad018ef385788889269ddb21e89f16f89d0f000701ad01bcf102000601ad01c721dd200cdb06001a01ad01f801000602d701e52bd5098609ebcaed9dd5079bd983a6e903a3eea4b4c701fbf5afb9910183fab7aa8f3bfdbc87c123febdd1a70bffbf9b8d0a91aebdb109d0b9caf903b0ba94bb039ae8c3d30283bcbfbd75f8cbb34f000501aa01a8999103000901aa01cef1a703000501aa018fe3bb78888926bbe521e89f178aa30f000701aa01bfcf02000501aa013ff921dd200ce507001a01aa01ed010100000dd702000cf92be9098607a6fdc4b38d03a8fef0c5e301feffa9f6d50185c8e599cb3cdba2aec524b6e1b5c30c92a0bcc10aa19babf509dfc0f7dd03b5deb9a7039feafd9f0286d2a2b177b183ff53000501a701e5d6d503000901a701d7d5c303000501a70191c4a778888926f7f921e89f17aeaf0f000701a701c58b02000601a701dd21dd1f0cf906001a01a701d601020000000cff2bef098607aaaef1c3cb03aac3ede4c501fff5c1efc3018686d9ae9d3cf7b4a0d324c7d2c6e50c97f0ecf70aa5fc80a309e48391fb03b7a9aae103a1abdba90287cc808777e8aec9489cedb527f88fc358000901a701daa6e503000601a70187e17888892789ff21e89f17b9990e000701a701c6dd02000501a70140fb21dd1f0cff07001a01a701cf01000601a701832bf3098607accfe4f99f03abc796ceb10280c4a795b70186affc91a93d8a95c28724d2f3a7d10c9bd18d9b0aa991e39709e784ce8f03b8b0cbdd03a2ac9a8502889d93eb788da0a549000501a70184b5b703000a01a70187d102000601a701b4dd78888927968321e89f17c0b50e000701a701c7e902000601a7018f21dd1f0d8306001a01a701cb01000601a701852bf5098607ade09ed48903ac88eb83a70280ebd9e8b10186c4cdc2ef3d93c692e124d8c3d8870c9dc19dad0aaadcd4d109e8c5ac9903b8f49c9b03a2ecb9b30288c5dddd789fd9934900050195018ac8b1030009019501dcf88703000501950192cb9b788889279c8521e89f17c4830f0007019501c8af020005019501419921dd1f0d8507001a019501c90100060195019d2c8d09860188bc9e95b73e848ddb99259c889d8f0cb482df850abddfa68909face959103bf9fe28303a8efb1db028cacd4b579fd83bb370005018f01d4abe9030009018f01e7bd8f030005018f0194d98378888927e49d21e89f17efab0f0007018f01cef7020006018f019121dd1c0d9d06001a018f01af010005018f010da12c9109863e96eefccd25a7a8fdfb0cb7e2ffa90ac0f588fd09fdcfd1a503c0a782ff03a9eff0b7028cfde8997aa1f597489cedb528e0d1dd13d9a9bd0aa8d8e305e99dfb02e8989b019585ff78888927f0a121e89f17f6c70de29306e1d303d08301ec8b7bd542a521dd1b0da10b9f0ad70983038101e701a5694d372321150f0b07050301130dab0101018c00430101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1367component_01Block89 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,1,true⟩,⟨1439,1,true⟩],1485,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1367component_01Block88 (.nil))
      25 2144 0xfc702000bcf2abf098620e3a487b5c713d595d1a09108f895bc9a9f06c7879b8adb02fdb1e9b3b501e4ead8ebd377eedfa68d36bdfce2e320d8b1a1d50af2e5e0c7099abe80b308dfc2bb8b0388ea809102f59693d901ebd999d7019ff79add4ec8b39d23db8bd315b6d3e50b9cd0bb70000504ff0187e7b30182cd917c88d968e9ed22f8cf21e89f14fbc909c3e706e1d30396cd01ec8b75bd3a8b2085230bcf2b001a01db01c6010200000202190e09190f0301030101230a020113040101141a000804fb01c302000bd12ac1098620e8f6a7fbd913d8c6feb0cf08f9dab9b98106c897d4e5c502fdf3bde8ab01e5928bbecd7883b0d7d336c7adb3bd20de81d28b0af4d5f0d9099c88f1ed08e18399950389add0cf02f5d6b38701ec81e3c901a092df834ed5f6c323e19ecd15baabfb0b9ec7e506e5d2b10388aaed0182e3cf7c9e8768fbf322fed121e89f14ff970de29306ffdd03979301f4a57bd53a952085230bd1019f001a01e801c2010200001304290a180f0402111e0201010a030c1000000010030317033b0d400301010102010e28000a0998010bd52ac5098620f49ae987fd13dfa9d8d1cb08fce4b3f6c506cab8c89b9902fef6e6d29701e5e0f0e4c178acd3badf36da8ed4f120e9a2b2f70af8b690fd099f9ed4e108e484d5a9038ab4f1cb02f6d6f1e301ecd2f7ad01a0c9e7cf4ef0fd8f23edc4c115c1dca70ba2b6b906e7fdb50389b1e1018390cb7cc8e3699fff238ad521e89f1586b30de29307829103989f01f4f97bd53aa92085230bd5019c001a01bc01bb010005098f010bdb2acb0986218591cadab313e9bde083850981b3abd2eb06cde9f5abd70380bbe3f0f901e6d788ddaf78eac7cfb136f6a0c6ff20fa93c4990afe86c1b309a3ffa98f08e8c6efc7038bffe38502f897cfed01edccd58301a19cb4c14f99c78123fffdaf15cce4e90ba89cb76c000501d7018afc8f0183d4857d88ed69d691239cdb21e89f15919d0de2930785df0399f101f5f77bd53ac72085230bdb2b001a01d701b1010100000f0502031818160d0a0101190f080d0d101600070686010f9d02000be72ad7098621a6ff8dff9f13fde5eee5f9098ad19b8bb706d4cccfccd30383c5deaebd01e8c3b8cf8b79e6aff8d537aec4ab9b219bf5e6dd0b89a7a29f09adc0d1eb08f1cba483038f95c5f902fb998c8101efc090af01a2c1cea54feadae524a4ef8b15e2f5ed0bb3e8b306c8b8bf038e90eb0184daf97e89816ac2b523c0e721e89f15a6f10de293078cfb039d9501f7f37bd53b832085230be701a0001a01b3019c01000508e5010bf32ae3098614928dfdc8ed0993ef8ac48306dbafa9edcf0386cfd8ec8101eaafe8c0e77ae298a1f937e6e88fb721bdd889a10b94c8838b09b781fac708facfd8bf0392aba8ed02fe9ac89501f1b3cbdb51000601b601b8c1d124c9e0e714ecc0b90b000501b6019ce9a103000501b60185e1ed6baed923e4f321e89f15bcc50de29307949703a0b901f9ef7bd53bbf21dd210bf324001901b6010f8902000505fc01fd02000bfb2aeb0986149fd3b28ae5099a82ffbf8b06dff190d8f70388d6aabfd901ebcdb38ccf7bb4dde891388caad29f21d499caf90b9c88c3d309bdadc0af0980d2d0e70394b9eae503809bc5cd01f2d5f3a354000501b6014cebf4a924e2accf14fac2d10c000501b601a0aaf903000501b60186bbe56bf6f123fcfb21e89f15cafd0f000701b601a2d102000501b6013be721dd210bfb07001a01b601fc010200000eeb02000c872af7098614b3fbc0edd909a3a0eef7d706e6d3eaf9f3038be0a4fd9d01edb9e2feab7cb0c691b538c4ceb6bb21f5fbedbd0ba7a9a4bf09c6eee98b0989d785a30397cfcdd903839d81e101f4c9aecf5a000601dd01b980ad25879eab158fc5f50b000501dd01a5cdbd03000501dd0187c2d96ce39524a18721e89f15e0d10f000701dd01a5f502000601dd01a321dd210c8706001a01dd01ea010200000f04040118340f02020115030c09030f09011200000005133401690e300411050a26000a05d6010c8d2afd098614be8fc89f9309a7efe6d3fd06ea85988ab1038da5a29bff01eeaffaf7997ceebaa68738e0e0a8c92286ecfedf0bacf9d4f509cbcfbdb9098e999fc103999abf930384dddfeb01f5c38ca551000601b301dfc6af2599d799159a87c70b000501b301a89edf03000601b30186936d99a724b38d21e89f15ebbb0e000701b301a7c702000601b301c121dd210c8d06001a01b301e1010005049c010c912b81098614c4f2a2c08f09aaf9e191c106eca68bc085038ea8cb85eb01eefee09d8d7d97dd899338f3c1c9fd22928ddfcb0bb0d9f59909cee5a0ad09919adbd5039aa1e08f0385de9ec701f694a08951000501b6014df99fdb25a5fd8d15a188d30c000501b601a9ffcb03000601b601b38f6dbdb324bf9121e89f15f2d70e000701b601a8d302000601b601d521dd210c9106001a01b601db010100000ed302000c972b87098614cf86a9f1c909afc8d8ede706efd7b8d0c3038fedc8a4cd01eff4f895fb7dd5d19de5398fd3bc8b22a2fef0ed0bb6aaa5cf09d3c5f4db0995dcf5f3039becd1c903879efcd101f78dfddf5a000601b3019fe5dd25b8b5fb15abcaa50b000501b301acd0ed03000501b30188f6c978888924d19721e89f15fdc10f000701b301aaa502000501b3013cf321dd210c9707001a01b301d201020000000c9f2b8f098614dccbdeb3c109b5dccde8ef06f4999fbbeb0391f499f8a501f192c2e1e37ea896e3fd39b595fef322b9c0b2c50bbdeae69709d9f1bac3099bdfee9b039dfb93c103899ffa8901f8b0a5a7019ae2b3cd4ed398b525d181e315b9ccbd0aa8d8e305b092c502e8989b0189d0c178888924e99f21e89f168bf90de29306e1d303acbd01ec8b7bd53d9b21dd210c9f0b9f0ad70983038101e701a5694d372321150f0b07050301130ec7010101b6002f0101000100
      (by decide) ⟨742, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1367component_01Block90 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,1,true⟩,⟨1439,2,true⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 160 0xec30200052301b90217013018070505010202011305180d020a0112050eb71800052301b30100052301a1020d0b0118301107210701070903050302010212050e9f020300000e9b1e000506019301000506019101000506018b010005060185020100000e810700050601fb0100050601ef0100050601d70100050601d10100050601cd0100050601cb0100050601b1020100000dad02010900430101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1367component_01Block91 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,1,true⟩,⟨1439,2,true⟩],1447,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1367component_01Block90 (.nil))
      36 216 0x109502000506018d0201000010890700050601fd0100050601e50100050601d30100051e01cf02210306121602180f02042d04020d0a02101300053701c90100053701c5020305021602120626320e06030206010110050fc31600053701bd020b41181502190c0902010d0803010e050200000fb3020100000f9f02020402250507180b06040201300c0c0110050f9d020300000f8b3800050601ff0100050601eb0100052001e3020f180b0602021b120303020703050105010112050200000edd1b00050601d5020100000ec902010900450101000100
      (by decide) ⟨723, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1367component_01Block92 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,2,true⟩,⟨1439,1,true⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 148 0xec30200051f01b9020d0a03070d16140a1402011930010e050eb71400051b01b30100051b01a1020e23281302031c1c0e030a050e9f020300000e9b16000506019301000506019101000506018b010005060185020100000e810700050601fb0100050601ef0100050601d70100050601d10100050601cd0100050601cb0100050601b1020100000dad02010900430101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1367component_01Block93 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,2,true⟩,⟨1439,1,true⟩],1447,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1367component_01Block92 (.nil))
      36 225 0x109502000506018d0201000010890700050601fd0100050601e50100050601d30100051e01cf020e051d02182c020101160812090707021200064501c90100054501c50201030102030103020112060140040201010b0c4101020102010148311c050fc32200053901bd0215070a0e3d0402031901170109010e0110050200000fb3020100000f9f020c02230904110402191503021001020410050f9d020300000f8b3a00050601ff0100050601ed0100051c01e3020a360202020127080205050607020e050200000edd1700050601d5020100000ec902010900450101000100
      (by decide) ⟨723, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1367component_01Block94 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,1,false⟩],1441,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1367component_01Block81 (.cons rankEight1155Head1367component_01Block75 (.cons rankEight1155Head1367component_01Block69 (.cons rankEight1155Head1367component_01Block63 (.cons rankEight1155Head1367component_01Block57 (.cons rankEight1155Head1367component_01Block56 (.cons rankEight1155Head1367component_01Block55 (.cons rankEight1155Head1367component_01Block87 (.cons rankEight1155Head1367component_01Block85 (.cons rankEight1155Head1367component_01Block83 (.nil)))))))))))
      32 497 0xffb02000bab2aa309862094bccbc0eb13a5f193da8d08e2d6abeee306b7a5dbf3af02f69ce3faa101e0c4bbfcc775cec3fe9935bafbff972089e3ffc10ad8cbffeb0984acaea708c4b59dd70381b9ba8d02ec91df9d01e7a2bcbb019c87cdb14d8bbee923859cc7158391910b81d28f06cfb9cb0380b9a70180938d79889d66a581228cab2280a714bacd09a6a306e8ef038ce101ee8775bd38d72085230bab01a0001a01d901fa010200000101010216020b030a1813350f04010103011218000801c901f702000bad2aa50986209a92ee81ed13a9a4f59adb08e49cb5a3b506b8b6fcb3c902f6dee78be701e0ec8ad3f175e3a487af35c4b3a6a1208fb8b0c70adabdbaed0985f8b09108c5f5fbe10381fdbadb02ecd1fecb01e7cba39d019ca391d74d998bdf238bb3f11586ebf70b83cae906cd8ec70380fd910180a9db799dcb66b7872292ad2280a714be9b09a7f506ea89038da701eeb175bd38e12085230bad0ba70ad70983038101e701a5694d372321150f0b07050301130ff6010201bc000c6e010f830200050601fd0100050601f90100050601f30100050601e90100052101d70211040401015402030102051e1216010210050ed51600051f01c50100051f01b902070404031008182c020101132e080e050eb7020300000ea7020100000e9f020122003d0101000100
      (by decide) ⟨720, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1367component_01Block95 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,1,true⟩,⟨1433,1,true⟩],1603,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      26 2222 0xcc72bb109861594faf9f3ef09cfaca091e10786fea8d1a5039ab9b5b0cb01f6a2b9d0ad0180ffe19df33ad1ac999d23979ac2ab0bdd88ebb909f4a3bbcd09b9eec7e303a6e193ef0393a4eda101fdd3f2a973a6918757000501b001b7b0ad03000901b001bee2ab03000601b001c6ef77c7ff25e1c721d69916d4910e000801b001b501000601b001e321cb210cc706001a01b0019b010005038f019902000cc92bb3098609d0f0b4a08f07888e95a08b039afae6e08501f6c9d7a083018194a7cddd3adad7e993239ce7f2a50bdef7fbb709f5edc0e309bbafa5ed03a7a4c0a10393e58ccf01fdfca6c773b8c08953000501df01bdc08303000901df01bfd2a503000501df018cdda177c7ff25e7c921d69916d7df0f000701df01b7fb02000501df013eed21cb200cc907001a01df019801020000160119181810030301012e0103020803040201010101161c00050389015d061a031201020f050202010c000c038901cd2bb7098609d3f8dcbceb078aadeebdd7039bfdc9bef901f79892bfaf0181bdb4adb13aedaf88ff23a882d2990be2d69bb309f981cb8f09beb0e28103a8ab99850394e5cbab01fecd8f8373dd9e8d4f000501b001c9dfaf03000901b001c1b29903000601b0018a8577c7ff25f3cd21d69916defb0e000701b001b98702000601b0018121cb200ccd06001a01b001930100050389018d02000cd32bbd098609d8c598e7f5078dddb4aa89039dc1ddcda701f88debaeb10181fb87bcef3b89b1f8e123b8eae2870be8a3cbad09fddfdad109c2f2fc9f03a9f59e9b0396a6a9b501ffc6abdd7494ab9353000501d901dc8eb103000a01d901828702000601d901cd9b77c7ff2685d321d69916e9e50e000701d901bad902000601d9019f21cb200cd306001a01d9018c010200000c11150416021614010301190e0c160110000000160317060e0a18133508040a01020e28000b04c301d52bbf098609da89acf6a3078eeda0f8ef039e838efce101f8b588fe8701828fcdecd93b92ddc8d723beb892810bea92dbab09ffa9dfe709c4b3daa903aab8cacd0396e6c8e301ffeedffb74a6da954f000501b001e29e8703000901b001c4f28103000501b0018de3cd77c7ff268bd521d69916edb30f000701b001bb9f02000601b001a921cb200cd506001a01b00189010100000e8302000cdb2bc5098609ded5e9a1ad07929ce6e5a1039fc7a38b8f01f9aae1ed890182cda0fc973baee0b8b923cfa0a1ef0befe08ba50a8487efa909c8f5f4c703ac82cfe30398a7a6ed0280e7fcd574dde79b47f6a7b326f4cd8961000901b401c7c1ef03000501b4018ea6e377c7ff269ddb21d69916f89d0f000701b401bcf102000601b401c721cb200cdb06001901b4010e820102040007038d01f702000ce52bcf098609e6aacde9930797ec85ef9f03a28e99f8b101faeef5fbb70183b480eba93bddbac88723eba391d10bf98bdb9b0a8bfa899709d0b9caf903aed3addd039ae8c3d30282b281eb75b9d2a553000501d901939bb703000901d901cbf1d103000501d9018f96dd77c7ff26bbe521d699178aa30f000701d901bfcf02000501d9013ff921cb200ce507001a01d901f601020000130101011b1206200c011b180c0703010101120000000811322c010101012d010111010202010102122e000a0980010cf92be3098607a38ac4839b03a79c87d2f501fdf79e9893018581c0c9cd3cbaeee7a324a3a8f1950c8be2fb870a9bdebcf309dfc0f7dd03b3f4e9d1039feafd9f0285c68c9776f1a8b94a000501ae01d0b89303000901ae01d4d19503000501ae0190f6d177c7ff26f7f921d69917aeaf0f000701ae01c58b02000601ae01dd21cb1f0cf906001a01ae01df01000903ff01d902000cff2be9098607a6ba89efcd03a8e09be1a301feecf787950185bf93d98b3cd6f1d78524b49181830c91b0ab810aa0bcccb509e48391fb03b5beeee703a1abdba90286bfa8f177a8b5bf4d000501aa01e2e79503000901aa01d7a18303000601aa01b9e777c7ff2789ff21d69917b9990e000701aa01c6dd02000501aa0140fb21cb1f0cff07001a01aa01d801000503f301d502000d832bed098607a8d9e38d9903a9e2fec09701ffbbb2a6c10185e8a0b8df3ce9c8f6f124bfabe0f70c958ecafd0aa3d0d6e109e784ce8f03b6c5c7cb03a2ac9a8502879091ad77cd93c34d000501a701ef86c103000a01a70180f702000601a701e6cb77c7ff27968321d69917c0b50e000701a701c7e902000601a7018f21cb1f0d8306001a01a701d401000504fa010d852bef098607a9e9cfdbff03aaa4afefd101ffe2cff6970185fce6e8c93cf2f4c6e724c4f990f10c96fddafb0aa59adbf709e8c5ac9903b788f3fd03a2ecb9b30287b8c5cb77dfc2c547f6a7b327f5969752000901a201d9f0f103000501a20191fcfd77c7ff279c8521d69917c4830f000701a201c8af02000501a201419921cb1f0d8507001a01a201d101010000010700810db902000d9d2c8709860283b9b3b29f0187f3b3a6c13de38085ef258899d0a90cadb39ae30ab89399ff09face959103bdb188d503a8efb1db028b9db8b379bbf6dd4b0005019801bed29f030009019801e4b0a903000601980189d577c7ff27e49d21d69917efab0e0007019801cef70200060198019121cb1d0d9d06001a019801b8010005019801b502000da12c8b098601889cc086953df5d7a5db2593b4b09d0cb191badf0abba7a4ab09fdcfd1a503beb7e1b903a9eff0b7028beea0ef79e0d4e13b0005019901caf1cb030009019901e6909d030006019901b6b977d0e327f0a121d69917f6c70e000801990183010006019901a521cb1c0da106001a019901b4010200000db302000da32c8d09860188b186b5ff3dff82f5d1259981e0970cb380cadd0abcf1a9c109ff90afaf03befb8deb03aab08fe5028c96d58d019a8fe6db47f6a7b328d181a113cee7eb0aa397f505e7809702e6d7fd0194cceb77e2e927f6a321d69917fa950de29306de8503d0c901eb8d7b9342af21cb1c0da30b990ad70983038101e701a5694d372321150f0b07050301130db20102019c00310101000100
      (by decide) ⟨801, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1367component_01Block96 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,1,true⟩,⟨1433,1,true⟩],1491,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1367component_01Block95 (.nil))
      32 2558 0xbd52abf098620e2d2dfddab13d4e4ecd1cd08f7ffa5dfa306c6f6f9c5ef02fdaab79fe101e4e6a1938777ecb5f7d936bcf5cdd720d7e095810af2cadcab099aa794e708e484d5a90388e2b1cd02f6d6f1e301ebd4d0fb58000601bf01c6f0a923dab38715b69ed10b9cb4cf0f000501bf0187dfe70182cacd7cc8e3699fff238ad521d6991586b30de29307829103989f01f4f97b933aa92085230bd52b001a01bf01c7010100000fbd02000bdb2ac5098620f3c0bcfba513def3be96e308fccbe28aad06caa6bfb2a102feeecbae8f01e5dbfa828978aa89879736d8f8bdb920e8c8a4ef0af8988ca5099f85a4a908e8c6efc7038aacb6e302f897cfed01eccdedd560000501bf014eefa4c723ece28915c1a19f0ba297c110000501bf0189a9a901838de37d88ed69d691239cdb21d69915919d0de2930785df0399f101f5f77b933ac72085230bdb2b001a01bf01bc01000501bf01a902000be72ad1098621959bf7b79913f390e1a18f0985e4dae0c106d185cb8b850381f6f3caeb01e7c7abe08d79a5afa6933790fe9cfd218a98c4cb0b83b2ec9909a8c1c3ad08f1cba483038dc0c18f02fb998c8101eec0a7895a000501bf014fc08d832491c08d15d7a6bb0baddda506c4f7f9038cbcad0184948f7e89816ac2b523c0e721d69915a6f10de293078cfb039d9501f7f37b933b8321cb230be740001a01bc010510a8010f9502000bf32add098621b6f7b1f38d1487ae84abbb098efdd3b6d506d7e4d6e3e90384ff9be7c701e9b2ddbe917aa0d5c58f37c983fcc121abe8e4a70b8ecdcc8d09b1fde2b108facfd8bf0390d4cbbb02fe9ac89501f0b2e0bd5b000601b301b8c1d124b69e9114ecc0b90b000501b3019a84a703000601b3019abb6baed923e4f321d69915bcc50de29307949703a0b901f9ef7b933bbf21cb220bf323001a01b3019401000510a2010bfb2ae509861494ec9bdd8309958ea3f08d06dca4899f81038784e1a5af01eacfd3fce97af2ef84b737eeb2bc9921c29ea48f0b968a8c8509b8a5f7890980d2d0e70392e1fd8303809bc5cd01f1d4b1b551000501b6014cebf4a924cedce914fac2d10c000501b6019dc48f03000501b60185f4836bf6f123fcfb21d69915cafd0f000701b601a2d102000501b6013be721cb210bfb07001901b6010f8702000504a001f502000c872af1098614a989bee7af099ea79cc6a106e38394f7e5038a8d89c28b01ecbb85daed7bee95a3b338a6b89bdd21e3eec3eb0ba1a4ebf909c1e2968d0989d785a30395f687af03839d81e101f3c6eae954000601b701b980ad24f3baed158fc5f50b000501b701a2e3eb03000501b70186faaf6ce39524a18721d69915e0d10f000701b701a5f502000601b701a321cb210c8706001a01b701f40102000001070081000c8d2af7098614b39890acc509a2f3d8f1ab06e6b2dae497038bd19dd0b901edb0dec9ef7cabe8b2f138c2bb8bbf21f4d6d3d90ba6f29bf309c6c0a5cf098e999fc10397c08cc50384dddfeb01f4c087c35b000601b301dfc6af2585e9ef159a87c70b000501b301a5b3d903000601b301bdc56d99a724b38d21d69915ebbb0e000701b301a7c702000601b301c121cb210c8d06001a01b301eb01010000000c912afb098614b9f79c85a909a5fc818e8706e8d2b481e3038cd480afad01edff99e99b7cd4f592c538d592abab21fff1b3cd0baad0bbef09c9d4affb09919adbd50398c6e5a90385de9ec701f590efff019a8fe6db4df99fdb2592899b15a188d368000501b501a793cd03000501b50187eaa977c7ff24bf9121d69915f2d70f000701b501a8d302000601b501d521cb210c9106001a01b501e501000504f901dd02000c972b81098614c485edcabf09aac8bdb99106ec81f9ee95038e9894bddb01eef4f2d89d7d92c8a28338f1959b8d2290d9c3bb0bb09debe909ceb2bfbd0995dcf5f3039a90eabf03879efcd101f68a8cd96feda8d758000501e401a4b89d03000901e401a9e3bb03000501e40188adbf77c7ff24d19721d69915fdc10f000701e401aaa502000501e4013cf321cb210c9707001a01e401dc0102000004020219300609040927110501031300081601102c12181202021a13050c070c00050101011202000b01e0019f2b89098614d1c484fc8709b0d98df2c906f0c1aca9ad03909dd9fbc301f091e996f57de4e1e1ab3996c3dae522a78f83a30bb7daabe109d4dad495099bdfee9b039c9e9c8703899ffa8901f7abddd170b6e4df54000501e001bcf6f503000901e001ada3a303000601e001878777c7ff24e99f21d699168bf90e000701e001acbd02000601e0019b21cb210c9f06001a01e001d10101000015021f0d0318021701181803090502020301120000001c030312191f0c06030201121d1a0e2a000a078f010ca32b8d098614d8a390d4eb09b3e1b68fa506f2e185c6f90391a0bcdab701f0e0a4b6a17e8deec0ff39a99afad122b2a9e3970bbbb8cbdd09d7eedec1099ee1aaaf039da4f4eb038aa0b8e501f7fcc68d70dbc2e355000501b501c996a103000901b501af839703000501b50189b3eb77c7ff24f5a321d6991693950f000701b501adc902000601b501af21cb210ca306001a01b501cb010100000ec102000cab2b95098614e5e1a886b309b9f286c8dd06f7a0b882910393a682989f01f1fd9af4f97ee08880a739cec9baa922c8dfa2ff0bc2f58bd509de96f39909a4e4a2d7039fb2a6b3038ca1b69d01f99e978571a4feeb5e000501b501e1d4f903000901b501b2c2ff03000601b5018db377c7ff258dab21d69916a1cd0e000701b501afe102000601b501d721cb210cab06001a01b501c001000501b501bb02000caf2b99098614ecc0b3df9709bcfaaee5b906f9c0919fdd0394a8e4f79301f2cbd694a57f8994dffb39e1a0da9522d3fa82f30bc6d3abd109e1aafdc509a7e5deeb03a0b8ff97038da1f4f901f9eeffc171c9dcef47f6a7b325edf4a560000901b601b4a2f303000501b6018aba9777c7ff2599af21d69916a8e90f000701b601b0ed02000501b6013deb21cb210caf07001a01b601ba01000501b601a902000cbd2ba7098615848d9cd5f509c7d7bbc9fb0781af89c7a70397f2bec3a901f4dea5c1ff01809981aee13aa2d289cf22fb97d2c90bd3dd9bc309ecb1a1df09b2aaf1b103a490b5f50390e3d0bb01fc89ed9372caa5fd59000501b60198e1ff03000901b601bab2c903000501b6018bd6f577c7ff25c3bd21d69916c28b0f000701b601b4d702000601b601b121cb210cbd06001a01b601a8010200000ea302000cc12bab0986158aeca8aed909cadfe3e6d70783cee2e4f30398f5a1a29d01f5ace0e1ab0180c28e8eb53ab5a9a9bb2386b2b2bd0bd7bbbbbf09efc5ac8b09b5acadc503a5978ed90391e48f9701fcdad5cf72ef848147f6a7b326a581ab13cee7eb0aa397f505bc92bd02e6d7fd018c83d977c7ff25cfc121d69916c9a70de29306de8503b5e301eb8d7b933ec521cb210cc10b990ad70983038101e701a5694d372321150f0b07050301130ea2010201b9003d0101000100
      (by decide) ⟨745, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1367component_01Block97 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,1,true⟩,⟨1433,2,true⟩],1571,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 188 0xecd021e300906021c03060b05020c010c1100063a01c30100050601bd0100050601a90100050601a501000506019d01000506019b0100051c01950224330805010113051601010d09031000061c018d020100000e8b021b300906020713260402010106020e050200000e831d00050601f70100052201e1020b08070f211404090602020101010130050d040414050200000dd91d00050601d50100050601d30100050601b90100050601b5020100000db302010900430101000100
      (by decide) ⟨785, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1367component_01Block98 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,1,true⟩,⟨1433,2,true⟩],1449,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1367component_01Block97 (.nil))
      35 153 0x10990200050601950201000010890700050601f10100050601df0100050601db0100050601d30100052101d102211b220a0409060201140a170111070110050fcf020300000fc91c00050601bf0100050601a9010005060197020100000f890700050601f70100050601ed0100050601e70100050601df020100000ed302151d300c080201140302090e04090c011005021b00450101000100
      (by decide) ⟨724, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1367component_01Block99 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,2,true⟩,⟨1433,1,true⟩],1571,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 209 0xecd02020203181818040a060201011719090403010701141800053a01c30100050601bd0100050601a90100050601a501000506019d01000506019b0100051c019502073c0c1004010101010b1d050c100e1100051a018d020100000e8b021403202c01010128090405100c050200000e831b00050601f70100053701e102310710051209130101010101330d070210050200000ddb021813053d0405011702110d0704080e050dd9020300000dd53200050601d30100050601b90100050601b5020100000db302010900430101000100
      (by decide) ⟨785, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1367component_01Block100 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,2,true⟩,⟨1433,1,true⟩],1449,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1367component_01Block99 (.nil))
      35 168 0x10990200050601950201000010890700050601f10100050601df0100050601db0100053801d5020301020102060d355c481c010c050fd31200051b01d102041b0a08171d0101180e08011701010110050fcf020300000fc91c00050601bf0100050601ab010005060197020100000f890700050601f70100050601ed0100050601e70100050601df020100000ed302420a040427021b150309060603010e05021900450101000100
      (by decide) ⟨724, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1367component_01Block101 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,1,false⟩,⟨1433,1,false⟩],1435,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1367component_01Block96 (.cons rankEight1155Head1367component_01Block98 (.cons rankEight1155Head1367component_01Block100 (.nil))))
      23 1775 0x14140110b30201000010a102010a000b0f8b010b9f2a8909861fcaf798cfe112f9e18ee38708cecf86dbc906a8cb84f6ad02efc5829ec301dcc381abf573c1c9ecab34c0dbdfe51fc0b786a30ac092ace108efd8899508bbb0e99b02fac8838702e990a38901e391ced1679fa3df4bdb9a9b22b58bf514d387930ae8bacd04f5a6a302f9ca957dee8778888965b8dd21e89f21d69914a4f9099cb706e1d30389bd01ec8b75bd389b2085230b9f019a001a01bf01af01000a0ab001a72a9109861fe1b494f7d913879fa694cf08d4dfd7958106ad8ab7b1c502f1cac7dcab01dddff7eacd7493e3abd334e68a9fbd1fd6ecc68b0ac7ceecd908f6809ded08c1b3e1c302fcd5b4cf02eb91a0c101e4b39fc956000601be01918ac322cdcacd14e1dffb0af093e50f000501be01fbd6ed7ec7cf78ddc16680f52280a721d69914b3b109a2ff06e6bb038bd501edb375bd38c32085230ba72a001a01be019f01010000109702000bab2a9509861fecd2d38bd5138dfeb1edb308d7e7ffb1dd06afaa90cf9102f2cdaabb9f01deaeb389f974bcf08ba734f8e1bfa91fe287a5ff0acbad8cd508f994a89908c4b59dd702fddc8db302ec91df9d01e584888560000601be01ac82d722d9e9f914e98caf0af480b10f000501be01fcdd997ef4b379889d66a581228cab21d69914bacd09a6a306e8ef038ce101ee8775bd38d72085230bab2a001a01be019601000501be019302000bad2a9709861ff2a1f295d31391adf7d9e508d9ac93c08b06b0b9fd9df702f38edbead901ded5d0d9cf74d1b6bb9135828d8f9f1fe7d4d5f90acd9c9cd308fadeadaf08c5f5fbe102fe9fb9e502ecd1fecb01e5acbca35a000601be01b9bee122dff9cf14ece2c90af5f6d70f000501be01fda0af7f8ae5799dcb66b7872292ad21d69914be9b09a7f506ea89038da701eeb175bd38e12085230bad2a001a01be019201020000108702000bb32a9d098620838fcfb3cd139bbcc99efb08ddf8cfeb9506b3e9c38aa902f4d2eff98701dfcba9c8d1758f89cacf359e8fff811ff8bce5e70ad2e9cccd08ffbcbcf108cab895ff02ffe9befb02ee92dcd501e6a5d8fd60000501bb014ce1f2ff22f2a8d114f7e5970afbd9c906c4f7f902fee9f17fcdfb79ddd566ed9922a4b321d69914c98509aceb06edd7038ef901efaf75bd38ff2085230bb33f001901bc01108602000602fb01bf2aa9098620a4eb89efc113afd9eca9a708e791c8c1a906bac8cee38d02f7db9895e301e1b6dba6d5768aafe9cb35d695dec5209a8d85c30ade84acc10988f8dbf508d3bccabb0382fdc9a702f19498e901e89892b156000601bf01b2dbbb239786d5158deab30b879fad0f000501bf0181fcf50180d4a77adde967d9bd22c8bf21d69914ded909b6d706de8503929d01eb8d75bd39bb2085230bbf2b001a01bf01ef010100000fdd02000bc92ab3098620c0f7a5a1b713c0c7c9c7a108eee6ad898f06c097eded8b02faa28f838501e2faefb58376f18fd8dd3684efee9320b68ff5a50ae7affcb70990eaf5e308db80a0ed0385cea7a102f3d5b5cf01e9e297c760000501bc014df687ed23b5d58315a099b50b90eeeb10000501bc0184cce30181c4a17bc8cf68b3db22e6c921d69914f0df0de29306faf50394fb01f2fd7b9339ed2085230bc92b001a01bc01dc01000504d5010bcb2ab5098620c6c6c4abb513c3f78fb3d308f0aac197bd06c1a7dabbf102fae3c0b2bf01e3a28d84d97785d688c7368e9bbe8920bbdda59f0ae99f8cb50992b4faf908dcc0fef7038691d3d302f495d4fd01ea8acbe557000601c00183c3f723bbe4d915a3efcf0b92e5910f000501c001858ff90181dad37bddfd68c5e122eccb21d69914f4ad0de29306fc8f0395c101f3a77b9339f72085230bcb2b001a01c001d90101000001070081000bcf2ab9098620d1e582bfb113cad69b8cb708f3b2e9b49906c3c7b3d9bd02fbe6a391b301e3f0c8a48577aee2e89b36a0f2ddf520c6f885930aecfdacb10995c985a508dfc2bb8b038798acb702f59693d901eadbb4a161000601d9019ebc8b23c8848515ab9c830b96d1dd0f000601d90196a5018287b77c88d968e9ed22f8cf21d69914fbc90de29306fec30396cd01f3fb7b933a8b2085230bcf2a001a01d901d1010100001503180611011d0c010301010117181603011218000701c4010fcf02000bd12abb098620d7b4a1c9af13ce85e0f8e908f4f6fdc2c706c4d7a0a8a302fca7d4c0ed01e497e5f3db77c3a9988536aa9eadeb20ccc5b58d0aeeecbcaf0997938abb08e18399950387dbd8e902f5d6b38701eb83e8bf019a8fe6db4eabf89523ce93db15aef29d0b98c88306c4f7f90386d9bb01829de97c9e8768fbf322fed121d69914ff970de29306ffdd03979301f4a57b933a952085230bd10b990ad70983038101e701a5694d372321150f0b07050301130fce010201bd00270101000100
      (by decide) ⟨717, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1367component_01Block102 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,1,true⟩,⟨1429,1,true⟩],1581,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      32 2627 0xcaf2b95098614e586fbf9db09b9c8fe94b506f782a9a8c9039398aa86e701f1f4ffd0f17edbe1aaaf39cccf93a122c7c98bc70bc2c383ed09ddeccd9109a7e5deeb039fa499db038da1f4f901f995dc9d71a192d347dcce8725e0b0f15e000901b501b2abc703000501b5018a88db779da32599af21ca9516a8e90f000701b501b0ed02000501b5013deb21bf210caf07001a01b501c101000505fe01af02000cbd2ba3098614fccbadc88109c4a2a0acaf06feeeb9edab0396e0e08ee501f486ecefa37feb9ac6bd3a8de994b322eed8d9850bcfc89dd709e8eef88309b2aaf1b103a2faa8810390e3d0bb01fbafe4e772a1ade958000501b3018b8fa303000901b301b8b98503000601b301a581779da325c3bd21ca9516c28b0e000701b301b4d702000601b301b121bf210cbd06001a01b301ae01000607ad01c12ba709861583a884f0d509c7a9bcb39b07818daca5c70397e394918901f4d58c8a9f01809498cec13aa0b9ddef22f9efb8a90bd3a592e309ec81f1ff09b5acadc503a480d0d50391e48f9701fc80b0b372c5fedd55000501b30197aa9f03000901b301ba98a903000501b3018bd1d5779da325cfc121ca9516c9a70f000701b301b5e302000601b301c521bf210cc106001a01b301a90100051395010cc72bad0986158db387edd309cbf4a6bdbd0784bbd7f9f10399a6e294bf01f5cabaf2d90180d1d5dac73abcb2cc89238ad1c79f0bd8f0c2b509f0dea8f909b9eec7e303a5ca8dd30393a4eda101fcf9a1e572fcf88b56000501e301a9d2d903000901e301bce79f03000601e30194d3779da325e1c721ca9516d4910e000801e301b501000601e301e321bf210cc706001a01e301a1010100001603020231161103010301301002020203011200000015021a0f081910030102024001020204102c000a11b9010cc92baf09861590e1b3c1fd09cdb7f4c0f30785cb9195ff0399e7fc95d101f5f1cac0970180e694dec93ac5daf0e723909cf6f10bdadefcfb09f2a7e5f709bbafa5ed03a68da1fd0393e58ccf01fda1c7cb738fa0c556000501b001afe09703000901b001bdd6f103000601b001aafd779da325e7c921ca9516d7df0e000701b001b7fb02000501b0013eed21bf210cc907001a01b0019f010100000e9b02000ccd2bb3098609d0bf90c7df0787ea83ce9b039aeab097f501f6bfe9db9301818f92e6cd3ad8abbaa3239bb3d6950bdebbf28709f5badff309beb0e28103a793cad10394e5cbab01fdf2939773b3f1b959000501b401bbfb9303000901b401bfb69503000501b4018cd7d1779da325f3cd21ca9516defb0f000701b401b98702000601b4018121bf200ccd06001a01b4019a010203000702e1019302000cd32bb9098609d589fad281078b98afa2c5039cadfe9bab01f7b598c3cd0181cccff2d33af4a4a8bd23ac95e58b0be487a1d909fa9796ed09c2f2fc9f03a8dd87cf0396a6a9b501feeb84c973eaeae753000501ad01cea3cd03000a01ad01858b02000601ad019acf779da32685d321ca9516e9e50e000701ad01bad902000601ad019f21bf200cd306001a01ad0192010006049501d52bbb098609d6cdc8d5b7078ca7e8bed3039cef989cbd01f7dca8918b0181e18ef6d53afdcccd9b23b1e194dd0be5f5dc9f09fbe0d3eb09c4b3daa903a9a09bf90396e6c8e301ff93aaaf73fd93a14f000501b401d4b18b03000901b401c2f4dd03000601b401b0f9779da3268bd521ca9516edb30e000701b401bb9f02000601b401a921bf200cd506001a01b4018f010008048f010e8902000cdb2bc1098609db98b2dfd9078fd69492fd039eb2e69ff301f8d1d6f9c501829ecc82db3b99c5bbb523c2c3a3d30bebc18bf10a80bd8ae509c8f5f4c703aae9d8f70398a7a6ed02808c9be174b48ccf47dcce8726e6d9c55c000901b401c5c3d303000501b4018df3f7779da3269ddb21ca9516f89d0f000701b401bcf102000601b401c721bf200cdb06001901b4010e8802000907f801fd02000ce52bcb098609e2eab8f0e70795a3b29fc303a0f8e8a5cd01fa95a4fcfb0183858796e53bc88ef38b23debc91ed0bf4e9b0cf0a88acbbdb09d0b9caf903adb9bec9039ae8c3d30281d5d8df758fd6f153000501a701859cfb03000901a701c9f1ed03000501a7018ee3c9779da326bbe521ca95178aa30f000701a701bfcf02000501a7013ff921bf200ce507001a01a701fc01000503ff010cf92bdf098607a0bdeeb8cf03a684ecb18101fd9cc183e70184d1fdbef93ca5a1e2b72496adeea10c87b9fa8b0a988b9dc709dfc0f7dd03b2d989ed039feafd9f0284e8d2db76c6ebb54a000501ae01c2a3e703000901ae01d2cea103000501ae0190c2ed779da326f7f921ca9517aeaf0f000701ae01c58b02000601ae01dd21bf1f0cf906001a01ae01e50101030007059d01df02000cff2be5098607a3ec9a8cf903a7c8bab4b701fe91efeca101858fbacaff3cc19ad0d124a78ffd970c8d85a9dd0a9ce7d4c109e48391fb03b4a2c6eb03a1abdba90285e1c48d76fde4e34d000501aa01d4cca103000901aa01d59d9703000601aa0185eb779da32789ff21ca9517b9990e000701aa01c6dd02000501aa0140fb21bf1f0cff07001a01aa01de010200000ddb02000d832be9098607a68b8cc59503a8caeeb6db01fee08f879d0185b8b8d3833cd3eb9a8d24b2a6dcbb0c90e29ee90a9ffacebd09e784ce8f03b5a8efbf03a2ac9a850286b28fd977a2b5d753000501a701e0e79d03000901a701d6fcbb03000601a701b2bf779da327968321ca9517c0b50e000701a701c7e902000601a7018f21bf1f0d8306001a01a701da01020000000d852beb098607a79ac5e1a303a98c88b7ed01ff879ed4db0185ccf7d7853cdd93beeb24b7f28c8d0c92d0d9af0aa1c48bbb09e8c5ac9903b5ec83e903a2ecb9b30286dab5bf77b4de9147dcce8727e6f4db580009019e01d7ec8d030005019e0191c8e9779da3279c8521ca9517c4830f0007019e01c8af020005019e01419921bf1f0d8507001a019e01d7010100000dbf02000d9d2c8309860282dcd9f6c30187c2ec879d3dccf6f7d324fafac7e50ca8fe97f70ab4b5e7a309face959103bc91f7e103a8efb1db028abdfb877990c3c947000501a201b096c303000901a201e2a7e503000501a20193d4e177acd727e49d21ca9517efab0f000701a201cef702000601a2019121bf1d0d9d06001a01a201be01000801a2010dbb02000da12c8709860283aaf991bf0187ebea8fa13ddfc7c18f258691a7890cacdb8d830ab7c8e19f09fdcfd1a503bd98a0b503a9eff0b7028b8ec6d379b594bd42000501a001bcb1bf03000a01a001878902000601a00181b577d0e327f0a121ca9517f6c70e000801a0018301000601a001a521bf1d0da106001a01a001ba0102000001070081000da32c8909860283d288defd018880a993a33de8efe5ed258bdcd6db0caec9c7c90ab9929e9d09ff90afaf03bddbb4df03aab08fe5028bb6ecb90199d8de8f47dcce8728c2befd13c7e6df0a9fc28105e4f6db02e5d7e9019497df77e2e927f6a321ca9517fa950de29306dbd103d0c901eab97ae742af21bf1d0da30b950ad70983038101e701a5694d372321150f0b07050301130db7010101a3003d0101000100
      (by decide) ⟨790, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1367component_01Block103 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,1,true⟩,⟨1429,1,true⟩],1485,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1367component_01Block102 (.nil))
      29 2403 0x607cf01cf2ab5098620c690a9f0cd13c3d6cca9fb08f09bdcf09506c19ceee3a902fadec9d08701e39f92c9d177848fe9cf368dc1b08120bba79ce70ae98d89cd0992a5ddf108dfc2bb8b03868cc9fb02f59693d901ea87c5fd56000601bf0182c1ff23bba9d115a3cc970b92d2c90f000601bf018af10181d8fb7c88d968e9ed22f8cf21ca9514fbc90de29306fec30396cd01f3fb7ae73a8b2085230bcf2a001a01bf01d901000507cf01d702000bd12ab7098620cbddc7fd9313c784f7fea508f1dfaaf3cb06c2aca7ffb702fb9fe3d19901e3c6a2978f7798ceedd13696e9d4df20c0f2ccb90aeafbc4930993ef9aef08e18399950386cfdea502f5d6b38701eaafebe35a000601d5018ff9a123c1b78f15a7a1890b94c8970f000501d50185cdef0181efa57c9e8768fbf322fed121ca9514ff970de29306ffdd03979301f4a57ae73a952085230bd12b001a01d501d601020000060402140730730518130506110213000808f9010fcf02000bd52abb098620d6f884969f13cde1cfa6f908f4e6c6fab706c4cb9ab7d302fca297d3bd01e494c1b28b77c1ccf5d536a9ba9e9b20cc89abdd0aeed8b99f09978294eb08e484d5a90387d686f902f6d6f1e301eb80b7af5b000601bf01aae7e523cdd28b15aecaed0b98b3b30f000501bf0186d3eb01829bf97cc8e3699fff238ad521ca951586b30de29307829103989f01f4f97ae73aa92085230bd52b001a01bf01ce010200000fc502000bdb2ac1098620e7dfdebbf113d7ecd2a3f708f9b1b184d906c7f9c68bfd02fde5e5d6f301e589f09ac577ff8a81db36c5b38cb520dcebbad30af4a3e8f1099bdecbe508e8c6efc703899fc3f702f897cfed01ebf9a8e160000501bc014ed38dcb23dffac515b9c9c30b9e949d10000501bc01889ce50182def77d88ed69d691239cdb21ca9515919d0de2930785df0399f101f5f77ae73ac72085230bdb2b001a01bc01c401000504b2010be72acd09862189af93879513ec82d89df30982c785999d06ced69db4d10380ed81dddf01e6f4cdebb978fa8499e736fda4e8e920feafd8bf0affbac89509a597b9d908f1cba483038cb2bdf302fb998c8101edeb8bc557000601c001a3d9972484cbb915cfc6ef0ba9d5f10f000501c0018baed90183e4f37e89816ac2b523c0e721ca9515a6f10de293078cfb039d9501f7f37ae73b8321bf230be72b001a01c001af0101000001070081000bf32ad9098621aafec7d2b9148098de97ef098bdcd9ade106d5b2f4dda50383f49de4cb01e8dfabbcad79f4feb1f337b596c59d219ff3f6ab0b8ad1a7b909aed0a7cd08facfd8bf038fc5b7ef02fe9ac89501efdceea961000501b9014ff4a4e324a99cad15e5c49b0bb597c506c2ccf5038ec0cd0184eaef7f89956baed923e4f321ca9515bcc509e1ab06dbd103a0b934000601b601bf21bf230bf306001a01b6019b010100000f8f02000bfb2ae10986148dd28ce9970991eb91bbb906d9f0d9cddd0385f985e99301e9fbe9f2a57ac6fac1fb37dab7d89521b6a1b4f30b928b91d109b4f69bc50980d2d0e70391d2899703809bc5cd01f0fe85c15a000501b3014cebf4a924c1d2a514fac2d10c000501b3019bd4f303000501b30185c4976bf6f123fcfb21ca9515cafd0f000701b301a2d102000501b3013be721bf210bfb07001901b3010f8e02000604d001872aed098614a1e892e393099b80e5cffd06e0cdb0f6b1038980a1efff01ebe6c7c3997bc1f4da873892a9b4c921d7e5d2df0b9da1f0f509beaf89b90989d785a30394e5839303839d81e101f2efe8a550000601cc01b980ad24e6a399158fc5f50b000501cc01a0f2df03000501cc0186ca936ce39524a18721ca9515e0d10f000701cc01a5f502000601cc01a321bf210c8706001a01cc01fb0101000010060d19182f010412020b0d16030e14000801d201f302000c8d2af3098614abf395e091099fcbcfda9f06e3fbdccadb038ac3eff3b501ecdbf6abd37bffb1e68d38aea2a2e321e8c7e1d50ba2eda0c709c38bc0b3098e999fc10396aec0910384dddfeb01f3e8d9d70199d8de8f4ddfc6af24f8cbd3159a87c765000501d101a3c1d503000601d1018d91779da324b38d21ca9515ebbb0e000701d101a7c702000601d101c121bf210c8d06001a01d101f20102000037180906030103012e02010b0105010301010101141a00070788010eed02000c912af7098614b2cfed88e509a2d2ebe18b06e69acf82f7038bc6a3f5d901edaa95c6cf7ca8afee9138c0f2ec9f21f3dec0f90ba6ca95d309c69ebaaf09919adbd50397b4e8e50385de9ec701f4b9a5a36f8eb3ed59000501b20184e6cf03000901b201a5a0f903000601b201b9e5779da324bf9121ca9515f2d70e000701b201a8d302000601b201d521bf210c9106001a01b201ec010006049c01972afd098614bcdaf085e309a79dd5ebad06e9c8fad7a1038d89f1f98f01ee9fc4af897ce5ecfa9738dcebdab92284c0cfef0bac95c5a509cafaf1a90995dcf5f30398fea5e303879efcd101f5b296d56fc5ad9b54000501b501978f8903000901b501a7efef03000501b50187fce3779da324d19721ca9515fdc10f000701b501aaa502000501b5013cf321bf210c9707001a01b501e3010100000ed902000c9f2b85098614ca949ed78b09adac8df98506ee86dfc7d9038f8ed9fdd701efbc82e5817db7e98a9f39828cedb1229aee8eb70bb3cfafbd09d1a0e5a1099bdfee9b039b8af78b03899ffa8901f6d3aded708ecf835e000501b501afc58103000901b501abaeb703000501b50188d68b779da324e99f21ca95168bf90f000701b501acbd02000601b5019b21bf210c9f06001a01b501d8010200000ed302000ca32b89098614d0f0f5ffdf09b0b3a9fff106f0a5d1fff50390918dfffb01f08aa1fffd7de0e792a33994ddb6ed22a684eddb0bb7aca4c909d4b3df9d099ee1aaaf039c919fdf038aa0b8e501f7a3f9b970b39ff75e000501b201bbdffd03000901b201ad8ddb03000601b20182df779da324f5a321ca951693950e000701b201adc902000601b201af21bf210ca306001a01b201d201020000000cab2b91098614deaaa4d18709b6c1e28dc906f4e3b6f0ad039295f684c301f1a6e0b5f57eb2e3a2ab39b9fec9e522bcb2aca30bbee68ee109dad9d39509a4e4a2d7039e9df187038ca1b69d01f8c590d170fcc1df47dcce8725d495f513c7e6df0a9fc28105b0cca302e5d7e90189dc87779da3258dab21ca9516a1cd0de29306dbd103afe101eab97ae73dd721bf210cab0b950ad70983038101e701a5694d372321150f0b07050301130ec7010101b500370101000100
      (by decide) ⟨742, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1367component_01Block104 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,1,true⟩,⟨1429,2,true⟩],1571,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 216 0xed50200050601c90100050601c30100050601b10100050601ab0100050601a30100053001a10202030005040102010101040006340118013c0206020118013c0801010116025e0422050200000e9b19000525019502200201191822070431010a06020210000501010114050e93020300000e91020100000e8b020801142c661a1804140f070101010e050e892400051701ff020d0703011429150f300908080c050dfd020300000de71800050601df0100050601db0100050601d90100050601bf0100050601bb020100000db902010900430101000100
      (by decide) ⟨785, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1367component_01Block105 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,1,true⟩,⟨1429,2,true⟩],1449,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1367component_01Block104 (.nil))
      35 230 0x10a10200050601050185011091021b1b061e0e190b2a16010a0e00051a01f9020e270215030b08020101012e020d01040601121500052201e70100052201e30216050e0a180f0207260802020d0203010101010114050200000fdb1d00050601d90100051f01d1021b020e5002072b02030804020a010e050fcf020300000fc71a00050601b101000506019d020100000f910700050601fd0100053e01f50202024f05020604010101300c05010302010112050ef31800051b01ef02040101012e180b0802020318040d041c10050eed020300000ee5020100000ed902012400450101000100
      (by decide) ⟨724, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1367component_01Block106 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,2,true⟩,⟨1429,1,true⟩],1571,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 218 0xed50200050601c90100050601c30100050601b10100050601ab0100050601a30100052201a102010149040b0202010a00055e011409020102160114050200000e9b0e00051b0195020f020d0d1910081503490a050e93020300000e91020100000e8b022907180c0c1818181106010701090202030112050e893300051b01ff02080809020514080c1c1830150101010110050dfd1600051d01e70100051d01e1020a0b1014011a7808112e02010c050ddf020300000ddb1800050601d90100050601bf0100050601bb020100000db902010900430101000100
      (by decide) ⟨785, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1367component_01Block107 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,2,true⟩,⟨1429,1,true⟩],1449,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1367component_01Block106 (.nil))
      35 248 0x10a10200050601050197011091021f012f2109020202190d0405010a0c010102121600052001f902710103010119110501011103040d04050101181206090f01181b00051801e70100051801e302181a1e371d0a071201010a050200000fdb1300050601d90100052d01d10205020400050101011501010140040201590402010111013616040f081c050fcf020300000fc71f00050601b101000506019d020100000f910700050601fd0100053e01f5020d040205170118300a2016030102010210050ef31600051d01ef0213060402012e2c02020101300d040202030112050eed020300000ee5020100000edb02012600450101000100
      (by decide) ⟨724, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1367component_01Block108 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,1,true⟩,⟨1429,1,false⟩],1431,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1367component_01Block103 (.cons rankEight1155Head1367component_01Block105 (.nil)))
      22 1780 0x10c70200050601bb0201000010a9021d17031219021b15010b0202020205031005021b000501010b088c019929ff09861faeeafd9deb12e8f3b1c58d08c6faa293e306a2fbe5ecaf02ecfe8bb1a101dafeed9dc772dae9fd99349281d0971fa4b496c10ab6e6dceb08e7e5efa708b6eecefd02f7f7a58d02e7cfc4ff01e1c7c9bb66c3b8d54b97ede92296bdc714c0d8910adeeb8f04f0f6c102f6faa77cfe8d77c7ff6582cb21d69921ca95149a8f0997c106de850387eb01eb8d75bd37fd2085230b990199001a01bd01c50101000010b902000b9f2a8509861fbfd2d7c3bd12f2feb4c28b08cbc58c9e8506a6aa91c0d902eec1d9b4d701dbf49c86817398a7899f34adfabeb11fb596a5b70abcb28cbd08ecc2a6a108bbb0e99b02f9c0e28b02e990a38901e2c0baed66fab2834bc093cf22a8e68114cbd6e70ae4cbf904f3c5b702f8c3a17dc18b78888965b8dd21e89f21ca9514a4f9099cb706e1d30389bd01ec8b75bd389b2085230b9f01a3001a01f101b801020000060103181301030f0a120401012b0103010c01070104160000000b020344030118200e020c0b01012d000604e3010701c10100000ba72a8d09861fd687cff5d51380b7e393b308d1d3c4abdd06aae7f6b19102f0c6c1b99f01dd90dabbf973eaa399a734d39bd1a91fcbc3e3ff0ac3ebf6d508f2e89a9908c1b3e1c302fbcdb3b302eb91a0c101e3e1d28559000501bf014bf5f0d722c19bf914daaaaf0aeca2b110000501bf01facf997e9ab378ddc16680f52280a721ca9514b3b109a2ff06e6bb038bd501edb375bd38c32085230ba72a001a01bf01a70101000001070081000bab2a9109861fe1a28c8ee1138794babc8708d4dae0b2c906ad86e8e9ad02f1c8f5bbc301dddef9d6f57493a1a1ab34e5ec9ae51fd6dac3a30ac7c8ebe108f5fb949508c4b59dd702fcd3dc8702ec91df9d01e4b29dd161000601bb0190df9b22cdb6f514e1d4930af08dcd0f000501bb01fbd5957ec78779889d66a581228cab21ca9514bacd09a6a306e8ef038ce101ee8775bd38d72085230bab2a001a01bb019f01000508c3010bad2a9309861fe6efaa9ba7138ac2e690b108d69eaeb5ff06ae96a285bb02f28a8fbcd501de8689a4b374a7e0a5ad34ef94bfc31fdca5f2f50ac9b7a6a708f7c4d19308c5f5fbe102fd96f0b102ecd1fecb01e4dac3b757000601e5019e96bd22d3c4b314e5a9850af2839b0f000501e501fc98937eddb1799dcb66b7872292ad21ca9514be9b09a7f506ea89038da701eeb175bd38e12085230bad2a001a01e5019b010100000e080a260215181b16040c0602120005120106110118031817311611010303030e0f000b01f901b32a9909861ff7d784c0f91394cde98daf08dae998c0a106b1c4cdd9e502f3cdddc08b01defbb88ced74e59db1b3358b8daddd1fed8881eb0acf82d5f908fca1888d08cab895ff02fee0adaf02ee92dcd501e5d3b4e956000501f9014cc6bca322e5eced14f0a7db0af7e48506c2ccf502fde18d7fa0af79ddd566ed9922a4b321ca9514c98509aceb06edd7038ef901efaf75bd38ff2085230bb33f001901fa01108f010100001408020828181103010318180d01030301041200000002020202020101010201183309060301010154060302010e510d0a0101011e3b000b03a901bf2aa509862099a6b98c9d13a8e3ef87ab08e3feecd4e506b8a1a582b902f6d4f9c6f701e0e695dde175e097c9bf35c2ff8a91208ecc9fd70ada99b59d0985d9f68108d3bccabb0381f3a7ab02f19498e901e7c597cd56000601bf019787ef238abde11586a5870b83a5d90f000501bf0180f3810180a6ab7adde967d9bd22c8bf21ca9514ded909b6d706dbd103929d01eab975bd39bb2085230bbf2b001a01bf01f7010100000fe502000bc92aaf098620b5a8cfcafb13b9cbc9acfd08ebd0f2e5f306bdeec38eff02f99afbccd101e2a9e3e19776c6d2ddc935f1c8c1e720aac58df10ae3c1d9fb098dc9a6f708db80a0ed0384c38cfd02f3d5b5cf01e98ed4cb60000601ea01da9c9923a981971598cdc10b8cf1df0f000501ea0183c1f7018195fd7bc8cf68b3db22e6c921ca9514f0df0de29306faf50394fb01f2fd7ae739ed2085230bc92b001a01ea01e40102000023121509091016012f01010216010e000000040815150201181304010804030501010102122a000a01c3010bcb2ab1098620baf5edd7c113bcf9f581a708ed94c0e9a906befdfcab8d02f9dc95cde301e2d0f3aed576db91e1cb35faf0e6c520b090bdc30ae5b094c1098f92e3f508dcc0fef7038586a1a702f495d4fd01e9b6fab10199d8de8f4de7d3bb23af8ed5159ca2b30b8ee7ad06c2ccf5038484f50181aca77bddfd68c5e122eccb21ca9514f4ad0de29306fc8f0395c101f3a77ae739f72085230bcb0b950ad70983038101e701a5694d372321150f0b07050301130fe1010101b900230101000100
      (by decide) ⟨715, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1367component_01Block109 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,1,false⟩],1429,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1367component_01Block101 (.cons rankEight1155Head1367component_01Block94 (.cons rankEight1155Head1367component_01Block89 (.cons rankEight1155Head1367component_01Block91 (.cons rankEight1155Head1367component_01Block93 (.cons rankEight1155Head1367component_01Block108 (.cons rankEight1155Head1367component_01Block107 (.nil))))))))
      24 1310 0x10c70200050601bb0201000010a902190402010a0c0213042604040201180a0e0908081405021f00140aef01109302000ba72a9709861ff2b6fcbadf1391bacad6b908d9b1f3b2f706b0be98f29302f390d190fd01ded6e3f0cb74d283c7953582b094db1fe7e9d99d0acda39ddf08fae4a3ab08c1b3e1c302fea1b6b902eb91a0c101e5add3ef019bd0c4e54cb9f1a522e090cb14ecf0ad0af5fdf370000501be01fda2ab7f8bb978ddc16680f52280a721e89f14b3b109a2ff06e6bb038bd501edb375bd38c32085230ba72a001a01be019201000501be018b02000bab2a9b09861ffddbbdc78313989da4f7b508dcbbedf0bb06b2df8ca7e702f493f9fae901dfa5c996bf74fba6aaa1359591b68f1ff38aba890ad183be8308fdfa869f08c4b59dd702ffa8d7b502ec91df9d01e5fee7d3019c87cdb14cd4f7f122ecb6bf14f4a0d90af9ecc76f000601be01a99f7fb8b579889d66a581228cab21e89f14bacd09a6a306e8ef038ce101ee8775bd38d72085230bab29001a01be018a01020000108702000bad2a9d09862083adde8d95139bced287f308de80eb8f9d06b3efc682d102f4d5ceafdf01dfccfbe9b9758ff7dbe7359ec286e91ff8daeabf0ad2f3ce9508ffc4f7d908c5f5fbe102ffeca7f302ecd1fecb01e6a7b1c5019ca391d74ce2bb9722f2c9b914f7f8ef0afbe3f106c8b8bf02feecd97fcef3799dcb66b7872292ad21e89f14be9b09a7f506ea89038da701eeb175bd38e12085230bad01a4001901bf011086010200000ffb02000bb32aa309862094a4bfdfcb13a5e2d9b9ad08e2cfe2ebc306b7a0f3938f02f69acbcec101e0c393e2a775cdebf0b935bad3f8f72089cbfbe10ad8c3fecb0984a5cc8708cab895ff0381b799ad02ee92dcd501e7a18f9b019cf5dec94d8b8589238582a7158381b10b81c9ef76000501bc0180b787018092ad79ddd566ed9922a4b321e89f14c98509aceb06edd7038ef901efaf75bd38ff2085230bb32b001a01bc01fa01020000000bbf2aaf098620b6928384b713ba8ae89ca108ebedd2a48f06be83cdb48b02f9a4c68c8501e2afc3d48376c9d499dd35f2f7dd9320abae9ea50ae3e4dfb7098de6f4e308d3bccabb0384ccfca102f19498e901e994cac7019e9af8ad4ddc98ed23a9f483159992b50b8d95eb72000501bc0183cbe3018199a17adde967d9bd22c8bf21e89f14ded909b6d706e1d303929d1f000601bc01bb2085230bbf06001a01bc01e301000503a8010bc92ab9098620d2ada5e39113cb81c9eed708f3c6c4bdf906c3d5edfa9d02fbecec94d301e3f4c0f2e577b0eb91bb36a1eaf0d520c7c090b30aed95b0910995ddac8508db80a0ed03879f8ed702f3d5b5cf01eadfbc81019fa4cdeb4e9fe9ab23c8d2e515abcba30b96eabd6c000601ec019d85018289d77bc8cf68b3db22e6c921e89f14f0df09bef106e1d30394fb1e000601ec01ed2085230bc906001a01ec01d1010100002103180e060411370e04130c0c00000019030101080e0101181810030202192e02011228000701c701010700810000000bcb2abb098620d7ffc6a9a313ceb2f6ff9508f58bc1dcdb06c4e6a7d58702fcaec0c9c901e49bf3c5df77c5bcc38136ab9bc1af20cd90c0e90aef85c0a30997a89dbf08dcc0fef70387e2df9502f495d4fd01eb8885f3019fc092914eadacd123cee5df15afa3b90b98e1e706c8b8bf0386e0bf0182a0957bddfd68c5e122eccb21e89f14f4ad09c0c306e1d30395c101ec8b75bd39f72085230bcb0b9f0ad70983038101e701a5694d372321150f0b07050301130fcd010101c000270101000100
      (by decide) ⟨714, rfl⟩ (by decide +kernel)
end

theorem rankEight1155Head1367component_01_closed : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1367,1,false⟩],1429,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  rankEight1155Head1367component_01Block109

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H3_R1_H1_R1_H4_R2.H2 := by
  change rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1367,1,false)] 1429 3 (10^21)
  exact box_closedBelow_iff_raw.mp rankEight1155Head1367component_01_closed
