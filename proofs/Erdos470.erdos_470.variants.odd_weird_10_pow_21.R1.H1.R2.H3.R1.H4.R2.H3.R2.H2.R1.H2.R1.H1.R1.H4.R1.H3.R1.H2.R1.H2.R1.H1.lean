import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1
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
  private theorem fangEightIntervalAt1847component_02Block0 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1847,1,true⟩,⟨1867,1,true⟩],1915,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      12 2572 0xf8d6fb9098601e1acdb9db49ad766b79deabad1f93dbaded9bce4af2098d696bea8b10ed184a1bf9dff08e3e8fabfc59902f6cdd3bfecb301eaa0e186e6af01e7dfc6b8b7ab01e088b2f886eb4e8af5d7cce54d9fece892b92eecf9e7e1a315a5f1c6b7ed0fcefdf7f5e1078cd0c292cf04a196daf1c9029dc8ecc7d70181e6f794f94df0fad9af19fafe9de519d7b1e7b91087ddc2ad05ad9f968f0596c48fcf039b92da8901a7000602910189869e833ea5df8d25b09fbb13ca84a508f38dcb05abbbad01e3e98f01dca2cf0188a2a72db68d2db08b1ba0bb0cb1d5098ae90490c702bd9101a68f3c00060291018d01001c029101fd010103000608b501c9098601e39bbc8097c98767a3e18bdc95c93dfbedba9dd9df20bae48083af810ee0c4dd8d95af08ed8fd1bb8ce902f9dac5e984a301ec98f9d8fbdf01e9d58ae1fa9b43000808b501ddd39dd3f54df1d8f5fe892f9ecbc4ff9315bcb9cdf3fd0fdfc3ecaab107949399fbff04a5d8a99799029ff7b486870182f0bac8c94ec3bcdedf1a96bef4f519f2cce3891098dfc6bd05b2f597bf4e000708b501c6a7d903000702910197b7f33ee7df9d25d7ecab13dee3b508fcc4bb05b18fbd01e5dabf1b000c08b501b08b02001908b5011c029101eb01000708b5010706a401a88cc3feed67b1a9bff0ae833e83ffa6a9e8b520bf85dd9bffeb0ee2bce4c6f4a508eea4bcaac5e302fa8c948e97a101ecb7fce39eb501e9f3e3a792c93d000808b501e7fef6b4e74dfbf6b7dbc32fa4e5e0d2f115bfa2ceebbf0fe1cccaf0fb07958bc4f99504a6a0c2fbf302a09d9cfded018381d2ff834ecde4ffb51a99f6ffe719f68092c3109aefe6ff05b3cff7d54e000608b5019efce1b304000806a401cb913eefff9f25dce5f913e1afa708fddba905b1e9ff01e5f8d51a000c08b501b08b02001a08b5018b01001b06a4010508b501d301000508b501e109863eddc3cbaf89e720edf8deaaf8f90ef7e5b6c288b708fb89d3f4b8a102feadf1a6e88b01ef8d9ed49be701ecc5b1a09ec334000808b501d9dfc6decd4eecbb8adfc12fe98690ebfb11000701fe01f8acdaf9a9079fb79dda8704acbadecfd102a3bd9fa3cf0184bedfd6814fbf9fe6e71abfdff7cd1a9bb59cc110b2a2ccd505bbb699c736000608b501a3d3dc9104000601fe018bf19edb3fcadfb526939fd313fdf28d098ad6e305b9cdd501e8c4c71c000c08b501b08b02001908b5011c01fe01d2010200000fcd02000fbb6fe7098620faddf5f4ebb70efdcdccefa59908fec894c2e38f02ffc2dc96a18501efeaa7f383e901eda1baefe7cd39000708b2014ff8e2d181a34f8b93cff7ef2ffbd4e3e7951ffcfaf8de9b0ffec6f6cd8707a2a09ed1c904ae93abfddf02a4aeda8b810184f2a8f9af4fde98c8e91aca8898a31aa5cfaaef10b8d3ae9b05bdc6ba894f000608b201a4f7899f0298ce8af1018ca7d8b53fe3bfbb26a28cbd1485d5e3098e9bad05bbdd9b01e99f8926000c08b201b08b02001a08b2018b01001a02a101cc0102000005001208b0019d6fcb098601e3b9cbdac4a2f167b1b9d7d99bbf3e848981b5c3d920bf8ae8aea9c70ee2bf8cc3cd8908eea5edf5ae9f02fa8ccfa78fb501ecb8a1e5b1d901e9f487f6c4fd01e1f5e5cfa1db4ee88ba1e5f34dfc82d296ff2fa4ed94a3c515bfa5fdcaab0fe1cf86e19707958cd4c3b904a6a1998eef02a09dca8df1018381e7c0bf4ecdf1a6d91a99fb8cf319f68499ff109af2abeb05b3d0e3f9059c8288ff039efda2af01a50007029101a9e0e53ef0898b25dcebed13e1b2b308fddcdd05b1eaeb01e5f8f901de8bff0189b2d72de69d2db68d1bbdab12ccf30994b90494f702bfe101a7bf3b00060291019d01001c029101e90101030006069f01cd098601e3d7bbe1a9cebb67bf83f287a3d53e8c9bf7d195b320c3ad8df3d4ad0ee4b7b4eee0c308efbaecc2b9f502fabea49693a701ecd7a8fe8fb301ea92e4c4c6bf4300070697014ef2b8aa85914e86a1c1c2952fab88999cd715c28faeaff90fe3d888b49d0796858fbad304a6e9bcbce502a0c3b887bb018393829ad54ed89af6b31a9db3d29119f9b88395109d82f0b905b4abd0934f00060697019fb3e3a50400060697018abbf6b73ef8aa9925e1e68f13e3fed108fef3df05b2c5b901e697931c000c069701b68d0200140697012d2ba50f9f05001c028501e7010100000fd102000fb56fe309863ee5ec8c81989120f2a6aaeeab8f0ef9e2f0c9b6c108fca1dd92baa702fee0c9dbbe8d01efacf88e969101ece4df9ed7954000070686014fe4a884dcdb4ef6f58a9d872fefb1cfd19d12000601fb010ffabb9ac5df07a0b297d9f104ad84c1b5f702a3e3f1c0e90184d0a7fac74fc9e4e3911ac3a1cbdb1a9ef2888710b4b8e39305bc92f6b1370006068601a48badb704000701fb0183e4bd3fd396b32698a7851480c59b098bf0f505baaa9301e8e3b11b000c068601b68d0200140686012b2ba50fb505001c01fb01d001020000000fbb6fe9098620ff8d9bbeabc10effcbe9caf0ef08ffe0d8f9dda902fff5c8a8c9e301f08a8dd8af9f01edc0f588dbdb01e5b2f4d2e48d5083af9dbab54f95d1d89ec9308282debcd3208199c880fd1080d69fbef107a39bc8bfbf04aeddabbfd902a4d5bbadc7018583f889894fe8e1d29f1acdcb9bb51aa98dc3c910baeab0fd05bea3baff05a6a69cc903a5aef0990298f3a4d7018cbaa5b33febf9dd26a795eb1488a9f5098fb5fb05bcb9fd01e9bdff01e1c1c9018bc1b12ec0bb2db68d1bf3bd12e6d709a6bf049d9102c4d701aa89668d2a2ba50fbb0f8d01e1001a029701c901010300090101090482019f6fdd098668acd783bed0e53ece81828bfda320e5e893b0f8bd0ef48cb7adc2b308f8edee81db8502fdcfa4d5f3d701eed28ad597a301ec8aeeafe5ef01e293bbfa95894fc683c787e14ed8fa8ff7a52fdd9bddeb8715d8f5aad3c90ff4b3f4cead079dd1e3c6c304abb188c3f502a2f590d4ab01849dfbf7e54fabcaaea31ab998e4e11a94f788a510ae9bbc8905ba899483059cd9e89503a2ebf2b5028fa7d1b1018bced0e73fbb81e92689e7bf13f8f9a10988b78f05b8a18901e88b8301dea9950189c4dd2dec9f2de69d1bc0f912ccf30995d30495bd02c08b01a7d5668d2c2ba50f9f01e6001c01f401d501000501f4010fb56ff309860f89cec184a7910985e2a782cad70381f68d80ee9d01f1aac3dde8e101eedfcf929ca501e4d9f1d28a8350b8ebf4cdcb4fcac58689b730a28dc5fbad20a38ec2978d108baf97a98f07a889e7d8c104b1d2d7e8a702a69983aab90185dcea9ef7509e8cc5e11adfaeeccb1abad8e4b710c5ea978305c1f8dd8105a49eff8703a7c8b7e7029b9cf387018d9892cd4096cea326c0e2951495de8b0995c28505c08e8301eada8101e0ea87018b8b9f2eaeb52de69d1be8d312e6d709a2f1049bbf02c3d901a9c7668d292ba50fb50f9d0ecb0eb70983038101e701a5694d372321150f0b07050301150fbf010101f1000822010fbd02019926411d01012107110302140a02030110050fbb02031a00110101000100
      (by decide) ⟨957, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1847component_02Block1 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1847,1,true⟩,⟨1867,1,true⟩,⟨1907,1,false⟩],1909,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      20 2313 0x10b102000ef96f8d098602acaaf5a6ba8ce701dc9fbcb5e6abc3648ea78ce8d9cd3c88cad4bee8fb1fbbad99fcaae50ea6cedda19f8b08caaf9eadc5ed02ee8fdfb9eccf01e4f9d9bed2fb01e2bfe1fefca701dddfd3cb859f4ca8c8bfc6a94bbff5ffd48d2de591f2f6ff14e893e2e4d10fa1dba6a7d506f886cbcc9b0494eaadaddd02978d85bcc37eeed3f8cd4c8f98e1fb19afddcba9198cf8ad8d0fd996b191059ddce5db058fd6d7f30391eaf09d01b6d3bed30185f8fadf3cf194f124c3f2f71391a3e908d9a7c7059bfe9101ded4db01d9fef30186edeb2cf9f92ce7f31afcaf0ca1a108fee5048b8b02b9ed01a4b365812e2ba50ef901fa001c029c01b0010005029c019b02000f8b6f9f098602af94d1cd9cbc9501dea8ddfcf2dfa96586f0c4b494873cd0f6dc9fa5d11fe19fdafe8dcf0eb7ebc0d0cc8108d4da8d96e0e702f1c8d9dcf5cd01e78db981a3d101e4d0c7b4fad501dfeadccd93bd4d84bdd5e19b4c9aed91d3c72e9ca580a0dd15819cbaa6930fb48caae09f0780b493b7b10499ec8bd4b70299dd98b2a9018087b9d1874ceaefb0d119cea5909b19ab95fec70fec8a9bd305a483b3f10595ecb0b90395ceebf701b100070294019aa3fd3dbabef324eff2c513a8a9db08e3e4b505a2a2d301e0e0f101dc85b9018890a12db08b2ce7f31b9ced0cb0830989cf04908102bce701a5f9668d2e2ba50f8b42001c0294019a0100050294019902000f8d6fa1098601dec69acbf48fdf6594a3ae91eff13cd8fbcef18ff71fe5bad3fea6e90eb9e0bdb9b4c708d5ed8ba2b99102f1f9d98bbddb01e7ac8ade81f701e4eeef90a59301e088b2f886eb4d8ed8f4d5fd4ca4fab08cb12ea2b5acb3cb158480fcf4c50fb691e491990781aafefc97049ab3b2cac1029a82c594df018098b6daf14cf5879cf719d1d7defd19aec3f9b10fee978b8505a4dd83d70596c48fcf039684cf8101a9000602940187ac9aab3dc2d1e524f4e4a313aaf1bd08e4f9b305a2fc8501e0fed701dca2cf0188a2a72db68d2ce7f31ba0bb0cb1d5098ae90490c702bd9101a68f3c00060294018d01001c029401980100050294018702000f9d6fb1098601e0b1ffc3ff938f65ffb9fbffcec13d99a2e3ffe2a72087929bfff0b90ec988a3fff8f708df84fbfffbe102f581d3fffecb01e9a198c3f4a701e6e1aceaf98301e1f5e5cfa1db4de0b2ebfc8d4cf5e4a3d3812ed3b88dcabb159aa591e7d50fc6bdaf98e90788e1dba2c7049eede9fb91029cadaba88f0181a09fa9c14dc6c5ffa719ececd58d19c9b3d0810ffefe869505aaaa8287059c8288ff0399b2e7d101a90007029401bbcd9b3e83e8f5259bf29313bfafcd08eea1a305a8c79501e2ed8701de8bff0189b2d72de69d2ce7f31bbdab12ccf30994b90494f702bfe101a7bf3b00060294019d01001c0294018601020000108502000f9f6fb3098601e0cfbc9380c3c5668cece5ddaaab3da1a7d6d1cccd208bad958089d30ecafda0e8e1bd08e097fa8bd48b02f5b2d3aec6d901e9bfeaa0d2cd01e6ffd4c6a3c101e293bbfa95894deace8af0ef4cfff1c28beb2ed9c8b9dda9159d89d4b6870fc8c2e8c9e30789d8c6e7ad049fb590f19b029cd2d88ac50181b19cb3ab4dd0ddebcd19f09fa3ef19cce1caeb10818af5c705ab83d1ed059cd9e8950399e8cadb028fa7d1b10188cdc3c93e8bfbe725a0e3f113c1f7af08efb6a105a9a0c701e38aed01dea9950189c4dd2dec9f2ce7f31bc0f912ccf30995d30495bd02c08b01a7d5668d2d2ba50f9f01f8001b028c011084020005028c01ed02000fb56fc9098667a09bf0e49cb93df9ddc3d5ddef20b9d5c8829ef10ee083fde9dfbf08ece8e58c9fd902f9cdccaedff301ec90ed9cdfef01e9cd89b2f6eb01e4d9f1d28a834edaf9def5a54def8390fcf92f9cfc9face35a0007028c01defedfe4a10793f3e5dc8f04a5c5bd8489029fedc4c5970182ebfc9fb94ec0e492ef1a95cc86a519f1db91f9109898beed05b2ddbfcf05a49eff87039eb88cc9400007028c0192d9c33ee5cbcd25d6c6fb13de8ce508fc9d8b05b0f7ed01e5d2cf01e0ea87018b8b9f2eaeb52ce7f31be8d312e6d709a2f1049bbf02c3d901a9c73b0006028c01b501001c028c01ec010005028c01e702000fbb6fcf098667c8b4adfdaff73e91ec9bcb9ce120c6a6b382eabf0ee5e2f4a4999108f0a1dfafa8d702fae0cabab89d01ecece2b2fae101eaa880c4f6a501e5b2f4d2e48d4ef9cbbbd3cb4e8daaeca7b72fafada3e5ad5a0007028501e58f8bf78f0796d8a8aac104a79bb1e6a702a0ddcaecb901839ef3bcf74edfabd7e11a9fe3f2cb19fbe582b7109ebf8d8305b4eaaf8105a6a69cc9039fd9b5e702958fd5a9018ac8bccd3efe84a325e59c9513e5e48b08ffdc8505b3848301e6ac8101e1c1c9018bc1b12ec0bb2ce7f31bf3bd12e6d709a6bf049d9102c4d701aa89668d2c2ba50fbb0189001c028501e6010200000fdf02000fc36fd709863eb1ffe692c5f920d7929783cfa70eedb6e7c7bba908f4edd7de89ff02fca4c7f4d8d501ede7a9a5f3f901eba19fb2a09d01e6a9cdfeb1c54fa2b8b7a6d34eb5dfe68adf2fc7eed4b0e559000701fb01eda4f1baf7079ab3d6bdd904a9b8cdbecf02a1f2fdf6910183e2e7e49f4f888b88f91aadaeadd31a899ceddf10a6f2cacb05b7d0ee9905a98599a103a1b0c28f40000701fb019096853f9ecfeb25f8e38d13f083930984affd05b5e9cb01e7a39901e2b6a1018c89c92ed8c32ce7f31c81f512e6d709aba7049fa902c5ff01aae1668d2b2ba50fc342001c01fb01de01020000000fc96fdd098620e3e382849af50ef395de81f4fb08f8a6d28192fd02fdb7c680b0ff01eec39ebc8eeb01ebfc96c49fd701e782d0ff8bcf4fc18a9484f94ed487c1b59d2fda9fd8e9af1fca8bc1bd830ff3b59dcde5079d98998c8b04ab8ec2a0ed02a2e3849db3018495df81dd4fa6d2cdeb1ab7c699f91a93a6de9d10ad9998e105b9ddddcb05ab8cb6e303a2d1ebad02988fe295018bc5f98f3fb788c12687b8a713f7dab90987eef705b7f5e101e7fccb01e38de3018cbfdb2eeac92ce7f31c8cdf12e6d709aef504a0fb02c6fd01aba3668d2a2ba50fc90ef30ecb0eb70983038101e701a5694d372321150f0b07050301150fd7010100000fd302590401011a071d231804010101011d031010030204080a0203011a050202a000250101000100
      (by decide) ⟨954, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1847component_02Block2 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1847,1,true⟩,⟨1867,1,true⟩,⟨1901,1,false⟩],1903,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      23 2803 0x10bf02000ef36f81098602aab9e2b7a397f301daeed0dbde88ff63bdf692b6b2d13bd8ada4d3eb971fa28bc3fb93c90e9b90f0acabe708c3bda9e7b3f102ebe9e3a2bbfb01e3c1ef929d9701e189f3dafdb301dd86d0caab954beba58689dd4b83a6c8ff912dc0afea85eb14d7b8d38ea50f95bace81f906f2bdc6afb70491bec3e9a10295acf8edff7e88e5bdd14bd289d897199badf2dd18f8e4cc910fccc994e50599c386f7058dcfbab1038fa89de101b5c0eacf01858db4cb3cc0a3c524a6c8c31381f59d08d2a9d30597e5e501dda1f701d9a7b10186b7d92ce7f32cd5ed1af1c50c9cab08fb970489b902b8ef01a3f101f30006029801f301001c029801be01000504b3010ef96f87098602abb1fba7b489f901dbc6e2fae1f69d63e5feb7e6d8d33bf0b2a1bdcee51faed7a3e9b5bb0ea0edbeea8cd508c6f4f2bfd4b302ecfca6959c9101e49dbfa6a4e501e1e4c69dcab901dddfd3cb859f4c89eab7b6f74ba1c289ee932dd2d9baede114dfe2ec9acf0f9bc8bea4cb06f5a0f9b3c5049393e2b8c302969cd2859d7ebbc899d34bf0c4f5e519a5c1d1f71982eab5930fd2ed9e8f059bcf8a85058fd6d7f30390c9868301b689f78d0185c382813cd8d2af24b597e91389c9b708d5e7990599f18f01ddfb8501d9fef30186edeb2cf9f92cd5ed1afcaf0ca1a108fee5048b8b02b9ed01a4b365812e2ba50ef901f6001c029b01b70101000010a302000f8b6f99098602ae9ac5f7e6e08b01ddcf99d7edbdf764de97a7f7cad93cb8c197faf9cf1fd4bac3b49b910eb283aaa3af9f08d19bccc8b5f902f0b3eeedbcd301e6b0afe2bbcf01e3f4bde5b1cb01dfeadccd93bd4ce5bacbbec54bfc94ccbb992e89d6ada5c314f8e1b7bfcd0fadf28f8cc106fdcb92bfef049893bea6a90298ebddcaf77fd3f0add94ccbf6cecf19c3fcefc519a0fbf0990fe5d9ba8d05a1f393af0595ecb0b90394abbee901b60007029801e3eaa33da1deed24e185db13a0c68508e09feb05a0938d01e086af01dc85b9018890a12db08b2cd5ed1b9ced0cb0830989cf04908102bce701a5f93b00060298018b01001c029801a201020000000f8d6f9b098602aec2ce9d97868d01ddeccab7c48d8164ebc4df87d7af3cc0c2ec9e9ae91fd8d3e3aea6b70eb3f7c4b7fa9908d2ae8fbb968f02f0e4dabeb28501e6cef593e8e901e492d9a6a0cd01e088b2f886eb4cefd1dbf8a34c869de28aef2e8fe49dc89514fbc4eac3db0faff6df988706fec1ce96c90498dac8c0df029990fba8817fe4e6ccaf4cd68aade919c7ae8fa319a4a8bdef0fe7e5bd9b05a2ccbf890596c48fcf0394e18c9f01b3000602910186f5d9b53da9eebb24e5f5bd13a38ce308e1b4ad05a0ec9b01e0a48901dca2cf0188a2a72db68d2cd5ed1ba0bb0cb1d5098ae90490c702bd9101a68f668d2e2ba50f8d43001c0291019f0100060291019d6fab098601dfd7d0b4f985d165d6b09888bcdf3d80d08eb8a4b91ffa9de2ff80e70ec39995dcd1e908dbc2a6d197bf02f3ebb7c5dd9501e8c3a09ed2b901e684b5ad98dd01e1f5e5cfa1db4dc18adfc6934cd6e78f889f2ec0d39fdda51591e082e4cb0fc09bdff4b70785f5abcc99049d939a948f029bbae990d10180ec98c1df4da7a8a7b919e2b88d9319bf8dab9f0ff8c5d68b05a8979cd9059c8288ff03988df7cf01a5000702910184d2c53deaebab258cf3cd13b7c2d308ead8bd05a6b58b01e291d901de8bff0189b2d72de69d2cd5ed1bbdab12ccf30994b90494f702bfe101a7bf3b00060291019d01001c0291018d0100060291019f6fad098601dff58194cfd4db65e3ddcf98c9b53d88d1e2dbc5d31ffeb782f98c8d0ec58daff19ce308dcd4e9c3f7d502f49ca396d2c701e8e1e5cfffd301e6a2d0ee87df01e293bbfa95894dcba1effff14ce0f0a4d7f52ec6e18ffff71594c3b5e8d90fc2a0affffd0786ebe7a2f3049ddaa4aec5029be086eddb0180fd8ee0b54db1bc86d319e5e9acf119c2b9f8f50ffad1d99905a8f0c8b3059cd9e8950398c3c585028fa7d1b1018896c1d73df2faf92591e3af13ba89b108ebecff05a78e9901e2afb301dea9950189c4dd2dec9f2cd5ed1bc0f912ccf30995d30495bd02c08b01a7d5668d2d2ba50f9f01ee001b028901108b020006028901b56fc3098666f6d1adc9d4e73de0e481dfb2f120accce2b888af0eda8bcfd3d5a108e9a0c9b299c702f8b5c390dded01ebb1e0eef0f101e8eeffb7ccf501e4d9f1d28a834ebba0a4fafb4dcfd592c4a72f89f9e2fcfd560007028901d8d3a0feff079182f7dcd104a3e894d197029ef9cdedc90182b7a3b1e74ea1959df11a8b8789fb19e7a4cfa71091d5fbb305b0c7a99105a49eff87039d9198d740000602890189db889d3ecca6d325c7b0e513d693bb08f8ced505aee2b301e4f69101e0ea87018b8b9f2eaeb52cd5ed1be8d312e6d709a2f1049bbf02c3d901a9c73c0006028901b501001c028901f301010000000fbb6fc90986679ed9d2f9fae93df8e8fec996bf20b998c2a6aaa10edfe89e91b68f08ecd8928aba8902f9c88683be8301ec8db182f8bf01e9c9d1fa99fb01e5b2f4d2e48d4ed9e5d6a8954dedf0d3b3a92f9ca3b3e4f35d0007028501dee191a1d10793e6aae0df04a5bdb3a0b9029fe9a784e70182ea868de94ebfd0bbbf1a959ae99519f1aab8a91097fa84dd05b2d3ac9f05a6a69cc9039eb280f90294a087f7018a90d5d33ee4d5bd25d6808b13dde7d508fc8c9b05b0eddd01e5cf9f01e1c1c9018bc1b12ec0bb2cd5ed1bf3bd12e6d709a6bf049d9102c4d701aa89668d2c2ba50fbb0189001c028501ed010100000fe502000fc36fd109863e98efcfd69ba720c9fdc28ed7b90ee7b986e3e1f708f1a29dd5bae102fb8bb4c793cb01ed87c6c8ada701eac2bffdd68301e6a9cdfeb1c54f82c2988f8d4e9695a9f2812fb4daf4efbb59000701fe01e6f3d1cfe90797c099bbc704a7d9dc8a9102a0fe9df98f0183addf88c14ee89fb8a71aa2dfe88d19fedcef8110a0aa919505b5b8db8705a98599a103a088b6d140000601fe018ad8929b3f8593f525e9bf9313e882cd0980dea305b3d29501e6c68701e2b6a1018c89c92ed8c32cd5ed1c81f512e6d709aba7049fa902c5ff01aae1668d2b2ba50fc343001c01fe01e401000501fe01df02000fc96fd7098620d6c9a1fcf9ab0eed95d5a1c2e508f4d9e6addba302fc9df7b9f3e101ede396dcb4f501eb9d92c0a38901e782d0ff8bcf4fa187c9bca74eb4b0eae1832fc784c5d7b14c000701fe01ed81c1f2bb079aa3ccbfd504a9aefad9b302a1edf790ad0183e0c1e4c34f86dad5f51aacf3c7a71a88e2d88310a6ce9abf05b7c4de9505ab8cb6e303a1a99ef340000701fe018ddfd13f9dc2df25f88eb913efd6e709849be905b5ddbf01e79f9501e38de3018cbfdb2eeac92cd5ed1c8cdf12e6d709aef504a0fb02c6fd01aba33b000601fe01c901001c01fe01de01000501fe01db02000fcd6fdb098620defbe1f18ff70ef0fe89cad8d908f6feec939bcf02fcffcedbdec501eea0a1bf8fa901ebd9c9c2818d01e7bdfdd4f2ab4fb5b5eaafe34ec8c39680af2fd3a0a69cd51fbdafd3d4dd0ff18ae289c7079c90c3ed8904aabd8f8e9f02a2b8b2cac1018482aea1ef4f9b8294a91ab3d686e31a8fbbf3af10aae6a0db05b8f7b5c905acbbf58f03a294b9df02979efa8b018bb1bdf53fade1fb2681edfd13f4e4a30986c4ed05b78fdb01e7dac901e3c88f018ce3e72ef6cd2cd5ed1c93fb1392c109b1a904a28702c7d101abcf668d2a2ba50fcd0eed0ecb0eb70983038101e701a5694d372321150f0b07050301150fda010200000fd90208028100050f012158040201011c54050301030101010103011902013e22211e050fd302031e002b0101000100
      (by decide) ⟨951, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1847component_02Block3 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1847,1,true⟩,⟨1867,1,true⟩,⟨1889,1,false⟩],1891,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      27 3525 0xeed6eef098602a7d197e6f0c1e101d8e699fed2c1a562c5dda2a5c0cb3b909eae96c0ad1efca8a4b0adf30e89fb84f3899d08b996cfded2ab02e8b29aca9bb901e1aefed686ad01def9fc9396a101dcadcdc9d18b4b8fd4f2828f4aa8d486b28b2d89b2f7ce8914beba87e9a70f8390fd9a8306ea93ada38d048cbee7fbbb0292ddeda8a57cf0bda9cb4af6d7ffad18fcf2d58f18dad3918b0fb9dcf8e705939efdcd058bc89cef038bc5e4fb01b3e5c5950183eccca93bf7978723fadad112eaf8cf08c7f1810591c3e701db96cd01d8cfef018681c72cd5ed2cb1e11ae6db0c97b508f7c90487e702b7f101a3af01f00006029801ed01001c029801d50100050afa010ef36ef5098602a8c8cfc88ca2ff01d9bde581d5e6bb62edc598848bd53ba88ff4e8edb31f88e9edf9fcad0e8fd383b7b8c308bccbb5a1a1f502e9c3e78b8ba701e28a84e5e7b301dfd485b6febf01dd86d0caab954bae81cccd914ac6d792aa952d9bcde194d714c6ddc3b7f90f8999f5dc9d06ecf4c192d3048e92daa4e50293ccec9fbb7da2f782d54b94faceb31986fe9a9118e4d0eb950fbffbf8b90595a9a893058dcfbab1038ce5cba501b4ae96cb0184a1eeb73c8fb29924899e8f12f2c6d108cbabdf0593cdb901dbef9301d9a7b10186b7d92ce7f32cb1e11af1c50c9cab08fb970489b902b8ef01a3f101ef0006029b01f301001c029b01cd0101000010c702000ef96efb098602a9c087a9a8849d01da95b084d98bd16395ad8de2d6df3bc081bbbb9ab91f95abb7c3cae70e95ab81fbe7e908c0809ae3f1bf02ead5b3cbfb9501e2e58af5c8b901e0ae8edae6dd01dddfd3cb859f4bccaea798934ae4da9ea29f2dade8cadba514cf80ff86cb0f8fa2ee9eb706efd5d58299048fe6ccce8f0294bbeb96d17dd5b0dbdf4bb39d9db9199189df9318eecec59f0fc69af88b0597b3d2d9058fd6d7f3038e85b1cf01b4f6e8810184d790c53ca7cdab2497e1cd12fa94d308cee6bd0595d78b01dcc7d901d9fef30186edeb2cf9f92cb1e11afcaf0ca1a108fee5048b8b02b9ed01a4b301f80005029b010ef902001c029b01c6010005029b01b102000f8b6f8d098602aca6aeccfba7f701dc9c918de2fb93648ce4eefeb7fd3c87d68fb2a1cb1fbaf094a0b6950ea6b2fdc8f5db08ca9ecbabe09d02ee8a998ecadf01e4f69da4ebcb01e2bcaac69fb701dfeadccd93bd4ca7b4b6f9994bbee3c28abd2de4b987af8f14e7ebb1f2c10fa1bdd7e58506f7f990d0eb0494e2a3ca8d029788e7fc937eecdde6fd4c8e858acb19afacae99198cc7d3bd0fd8f7f781059dd2d2ab0595ecb0b90391e4e4cd01b6d0dca30185f6f6ef3cf09ee124c3ac871390fed908d996d7059bf48101ded1ab01dc85b9018890a12db08b2cb1e11b9ced0cb0830989cf04908102bce701a5f901f20006029b018b01001c029b01b00102000010af02000f8d6f8f098602acce96c2d9f38101dcb9aa8ee487c5649a87c0f3a6ab3c8fd1a6f8b0cd1fbf86828ea5d30ea8a5d2b585bd08cbb097ecd08b02eebadda49ad901e594c9ffb6cd01e2daadd297c101e088b2f886eb4cb1c3aabcef4bc8e4c687eb2deac1fff1a914eaccc5e2870fa3c0d5a5e306f8eeeccbad0495a8f4ad9b0297ade7cec57efdc6afab4c9890cfcd19b2daefef198ff1c6eb0fdb82a1c7059eabb5ed0596c48fcf03929a86db01b6e8f7b5018688d7c93cf8a7e724c897f11393c3af08daaaa1059cccc701deeeed01dca2cf0188a2a72db68d2cb1e11ba0bb0cb1d5098ae90490c702bd9101a68f65812e2ba50f8d01ff001c029101ae01000610da019d6f9f098601dea2f296ecead565849cd09a999b3ccfaae3a9a8dd1fe0b4f0fda1c30eb7baf99683cd08d4bcfbf3cefb02f1befed19aa901e787afd48edd01e4cac6b1d89101e1f5e5cfa1db4d82bac6da9f4c98ece5f2db2e9b89c482f91580d5e4deb70fb3d8c1abd307809ccc9fbd0499ddfac68b0299d5e4e1d50180848af29b4ce8ecf7dd19cdcefd9f19aac0e1db0febd4f5f705a3f1d1fd059c8288ff0395c497cb01a5000702910196dd993db8f09724eef6c113a7e8df08e3c6f105a290f701e0dafd01de8bff0189b2d72de69d2cb1e11bbdab12ccf30994b90494f702bfe101a7bf3b00060291019d01001c0291019b0100060291019f6fa1098601dec08b97edf7876591bfa28f87c93cd7a5faefb7df1fe4cadeeb91810eb9adce8293af08d5cec8b4bee902f1efc2e6eaa301e7a5dcaed9df01e4e8c9bdd09b01e293bbfa95894d8cc9ba9df54ca2ede9f0892ea192bcc5931583b6f8cdfd0fb5dbbeecb1078192a899ff049aa4cba9990299fae4b487018094f3bac94cf2f8bcdf19d0fdbef519adead5890feddfa0bd05a4cab5bf059cd9e8950395f9b9d9028fa7d1b10187a8bdf33dc0f99d24f3e2ab13aaadb508e4dabb05a2e9bd01e0f8bf01dea9950189c4dd2dec9f2cb1e11bc0f912ccf30995d30495bd02c08b01a7d501e700060291019f01001c029101990100050eb3010fb56fb7098601e1819ea2f9ffad66a3bca794c5c33daef0fdf2dcf52092bb97a3dbab0ece9af3a7c0e508e29091fe8da302f685b0d4d9e101e9f3c89392f501e7b2ebc0f98901e4d9f1d28a834dfbedb186a74d90f995d3832ee3f4ea9db15f0007028c01cbfca3b4bb078ba19bddd504a0adc3ebb3029d91e0bead0181cdf1d6c34de1f7b3f519f5fd91a719d2b7ca831084d0f4bf05ac9afc9505a49eff87039ac3b0f3400006028c0188ebe5d13e99dcdf25a984b913c6a0e708f1b1e905aab7bf01e3bd9501e0ea87018b8b9f2eaeb52cb1e11be8d312e6d709a2f1049bbf02c3d901a9c7668d2d2ba50fb543001b028c011081010100000ffb02000fbb6fbd098666cba49cf390cd3dc6e2c4c589fb209efce0eda9e50ed3f2f1ebf08b08e5c4f7c0dced02f796fd95c9cf01eacecea2f3fb01e88cf4e4e1a701e5b2f4d2e48d4e9a9a8bd1a94daefca1cb8d2ef68fd3e3ff610007028c01d2859bf6d5078e82afcd9b04a281b694dd029e80dfb5c3018280abafcd4e809a82fb1a8088d6a919dcb5a48d108aeff49105aea5a6db05a6a69cc9039be3979d0292c0ed930189a187df3eb1f7f125b7c7f713cdeee908f4ecc705acc19101e495db01e1c1c9018bc1b12ec0bb2cb1e11bf3bd12e6d709a6bf049d9102c4d701aa8901820006028c01bb01001c028c01fa010005028c01f302000fc36fc509866780aee4c6ca853de6cfa2ddc68320afd498a4e7dd0edbbdc59caf9308ea8ba9c49ca502f8d98dec89b701ebc8818da08301e9858194c1cf01e6a9cdfeb1c54ec2d5d9e0814dd780b1c0c52f8eb3b5ece75a0007028501da9191f9cd0791d99fb7a304a49bf9a195029f94ddff8b0182c3cdd1854ea8c897831a8dc2dd8119e9dcf1c51093999ea905b188b4e305a98599a1039db89fd540000602850189e88ac73ed29c8925caf79f13d881c108f9baef05afa3a901e58be301e2b6a1018c89c92ed8c32cb1e11c81f513838509aba7049fa902c5ff01aae1668d2c2ba50fc343001c028501f2010005028501ed02000fc96fcb09863dfec0e9aff38920bc95e1eeb6970ee195c3e0deb908edc08f86ebef02f9eadaacf9a501eca3879d818901e9df8ab8a9ed01e782d0ff8bcf4ee182b4ab834df583bdb8cf2fa0ce9fb3b5530007028501e09a8abbe70794bab3a6e904a5efebcabf02a083dcf6a10182f687aa8f4ec6eae6891a97cea28319f3dacbcf1099b89dfb05b392dfa905ab8cb6e3039ed885ff4000070285019dacd53eeab79b25d9badd13dfcfc308fcf5cd05b1acfb01e5e4a901e38de3018cbfdb2eeac92cb1e11c8cdf13838509aef504a0fb02c6fd01aba33b0006028501c901001c028501ec010005028501e902000fcd6fcf09863e8eb798bc918d20c4c1bdca95930ee4faedb8fdfd08efe3a888cbcb02facbe2d8999901ecdfe0d2978d01ea9b90d09a8101e7bdfdd4f2ab4ef5a09bb2af4e8985c5b3ab2face090b7e9530007028501e4a085bda30796a5eb9bed04a6fd8d90db02a0cddc9b85018397d8baeb4edb81f08d1a9eaba5af19faaeb2ab109dccf38705b4c4a6ad05acbbf58f039fc2ca9b400007028501c0ee893efac9a725e392b113e4d8ef08ff9ce105b2de8701e69fad01e3c88f018ce3e72ef6cd2cb1e11c93fb13838509b1a904a28702c7d101abcf3b0006028501cd01001c028501e8010200000fe702000fcf6fd109863e96b2b082a08f20c8d7abb884d10ee6edc2a58ddf08f0f4f4c9bbb902fafca6ede99301ecfe8dace28f01eab993dc928b01e7dbd3ffe5d94effaf8ef6854e9386c9b0d92fb2e988fa8359000701fb01e6a382fe8107979bc796af04a7c3ddf3e902a0f2dbedb70183a8c183994ee58db58f1aa1d9e78519fdd8a5d9109fd79dcd05b59d89ef05ad93d4a5039ff7eca940000701fb01d2cee33f82d2ad25e7fe9b13e79dc50980b0ab05b3b6cd01e6bcef01e3e5a5018cf5ed2efccf2cb1e11c97c913838509b2c304a2cd02c7fb01abe5668d2b2ba50fcf42001c01fb01e601020000000fd36fd5098620d1838793e3cd0eead2ebfdada308f3988dcb9b9502fbddaf99898701edbae6e1f89301eaf599f4829f01e89780d5ccb54f93ccf5fdb14ea788d1abb52fbefaf9feb71fa3f7f884910feaa8fdffbd079986ff8bb304a8d0ffba8502a1bcdb929b0183ca9293f54ef9a4bf931aa8b6eab11a84ac8cb510a3ebf2d905b6ced0f305aec392d103a0e2b0c50295bda9f7018af690973f92e4b925f1d5ef13eca6f10982d7bf05b4e7d901e6f7f301e49fd1018d99f92f88d32cb1e11c9ee513838509b4f704a3d902c8cf01ac91668d2a2ba50fd30ee10ecb0eb70983038101e701a5694d372321150f0b07050301150fe1010101fe00330101000100
      (by decide) ⟨945, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1847component_02Block4 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1847,1,true⟩,⟨1867,1,true⟩,⟨1879,1,false⟩],1881,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      31 4036 0xee16ed909860582ef94dad3aafd02a49ba0d7e087f301d6a586f3c6b8ff61b3e09da082d13ab8d3ab939b971eceb7ebf7e3c90df58ddfcddbe708acd5869583f102e49cacdcabfb01dee192f1cd9701dcafda8fedb301dafbc7c89cf74aa0b0fb99dd49bac8dacf912cc6d0c9f5eb14a08dad9ea50eecf098d1f906e084b9dfb70486b5efb9a1028fc6f19dff7bb7bf8dd14a87d9889718d7f382dd18b6869c910fa2eba4e5058bceb6f70587b9e1eb0386fbede101b1db9acf0182a9a4cb3b9eb3c523c5b8c312cf859d08bb99d30589f5e501d8d1f701d7a0eb018595a32cb1e12c93d71ad1870c8dc908f0ad0484c302b5f501a2ab01f8000602a301e101001c02a301f101000508f101e302000eed6ee509860586f9f2e0e4a1d902a688eeabff83d701d7d3a6a0a1b5f36282fa8ed5819d3ae89688e69aab1ee7aa84cdf5b50e80b6828c92bb08b3ba81a0f1bd02e6be80b5d0bf01e096a3dfa4ab01dde2f2ceeb9701dcadcdc9d18b4adce19fe1b949f6a69aa3dd2ceaedc6a0ef14b0c988d4e10ef8f9ece0a506e5c382f1cb0489dbb4f7ad0291a3d8d6f37c9bee909d4ac3f5a3ab18ebfcb6b918c9f48cdd0fafa0e9a1058fe0a38b058bc89cef0389b9e1ed01b2ebdb83018393a0cf3bcec98123e2abe712de96f908c28ab7058e86a101da828b01d8cfef018681c72cd5ed2c93d71ae6db0c97b508f7c90487e702b7f101a3af65812f2ba50eed0281001c029b01e2010005029b01db02000ef36eeb098602a6ffd5968ec1c901d8aab5f6cef4ad62aac787afc0c33afff7b7cfd9f51ef3e390f8feab0e868a93abade508b6ecbee6e8a302e7ceeaa2a2e101e0f0ec968ff501debcbeeeaa8901dd86d0caab954afaf9b285a74a9494fa8e832cfcfc84b6b114b8e6f6afff0efefed6e7bb06e8a2a7bad5048bae97d6b30292928cb3ad7cce85d1c34ae283b0f518f68190a718d3eb85830fb5bbcbbf0591e99995058dcfbab1038ad8dbf301b3b3fb9d0183c89ed13be6d3df23f0e5b912e5dfe708c5c2e905908ebf01dada9501d9a7b10186b7d92ce7f32c93d71af1c50c9cab08fb970489b902b8ef01a3f101f20006029b01f301001c029b01da01000506ce01d302000ef96ef1098602a7f6bc809dffbb01d981c5ccfcb2e762d2948089ffe93b97d8e6b999bf1f809c9da487a10e8bdea4cac98f08ba9efcacdf8902e8dfd48ef58301e1cbb4ccfbbf01df968b8de8fb01dddfd3cb859f4b9991c4a9954ab283d9f8a92d8f8ac2cbf314c184e48b9d0f8583c0eed106eb81cc83df048d80fab5b9029380c08fe77d809d92e94b8091bebf198085ea9518dde1fda90fbbd6addd0593f28f9f058fd6d7f3038bf7d5f901b3fc9bb70183fd9cd33bfedebd23ff9f8b12eda8d508c8fb9b059296dd01dbb29f01d9fef30186edeb2cf9f92c93d71afcaf0ca1a108fee5048b8b02b9ed01a4b301f200050298010ef902001c029801d201000606c6018b6f83098602aadaf0beccb99101db86f4d084ee9563c8faea99bddb3bdefcf2f5d89d1fa5c7c2a5a2830e9cdad8a89b8d08c4b6b4fec3bb02ec9291d4ebe901e3db8df1be9d01e1a2efeca5d101dfeadccd93bd4bf3d9fb94df4b8bcff9b79b2dc5b5fd8cb914d9dead9cf70f9791ff849306f39fb9defd0491f9a2d2cb0295cbdba5957e96e3d6db4bdabbe79d199e93f7df18fbc6e69b0fcea6d4b7059a8cf1bd0595ecb0b9038fd4c48b01b5d4fc8501859c96d93cc6fed724aacc811384839f08d3a4b10598afb701ddbabd01dc85b9018890a12db08b2c93d71b9ced0cb0830989cf04908102bce701a5f901ee0006029b018b01001c029b01bd01000508cf01bb02000f8d6f85098602ab82bdb7a6f8b701dba3f9ece9add363d694bd8cfdbd3be6f2d7ee988b1fa9dac6b3cfd50e9ecc88dda49b08c5c79eeb95dd02ecc2b4f9879f01e3f9a683e28b01e1c0decc8ff701e088b2f886eb4bfde281a0d94b95ca99affd2dcbbae793cf14dcbdd1e6810f9993cd86c506f494c5f7ab0492bfc3c7cd0295f0c1eed37ea7c0ecbd4be4c0c18b19a1c095d918feeeb8fd0fd0afcac1059ae598eb0596c48fcf039089c28d01b5ed86e30185adebaf3ccf82a124afb4c71386c69908d4b797059987c101ddd7eb01dca2cf0188a2a72db68d2c93d71ba0bb0cb1d5098ae90490c702bd9101a68f65812e2ba50f8d01f9001c029301ba0102000010a902000f9d6f95098601dd8ca3d38da9c364bfe1d4a8fbcd3ca6a0ffb296fb1fcaf2e7a6bce50eadd78c85ed8b08cecdedd0a7ed02efc4cf9ae2cf01e5eae79680fb01e3afd4cae2a701e1f5e5cfa1db4ccea2b280a94be59c98f68d2dfbe1b7ccff14f2b7f6aed10fa9a0bd99d506fbbda7ba9b0496f1caefdd029896f6bac37fadaa9acd4cb4e68ffb19bca285a91999abcf8d0fe0f6fb9105a0a7d3db059c8288ff0393b1b29d01b7addcd30186bb90df3d8f9ef124d5f8f7139adde908ddcdc7059ec89101dfc2db01de8bff0189b2d72de69d2c93d71bbdab12ccf30994b90494f702bfe101a7bf01f000060290019d01001c029001a801000608c1019f6f97098601dda9a8eff1e98164ccfba79cbbaf3cae96e4aad6e91fcf85ebb4eab70eafc8bcbaf69908cfded7bcfa8f02eff4f2befe8501e688ffa8a4e901e3cdc3aacccd01e293bbfa95894cd8aab88ca34bef96b8eeef2e81e6a1d49514f5979af7db0faba28b9c8706fcb2b3d2c90497b7ebe4df0298bbdd84817fbe87b0af4cbeeae9e919bfcea3a3199cd3a1ef0fe2fff19b05a0fffb89059cd9e8950393e6b09f028fa7d1b10186cce5b53d97a2bb24dae1bd139da0e308dee0ad059fa09b01dfe08901dea9950189c4dd2dec9f2c93d71bc0f912ccf30995d30495bd02c08b01a7d501e600060291019f01001c029101a501000608ba01b56fad098601dfe8e2acc3a3ab65de95b792f8e53d85a6bad895a31ffcd798d2e0bd0ec4a7d182dab308dc97e3e8838502f487f6cdabd701e8d588f1afa301e69685c8ddef01e4d9f1d28a834dc782fb8fe14cdcd7989fa52ec49bb0a3875e0007029401c1b3e5b6ad0786bab9dec3049dbcd5ebf5029bd0c5acab0180f6889fe54dad9ec6a319e4b4ece119c187b0a50ff9e2848905a8cbac8305a49eff870398ad9ab54000070294018f88e73defc9e9258fdfbf13b981a108ebaf8f05a6e98901e2a38301e0ea87018b8b9f2eaeb52c93d71be8d312f69309a2f1049bbf02c3d901a9c73b0006029401b501001c0294018d01010000108702000fbb6fb3098601e0bff282f0e1e56685e2afedb88b3d9d87e9c1d4ed208990a4fde9b30ec9fbe2a1f5dd08dfcaa1adf9eb02f598e0b9fdf901e9afd1a89aed01e6efd1e89ce101e5b2f4d2e48d4de59b8db3cf4cfac5f889cb2ed6a9eeb8c9680007028c01c7b8cfbdc3078999dea7cd049f8fb8cafb029cbef988e50181a89fe18b4dcbacd3ed19eeb9c6cf19cafea8cb0ffffce6a705aad4a28d05a6a69cc90399cc94bb029186ec950188c486e93e87d4c7259e999113c0ca8f08eee7c105a8f1a701e2fb8d01e1c1c9018bc1b12ec0bb2c93d71bf3bd12f69309a6bf049d9102c4d701aa89668d2d2ba50fbb0189001b028c011086010200000fff02000fc36fbb098666bac8fbbbb7933dbcdefda3d4a52099dcb5b79ffb0ed1c1a3f69a9508e48dc8e0c2f302f6d9edcaebd101eaa8b1f1aaa501e7e78ce7c5f901e6a9cdfeb1c54e8dbba5e3b74da2aef7ecd32eeebd96d5a1610007028901cfbf87c78b078cee8f898504a1a8bc9f83029dd293aedd0181eb94b8934df3bfbba519fbeabeb719d89cf3d31088a0becf05adb5bfc505a98599a1039ba08cc34000070289018ad9c13ea7e2ef25b1bba913cad5f708f3b2d905abd1cf01e3f0c501e2b6a1018c89c92ed8c32c93d71c81f512f69309aba7049fa902c5ff01aae13b0006028901c301001c028901fe01020000000fc96fc1098666e295f495f6b93dd4c0ac8d93ef20a695c1e2a8f10ed795b595b5bf08e7c086a6b9d902f7ead7b7bdf301eb82faa895ef01e8c0d98784eb01e782d0ff8bcf4eabd3b887a54dc09dd7d6f92f80cbd4eae35d0007028201d5c3f1cea1078fcdb3d28f04a2fb9efe89029ec0c78b9701829dabf9b94e91cdc8ef1a85ef98a519e293ebf9108ebba0ed05afbeb5cf05ab8cb6e3039cbf86c9400007028201bfd7c33ebfedcd25bff4fb13d29ee508f6eb8b05add9ed01e4c8cf01e38de3018cbfdb2eeac92c93d71c8cdf12f69309aef504a0fb02c6fd01aba3668d2c2ba50fc942001c028201f7010006028201cd6fc509863de4abf5fe93cb20aebbc9ff84950edaf895ffc7db08e9e1d9ffde9d02f8cb9dfff4df01ebbfaaccddcb01e8fcb6c6d9b701e7bdfdd4f2ab4ebfe3c49f994dd49297c8bd2f8cd5a8f98f4f0007028201d9c78dd3850791b7cc82eb04a487e0e88d029f8a949e930182bee6a4fd4ea5d6fccb1a8cc7d49919e8e391bd1092cd8d8105b0ef84ab05acbbf58f039da982cd400007028201e380ef3ecff4e125c9c68713d7a4d908f990d705af8a8101e583ab01e3c88f018ce3e72ef6cd2c93d71c93fb12f69309b1a904a28702c7d101abcf3b0006028201cd01001c028201f3010006028201cf6fc709863deca1daf6d3b920b2cece8db1e70edce9c6b4d0e908eaf2c3ecb0bf02f8fbc1a4909501ebddc2df81b901e99aa5a6c3dd01e7dbd3ffe5d94ec9ebcaab934dde8cb7c19f2f92da9380a54f0007028201dbc8dbd5b70792acd89b9904a4ce81dd8f029faefae7d10182cfc3badf4eafdbd6b91a8ff3f29319ec8ae49f1094d6838b05b1c7abd905ad93d4a5039dde80cf40000602820189f4d5c53ed7f8ab25ceaecd13d9e7d308faa3bd05afe28b01e5a0d901e3e5a5018cf5ed2efccf2c93d71c97c912f69309b2c304a2cd02c7fb01abe53c0006028201cf01001c028201f1010006028201d36fcb09863dfc8da4e7d39520baf4d6aa8d8b0ee0cca79ee38508ed9497c5d58302f9dc87ecc78101ec99f383c99501e9d682e698a901e89780d5ccb54eddfbd6c3874df280f7b2e32f9ee3e78ed14f000701f401dfcbf7da9b079496f0cbf504a5dac3c793029ff8c7facd0182f0fde6a34ec3e58a951a96ccae8719f2da89e31098e7ef9f05b2f7fab505aec392d1039ec7fcd340000701f40197fef13ee7ffbf25d7ffd913deedc708fcc98905b1929f01e5dbb501e49fd1018d99f92f88d32c93d71c9ee512f69309b4f704a3d902c8cf01ac91668d2b2ba50fd342001c01f401ed01000501f4010fdb6fd309860ee891e8f387bd08f1d7bef89e8b02fb9d94fdb4d901ed92d3ccd8cd01eacdbde5c1c101e98dda8199ed4f869beef2ef4e99e9f795eb2fb6f78faba91f8edeebd6a70fe7d2afe3e30797eba1adad04a7f3c79b9b02a18be2a0c50183b3f2bdab4eebf7f1cd1aa3fda5ef19fff8d4eb10a18bc7c705b5d997ed05b1a28fa903a09bf4db029481a791018aded1c93f888de725eba1f113e8f9af098194a105b3f2c701e6d0ed01e594a9018de2912fa0db2c93d71cad9d12f69309b9df04a5f102c9f701ace9668d292ba50fdb0ed70ecb0eb70983038101e701a5694d372321150f0b07050301150fe5010101f1003b0101000100
      (by decide) ⟨940, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1847component_02Block5 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1847,1,true⟩,⟨1867,1,true⟩,⟨1877,1,false⟩],1879,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      32 4308 0xed76ecd098604fee4b6d4c2b4a102a2add383c18c8f01d4f6e7c6ebbc8b60e4c6abeb84853a8990cdc09c831eb5c5d3a1d1dd0de9e5bd8fa59308a5f08b8996a502e1fad98387b701ddac8283f68301dafcc1d0efcf01d9e797f1dc9149e480d6d28148feeb9afac52ca2b3cdcae7148fd1d1e7e90ee0e6c4c3cd06dac5f0cda3048390a9fb95028dea89e58b7ad3908b8549cbbced8318c3e9cf8118a298abc50f96b5e0a90587bccae305848385fd0384bdf9d501b0cada9b0181bfa8c73aee9e8923a8c59f12bff3c108b4a8ef0585e5a901d7a1e301d68efd0184bb852c93d72c8dd51abf810c85af08eaab0481e502b4a301a1bd01f8000602a301d701001b02a30111810200050da601f502000ee16ed70986058297c9d7d085e702a3f3b8e281bce901d687edf2c5accd61a6bdcbab94a33ab0d893cd8c951ecaa1fe89f48b0df39b8ae1cc8508abc3b9d4948302e3ebe8c6dc8101dec2e697829501dc91d783f5a901dafbc7c89cf74a96a287d68749b0c7d6d1e32cc0c7d1b3d1149dac99aedf0eeaed9b919b06df8edde4f50485ef9ed693028fa1f1cbcd7ba6d6c5a349fdcdc39518d4c4c18718b2dca8e30fa0e0fa9f058af5d3b50587b9e1eb0386c6cbd301b1c2ffbd018297c3f13b96aabf23c0ccd912ccc0c708ba868905899d9f01d8b4b501d7a0eb018595a32cb1e12c8dd51ad1870c8dc908f0ad0484c302b5f501a2ab01fa000602a301e101001c02a301f40100050d9601e502000eed6ee309860586a1e0c1e0b4bb02a5e0e686ceddd501d7b5f5c0cae6e961f5ccd7c4f4c73ae094b4c2f9911ee390e4d3ea8f0dfec1e7f7c7c108b2a7beae91a702e68d94e4db8d01dff7deadf79101ddc4d78dfc9501dcadcdc9d18b4ad2ca8fa7db49ec9d84d4872ce4dfd5fe9d14ade5d5d0d30ef6f59cd4df06e4ccc79af1048994aadcf70290febaf9e97c8af7f1c74ab9e1c49118e8cb96db18c6c7bf870fad94e693058f86f7b1058bc89cef03898494b701b2d3ac99018381b1bd3bc6b9b323ddbc8512dbd09b08c0f5f5058dad9301d9e4b101d8cfef018681c72cd5ed2c8dd51ae6db0c97b508f7c90487e702b7f101a3af65812f2ba50eed0281001c029801e40100050d86010ef36ee9098602a6d7bcd8f5ae8b01d88cf9a7cdc3f7629d949dd1e4d93af7f2c4fdefcf1eefc897f8e5910e849596c2c59f08b5d9c0db8ff902e79deaf3dad301e0d29ab9b1cf01de9e9792ffcb01dd86d0caab954af0de9390c54a8a87dbd5992cf6ebd8a3c314b682b3e1cd0efcf99db6c106e7abbbf5ef048ae6f0e0a90291ecdfd0f77cbd88c7d94ad7ebc4cf18f2cec1c518d0bd8a990fb3aedc8d05918fc9af058dcfbab1038aa2f8e901b39bc2c70183b6a8a33bdec0ed23ebf3db12e3988508c4adeb058fb58d01dabcaf01d9a7b10186b7d92ce7f32c8dd51af1c50c9cab08fb970489b902b8ef01a3f101ef0006029801f301001c029801dd0100050298010ef96eef098602a7ce93ab9bfec101d8e3fd8ed0a18562c4dbe3ded4eb3b8fd0d5b8e68d1efbffcb9de0930e89e8c58dc2fd08b98bc3888ecb02e8aec182da9901e1acd6c4ec8d01def7d798838101dddfd3cb859f4b8ef296f9af4aa7f2b2d6ab2d88f7dac8e914be9f91f2c70f82fd9e98a306ea8ab0d0ed048cb9b6e3db0292db84a8857cef999deb4af5f5c58d18fcd1ecaf18dab2d5ab0fb9c8d2870593989bad058fd6d7f3038bc1dd9b01b3e3d8f50183eb9f893bf6c8a723faabb112eadfef08c7e5e10591bd8701db94ad01d9fef30186edeb2cf9f92c8dd51afcaf0ca1a108fee5048b8b02b9ed01a4b301ef00050298010ef902001c029801d50100060298018b6f81098602aab297a28fefe301dae988c3d8b8af63bbb2b685a5a13bd6eb86e9c9c71fa1a5e58cd1990e9ae2d0eebc9708c3a1ca8f8ac102ebe0c3afd8eb01e3bc8ae79bc701e18497a78da301dfeadccd93bd4be9aea2b3ed4b81b2b7d9e12dbf9be1b8db14d6f5aca5b50f9589a0bdc906f2a78ee1e70491b188edf10295a5f2adaf7e85cba0a14bd093c6c7199adbeced18f893b6e10fcc96b3f50599b291a70595ecb0b9038f9e8ab101b5bc9bff01858a83bb3cbeded524a5d2b31381b7ad08d28dc30597d4f501dd9ca701dc85b9018890a12db08b2c8dd51b9ced0cb0830989cf04908102bce701a5f901ee00060298018b01001c029801bf01000608cf018d6f83098602aad9dee89cdff501db8689e684828963c8caa2def5a73bdedfe1d2c6b11fa5b8a0eea4ef0e9cd3e0b290e108c4b2a09e8a8702ec90e08a83ad01e3da9eeb84b101e1a281fe8eb501e088b2f886eb4bf3b4f981bb4b8babaa84e72dc59fe29abd14d9d4a180b30f978acbb3bf06f39c8b80910491f7a099d70295cad3f5897e96a692a74bda96f1b1199e87d0bb18fbbacfe70fce9f85f3059a8aacd10596c48fcf038fd3819701b5d4a3b901859bd5dd3cc6e19324aabaa51383f9fb08d3a0950598acf301ddb9d101dca2cf0188a2a72db68d2c8dd51ba0bb0cb1d5098ae90490c702bd9101a68f65812e2ba50f8d01f5001c029301bd01000508c801ab02000f9d6f93098601dcee93f8e0cfd964b28988abf5d73c9e85b89aad811fc6cbfefbc29f0eabdcdccfb5b108cdb7d19686b702ef92c5dcd7bd01e5cbbf89cb8101e390d7b697c501e1f5e5cfa1db4cc3eaadeeab4bdaf2bcdd972df5bfe8a8cd14efcbc6d8a30fa795a2e2ef06fac3ecf2e10496a8daf8870297f0e0b2d97f9bfda2d74caab1c88119b8e5edab1995f498970fdee495e3059fcc87a1059c8288ff0392fab7c701b794df890186a8e7ed3d86f58324d0f9b513988eeb08dcb5a5059dece301dfa4a101de8bff0189b2d72de69d2c8dd51bbdab12ccf30994b90494f702bfe101a7bf01ea00060293019d01001c029301aa0102000010a902000f9f6f95098601dd8b959b8c99b364bfa0f585c5dd3ca5fa9383a9eb1fcadebadd95f50eadcdec9389fb08cec8a7a585fd02efc2e2b781ff01e5e9d38db3eb01e3aec28d98d701e293bbfa95894ccdf184bbf94be4ebaf889d2dfbc3e98aaf14f2aabbb3a10fa996cdd8e506fbb8e9918b0496eef2a3ed029895c1fab37facd894dd4cb4b4f2eb19bc91d0f919999bb19d0fe0ece7e105a0a4a2cb059cd9e8950393afaead01b7ace6c30186baba8f3d8ef7c124d5e1a7139ad1b908ddc7f7059ec4e101dfc1cb01dea9950189c4dd2dec9f2c8dd51bc0f912ccf30995d30495bd02c08b01a7d501f000060291019f01001c029101a80100060abf01b56fab098601dfcaa394ebc49165d0a7a0dfb69f3cfcfdfa8686f91ff8a9cc8faea70ec2aa96fbaca908daffdaca80ff02f3d59e98d5d501e8b5afb7b4f901e5f6d7caa59d01e4d9f1d28a834dbcbabd91d34cd29d98e1df2ebdeff1bde55e0007029101bfa5a5e9f70785bfbfded9049cf2f385cf029ba9f38f910180e4bffb9f4da2d9c9f919e0f398d319bdcac4df0ff7cbedcb05a7eecf9905a49eff870397f5c98f40000602910187fcc3853de792eb258ad88d13b6ae9308ea94fd05a68ccb01e2849901e0ea87018b8b9f2eaeb52c8dd51be8d312f3c909a2f1049bbf02c3d901a9c73c0006029101b501001c0291018f0100060ab001bb6fb1098601e0a1a6fbeea19f65f7eee6eca6b13d94dc8ac0fdb72084e0ffb4a9a90ec7fdc5c6aa8708deb1dcf6ffd102f4e5f4a7d59b01e98febc2efb701e6d097cfa8d301e5b2f4d2e48d4ddacec0fabd4cf087efe2f12ecffbf3e38b5e0007028c01c5a9a6cbd907889eb4b9d7049ec5b98981029c9897e69f018196d0d1b14dc0e3cab719eaf6c3bd19c7c08ff10ffde5e3c505a9f7a19705a6a69cc9039994adc10290e1d2af0188b1b9eb3dff9aa525998fe313bdf5fd08edccf305a894c501e2dc9701e1c1c9018bc1b12ec0bb2c8dd51bf3bd12f3c909a6bf049d9102c4d701aa89668d2d2ba50fbb0189001c028c018901010000108102000fc36fb9098666acce99d2e6c93db4aef5e4f0df2095aaeebaf8810ecfc283d4fcaf08e2f4b5b2fde902f6a6e790ffa301ea88bbd292df01e7c7c2abad9b01e6a9cdfeb1c54e82e99bb0f54d97ebb98f892ee88bf6ea93600007028c01cdaed2a3b1078bf2a5b2ff04a0de96b899029dab9e85870181d9bc99c94de8f0f5df19f8a5d1f519d4dcf489108688abbd05acd88ebf05a98599a1039ae888d9400006028c0188f882f33e9fa49d25acafab13c880b508f297bb05aaf4bd01e3d1bf01e2b6a1018c89c92ed8c32c8dd51c81f512f3c909aba7049fa902c5ff01aae13c0006028c01c301001b028c011080020005028c01fb02000fc96fbf098666d495dfdfd6db3dcc8d869fe79d20a1e2a1dff3830ed595b29ffa8d08e6a6b7dffcbb02f7b7bd9ffee901eae2f7ddcd9d01e8a182b0b0d101e782d0ff8bcf4ea0fd9f99df4db5d690909b2efa97f98fb95a0007028501d3b2d38593078ed19a8dfd04a2b0dcbbcb029e99c2dc9501828bccefdb4e86faf69d1a82a8fcdf19ded2bf9b108ca2a1b705aee0e0bd05ab8cb6e3039c86ed8b400007028501acf9d93eb7abd725bae78113cfc89f08f5cfb105acfcb701e4a9bd01e38de3018cbfdb2eeac92c8dd51c8cdf12f3c909aef504a0fb02c6fd01aba3668d2c2ba50fc942001c028501fa010200000ff702000fcd6fc309863ddbf6bbf1e0f120aa8799a39aaf0ed8f7d1a7a3a108e8c7e3fdfbc702f897f6d4d3ed01eb9f9fe59ef101e8dcd7deb2f501e7bdfdd4f2ab4eb58accb4fb4dc9c7f4e6a72f869ffad2fd590007028201d7b5a8f0ff0790bb92cad104a3bd8b9397029ee385ebc90182ad82d3e74e9b81cbf11a8980c3fb19e5a0f1a71090b3c5b305b091979105acbbf58f039cf0dad7400007028201d09e9d3ec7b0d325c4b6e513d4cdbb08f7f4d505aeacb301e4e49101e3c88f018ce3e72ef6cd2c8dd51c93fb12f3c909b1a904a28702c7d101abcf3b0006028201cd01001c028201f601020000000fcf6fc509863de3eb96dadddb20ae99d584ee850edae8e0eaf7eb08e9d8ba8cfb8d02f8c893aefeaf01ebbdb3e987db01e8fac2b5b48701e7dbd3ffe5d94ebf91a382c94dd3c0e791ad2f8ca3fbb4df560007028201d9b6d3e6f50791b08ee8fb04a483a2befd029f87e7b3a30182bdddc5ed4ea584f6db1a8caca7c919e8c88aad1092bc97b105b0e9b2bb05ad93d4a5039da5d1bd40000602820189e1f0bf3ecfb39125c99ed713d7908908f987a705af84b101e581bb01e3e5a5018cf5ed2efccf2c8dd51c97c912f3c909b2c304a2cd02c7fb01abe53c0006028201cf01001c028201f3010006028201d36fc909863df3d4ccacd7af20b6beccc895b10edecafff2a0ff08ebf9e6aafa9902f9a8cce3d3b301ebf9dbf0d9af01e9b697e3b6ab01e89780d5ccb54ed39ed09de54de7b2cbe7b92f98abfcf8a34f000701f401ddb9a9d2e107939a87a5cf04a58fd196c9029fd1aac2d70182df93a9f94eb98bccaf1a9383eee519ef96bcb91096cdbbad05b299e98f05aec392d1039e8fbf8940000701f4018595833edfb88d25d2eebb13dc95a508fbaccb05b0b4ad01e5bc8f01e49fd1018d99f92f88d32c8dd51c9ee512f3c909b4f704a3d902c8cf01ac91668d2b2ba50fd342001c01f401ef01000501f4010fdb6fd109860ee68fbe80f3a708f0bcbee6f8b102fae9bfccfdbb01ecf2abfffcd701eaadc2bfbaf301e98dda8199ed4efbb9aad49d4e8f969593d12fb0bbffffab1f8ac09cb3c50fe5bed5aab90796edf89ef704a7a8aec5e102a0e4b0e1bf0183a1fef2914ee198f7d71aa0b2fd9d19fcb3a0d1109ef083a505b4fad6b705b1a28fa9039fe39aa10293dbd9e3018acbde8b3effc28525e68e8313e69fdd08fff79305b394a501e6b1b701e594a9018de2912fa0db2c8dd51cad9d12f3c909b9df04a5f102c9f701ace9668d292ba50fdb0ed50ecb0eb70983038101e701a5694d372321150f0b07050301150fe7010101f1003d0101000100
      (by decide) ⟨939, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1847component_02Block6 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1847,1,true⟩,⟨1867,1,true⟩,⟨1873,1,false⟩],1875,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      34 4618 0xed56ec7098604fcdfab9fba9cf702a1b6fcb19abbd901d49fe3dfe8defd60bcfee5de93f339f1b2bd85a5c51ea98e9ffcd6db0de4928ec4a7b508a2be88dc97d302e0ea82f487f101dcd1c5f8bbc501daa381cbec9901d9c9c1c6e8e349c5ecd2e99748e180c3f9b32c90a7cba5c11487b4f3d6ef0edae2c3e1eb06d7e6fbf2a50481bde3f7e3028cfbe58dfd7aa0ffb4f349adb2ecc518b9e6a4971898a2e0b30f909beaaf0585b3f8e50583aba6e703839f95a301b082c3ed01818ab1e13ad696cf239a8dc912b8abd708b0f0f90583ddaf01d6c9e501d5f1e70184a8ff2c8dd52c81d11abbb30c83dd08e99104819f02b3f901a1a701f8000602a301d501001c02a3018901010000118702000ed76ec9098604fdb697a7e7b7ad02a1deb9928c8dc301d4bcdd8da2bd8f60ca93868484c139f9a583cf9ca71ead9fcb84f6b90de682dca592f708a3ceb7aff1e102e19a92bad0cb01dcefd1dfaea701dac0e4919b8301d9e797f1dc9149cff0caba8d48eaf6db89812c96a9f9bcbb148a9388d5d50edce3a8bee906d8dbd89cc7048283e89191028da0bcd28f7ab1d5dfc149b7b3b9a718bd91938d189bc986810f92a3f49505868bfc8705848385fd0383d3fdd101b09ac4df01819bff9b3ade96f5239ef49312baedcd08b283a30584b59501d6e78701d68efd0184bb852c93d72c81d11abf810c85af08eaab0481e502b4a301a1bd0280000602a001d701001b02a00111860200050dac010ee16ed309860580e8b3d1c9bbbb02a3a3e8f6c4a6d501d5cdbbf0c393e9618bf8a7c1b7c73aa0e1e4c0ee911ec1f6a2ae958f0defb5e189acc108a9a0a0d2b4a702e38ae09bbc8d01de868ce1ec9101dbd5d0ec859501dafbc7c89cf74a8284a0cedb499cc5ced7872cb4b5e0af9d1497e9f1cfd30ee6e7a08fdf06dda3a5eff10484e1fd8ff7028ed7f2a6e97b8585b4c749e9b6b99118cde7bddb18ac88c2870f9ccca5930589c48cb10587b9e1eb0385dc87b701b192c9990181f482bd3b8698b323b6f58512c7b79b08b7def50587ec9301d7f9b101d7a0eb018595a32cb1e12c81d11ad1870c8dc908f0ad0484c302b5f501a2ab01f7000602a001e101001c02a001f90100050da4010eed6edf09860584f1bc83d8d9ff02a590d5bbee91d101d6fb94819dc8d561daf1e9a4db9b3ad0918bfcb6dd1edadea4dfd3c30dfad9b3ceb1cd08b082b8c8d0fb02e5abbdc2f0a901dfbad3cb9cdd01dd88a08c9e9101dcadcdc9d18b4abe9beeb49f49d88ad9b4db2cd8c3f5b8f914a89eefc8b70ef2ebfcbdd306e2dfcfedbd04888696a88b0290b3ffbfd57be98bb49b4aa5ba85dd18e1e8d79f18bfeea3db0fa8fcdff7058dd49ffd058bc89cef038898f9cb01b2a2cec50182ddd3993bb69a9723d3dcc112d6c2df08beccf1058bfaf701d9a8fd01d8cfef018681c72cd5ed2c81d11ae6db0c97b508f7c90487e702b7f101a3af65812f2ba50eed01fe001c029b01e90100050d9401e302000ef36ee5098602a6878bdec3878f01d7d28089cae38b6282aeca96ad853ae7e8dfda9b831ee792a5f8b2dd0e80ab9cf0f49308b3b3c4c3dfa502e6bbec96cab701e094f6fff58301dde1c7dcaacf01dd86d0caab954adca7d5a78149f5ed9ee3c52ceacafffde714b0b9aec4e90ef8eeaad4cd06e5bde4eca30489d8a2f4950291a2868c8b7c9b8eb4854ac3bbec8318ebe9a48118c9e194c50faf94fda9058fdca9e3058dcfbab10389b7b2d501b2ead19b018392bbc73bce9b8923e2909f12de88c108c283ef058e82a901da80e301d9a7b10186b7d92ce7f32c81d11af1c50c9cab08fb970489b902b8ef01a3f101f20006029b01f301001c029b01e2010005029b01db02000ef96eeb098602a6fdc28197fccd01d8a8ec91f7fdc162a9ebab87feef3affc0b3b7ffa91ef3c6a79191f70e85fd8693b6d908b6e4d0beedcf02e7cc9aeaa4c501e0ef9ab4cda901debaefacb78d01dddfd3cb859f4afab3bc99e34a93cfe492af2cfcd28ac2d514b8d3edc19b0efef0d8ebc706e89bf9eb89048baaafc09f0292908cd8c17ccd91b3ef4ae1bdd2a918f5e9f0e318d3d485af0fb5ad9adb0591e4b3c9058fd6d7f3038ad5ebdf01b3b2d3f10183c7a3f53be69bfb23f0c3fd12e5cea308c5baed059089db01dad8c901d9fef30186edeb2cf9f92c81d11afcaf0ca1a108fee5048b8b02b9ed01a4b301f20005029b010ef902001c029b01da010005029b01c502000f8b6efd098602a9e0e4e996dd8701daadb0aaffcce363a0a1cddcf4ad3bc6c7aed1ac9b1f98e2aadbafc50e96f2c1fafeab08c0f7f4b098cd02eafda6e5b2ef01e2fe84d2d69b01e0c6e69cdcc701dfeadccd93bd4bd4d6f0f2894aecf7b49eed2db2e7aa919f14d1a3aab6b10f90f7e3b0b506f0b6b8e7bb0490a0d5a4bd0294daa0bde37de39ab3ad4bbbc3859b1993ebd78918f1acd7ed0fc7f5f2f10597fcd0fb0595ecb0b9038eb196fd01b58adbf30184e5dcff3cae9ed1249bdf9712fc9fc908cfdfe705969ff101dcdffb01dc85b9018890a12db08b2c81d11b9ced0cb0830989cf04908102bce701a5f901f20006029b018b01001c029b01c40102000010c302000f8d6eff098602aa88a1ca88aef101dacaa9d8b9aaf563adb5ee82e4fb3bceb9f59ba2fd1f9cf3d5e3cfa30e98e38fdbe9ed08c288a383f2db02ebadb6abfbc901e39c90b9c8fd01e0e4c8e28bb101e088b2f886eb4bdedae8c2ff4af6edcbaebb2db8e9d8a89914d481bfb5970f92f8c88db306f1ab9591dd0490e6d9bdeb0294fef881f57df3f0ddfb4bc5c3d1fd199796c5ff18f4d2fdbb0fc9fdfcd70598d4d49d0596c48fcf038ee5ffab01b5a2dce50184f7aab93cb69ef724a0c5e112fee1bf08d0f2910596f7d701dcfd9d01dca2cf0188a2a72db68d2c81d11ba0bb0cb1d5098ae90490c702bd9101a68f01f800060298018d01001c029801c201000606bc019d6f8f098602acc487d195bdc101dcb1f4c4879c856496d7f0b1e9eb3c8dcea9ead98d1fbdfeaea5cd930ea7e7fde2c5fd08cb8b98a1c3cb02eeaeb2e0c19901e58ceef0df8d01e2d2dd8d828101e1f5e5cfa1db4caefaa5caaf4bc69f84abab2de8fcc9dfe914e9f2e7abc70fa2feedf5a306f8d0f7e3ed049596fb88db0297a4b4a3857ef9a3b2eb4c95c8b88d19b1edbdaf198f85aaab0fdabecb87059e94eead059c8288ff03928cc29b01b6e2e3f501868496893cf6a1a724c6fab11392f0ef08da84e1059cb68701dee7ad01de8bff0189b2d72de69d2c81d11bbdab12ccf30994b90494f702bfe101a7bf65812e2ba50f9d01f5001c029001af01000606b5019f6f91098601dcceedf1c0fa9764a3ec90d7dab93c95c0f0b4cfef1fc28fd9adecf10ea9d8cbc3b1bf08cc9bc6f59dd902eedec2a789f301e5aafad7d1ef01e2f0bfd2b0eb01e293bbfa95894cb8fe9d9ba54bd0959bbaf92deefef7f6e314ecd0fcaaad0fa4ffd2d2a106f9c5d48e8f0495dcffa2890297c98be7977f89f9ddb94c9fc984ef19b598aca51992abcff90fdcc6d4ed059eecf1cf059cd9e8950392c1aac901b6fae4e7018695e3c33cfea1cd24cbe0fb1395b2e508db978b059d8ded01df84cf01dea9950189c4dd2dec9f2c81d11bc0f912ccf30995d30495bd02c08b01a7d565812d2ba50f9f01ed001c029401ad01010000109502000fb56fa7098601df8da4e5bc85dd65b4caf3f8b1933cecacf8e1eaa51fefceb388c9fb0ebeafa2ecd09508d8cfc88dfcf302f2efedafa9d101e7f5fcc3c0a501e5b7fbcdb3f901e4d9f1d28a834da7a9c195b74cbda999e6d32eb198f3f3a1680007029101bb88a6d18b0783c9cbdf85049bdfadb983029adcced4dd0180c1afb2934d8dcfd1a519d9eff0b719b6d0edd30ff39fc0cf05a6b595c505a49eff87039786a6c340000602910187d7b7c13dd6a4ef2580c9a913b187f708e7e0d905a4d3cf01e1c6c501e0ea87018b8b9f2eaeb52c81d11be8d312eeb509a2f1049bbf02c3d901a9c73c0006029101b501001c029101940100050ec1010fbb6fad098601dfe490ede9a09365dc87d4ea82fd3d8484ccbfcecb1ffc82b4a1a9950ec4818c8f92db08dc80d4898b9d02f4809c8383df01e8d09ff898cb01e691a39dc0b701e5b2f4d2e48d4dc5b5a888994cdb8bdf95bd2ec39ffeb88f5f0007028901c18ad4e8850786a7e0ddeb049db1ba858d029bcad5a1930180f3b2b1fd4dabd1b7cb19e3f0bd9919c0c3debd0ff9b7de8105a8bd9fab05a6a69cc90398a4dfcd0290979ee301888c9fef3deea5e1258efd8713b8cdd908eb97d705a6db8101e29eab01e1c1c9018bc1b12ec0bb2c81d11bf3bd12eeb509a6bf049d9102c4d701aa89668d2d2ba50fbb0189001c0289018d01010000000fc36fb509866690d8d681c5b53da3cee6e7a9d3208cc7e0c2a88d0ecbc3c392c0e308e0c28ed7f3d502f5c0da9da6c701e9c8cf93e3d301e788adb2fbdf01e6a9cdfeb1c54dedc586cbf14d82e4bbd3f52edba9b793f75d0007028c01c98de7dbfd0789fad286f3049fc9caeac5029cddb3b1db0181b68bdcb54dd3d3ead319f19bf8f119cddcf4f51081d8859905ab9dacb305a98599a10399f88185400006028c0188d2d5d73e8ea6f925a297af13c2d5b108efe0ff05a9ba9901e393b301e2b6a1018c89c92ed8c32c81d11c81f512eeb509aba7049fa902c5ff01aae13c0006028c01c301001b028c011085010100000fff02000fc96fbb098666b895b6f3979f3dbba6bac58df92098fbe1db87a70ed195acb583a908e3f39ad381ff02f6d188f180d501eaa2f2c8bbf901e7e1d583889d01e782d0ff8bcf4e8bd0edbed34da0c78182df2eedb0c1d8e5610007028c01cf9095f2f7078cd8e785d904a19bd7b6cf029dcbb9fe910181e88edc9f4df1d5d0f919fb9cc5d319d7cfe5df1087f0a2cb05ada5b69905ab8cb6e3039b96ba8f400007028c0187be853ea6a7eb25b0cb8d13ca9b9308f397fd05abc1cb01e3eb9901e38de3018cbfdb2eeac92c81d11c8cdf12eeb509aef504a0fb02c6fd01aba3668d2c2ba50fc942001c028c01fe010005028c01fb02000fcd6fbf098666d2bdf7bef8bb3dcb8bc7d8fbbd20a19eb7ebc6e30ed4f6c7f6daad08e693f7fab69b02f7b1a7fe928901eadf8a96a1bd01e89d9a8de5f101e7bdfdd4f2ab4e9fd8dce0bf4db4b3afa1fb2ef9b59e86d95a0007028c01d391dfacf3078ec29fda9d04a2a7dfe9ab029e94e986b5018289bbb1bb4e85d6eabd1a81f2a3bf19de9cb0fb108c80b69705aed5bcdd05acbbf58f039c808aeb400007028c01aad8f93eb6a8b725ba98a113cf9eff08f5bcd105acf19701e4a5dd01e3c88f018ce3e72ef6cd2c81d11c93fb12eeb509b1a904a28702c7d101abcf3b0006028c01cd01001c028c01fa010005028c01f902000fcf6fc1098666dfd297e4e9893dd2fe8ea2f29f20a5afe2f3e6c10ed6e795d7c5ef08e7a4a6ce90a902f7e1b7c4dae301eafd95fd949f01e8bafcd394db01e7dbd3ffe5d94ea9dcd4b1b54dbea9c6b1c92effb7cc9dd35a0007028501d592c489f1078fb6fc84bf04a2ede482d9029eb9c0cac701829a91dc894e8fd7b79f1a859d92b519e1c2d6c9108e88bffd05afadbfff05ad93d4a5039cb4f399400007028501bca6b33ebea8dd25befeeb13d1e0f508f6cefb05adc8fd01e4c2ff01e3e5a5018cf5ed2efccf2c81d11c97c912eeb509b2c304a2cd02c7fb01abe566b72c2ba50fcf42001c028501f8010005028501f502000fd36fc509863de2e39bb6dfe320add2b984a5fd0edac8b1999cf308e9c583f5c4c502f8c1d6d1ec9701ebb9adcaf9e301e8f6c1ddf2af01e89780d5ccb54ebde4c3d3a14dd295f4d0e52f8bbca8cbc753000701fe01d9948dc3ed0791a0b4d98304a3f9ecb5b5029f82efd2eb0182bbbeb1a54ea3d8d0e31a8bf2f0a119e88fa1e5109298d3c905b0ddc6c305aec392d1039d9ec3f540000601fe0189dfc1a73ecea9a925c8cbff13d6e4e108f8f3cf05aef8c901e4fdc301e49fd1018d99f92f88d32c81d11c9ee512eeb509b4f704a3d902c8cf01ac9166b72b2ba50fd343001c01fe01f4010200000fed02000fdb6fcd098620be97e5a5a4f50ee28ae89ccafb08ee86bec4acfd02fa8294ec8eff01ecb1dce6c4eb01e9edcbf3add701e98dda8199ed4ee5f4a296f94df9eed18f9d2fa3c5e1a7af1f8282fdee810fe197a0b7e50794f3a6828b04a691fd9aed02a095cde3b30182fe97dbdd4ecbdb83eb1a999eabf919f5a8b89d109ab8fae105b3bdd3cb05b1a28fa9039ef1e5ad029390bf87018aa5f78f3eeeaac125dbe6a713e0ecb908fdbcf705b1d7e101e5f2cb01e594a9018de2912fa0db2c81d11cad9d12eeb509b9df04a5f102c9f701ace966b72a2ba50fdb0ed10ecb0eb70983038101e701a5694d372321150f0b07050301150fec0102028100410101000100
      (by decide) ⟨937, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1847component_02Block7 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1847,1,true⟩,⟨1867,1,true⟩,⟨1871,1,false⟩],1873,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 4887 0xed16ec1098604fadae786b2cdd502a0c0c68ec5c69b01d3c8f7d7bbc4c76095c284ecc28939d9dae9a7c19f1e9cda9ee3f7c10ddec0a5a1e4ef089f8cfce189a902dfd9d4a0ade301dbf7a2c3e39f01d9c9d9fbdfdb01d98e94f1828749a7e0ebf6b548c39dfecac92bfea0c0e0d313ff9ab4dabd0ed4e095caf106d588e6f3bf03ffebd7abd9028c8ddec1c779eefcb589498fb1869f18afe5d7b5188eafefc90f8a83ccfd0583abeeff0581fbe8bb038280dc9901afbac1970180d5c9b33abe95dd238bd9eb12b0e5f508adb9fb0581d5fd01d5f1ff01d5b7bb018484f32c81d12bfbcf1ab4970c80b908e6dd04809302b3a501a0fb01f8000602a301d101001c02a3019101010000118d02000ed56ec5098604fc88a7b8b7bfe902a18fb4eb8dcbc701d482e2bdbd95a360afe6f984c3ed39e9bde29ca8db1ea4fbe49b83850de2a0ff80d2eb08a1adb2cd988d02e0b9e699ddaf01dcb3b1f4d2db01da8596f4eb8701d9c9c1c6e8e349bbe5fc9bc948d787d1cead2c8aa3cac3df1484d5fefbf10ed8e198ebf506d6f1ffd3fb0480f7cccbfd028cd783c6a37a90a4c2ed49a3afc1db18b6bac0c91894fbc7ad0f8e9398b10584dbddbb0583aba6e70382ea9ebd01afeabcb30180f8dfbf3ace94912395a5d712b5e98908afdea7058385b101d6acbb01d5f1e70184a8ff2c8dd52bfbcf1abbb30c83dd08e99104819f02b3f901a1a70280000602a001d501001c02a0018c010006098101d76ec7098604fcdf87d1b9f8f302a1b6ec99b1ce9d01d49fd7f0bdfdd160bcf9b390c4df39f1af9ed6dcb91ea98cc6f6c8e70de491abf089e908a2bdcdc39fbf02e0e9ef96b59501dcd1b9cd8ab901daa2f5b1b0dd01d9e797f1dc9149c5e8c4ae9348e0fcbb909f2c90a58fb5a51487b3e48ccb0edae1dabcb706d7e6cc84990481bdc79c8f028cfbd688d17aa0f8c9df49adaedfb918b9e4f5931898a1b39f0f909afe8b0585b3d4d905848385fd03839effcf01b082ba8101818aaac53ad693ab239a8bcd12b8aad308b0f0bd0583dd8b01d6c9d901d68efd0184bb852c93d72bfbcf1abf810c85af08eaab0481e502b4a301a1bd01f6000602a301d701001b02a30111890200050b9101fd02000ee16ed10986058090e8cec696a502a2fc8180e5dbcb01d5b0a2efc287b760fed5d5ccc9993a98e6ccfadf8f1ebde0b4c0a5d10dedc38c9d9cdf08a88ed491c4b902e2da9c85ec9301dde7e087a18f01dbb7cde08d8b01dafbc7c89cf749f7f5ad8b854992c4cad9d92caeace7ed83149588dde08d0ee4e4a2cf8106dcadc9f5af04849bacace9028eb2f2d4b77af49cec9949dfaaf48f18cab8fc8518a8deced90f9ac1facd0588eba8ef0587b9e1eb0385a6e5a901b0faae870181e2a1e33afe8fad23b2899b12c4f2c508b6cbab058793cd01d7dbef01d7a0eb018595a32cb1e12bfbcf1ad1870c8dc908f0ad0484c302b5f501a2ab01fa000602a301e101001c02a301fc01000502a301ed02000eed6edd0986058499a9e4d4ece102a4e8cd96bdebcf01d6dde3a1c6f9cb61cdc4b294cec53ac88fb7d995c31ed6c584e5c89d0df8e599b9e6d308aeeff5d5f0e502e4fad1f1faf701df9c8e99efc301dcea84cbaf8f01dcadcdc9d18b4ab484ddfac149ce81c3e5852cd2b68596a714a5bbbcc4a90ef0e7acb28d06e1e99496e30487bf8c8dd502908ee1e2cb7bd89595c54a9ba6a6c318deb7b7c118bcc1d6850fa6f0dce9058cfaf4a3058bc89cef0387e3ac9501b28a9fdb0182cbe4873bae8ac923ceecdf12d3fc8108bdb8af058ba1e901d98ba301d8cfef018681c72cd5ed2bfbcf1ae6db0c97b508f7c90487e702b7f101a3af65812f2ba50eed0281001c029b01ec01000508e601e502000ef36ee3098602a5def3a1a9f3d101d7b4c3bac9b2d561f4fbe0b8d19b3adfe3ed88b0dd1ee2f7acf899c30dfeb6a0888bcd08b2a0c6b886fb02e68aece882a901dff6a5a396dd01ddc3a081809101dd86d0caab954ad28cb6b29f49ebe080aadb2ce4bad3eaf914add4ebf6b70ef6e8f1a3d306e4c6f9a7bd048990fbfe8b0290fcd9a9d57c8a91aa9b4ab9a3ffdd18e8b6d59f18c6b399db0fad888df7058f82d9fd058dcfbab1038981cfcb01b2d298c5018380c5993bc6889723dd9ec112dbc0df08c0eef1058da8f701d9e2fd01d9a7b10186b7d92ce7f32bfbcf1af1c50c9cab08fb970489b902b8ef01a3f101f20006029801f301001c029801e401000508e6010ef96ee9098602a6d599ac95fbd301d88ba3d3cbebdf629cb38edcd3f13af7b8a2b7cbf71eefa9d58aeae90e8487a6d6b0c708b5d1979a9d9102e79b87de89db01e0d0bcacbdf701de9cbbb6d19301dddfd3cb859f4af0948ee9fd4a89bebcf0b12cf6bfa2bfcb14b5ee9ba8c50efceab6959906e7a4deb897048ae2ebeec10291ead0f0df7cbc8dbef14ad7a1d8f718f2b5f2fd18d0a4ddb10fb39fbf8505918abfd7058fd6d7f3038a9ff38101b39a91af0183b5a6ab3bde85e523ebd0a312e385bd08c4a5b3058fb08501dabad701d9fef30186edeb2cf9f92bfbcf1afcaf0ca1a108fee5048b8b02b9ed01a4b301ef00050298010ef902001c029801dd0100060f97018b6efb098602a9b88bccda93d901da8fc49ed396fd6392d999c8dbf33bbeb5c2c59dc51f94c0cdc2dedb0e94fabac19fb508bfe389c0dfd302eacbd8c09ff101e2df81c8b3c501e0a88dd7c49901dfeadccd93bd4bcaab9891974ae2d9f2c1b32daccd8ebdc114cebaa9beef0f8eef84e9eb06efbe8deaa5048fd8bbbfe30294b4b7c5fd7dd281fcf34bb19ae4c51990b3cc9718edf9a8b30fc5e5d2af0597a1f0e50595ecb0b9038dfadda301b4f1fbed0184d3c9e13ca5fecf2496e5c912f9d3d708cec8f90595c5af01dcc1e501dc85b9018890a12db08b2bfbcf1b9ced0cb0830989cf04908102bce701a5f901ee0006029b018b01001c029b01c701000506ce01c502000f8d6efd098602a9dfc2fafe96af01daacb9d1d3ffab639febd3d4dce53bc6a6feffd1a31f98d1b09ea4bd0e96eae7b0d6b308c0f3a4b6e78502eafbe1bcf7d701e2fd89a0eba301e0c5ec9489ef01e088b2f886eb4bd4ade0a3e14aeccedc83a52db2ced3af8714d1988ecfc90f90efc6baad06f0b2da9ac304909eb68ff50294d98a88ab7de2d683e54bbb9a82a31993de80e118f19f94a50fc7edb8890597f9e8830596c48fcf038eafbeb501b589f9bb0184e594e73cadfde9249bcbbf12fc95a108cfdb8f05969d8901dcdf8301dca2cf0188a2a72db68d2bfbcf1ba0bb0cb1d5098ae90490c702bd9101a68f01f20006029b018d01001c029b01c401000506c701b302000f9d6f8d098602ac9afded9eabdf01dc93e4e9dac29b6488ffa4b4e3f53c85b2e2d2ef931fb9d7c5fad2cd0ea5edceac8ea308c9f4fbe7a29502edfca9a2b68701e4edc6e4a99301e2b3dff8b79f01e1f5e5cfa1db4ca4c2a1b8b14bbbf5a892b52de2dafabbb714e786b7d5990fa0f3d3bebd06f7d7bd9cb30494ce8b91850296fe9e9b9b7ee7f6baf54c8b93f09319aeb1a5b1198bcdf3b50fd8abe5d9059db9a1f3059c8288ff0391d5c7c501b6c9e6ab0185f1ed973cedf7b924c1faef1390a1f108d8ecbf059bdad901dec8f301de8bff0189b2d72de69d2bfbcf1bbdab12ccf30994b90494f702bfe101a7bf01f200060298019d01001c029801b201000606c0019f6f8f098602acc2b59bc2aeb501dcb0da9cdbaac9649691dec0e4e73c8da49f8da2f11fbde8a8d698af0ea7ddfb9bc5a108cb8596dda9c702eeacb29f8ded01e58bcebce0f101e2d1beb4fcf501e293bbfa95894caec4e9cafb4bc5ea91d4a72de8dcbfacfd14e9e49ce5f30fa2f4958eff06f8cc89ccd104959485e1970297a2f0ddc97ef8cac1e74c95938df119b1dbd9fb198ef3dfa70fdab3cbb3059e919991059cd9e89503928aa8d701b6e1e3f9018683b89d3cf5f6d324c6e0e51392e3bb08d9fed5059cb2b301dee69101dea9950189c4dd2dec9f2bfbcf1bc0f912ccf30995d30495bd02c08b01a7d565812e2ba50f9f01f5001c029401af01010000109702000fb56fa5098601deeee5cde4a6c365a6dcddc4eecd3ce484b88fdbfb1feba0e6c597e50ebcb1e8e5a28b08d7b7beeffaed02f2bd94fad3cf01e7d6a389c5fb01e598cdcefba701e4d9f1d28a834d9ce18397a94cb2ef9aa98d2eaaedb58dff680007029401b8f9e784d50782ced1df9b049b95cad2dd029ab5fcb7c30180afe78dcd4d838ad4fb19d6ae9ca919b394828d0ff189aa9105a5d8b8db05a49eff870396ced59d400007029401c4f1df3dcdedf124fbc1f713aeb4e908e6c6c705a3f79101e1a7db01e0ea87018b8b9f2eaeb52bfbcf1be8d312ebeb09a2f1049bbf02c3d901a9c73b0006029401b501001c0294019601020000109102000fbb6fab098601dfc5c5e6e6dfcd65ce948be8f1a33cfbd8edbef7951ff7d38ed7e98b0ec282efb3c78508dae88fd2918302f3cdaff0db8101e8b0ba92ed9501e5f1e984cca901e5b2f4d2e48d4dbae8dbcf874cd0cdd6eee32ebcf283e2d1680007028901befbabf69b0785acb6eff5049ce7bac393029ba3f3fecd0180e1e3a2a34da188ae9519e0adba8719bd85c5e30ff7a0db9f05a7e09eb505a6a69cc90397ecf8d3028ff284fd0187f9d2f13de5ebbf2589f3d913b5f9c708e9fd8905a5fe9f01e1ffb501e1c1c9018bc1b12ec0bb2bfbcf1bf3bd12ebeb09a6bf049d9102c4d701aa89668d2d2ba50fbb0189001c028901900100050ca7010fc36fb309866682ddf498f4eb3d9b9edfa8c68d20889699c680930ec9c4a2f1a2fd08dfa8fbaaaecb02f58dd3e3ba9901e9a8d8f4cc8d01e6e8e2f6e38101e6a9cdfeb1c54de2f2fc99af4cf8a0fcf6ab2ed4f897a8e9570007028901c6fdb2b8a30788fee8b0ed049effa583db029cb6be88850181a4b3bdeb4dc985a58d19edd78caf19ca9cf5ab0fffbff28705aabffbad05a98599a10399bffd9b400007028901bfff893e85e8a7259d8bb113bfffef08eec5e105a8dd8701e2f4ad01e2b6a1018c89c92ed8c32bfbcf1c81f512ebeb09aba7049fa902c5ff01aae13b0006028901c301001c02890187010006028901c96fb9098666aa95a2bcf7c13db2f394d7e1a72094c8c1d8d1b90ecf95a9bfc7f708e2d9cc8cc4e102f69deed9c1cb01ea82effdf3a701e7c1feacb48301e782d0ff8bcf4e80fad4d18d4d95ffb9bc812ee6fce5fdbb560007028901ccfef7a9e9078bdccdc1c704a0d194f491029da4b5cf8f0181d6afd2c14de782fea719f7d6aa8d19d48eb9811085d7a39505acc7e18705ab8cb6e3039adea0d140000602890188f4e09b3e9de5f525abbd9313c7c4cd08f1fca305aae49501e3cc8701e38de3018cbfdb2eeac92bfbcf1c8cdf12ebeb09aef504a0fb02c6fd01aba33c0006028901c901001b0289011081020006028901cd6fbd098666c4ba96d4f9a53dc2d68dccc8e3209cea878fdcfd0ed2f6839eb5f308e4fa81f8d3c502f6fe80d2f19701eabeffaee2e301e7fdbba5bfaf01e7bdfdd4f2ab4e94ffe4f6a14da9e98cbfe52ef2ffefe0c7560007028901d0fffacaed078dc5e6a28304a1dd8a94b5029deddad3eb0181f7d7e0a54dfb81b9e319feab93a119dada90e51089e6eec905adf7cfc305acbbf58f039bc7e2f540000702890197f6a73eade4a925b588ff13ccc7e108f4a0cf05ac93c901e486c301e3c88f018ce3e72ef6cd2bfbcf1c93fb12ebeb09b1a904a28702c7d101abcf3b0006028901cd01001c028901fd01010000000fcf6fbf098666d1ccd0e0fa973dcac7ca86fcc120a0fae9eba2df0ed4e6b08decf108e68a9ceedaf702f7ae89cfc8fd01eadd87879ac101e89b99e2858501e7dbd3ffe5d94e9f82ad88eb4db3ddf681d72ef981b4d28d5d0007028501d380bc9baf078ebab2d2a104a2a384e4c7029e92ad9699018288abe7974e8580d7c11a81d5c7eb19ddfffcd7108beed4a305aecfc6e105ad93d4a5039bfcc487400007028501a9c1ad3eb5e3c325b9eef513cf89ab08f5b2e505aceba301e4a3e101e3e5a5018cf5ed2efccf2bfbcf1c97c912ebeb09b2c304a2cd02c7fb01abe566a92c2ba50fcf42001c028501fb010100000ff702000fd36fc309863ddaaac2fbe3fd20a99cafa2aea30ed8c789ecdaed08e8aad2dae9db02f88e9bc8f8c901eb9996b889fd01e8d6d6db90b101e89780d5ccb54eb387bdadff4dc7c7c985bb2f8584beb59959000701fe01d781bfbcb30790a3cbb2dd04a3aefa84eb029edbd29af50182a9d3f4fb4e98ff92fd1a88aab0ff19e4cbd4bb108ffe9fd705afffb59d05aec392d1039ce686ab40000601fe0189ccd7b93ec5e1f725c3bae113d48cbf08f7d79105ae9ad701e4de9d01e49fd1018d99f92f88d32bfbcf1c9ee512ebeb09b4f704a3d902c8cf01ac9166a92b2ba50fd343001c01fe01f6010200000fef02000fdb6fcb098620b9dfba90c5ab0ee088bdaab6e508ecebbeb387a302f9cebfbbd7e101ec91b599e8f501e9cdd0cda78901e98dda8199ed4edb91ddf8a74def9aef8d832f9d8ad1fbb11efde4aecb9f0fdf83c5febb0793f5fcf3d504a5c6e4c5b3029fee9ca4ad0182eca490c34ec0fc89f51a95d483a719f1e3848310989db6bf05b2df929505b1a28fa9039eb98af30292eaf1d9018a9383d13ee5dedf25d6d2b913de92e708fc9fe905b0f9bf01e5d39501e594a9018de2912fa0db2bfbcf1cad9d12ebeb09b9df04a5f102c9f701ace966a92a2ba50fdb0ecf0ecb0eb70983038101e701a5694d372321150f0b07050301150fee0102028100430101000100
      (by decide) ⟨936, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1847component_02Block8 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1847,1,true⟩,⟨1861,1,true⟩],1915,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      14 2834 0x108502000f8d6fb3098601e0d081e7d0eaf9668d8cbadef6b73da1bad6b8faa1208bb78ee6fcff0ecb81e3e8fed108e09ad5beff9702f5b3c794ffdd01e9c0b2d5d8a101e7dfc6b8b7ab01dfac9d8e82a54deae69cc88b4d9fece892b92ed9d6f7c4ed159d909f88830fc8c7d2c1cf0789dadfd881049fb6b9b4e7029cd3b0adf90181b1c4c3b74dd0f5f5a119f0a7a78b19d7b1e7b91087ddc2ad05ad9f968f0594b3cb81039b92da8901aa000602940189869e833ea5df8d25b09fbb13ca84a508f38dcb05abbbad01e3e98f01dbc8810188a2a72db68d2db08b1ba0bb0cb1d5098ae90490c702bd9101a68f3c00060294018d01001b0294011084020005029401f301000508ee01c3098601e2be80af89fec966f9a389e1d0e73de2aed2d496f120adb6f4b8a4af0edabbef8df9a108e9bdc2d595c702f8bf969cb1ed01ebb7e59bd4f101e9d58ae1fa9b43000808ee01bda1dec6fb4df1d8f5fe892f8b949f90fd15b3cf82c1f30fd986dfdaff07919aabc0d104a3f69a8d97029f80fbb1c90182bacfade74ea39681f11a8bdcd5fb19f2cce3891098dfc6bd05b2f597bf4e000708ee01c6a7d903000702940197b7f33ee7df9d25d7ecab13dee3b508fcc4bb05b18fbd01e5dabf1b000c08ee01b08b02001908ee011c029401f2010203000706da019f01000606da01dbe0988191836786e5f3d1fc8d3deabd9297cabb20b1d6f192b9a50edcb390c2c8cb08ead1f0a7f8ad02f8f0d08da88f01ebd6dbc4b4bb01e9f3e3a792c93e000808ee01c7c996e6e94dfbf6b7dbc32f91abf48abf15b6b6eef9910fdb8ed1ae95079292a4fddb04a4be96989d029fa6d4e2830182cbe0db8d4eadba83bb1a8f93abe919f68092c3109aefe6ff05b3cff7d54e000608ee019efce1b304000806da01cb913eefff9f25dce5f913e1afa708fddba905b1e9ff01e5f8d51a000c08ee01b08b02001a08ee018b01001b06da01080f8b01db09863ec3dcccfd81e920e0b6ccf29fb70ef1d38085b19908f7b1e6b6b78f02fd90cce7bd8501eeaaf184cfe901ecc5b1a09ec334000808f101b8fb81c5a34eecbb8adfc12fd5b09ac395110007028501f1e5b3c187079cb9dd9dc904aad5eb91df02a2c5abf7810184889fcdaf4f9ec694e91ab4ecdca31a9bb59cc110b2a2ccd505bbb699c736000608f101a3d3dc910298ce8af1018bf19edb3fcadfb526939fd313fdf28d098ad6e305b9cdd501e8c4c726000c08f101b08b02001908f1011c028501d9010100000fd307000508f101e109863edc888bc79cc720ed96c380de990ef7b8e4a39f9708faeeefaedfc102fea4faba9feb01ef87d3feeec701eda1baefe7cd34000808ea01d7f1aaa4ed4f8b93cff7ef2fe7f799afdb1fefe7a49cf50ff7fd88bac9079fa1c9d4e704acaddfb2f102a3b6b888af0184bbd3d5a14fbdb299c71abf90dded1aa5cfaaef10b8d3ae9b05bdc6ba894e000608ea01a4f7899f029adeabb3018ca7d8b53fe3bfbb26a28cbd1485d5e3098e9bad05bbdd9b01e99f8926000c08ea01b08b02001408ea012b01000508ea018b01001a02d301d201000502d301cb0211060204010102031d0201390403181100060101012119060118040201010120050fc9020311000601011108b901f102000f9d6fc5098601e2dc83d7aebabf6786f684e6c9913deac6e9a3f8d720b1dbfa98f6890edcb5b7c5c1a708ead3a1a9dab102f8f18b8df3bb01ebd780b7aad701e9f487f6c4fd01e198ee91c1b54ec7d5bd8e9d4dfc82d296ff2f91b3a4d5ab15b6ba9ca6e50fdb918c9cb9079293b48cf704a4beec87e1029fa781dfbf0182cbf594914eadc6a5d71a8f97b79d19f68499ff109af2abeb05b3d0e3f90599efa3d1039efda2af01a90007029401a9e0e53ef0898b25dcebed13e1b2b308fddcdd05b1eaeb01e5f8f901ddb0d10189b2d72de69d2db68d1bbdab12ccf30994b90494f702bfe101a7bf3b00060294019d01001c029401f0010005029401ef01000506a501c7098601e2f9e7b98e98d56794bad4928b9b3df2d6b2be86dd20b5fcbf8283c30edeacf9de81cd08ebe7e2d280fb02f9a2cbc680a901ebf5faececdd01ea92e4c4c6bf430007069d014ed1fea4a49f4e86a1c1c2952f97cbe2c8f915b9a2b8b8b70fdd99a0edd307938bbdbdbd04a586f1d88b029fcce08fd50182dd88e49b4eb7ebd5dd1a92cec79f19f9b88395109d82f0b905b4abd0934f0006069d019fb3e3a5040006069d018abbf6b73ef8aa9925e1e68f13e3fed108fef3df05b2c5b901e697931c000c069d01b68d020014069d012d2ba50f9f05001c028501ee010005028501d702000fb56fdd09863ecc81d7dda19f20e4e2b48697c10ef3cfd1ebc4ef08f8c9b18da9a902fdc390af8de301eecabdb9c39f01ece4df9ed7953a00070693014fc3bf9396b54ef6f58a9d872fdbd98bc0d312000701fe01f3f383eaf1079db4a4d3bf04ab9fafcbd902a2ebeea1c7018499e0d5894fa986e69f1ab8acf7b51a9ef2888710b4b8e39305bc92f6b1360006069301a48badb70298f3a4d7018c83e4bd3fd396b32698a7851480c59b098bf0f505baaa9301e8e3b126000c069301b68d0200140693012b2ba50fb505001c01fe01d6010200000fd102000fbb6fe3098620f1c482c1bfef0ef9b698b585e108fc86f5869d8702fed7d1d7b4ad01efa7acda89b101edc0f588dbdb01e4d4c68887e34fe2b9c8d8bb4f95d1d89ec92feea2c59bbd1ff48494a4f30ffa8bc1debf07a09cc0e59104acf7c0bcd702a3dd89b2890184cd9bc5a74fc7f6f6b11ac2d2a7bb1aa98dc3c910baeab0fd05bea3baff05a48f99e703a5aef099029b83e9a5018cbaa5b33febf9dd26a795eb1488a9f5098fb5fb05bcb9fd01e9bdff01e0e4e7018bc1b12ec0bb2db68d1bf3bd12def909a6bf049d9102c4d701aa8901db0006049501bb0f8d03001a029a01d0010203000701010a048e01dd02000f9f6fd709866881e0d893848b3eb4a0b4f1e8ed20d8a9adfed5b30eedfbc3b9c9dd08f596f5a2c5eb02fcb2a78bc1f901edeff5b0aeed01ec8aeeafe5ef01e1b6b8a1f9a74fa5a7908fcf4ed8fa8ff7a52fc9cad6bcc915cfff84b2e70fedee9ce9c3079ad581bbcd04a9cccdd6fb02a1fdbafce50183e7c9ad8b4f8af8e7ed1aaea8a2cf1a94f788a510ae9bbc8905ba899483059ac6dedb03a2ebf2b5028eb883ff018bced0e73fbb81e92689e7bf13f8f9a10988b78f05b8a18901e88b8301ddcddb0189c4dd2dec9f2de69d1bc0f912def90995d30495bd02c08b01a7d565e32c2ba50f9f01ea001c01fb01dc0102030006028101ed09862187c0eda5d8910f83b4e09ce29f09828686c4baf90380d7acec93d301f0c7a0e0decf01eedfcf929ca52d000802810197e0a09fc54fcac58689b7308ea093acc32095eb94e4e31084e086b9c107a588e082ef04afebd39ba902a5a080f5f70185a5e992d94ffd8bf1cf1ad4aed0c51abad8e4b710c5ea978305c1f8dd814e0006028101a7c8b7e7029b9cf387018d9892cd4096cea326c0e2951495de8b0995c28505c08e8301eada8126000c028101e69d02001a0281019d01001a028101c501000b0281010fb56fef0986218becd4b9d09b0f85b1b282f5f509839dd19bad93038189f0b3e4b101f0e6ed95d28501eefefd90d4f701e3fbe7d6e08d50a2a4b1f0d74fd4ff85c6fd3094c984aa81209a8884ece11086edd6e3ab07a683a7b8e504b0b597d5a302a5c6c3a0bd0185b7aa9ab35087ccc3851ad7eeebd71abe95cffd10c880adc105c2d5b9eb05a288e8c903a880898d029bc28ced018daad8af409f85a126c5e9c71498b1990996dc9705c0eac101eaf8eb01e08dc9018b8b9f2eaeb52dec9f1be8d312def909a2f1049bbf02c3d901a9c765e32a2ba50fb50f9f0ec50eb70983038101e701a5694d372321150f0b07050301150fc3010101f800110101000100
      (by decide) ⟨957, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1847component_02Block9 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1847,1,true⟩,⟨1861,1,true⟩,⟨1907,1,false⟩],1909,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      21 2531 0xef96f87098602abafafce8c8ee901dbc4efdbb3c6cd63e58fefaedaa33befeff682b6951faeb4c3f58a8b0ea0ddd986d68508c6ebb5b79a8302ecf991e7de8101e49bc2b8ac9501e2bfe1fefca701dd84b7e9d3b14c899692e4874bbff5ffd48d2dd2a6f1d5d114dfcbedecdf0f9bb7d0c79b06f599a4cef504938f95fc9302969a9de5cd7ebabc8ba34beff0ed9519a5a5cf87198cf8ad8d0fd996b191059ddce5db058dc8fc9d0391eaf09d01b6d3bed30185f8fadf3cf194f124c3f2f71391a3e908d9a7c7059bfe9101ded4db01d9a59d0186edeb2cf9f92ce7f31afcaf0ca1a108fee5048b8b02b9ed01a4b301f00005029b010ef902001c029b01b70101000010a302000f8b6f99098602ae97f78effcadb01ddcda493c3fb8764dda7daaac3c93cb7fe9cccdbdf1fd497b9d2ed810eb1f3b1bcf7af08d192848afae902f0b0d6d8fea301e6aeb0c3fddf01e4d0c7b4fad501df8ed2fdcab34ce4e5c1a9f54c9aed91d3c72e89a3a7999314f8ca9db9fd0fade18d88b106fdc3b4bdff04988eeca5990298e9a6b8877fd2e2f6c94ccba1e0df19c3e0caf519ab95fec70fec8a9bd305a483b3f10593dc8ff70395ceebf701b60007029b019aa3fd3dbabef324eff2c513a8a9db08e3e4b505a2a2d301e0e0f101dbaaf7018890a12db08b2ce7f31b9ced0cb0830989cf04908102bce701a5f93b0006029b018b01001c029b01a20102000010a102000f8d6f9b098602aebfff87fe98bd01ddead4d2d480f164ead582d4ddbf3cbfffe7ffd1d91fd8b0d4f9dbc70eb3e7c9c2fb8908d2a4c5dbb09f02f0e1c1f3e5b501e6ccf5d3bfd901e4eeef90a59301dfac9d8e82a54ceefcc6bff34ca4fab08cb12e8fb190d9c514fbadcdb4ab0fafe5daf39706feb9ef91b90498d5f5f0ef02998ec3ebf17fe3d982bf4cd5b5b4d919c791e6f319aec3f9b10fee978b8505a4dd83d70594b3cb81039684cf8101b6000602910187ac9aab3dc2d1e524f4e4a313aaf1bd08e4f9b305a2fc8501e0fed701dbc8810188a2a72db68d2ce7f31ba0bb0cb1d5098ae90490c702bd9101a68f65e32e2ba50f8d43001c029101a001020000000f9d6fab098601dfd5d8cbd4afc165d5bfc5a6acef3d808cc39781a91ff9faafb0cff70ec38989f398d908dbb8d2dedbcf02f3e89bca9ec501e8c19ecfcfa901e6e1aceaf98301e198ee91c1b54dc0b4efefe34cf5e4a3d3812ec09fdcdcd51591c8cd879b0fc08ac9c9c70785edc4ad89049d8ec2ce9f029bb8af8ac10180eb89e1ef4da6d2d4a919e29bc6e319c9b3d0810ffefe869505aaaa82870599efa3d10399b2e7d101ac0007029101bbcd9b3e83e8f5259bf29313bfafcd08eea1a305a8c79501e2ed8701ddb0d10189b2d72de69d2ce7f31bbdab12ccf30994b90494f702bfe101a7bf3b00060291019d01001c0291018d0100060291019f6fad098601dff3898ae4b5ab65e2ecedd0c6e53d888e8ec9f7a31ffe93cad7bebd0ec4fda1f99cb308dccb94af918502f49986e585d701e8dfe3df91a301e6ffd4c6a3c101e1b6b8a1f9a74dcacbf585e14cfff1c28beb2ec6adc69d871594abfd81c90fc28f97b4ad0786e3ff80c3049dd5cc99f5029bddccbeab0180fbffede54db0e6a8a319e5cce2e119cce1caeb10818af5c705ab83d1ed059ac6dedb0399e8cadb028eb883ff0188cdc3c93e8bfbe725a0e3f113c1f7af08efb6a105a9a0c701e38aed01ddcddb0189c4dd2dec9f2ce7f31bc0f912def90995d30495bd02c08b01a7d565e32d2ba50f9f01ee001b028901108b020006028901b56fc3098666f5dfa9a0e3f73de09fcbfa88e120aca8f782febf0ed9fbaabbc59108e996e6a3dcd702f8b2a28bf49d01ebafdc89e6e101e9cd89b2f6eb01e3fbe7d6e08d4ebac9adf7cb4def8390fcf92f89c5cee1ad560007028901d8c1efcb8f0790fb8496c104a3e3b5daa7029ef78ff8b90182b692f0f74ea0bec3e11a8aea96cb19f1db91f9109898beed05b2ddbfcf05a288e8c9039eb88cc902958fd5a9018a92d9c33ee5cbcd25d6c6fb13de8ce508fc9d8b05b0f7ed01e5d2cf01e08dc9018b8b9f2eaeb52ce7f31be8d312def909a2f1049bbf02c3d901a9c701820006028901b501001c028901f3010006028901bb6fc90986679de7a29fb1d93df8a4ae92eacf20b8f4c8f7ca910edfd7f2cdd09f08ecceab94fcf902f9c4e3dca9d301ec8babb8accf01eaa880c4f6a501e4d4c68887e34ed98ebdb9c54e8daaeca7b72f9bef8ba2c3560007028201decfd98bc10793deb490ef04a5b8d2bda9029fe6e893f70182e8f594d94ebef9bfcf1a94fdeac519fbe582b7109ebf8d8305b4eaaf8105a48f99e7039fd9b5e74000060282018ac8bccd3efe84a325e59c9513e5e48b08ffdc8505b3848301e6ac8101e0e4e7018bc1b12ec0bb2ce7f31bf3bd12def909a6bf049d9102c4d701aa8965e32c2ba50fbb43001c028201ed01010000000fc36fd109863e98aadbdec2b720c9d9b69384a90ee7a8d2e5df8708f198b1d6d2d102fb8890c7c69b01ed85bff6b4b701eba19fb2a09d01e5caeec9e7ab4f81ead291bd4eb5dfe68adf2fb4a6b1a48b56000701fe01e6e290b6d90797b89eded704a7d4f8ec8102a0fbdde39f0183accdc4b14ee7c88fb71aa2c2dabd1a899ceddf10a6f2cacb05b7d0ee9905a6ed868f03a1b0c28f40000701fe019096853f9ecfeb25f8e38d13f083930984affd05b5e9cb01e7a39901e1d98f018c89c92ed8c32ce7f31c81f512def909aba7049fa902c5ff01aae165e32b2ba50fc342001c01fe01e5010100000fdf02000fc96fd7098620d6a58887cffb0eed859af7ea9508f4cff6c7f2f302fc9ad297fbd101ede18fa4faa501ebfc96c49fd701e6a3ccfb8f814fa0afe1d3b74ed487c1b59d2fc6cfede5a152000701fe01eceff9f78b079a9bced98504a9aa95cf8302a1ebb5fedd0183dfafe8934f86838ba51aacd6aeb71a93a6de9d10ad9998e105b9ddddcb05a8f3b7ad03a2d1ebad40000701fe01c5f98f3fb788c12687b8a713f7dab90987eef705b7f5e101e7fccb01e2b0ad018cbfdb2eeac92ce7f31c8cdf12def909aef504a0fb02c6fd01aba33b000601fe01c901001c01fe01de01000501fe01db02000fcd6fdb098620ded7bed5ad870ef0edcb83f1c908f6f4f9e8dddf02fcfca8cdc9f501ee9e99c3fe9901ecb8e5faf4d301e6dee19bfee54fb4ddebffb34ee8a1fea6f12fd2ebc0e6851fbd8ce3bd8d0ff0f995ccd7079c88c3fff904aab8a8e6af02a2b5f0e6b10184819bffff4f9aaab3991ab3b8e6b31a9a82d3f110b1b2f7c505bb90fd9705aaa2adc103a3bdb1c102979cc4db018be9e5eb3fc7aea526919be313fce9fd098a98f305b9a8c501e8b89701e2eac1018ce3e72ef6cd2ce7f31c93fb12def909b1a904a28702c7d101abcf65e32a2ba50fcd0ef30ec50eb70983038101e701a5694d372321150f0b07050301150fda010200000fd9021802028200050101013907110e150520071f011b02020216050fd302031500270101000100
      (by decide) ⟨954, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1847component_02Block10 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1847,1,true⟩,⟨1861,1,true⟩,⟨1901,1,false⟩],1903,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      23 2996 0x10c702000ef36efb098602a9befff894bc9d01da94cce0d3a3d16394fffdb1bedf3bbfe6b1d0f2b91f959da08bf2e70e95a4c8e2bfe908bffcabd4d9bf02ead48ec6f39501e2e4a3dba0b901e189f3dafdb301dcabd9b8abdb4bcc8bf3e0934b83a6c8ff912dadd3f8d3a514cef7ce8ecb0f8f9bfdc6b706efd2c4da99048fe4dcb68f0294baedaed17dd4f7c3df4bb2faf5b91990fea79318f8e4cc910fccc994e50599c386f7058bc2caff038fa89de101b5c0eacf01858db4cb3cc0a3c524a6c8c31381f59d08d2a9d30597e5e501dda1f701d8cdff0186b7d92ce7f32cd5ed1af1c50c9cab08fb970489b902b8ef01a3f101f30006029801f301001c029801c60100050f88010ef96f81098602aab6e7afd2beb701daecbaded68bd363bcf7e59bbfbd3bd7e1bcdda68b1fa1e3e8fa81d50e9afee9f1d29b08c3b2bfc497dd02ebe69596dd9f01e3bfce96f08b01e1e4c69dcab901dd84b7e9d3b14beac4dcfad94ba1c289ee932dbff684c9cf14d79eb0d0810f95a7ac98c506f2b4e5c5ab0491b9a3a9cd0295aa98ccd37e87c5aebd4bd1a9cf8b199b8defd91982eab5930fd2ed9e8f059bcf8a85058dc8fc9d0390c9868301b689f78d0185c382813cd8d2af24b597e91389c9b708d5e7990599f18f01ddfb8501d9a59d0186edeb2cf9f92cd5ed1afcaf0ca1a108fee5048b8b02b9ed01a4b301ef00050298010ef902001c029801bf0100060298018b6f93098602ad9e9dd68cc58501dcf484d8dec3d964b4df9cd9c1d73c9fd2de82c1811fc7b7c3c4ae9f0eac8dcd9f89b108cdd4fb92d2b702ef9ca9869bbd01e5d1cdc9df8101e3f4bde5b1cb01df8ed2fdcab34cc5ef98caab4bfc94ccbb992df6dca8accd14f092d894a30fa7c9b88eef06fadbc886e10496b6f884870297f89aa6d97f9faeeed74cacb5dc8119b9bcc9ab19a0fbf0990fe5d9ba8d05a1f393af0593dc8ff70394abbee901ac0007029801e3eaa33da1deed24e185db13a0c68508e09feb05a0938d01e086af01dbaaf7018890a12db08b2cd5ed1b9ced0cb0830989cf04908102bce701a5f93b00060298018b01001c029801a90100060cda018d6f95098602adc695bdf6c5e301dd91a9adb4e6af64c28794d297a13ca7d18cb1a7c71fcbcf86beb3990eae8182f9ba9708cee781e2bcc102efcd80cbbeeb01e5f086b2f9c701e492d9a6a0cd01dfac9d8e82a54cd08290fded4c869de28aef2dfce7d6fedb14f2f4f8ffb50fa9cd9cffc906fbd1d2ffe70496fde4fff102989da8dbaf7fb09e92a14cb6c5a4c719bcecb6ed19a4a8bdef0fe7e5bd9b05a2ccbf890594b3cb810394e18c9f01ac000602940186f5d9b53da9eebb24e5f5bd13a38ce308e1b4ad05a0ec9b01e0a48901dbc8810188a2a72db68d2cd5ed1ba0bb0cb1d5098ae90490c702bd9101a68f65e32e2ba50f8d43001c029401a701010000109502000f9d6fa5098601defbced2e6fbdf65acc6d497c3f13ce7c3ffa7dbf71fed8b9e8edae90ebd9cb0ccc0c708d7f7b6e18d9102f2d2bcf5d9db01e7e3ccfccdf701e684b5ad98dd01e198ee91c1b54da199d499fd4cd6e78f889f2eadc2cc8fcb158986ffd8c50fb9ebc48599078382aac897049bb4ccdec1029ac69c80df0180b798aef14d87c1e8f719d7eba2fd19bf8dab9f0ff8c5d68b05a8979cd90599efa3d103988df7cf01af000702940184d2c53deaebab258cf3cd13b7c2d308ead8bd05a6b58b01e291d901ddb0d10189b2d72de69d2cd5ed1bbdab12ccf30994b90494f702bfe101a7bf3b00060294019d01001c0294019401020000109302000f9f6fa7098601df98f3a7bd9eb565b9eecc9099bb3cefc2add6c2bd1ff1a2e188dfe30ebf8fe6a6f1ad08d989bdb0f79b02f38394bafd8901e88285e5e8bd01e6a2d0ee87df01e1b6b8a1f9a74dabaccccdbf4ce0f0a4d7f52eb3cdfae1d9158be9a0c3d70fbbefa8f5f30783f8b5c19d049bfbb9daab029aebaab5b50180c887d2bb4d91d1b1bd19db9b90bf19c2b9f8f50ffad1d99905a8f0c8b3059ac6dedb0398c3c585028eb883ff018896c1d73df2faf92591e3af13ba89b108ebecff05a78e9901e2afb301ddcddb0189c4dd2dec9f2cd5ed1bc0f912ccf30995d30495bd02c08b01a7d565e32d2ba50f9f01f8001b028c011092020005028c01fb02000fb56fbd098666cca5f3bfc6e93dc7b0abd9aabf209fa5c1c796a10ed485b5898a8f08e5d0869f868902f79ad7b5828301ead0f6eb8cbf01e8eeffb7ccf501e3fbe7d6e08d4e9afcf984954dcfd592c4a72ef6cafbe8f35a0007028c01d298fecdd1078e8badf4df04a286e8acb9029e83c8f8e7018281cfd9e94e80fccfbf1a80a9c59519e7a4cfa71091d5fbb305b0c7a99105a288e8c9039d9198d70294a087f70189db889d3ecca6d325c7b0e513d693bb08f8ced505aee2b301e4f69101e08dc9018b8b9f2eaeb52cd5ed1be8d312def909a2f1049bbf02c3d901a9c701820006028c01b501001c028c01fa010200000ff502000fbb6fc3098666f49ddba9c7c73ddfabb6e5de9120abec8ab5a58f0ed9dfd6989cc108e9869a8ec4a702f8acde84ec8d01ebaca1a6dc9101e9c9d1fa99fb01e4d4c68887e34eb9b5e29edb4dedf0d3b3a92f88ed87df9d600007028201d8a4ad9fdf0790edcedff104a3dbaf9ff7029ef2f496e90182b49dc4c74e9faba9911a8ab98ddb19f1aab8a91097fa84dd05b2d3ac9f05a48f99e7039eb280f940000702820190d5d33ee4d5bd25d6808b13dde7d508fc8c9b05b0eddd01e5cf9f01e0e4e7018bc1b12ec0bb2cd5ed1bf3bd12def909a6bf049d9102c4d701aa8965e32c2ba50fbb42001c028201f401020000000fc36fcb09863dffa4f0a0f8a920bcca969db8f70ee1adad81dfd908edceb4cdeccf02f9efbc99f9c501eca684cbc6a901eac2bffdd68301e5caeec9e7ab4ee281c3ece34e9695a9f2812fa19ac2a7d5560007028201e0b3c0e2c70794c5fac48904a5f6e38f9f02a087ade9c10182f7dad2ef4ec7e9cba91a97f8c3e319fedcef8110a0aa919505b5b8db8705a6ed868f03a088b6d14000060282018ad8929b3f8593f525e9bf9313e882cd0980dea305b3d29501e6c68701e1d98f018c89c92ed8c32cd5ed1c81f512def909aba7049fa902c5ff01aae13c0006028201c301001c028201eb010006028201c96fd109863e979ffbadabfb20c990df8bc7e50ee787ce90f28b08f184c8bdaaed02fb81c2e9e3cf01ed81af8795fb01eb9d92c0a38901e6a3ccfb8f814f80baad87a94eb4b0eae1832fb3bcce9dff4f000701fb01e6beefb4d50797a89baf9b04a7cbaa82dd02a0f6d987c30183aaa8bdcd4ee698a4fb1aa2888ca91a88e2d88310a6ce9abf05b7c4de9505a8f3b7ad03a1a99ef340000701fb018ddfd13f9dc2df25f88eb913efd6e709849be905b5ddbf01e79f9501e2b0ad018cbfdb2eeac92cd5ed1c8cdf12def909aef504a0fb02c6fd01aba365e32b2ba50fc942001c01fb01e501000601fb01cd6fd5098620d1bfe4ffd1d90eeaeeb9c5d3d708f3a8d5dcff8102fbe2f1f4aaab01edbea0d9cb8701ebd9c9c2818d01e6dee19bfee54f94e09deead4ec8c39680af2fbfd3abc29b48000701fb01eac6b99689079994b1a1a704a8d983fab102a1c0f5f0ef0183cc8784e14efab7b6871aa8e7e7ad1a8fbbf3af10aae6a0db05b8f7b5c905aaa2adc103a294b9df40000701fb01b1bdf53fade1fb2681edfd13f4e4a30986c4ed05b78fdb01e7dac901e2eac1018ce3e72ef6cd2cd5ed1c93fb1392c109b1a904a28702c7d101abcf3b000601fb01cd01001c01fb01e101000501fb010fcf6fd7098620d5d7a7f9d6d30eece1efa084bd08f4badcace98b02fc93c9b9cdd901eddcd9c2e5cd01ebf7e582f08f01e6fcabacb6d74f9ef396a1ef4ed2ccabd0852fc5deda94a91fb0b693a5930fecca9e86e3079a8abc9aad04a99ff0f69b02a1e684a5c50183dcf6a8ab4f84c6fecd1aac97d4ef1a92e8c18510acf2a3e905b9d0e1a305aaf9e8cb03a2ca87950296ac8b85018bc3ad873fb5f1c92686dddf13f7ab810987d9af05b7e8e901e7f8a301e387cb018cf5ed2efccf2cd5ed1c97c91392c109b2c304a2cd02c7fb01abe565e32a2ba50fcf0eed0ec50eb70983038101e701a5694d372321150f0b07050301150fdf010101f8002b0101000100
      (by decide) ⟨951, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1847component_02Block11 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1847,1,true⟩,⟨1861,1,true⟩,⟨1889,1,false⟩],1891,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      27 3515 0xeed6ee9098602a6d7c9d1dab5cf01d88d82e6caebcb629d98c5f3bcc53af7f590abd7c31eefc9c5c1c69d0e8495e5b588d308b5d9f0869ee502e79dfad7b4f701e0d2a4a8b1c301def9fc9396a101dbd2fb8784854af0e1b890c14aa8d486b28b2cf6edd4f0a714b683a6caa90efcf9f1d08d06e7abe298e3048ae787dbd50291ecebd4cb7cbd8e83c54ad7eee8c318f2cfcdc118dad3918b0fb9dcf8e705939efdcd0589bc99e1038bc5e4fb01b3e5c5950183eccca93bf7978723fadad112eaf8cf08c7f1810591c3e701db96cd01d7f6e1018681c72cd5ed2cb1e11ae6db0c97b508f7c90487e702b7f101a3af01f00006029801ed01001c029801dd01000508e6010ef36eef098602a7ced0a29ce9d101d8e4a9e5f380d562c4f08bb4a39b3b8fdced9faedd1efc85fca2dbc30e89ebb8bea9cd08b98da1f298fb02e8af8ba688a901e1ad84fe94dd01dfd485b6febf01dcabd9b8abdb4b8f81d4dc9f4ac6d792aa952d8980ffd0f914bea3aeb0b70f8380aac5d306ea8be4e5bd048cbaa2f08b0292dbbcf7d57cefb2fc9b4af684fddd18fcd6ff9f18e4d0eb950fbffbf8b90595a9a893058bc2caff038ce5cba501b4ae96cb0184a1eeb73c8fb29924899e8f12f2c6d108cbabdf0593cdb901dbef9301d8cdff0186b7d92ce7f32cb1e11af1c50c9cab08fb970489b902b8ef01a3f101ef0006029b01f301001c029b01d50100050aee01cf02000ef96ef5098602a8c5d6f2df9dd301d9bbd0e59b95df62ecc7d0f589f13ba7c4ca9385f71f88c2b383f0e90e8fc18bc7cac708bcc0d3de939102e9c09bf4dbdb01e287e5d3f7f701e0ae8edae6dd01dd84b7e9d3b14bada1f1a7fd4ae4da9ea29f2d9b94aab1cb14c6c3b696c50f8986e3bb9906ecebe7b297048e8dbe84c10293ca8e9adf7da1d7f4f14b949b92f71986deb0fd18eecec59f0fc69af88b0597b3d2d9058dc8fc9d038e85b1cf01b4f6e8810184d790c53ca7cdab2497e1cd12fa94d308cee6bd0595d78b01dcc7d901d9a59d0186edeb2cf9f92cb1e11afcaf0ca1a108fee5048b8b02b9ed01a4b301f20005029b010ef902001c029b01ce0100050ae701b902000f8b6f87098602abaaeae4a6b9d901dbc1c5e393d4fd63e3cea1b7bdf33beefbe0ee8bc51fadf7d7a7b0db0ea0c284e3adb508c6dae9a281d302ecf3cde0d5f101e49887d5a1c501e2bcaac69fb701df8ed2fdcab34c8882c78b974bbee3c28abd2dd1ceaad3c114dfa3cdc8ef0f9b9a8e9beb06f58bef98a50493878fc1e30296968283fd7eb8c6def34beeddd2c519a4f4c697198cc7d3bd0fd8f7f781059dd2d2ab0593dc8ff70391e4e4cd01b6d0dca30185f6f6ef3cf09ee124c3ac871390fed908d996d7059bf48101ded1ab01dbaaf7018890a12db08b2cb1e11b9ced0cb0830989cf04908102bce701a5f901f200060298018b01001c029801b80100060ad8018d6f89098602abd2c2a9e7a0af01dbded2e2f6b1ab63f0ebb8cd8ae53bf6f3d594d3a31fb28be9c7e2bd0ea2b3f5e6b8b308c7ebf9f0d58502eda3fdfaf1d701e4b6a7f1eda301e2daadd297c101dfac9d8e82a54c928da5f9e14bc8e4c687eb2dd7d4e3c98714e283d095c90f9d9ca198ad06f6819adcc30493cdc39df50296baf2baab7ec9a8b1e54bf8e584a319a8a1d6e1198ff1c6eb0fdb82a1c7059eabb5ed0594b3cb8103929a86db01b6e8f7b5018688d7c93cf8a7e724c897f11393c3af08daaaa1059cccc701deeeed01dbc8810188a2a72db68d2cb1e11ba0bb0cb1d5098ae90490c702bd9101a68f65e32e2ba50f8d01f5001c029001b50100060290019d6f99098601ddc7bae18c949b64dad4f1f9f1f53cb6b2f7c991931fd3acfbcaf0cd0eb1c2fdff90a308d0f4fee5f09502f0a6ffccd08701e6a8a9d6cb9301e4cac6b1d89101e198ee91c1b54ce2e39ceeb14c98ece5f2db2e8888aaf5b714f883e4fb990fadadb8fcbd06fdabf6feb3049880e0ff850298e1f5ed9b7fcfb5c8f54cc9a0929319c38adbb119aac0e1db0febd4f5f705a3f1d1fd0599efa3d10395c497cb01a4000702900196dd993db8f09724eef6c113a7e8df08e3c6f105a290f701e0dafd01ddb0d10189b2d72de69d2cb1e11bbdab12ccf30994b90494f702bfe101a7bf3b00060290019d01001c029001a301000608b9019f6f9b098601dde4c7e0eef0c964e7f2898fbee73cbeaaebefd8f11fd7c18deba2af0eb3b4ef829ba108d2868fb4c3c702f0d7afe6ebed01e6c6c9f396f101e4e8c9bdd09b01e1b6b8a1f9a74cecedfbdcfb4ca2ede9f0892e8e8ee3eafd14fae3e7c7f30fafafcbf8ff06fea1a2c2d10498c794db97029986e6a3c97fe0979be74cd3a7c3f119c6b7ebfb19adead5890feddfa0bd05a4cab5bf059ac6dedb0395f9b9d9028eb883ff0187a8bdf33dc0f99d24f3e2ab13aaadb508e4dabb05a2e9bd01e0f8bf01ddcddb0189c4dd2dec9f2cb1e11bc0f912ccf30995d30495bd02c08b01a7d501e600060294019f01001c029401a101010000108902000fb56fb1098601e0a4d6deace8c365f9b387fd8ccd3d95d1eb97edfb20859ed6cfc5e50ec899caa4948b08dec2c695d8ed02f4ebc2879dcf01e993acadd7fb01e7b2ebc0f98901e3fbe7d6e08d4ddbe48f9da94d90f995d3832ed0d5d5f7ff680007028c01c5c79cd2d50788ac81b19b049ecdcdd0dd029c9cbaf9c3018198c9abcd4dc1f8e6fb19eba8a2a919d2b7ca831084d0f4bf05ac9afc9505a288e8c9039ac3b0f30292c0ed930188ebe5d13e99dcdf25a984b913c6a0e708f1b1e905aab7bf01e3bd9501e08dc9018b8b9f2eaeb52cb1e11be8d312def909a2f1049bbf02c3d901a9c765e32d2ba50fb50189001c028c018801020000108302000fbb6fb7098666a18acdbdf3a33dadb9c88bc5952091db8db0db8b0ecdef9dadb58508e1f5f881d38302f5fcd2d5f18101e9ee8d83bb9501e88cf4e4e1a701e4d4c68887e34dfa84abe9874daefca1cb8d2ee2e980d8d1600007028901cbcdd5c89b078b8c83fdf504a0a0e8e593029d8b8c9ccd0181caeea4a34de08efc9519f5afd48719dcb5a48d108aeff49105aea5a6db05a48f99e7039be3979d400007028901a187df3eb1f7f125b7c7f713cdeee908f4ecc705acc19101e495db01e0e4e7018bc1b12ec0bb2cb1e11bf3bd12def909a6bf049d9102c4d701aa893b0006028901bb01001b028901108201020000000fc36fbf098666d5ffaa94a6eb3dcd9999a5e48d20a2abd6b2a2930ed5b6e1b9e0fd08e6bababca0cb02f7be93bee09901eae78df5ea8d01e9858194c1cf01e5caeec9e7ab4ea2afa7a3af4dd780b1c0c52efb82e4aee95e0007028901d3d6a1baa3078ee1b28eed04a2bab7d5db029e9ecdf68501828df4efeb4e88acc38d1a82e496af19e9dcf1c51093999ea905b188b4e305a6ed868f039db89fd540000602890189e88ac73ed29c8925caf79f13d881c108f9baef05afa3a901e58be301e1d98f018c89c92ed8c32cb1e11c81f513838509aba7049fa902c5ff01aae13c0006028901c301001c028901f9010006028901c96fc5098666fdd6efd58dc13de580f699bba720aee88d93b7b90edb8cb4c381f708e9edeca89ae102f8cfa48db3cb01ebc1eecbcda701e9df8ab8a9ed01e6a3ccfb8f814ec0cfc3ef8d4df583bdb8cf2f8d968f8fbb560007028201d9dcdaafe90791c1b4dbc704a48dd2ea91029f8d9f998f0182c099e8c14ea6c2d8a71a8cebc88d19f3dacbcf1099b89dfb05b392dfa905a8f3b7ad039ed885ff4000070282019dacd53eeab79b25d9badd13dfcfc308fcf5cd05b1acfb01e5e4a901e2b0ad018cbfdb2eeac92cb1e11c8cdf13838509aef504a0fb02c6fd01aba365e32c2ba50fc942001c028201f3010006028201cd6fc909863df4f0dee6cae320b790b1d49afd0edef096c997f308ec908dc5c1c502f9b084c1eb9701ebfeaf84e4e301ea9b90d09a8101e6dee19bfee54ed4e581cca14e8985c5b3ab2f99a380fac74f0007028201dde180a8ed0793ac8be48304a59abaa2b5029fd78085eb0182e1dd8ea54ebad1bbe31a93c5e9a119faaeb2ab109dccf38705b4c4a6ad05aaa2adc1039fc2ca9b400007028201c0ee893efac9a725e392b113e4d8ef08ff9ce105b2de8701e69fad01e2eac1018ce3e72ef6cd2cb1e11c93fb13838509b1a904a28702c7d101abcf3b0006028201cd01001c028201ef010006028201cf6fcb09863dfce8d38d92c120bba4c3f4ccdf0ee0e287cca2f108eda19e9494f702f9e0b4dc86fd01ec9ccfa1b0c101eab993dc928b01e6fcabacb6d74edeefe0baeb4e9386c9b0d92f9fa9b9f08d4f000701fb01dfe393a5af0794a1b7a8a104a5e0edfec7029ffbf0bc990182f2bee1974ec4d8edc11a96f2f9eb19fdd8a5d9109fd79dcd05b59d89ef05aaf9e8cb039ff7eca940000701fb01d2cee33f82d2ad25e7fe9b13e79dc50980b0ab05b3b6cd01e6bcef01e387cb018cf5ed2efccf2cb1e11c97c913838509b2c304a2cd02c7fb01abe565e32b2ba50fcf42001c01fb01ed01000501fb010fd36fcf098620c3cce8b5b0a30ee4c5e9d2b8ed08efc3bfb1bbdb02fac19590bec901ecd98fdac7fd01eaf599f4829f01e7b7bfcda6bb4ef3859e97ff4ea788d1abb52fabb6abdb991f9788f2f59f0fe3e7b99eb307968c8eb0dd04a6edd5b6eb02a0c5d1a8f50183948286fb4ed8e7d0fd1a9dcd9aff1a84ac8cb510a3ebf2d905b6ced0f305aca8dedf03a0e2b0c50294cb97d9018af690973f92e4b925f1d5ef13eca6f10982d7bf05b4e7d901e6f7f301e3c1df018d99f92f88d32cb1e11c9ee513838509b4f704a3d902c8cf01ac9165e32a2ba50fd30ee10ec50eb70983038101e701a5694d372321150f0b07050301150fe9010101f800330101000100
      (by decide) ⟨945, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1847component_02Block12 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1847,1,true⟩,⟨1861,1,true⟩,⟨1879,1,false⟩],1881,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      31 4080 0xee16ed309860580e6dbbba6daf302a3a386d591cc9d01d5ccf3e98cf3d1618bd7c785eedf3aa0ce9183c2b91ec1ebfcdda2e70defb18a938fe908a99db9a589bf02e389e8b7839501de85c1edf0b901dcafda8fedb301daa1bea4b4d94a81eba4d09349bac8dacf912cb4a6e2e3a51497e389fecb0ee6e2a0f6b706dda183aa990484e0cee68f028ed796fed17b84dbf3df49e99dc5b918cddf979318b6869c910fa2eba4e5058bceb6f70585afb7a50386fbede101b1db9acf0182a9a4cb3b9eb3c523c5b8c312cf859d08bb99d30589f5e501d8d1f701d6c8a5018595a32cb1e12c93d71ad1870c8dc908f0ad0484c302b5f501a2ab01f8000602a301e101001c02a301f90100050fb701eb02000eed6edf09860584efe2bdd2bad702a58ff2cac8b1f901d6facbbf9bbe9d61dad0ee9890d33acffda8c1d6e51edad3f6dfadbb0dfad4d8f194d508afffcef78cb302e5aac4fd849101dfba889aace501dde2f2ceeb9701dbd2fb8784854abe82de8ef749f6a69aa3dd2cd8b4ebd5e114a89882b2cf0ef2e6f99ccb06e2ddabbbc5048884e6f0c30290b3a3cd9d7be8e1d1d34aa5a0fde518e1e0a9f718c9f48cdd0fafa0e9a1058fe0a38b0589bc99e10389b9e1ed01b2ebdb83018393a0cf3bcec98123e2abe712de96f908c28ab7058e86a101da828b01d7f6e1018681c72cd5ed2c93d71ae6db0c97b508f7c90487e702b7f101a3af65812f2ba50eed0281001c029b01ea010005029b01e302000ef36ee5098602a686a8c5a3e4e701d7d1b7aaa2e3c362828dc1e1a1cd3ae7d4f4a0e0fb1ee787f3e0b2e50e80a6c0a0978b08b3b0d9e08ded02e6baf3a084cf01e094abb0cafb01debcbeeeaa8901dcabd9b8abdb4adc8ebaeea94a9494fa8e832ceabbf08eff14b0b2beccd10ef8e9a5afd506e5bbbfc49b0489d6f2f5dd0291a1a9f4c37c9ae4c0cd4ac3a2d9fb18ebe0f3a918d3eb85830fb5bbcbbf0591e99995058bc2caff038ad8dbf301b3b3fb9d0183c89ed13be6d3df23f0e5b912e5dfe708c5c2e905908ebf01dada9501d8cdff0186b7d92ce7f32c93d71af1c50c9cab08fb970489b902b8ef01a3f165812e2ba50ef301f9001c029b01e2010005029b01db02000ef96eeb098602a6fcdebfff97d501d8a8a395aa88e962a9ca95aab2c73affacbfffeb911ef3bbf0e1b88f0e85f8a7cf99c108b6e1e4c98fa702e7cba1c3858d01e0eecec6e99101df968b8de8fb01dd84b7e9d3b14afa9a97cddb4ab283d9f8a92cfcc2f4c89d14b8ccfae6d30efeebd1c2df06e899d3ccf1048ba8fefaf702928fb09be97ccce7afc74ae1a4b69118f5e1bcdb18dde1fda90fbbd6addd0593f28f9f058dc8fc9d038bf7d5f901b3fc9bb70183fd9cd33bfedebd23ff9f8b12eda8d508c8fb9b059296dd01dbb29f01d9a59d0186edeb2cf9f92c93d71afcaf0ca1a108fee5048b8b02b9ed01a4b301f20005029b010ef902001c029b01da010005029b01c502000f8b6efd098602a9e080b091b09f01daace6d6bff8db63a0809085e5b53bc6b3a39d89d31f98d7e7e4c88d0e96eddddca0e308c0f5858493d502eafcacac86c701e2fdb889c3d301e1a2efeca5d101df8ed2fdcab34bd4bdadebf14b8bcff9b79b2db2d881f3f714d19cafb4d90f90f2d5fbfd06f0b48fe6f304909fa38ac50294d9c391db7de2effcb54bbba9cad31993e398f118fbc6e69b0fcea6d4b7059a8cf1bd0593dc8ff7038fd4c48b01b5d4fc8501859c96d93cc6fed724aacc811384839f08d3a4b10598afb701ddbabd01dbaaf7018890a12db08b2c93d71b9ced0cb0830989cf04908102bce701a5f901f20006029b018b01001c029b01c401000508d701c302000f8d6eff098602aa87bd83dac19901dac9dffa97dabd63ad94abf3c0b33bcea5e7928d851f9ce991ba9f9b0e98deaaebf6f508c285b3a7949302ebacbbe2b1b101e39bc3e6a38501e1c0decc8ff701dfac9d8e82a54bdec1a28bd74b95ca99affd2db8daae878114d3fac3bdaf0f92f3ba82ab06f1a8ebe9e50490e5a78ca30294fe9ac9bd7df3c6a1b34bc5aa948519978e86d718feeeb8fd0fd0afcac1059ae598eb0594b3cb81039089c28d01b5ed86e30185adebaf3ccf82a124afb4c71386c69908d4b797059987c101ddd7eb01dbc8810188a2a72db68d2c93d71ba0bb0cb1d5098ae90490c702bd9101a68f01f200060298018d01001c029801c201000608d0019d6f8f098602acc3a2a0a3c8e901dcb1aa97d5e8cd6496b68ae198a33c8dba86baa8951fbdf3dee7d88b0ea7e393e9a88508cb88a5bf988302eeadb795888101e58ca1cc9e9501e3afd4cae2a701e198ee91c1b54caee0c48a874be59c98f68d2de8ed8f9fd114e9ebe482df0fa2f9dab59b06f8cecc80f5049595c79a930297a3d687cd7ef8f8c9a34c95aedf9519b1e4f5871999abcf8d0fe0f6fb9105a0a7d3db0599efa3d10393b1b29d01ac0007029001bb90df3d8f9ef124d5f8f7139adde908ddcdc7059ec89101dfc2db01ddb0d10189b2d72de69d2c93d71bbdab12ccf30994b90494f702bfe101a7bf65e32e2ba50f9d42001c029001af01000608c1019f6f91098601dccea3bbadcaaf64a3caa6cef3a13c95accaafabc71fc28588bdaf990ea9d3e0f8fe9708cc98d3e298c102eeddc6cbb2eb01e5aaada8fdc701e3cdc3aacccd01e1b6b8a1f9a74cb8e4b8a9ed4bef96b8eeef2deeefbbb2db14ecc9f88bb50fa4fabebbc906f9c3a883e70495dbcb9bf10297c8adbfaf7f89ceeea14c9fafa8c719b58fe2ed199cd3a1ef0fe2fff19b05a0fffb89059ac6dedb0393e6b09f028eb883ff0186cce5b53d97a2bb24dae1bd139da0e308dee0ad059fa09b01dfe08901ddcddb0189c4dd2dec9f2c93d71bc0f912ccf30995d30495bd02c08b01a7d501e600060294019f01001c029401ad01010000109502000fb56fa7098601df8cd9c3f2fde565b4a8d985dc8b3cec98b5b6d0ed1fefc3d2ebedb30ebeaab1a5b1dd08d8ccd0e39deb02f2eef0a189f901e7f5aea596ed01e69685c8ddef01e3fbe7d6e08d4da78fb787cf4cdcd7989fa52eb189a184c9680007029401bb838b81c30783c79ca3cd049bddf7aefb029adbefa4e50180c184858b4d8db5cfed19d9e79acf19c187b0a50ff9e2848905a8cbac8305a288e8c90398ad9ab5029186ec9501888f88e73defc9e9258fdfbf13b981a108ebaf8f05a6e98901e2a38301e08dc9018b8b9f2eaeb52c93d71be8d312f69309a2f1049bbf02c3d901a9c701820006029401b501001c0294019401020000108f02000fbb6fad098601dfe3c5aefaa38b65dbe5acceed853d83f08195db831ffbf7cfecf2dd0ec3fc98d4b49308dbfddbcc9fa502f3ff9ec48ab701e8cfd1bbb58301e6efd1e89ce101e4d4c68887e34dc59b93e7814cfac5f889cb2ec390a5bde7680007028901c185b794cd0786a5b0aca3049db083b495029bc9f5cc8b0180f386f4854dabb7ac8319e3e7e48119cafea8cb0ffffce6a705aad4a28d05a48f99e70399cc94bb40000602890188c486e93e87d4c7259e999113c0ca8f08eee7c105a8f1a701e2fb8d01e0e4e7018bc1b12ec0bb2c93d71bf3bd12f69309a6bf049d9102c4d701aa8965e32d2ba50fbb43001c0289018e0100050cad010fc36fb509866690b69c85d8fd3da3ba90e9e8cb208cbcf6c3cf950ecbbecd938cdb08e0bf94d8a19d02f5bfdc9db5df01e9c880aeb2cb01e7e78ce7c5f901e5caeec9e7ab4dedaae4e6994da2aef7ecd32edb99d68a8f570007028901c988c7ae850789f8a0b7eb049fc893bb8d029cdcd3ab930181b5e087fd4dd3b9d1cb19f1939b9919d89cf3d31088a0becf05adb5bfc505a6ed868f039ba08cc34000070289018ad9c13ea7e2ef25b1bba913cad5f708f3b2d905abd1cf01e3f0c501e1d98f018c89c92ed8c32c93d71c81f512f69309aba7049fa902c5ff01aae13b0006028901c301001b028901108501010000000fc96fbb098666b7f2efcee9f73dbb91dcc8f2e12098f0f3c4d4bf0ed190b4c28f9108e3f09fc1a2d702f6d08ac0b69d01eaa2a3c4d0e101e8c0d98784eb01e6a3ccfb8f814e8bb6c1c5cb4dc09dd7d6f92eeda0dac3ad5e0007028c01cf8af3c18f078cd6b4c0c104a19a9fc0a7029dcad9d2b90181e7e2f6f74df1bbade119fb93e4cb19e293ebf9108ebba0ed05afbeb5cf05a8f3b7ad039cbf86c9400007028c01bfd7c33ebfedcd25bff4fb13d29ee508f6eb8b05add9ed01e4c8cf01e2b0ad018cbfdb2eeac92c93d71c8cdf12f69309aef504a0fb02c6fd01aba33b0006028c01c901001c028c01ff010100000ffb02000fcd6fbf098666d29ba7aa9ff33dcaf6e4b2f9c520a193c6f082db0ed4f1cee1bbb508e690fc87a3d302f7b0a9ad8bf101eadebafe8fc501e8fcb6c6d9b701e6dee19bfee54e9fbeaa85974dd49297c8bd2ef9a5b2e9c1600007028c01d38cbbcdeb078ebfecc6a504a2a6a7c3e3029e9488c1fd0182898fc0f34e85bcc0c51a81e9c09719e8e391bd1092cd8d8105b0ef84ab05aaa2adc1039da982cd400007028c01e380ef3ecff4e125c9c68713d7a4d908f990d705af8a8101e583ab01e2eac1018ce3e72ef6cd2c93d71c93fb12f69309b1a904a28702c7d101abcf3b0006028c01cd01001c028c01fa010005028c01f902000fcf6fc1098666dfafc397faf13dd2e9a8a7fcf720a5a4f0c5d9e90ed6e29bf191c708e7a1aaaaa49102f7e0b8e3b6db01eafcc6daeef701e99aa5a6c3dd01e6fcabacb6d74ea9c29ea4fd4dde8cb7c19f2effa7defccb5a0007028501d58d9fd499078fb4c8c99704a2ecabc5c1029eb8dff9df018299e5e5f14e8fbd89f71a8594adfd19ec8ae49f1094d6838b05b1c7abd905aaf9e8cb039dde80cf40000602850189f4d5c53ed7f8ab25ceaecd13d9e7d308faa3bd05afe28b01e5a0d901e387cb018cf5ed2efccf2c93d71c97c912f69309b2c304a2cd02c7fb01abe565e32c2ba50fcf43001c028501f8010005028501f502000fd36fc509863de2ceb09283db20adc7c3f188850edac3b690bdeb08e9c286f0a58d02f8c0d7d08caf01ebb8de94addb01e9d682e698a901e7b7bfcda6bb4ebdca86e4c94df280f7b2e32f8bacb7a2df53000701fe01d98ee7e0f507919e80cefb04a3f8b3c8fd029f828ee9a30182bb92afed4ea3be9cdb1a8bea89c919f2da89e31098e7ef9f05b2f7fab505aca8dedf039ec7fcd340000701fe0197fef13ee7ffbf25d7ffd913deedc708fcc98905b1929f01e5dbb501e3c1df018d99f92f88d32c93d71c9ee512f69309b4f704a3d902c8cf01ac9165e32b2ba50fd342001c01fe01f4010200000fed02000fdb6fcd098620be8ceac7e4bd0ee285eacf96b308ee83bffca78502fa8195a9b7d701ecb18d87aba301eacdbde5c1c101e8ade88f86834ee5d9d7e3e14e99e9f795eb2fa3b5e7ef871f81f8c2cda90fe191f7faad0794f0f0dac304a690c3cff502a094ecc8ab0182fdebc3e54ecbc0c2a31a9995c0e119fff8d4eb10a18bc7c705b5d997ed05af86cb8703a09bf4db02938fe29f018aded1c93f888de725eba1f113e8f9af098194a105b3f2c701e6d0ed01e4b687018de2912fa0db2c93d71cad9d12f69309b9df04a5f102c9f701ace965e32a2ba50fdb0ed70ec50eb70983038101e701a5694d372321150f0b07050301150fec01020281003b0101000100
      (by decide) ⟨940, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1847component_02Block13 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1847,1,true⟩,⟨1861,1,true⟩,⟨1877,1,false⟩],1879,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      32 4342 0xed76ec7098604fcddd4b8fafb8f02a1b69adfdae6c101d49f9c92fea98560bcde9ff3cceb39f19ef9c5ae8d1ea98482db98930de48dbbb58afd08a2bba3d386cb02e0e98bf1829901dcd0fbc1b48d01dafcc1d0efcf01d98dcbd29d9f49c5d3eb91af48feeb9afac52c9098d9f0e91487ae91cac70edaddc8d0a306d7e4db98ed0481bcb6dbdb028cfb8ab0857aa0d695eb49ad9a8d8d18b9de84af18a298abc50f96b5e0a90587bccae30581fa8ff30384bdf9d501b0cada9b0181bfa8c73aee9e8923a8c59f12bff3c108b4a8ef0585e5a901d7a1e301d5b6f30184bb852c93d72c8dd51abf810c85af08eaab0481e502b4a301a1bd01f8000602a301d701001b02a30111890200050b8e01fd02000ee16ed1098605808fb4bbfec5e902a2fbaf8fd0e5c701d5afe6e9aa97a360febaaff0a1ed3a98d69cdcfadb1ebdd7eabcf1850dedbf999084eb08a88ca8d6b68d02e2d9b89ce7af01dde7a1d1a4db01dc91d783f5a901daa1bea4b4d949f7e0c5e1c949b0c7d6d1e32caea0a9eddf14958387b1f10ee4e08df9f506dcabd7e5fb04849a9b89fd028eb2a6c8a37af3faa0ed49df9693db18cab286c918b2dca8e30fa0e0fa9f058af5d3b50585afb7a50386c6cbd301b1c2ffbd018297c3f13b96aabf23c0ccd912ccc0c708ba868905899d9f01d8b4b501d6c8a5018595a32cb1e12c8dd51ad1870c8dc908f0ad0484c302b5f501a2ab01fa000602a301e101001c02a301fc0100050b8601ed02000eed6edd0986058497f4bfcfd2d502a4e7fae2deb19b01d6dda6eac59bc761cda8f69fbb893ac7fefa92f09f1ed6bcb3e5a8c10df8e1a396e3ef08aeedc8a7a2a902e4f9edb7e0e301df9bcfb1929f01ddc4d78dfc9501dbd2fb8784854ab3efe5dbb549ec9d84d4872cd2a9bd83d314a5b5e1c7bd0ef0e394abf106e1e7a0c2bf0487bdf9f4d902908e9598c77bd7f2ae894a9b91b59f18deb0bcb518c6c7bf870fad94e693058f86f7b10589bc99e103898494b701b2d3ac99018381b1bd3bc6b9b323ddbc8512dbd09b08c0f5f5058dad9301d9e4b101d7f6e1018681c72cd5ed2c8dd51ae6db0c97b508f7c90487e702b7f101a3af65812f2ba50eed0281001c029801ec0100050afe010ef36ee3098602a5dea0cca5978501d7b486eb92ddd961f4e099b787d73adfd3a8edeb811ee2eed8b9c49f0dfeb2a89a93b108b29e988fd8b702e68a88859dbd01dff5e6a1898101de9e9792ffcb01dcabd9b8abdb4ad1f7b5d8ab4a8a87dbd5992ce4ae86cecd14adcf8ed2a30ef6e4d7c4ef06e4c584f0e104898fe9aa870290fc8cc0d97c89eeb4d74ab98f868118e8afd7ab18d0bd8a990fb3aedc8d05918fc9af058bc2caff038aa2f8e901b39bc2c70183b6a8a33bdec0ed23ebf3db12e3988508c4adeb058fb58d01dabcaf01d8cdff0186b7d92ce7f32c8dd51af1c50c9cab08fb970489b902b8ef01a3f165812e2ba50ef301f6001c029801e50100050298010ef96ee9098602a6d4c6b5ebfcef01d88ae6ebe09feb629c97bcced4a53af7a7d7c8e5e31eefa0fd8ddffd0e8483ad9dc2f308b5cee7f88ec502e79aa2d2da9701e0cffd90ffe301def7d798838101dd84b7e9d3b14aefff85d5a14aa7f2b2d6ab2cf6b2d099c714b5e8bbdd890efce69added06e7a2e99f83048ae1d8dfb50291ea83e8eb7cbbeabba54ad78cd6e318f2aef2a118dab2d5ab0fb9c8d2870593989bad058dc8fc9d038bc1dd9b01b3e3d8f50183eb9f893bf6c8a723faabb112eadfef08c7e5e10591bd8701db94ad01d9a59d0186edeb2cf9f92c8dd51afcaf0ca1a108fee5048b8b02b9ed01a4b301ef00050298010ef902001c029801dd01000608e6018b6efb098602a9b7b7f2c0aead01da8f86edc8e6a16392bda695ba8f3bbea4e3d9d6891f94b7eb8ab3970e94f6bca7d1b908bfe0d7b1b0ef02eacaf2bb90a501e2dec1e0e48901e18497a78da301df8ed2fdcab34bca95f5cc834b81b2b7d9e12dacc0acfab514ceb4c2fdbb0f8eeae4a8e706efbc96a9e9048fd7a6ffbf0294b3e9e1a17dd1decf8f4bb185c9891990acc38318f893b6e10fcc96b3f50599b291a70593dc8ff7038f9e8ab101b5bc9bff01858a83bb3cbeded524a5d2b31381b7ad08d28dc30597d4f501dd9ca701dbaaf7018890a12db08b2c8dd51b9ced0cb0830989cf04908102bce701a5f901ee0006029b018b01001c029b01c701000508df01c502000f8d6efd098602a9deef95d7fafb01daabfc98b7fca7639fcfdcc7fea93bc6969df7feff1f98c8ccd191e10e96e6e8d3b6cf08c0f0f1feedc902eafafbaaa4c301e2fcc9b0e0ff01e1a281fe8eb501dfac9d8e82a54bd498baf5d54b8babaa84e72db2c1f093b314d192a7abdd0f90eba5b19106f0b0e2b99f04909da1bbf90294d8bc99a77de2b2d1a94bbb84e3ff1993d6f6d518fbbacfe70fce9f85f3059a8aacd10594b3cb81038fd3819701b5d4a3b901859bd5dd3cc6e19324aabaa51383f9fb08d3a0950598acf301ddb9d101dbc8810188a2a72db68d2c8dd51ba0bb0cb1d5098ae90490c702bd9101a68f01f20006029b018d01001c029b01c40102000010b302000f9d6f8d098602ac9aa9af94dfeb01dc93a6efb1acd76488e38fdc9ff93c85a1efeac6af1fb9ced98786b10ea5e9cbb1dfff08c9f2c6ead39902edfbc2a3c6b301e4ed86b0c8af01e390d7b697c501e198ee91c1b54ca4ace5c2e54bdaf2bcdd972de2ce89dba314e780ca9ded0fa0efadf3e106f7d5c3b4cf0494ccf59fc90296fdcfd9d77ee7d2e2f94c8afebbaf19aeaa93e51995f498970fdee495e3059fcc87a10599efa3d10392fab7c701b60007029801a8e7ed3d86f58324d0f9b513988eeb08dcb5a5059dece301dfa4a101ddb0d10189b2d72de69d2c8dd51bbdab12ccf30994b90494f702bfe101a7bf3b00060298019d01001c029801b201000606bd019f6f8f098602acc1e0d2acacb901dcb09c9aa0c2dd6495f5c68ee4933c8d93aa88efa51fbddfbacde4fb0ea7d9f7ddc59508cb82e1b88ff302eeabcb92dad101e58b8e80c5a501e3aec28d98d701e1b6b8a1f9a74caeafaaecb74be4ebaf889d2de8cfccf4a114e9deaecc8f0fa2efeefc8b06f8ca8fc485049592efdc830297a2a291dd7ef8a6e5934c94fdd6a519b1d4c7b719999bb19d0fe0ece7e105a0a4a2cb059ac6dedb0393afaead028eb883ff0186baba8f3d8ef7c124d5e1a7139ad1b908ddc7f7059ec4e101dfc1cb01ddcddb0189c4dd2dec9f2c8dd51bc0f912ccf30995d30495bd02c08b01a7d565e32e2ba50f9f01f5001c029101af01000606ae01b56fa5098601deeea6f1e7b59f65a6c09cbad2b13ce3f3aad6b1b71feb97ebd7f5a90ebcaddfbf9e8708d7b5868cabd102f2bcacd9b99b01e7d5e1f0a3b701e5f6d7caa59d01e3fbe7d6e08d4d9ccba5b6bd4cd29d98e1df2eaae0b0878b5e0007029401b8f5bad7d90782ccd4edd7049b94b2f581029ab5acfa9f0180afc2fdb14d82f4feb719d6a6ffbd19bdcac4df0ff7cbedcb05a7eecf9905a288e8c90397f5c98f0290e1d2af0187fcc3853de792eb258ad88d13b6ae9308ea94fd05a68ccb01e2849901e08dc9018b8b9f2eaeb52c8dd51be8d312f3c909a2f1049bbf02c3d901a9c701820006029401b501001c0294019701010000109102000fbb6fab098601dfc586f2b4f7b165cdf7bfd29eff3cfbc7d9b1ac991ff7ca90ac91870ec1fee4c2cdc908dae5d5f4e1df02f3ccc7a6f5f501e8aff8e09a9901e6d097cfa8d301e4d4c68887e34dbad2f5b3b34cf087efe2f12ebce4f9d285680007028901bef6fdf0d70785aab99bf9049ce6a2aaaf029ba3a4a2b10180e1bf83ff4da0f2cf9919e0a69ab319c7c08ff10ffde5e3c505a9f7a19705a48f99e7039994adc1400007028901b1b9eb3dff9aa525998fe313bdf5fd08edccf305a894c501e2dc9701e0e4e7018bc1b12ec0bb2c8dd51bf3bd12f3c909a6bf049d9102c4d701aa8965e32d2ba50fbb42001c028901900100050ca7010fc36fb309866682c1999cafe73d9b8dc2aacff120888d96c78baf0ec9c095f1e2a108dfa6c0aad4c702f58ceae3c6ed01e9a897a08df101e7c7c2abad9b01e5caeec9e7ab4de2dd8ad9fb4d97ebb98f892ed4eb86b5fd570007028901c6f98291ff0788fce9d9d1049efe8c9c97029cb5ee82c90181a48f8ce74dc8efbaf119edcfe8fb19d4dcf489108688abbd05acd88ebf05a6ed868f039ae888d940000602890188f882f33e9fa49d25acafab13c880b508f297bb05aaf4bd01e3d1bf01e1d98f018c89c92ed8c32c8dd51c81f512f3c909aba7049fa902c5ff01aae13c0006028901c301001c02890187010006028901c96fb9098666a9f8bcb3fcb53db2e1f185cad32094bfbb9ba78d0ecf919af591e308e2d790938ad502f69d85b183c701ea82ae9084d301e8a182b0b0d101e6a3ccfb8f814e80e4dad6f14db5d690909b2ee6efd080f7560007028901ccfac5aafd078bdace87f304a0cffbd1c5029da3e5aadb0181d68b93b54de6ed8bd319f7cf83f119ded2bf9b108ca2a1b705aee0e0bd05a8f3b7ad039c86ed8b400007028901acf9d93eb7abd725bae78113cfc89f08f5cfb105acfcb701e4a9bd01e2b0ad018cbfdb2eeac92c8dd51c8cdf12f3c909aef504a0fb02c6fd01aba33b0006028901c901001b0289011081020006028901cd6fbd098666c49da99984e93dc2c4e5c29cbf209ce0fea8e4a10ed2f1f3ccdc8f08e4f7c5ae848902f6fd978fac8301eabebdaffebf01e8dcd7deb2f501e6dee19bfee54e94e9e5aa954dc9c7f4e6a72ef2f2d6b2f3560007028901d0fbc7bbd1078dc3e6a6df04a1dbf0cab9029ded8a9ae70181f7b397e94dfaebc1bf19fea3eb9519e5a0f1a71090b3c5b305b091979105aaa2adc1039cf0dad7400007028901d09e9d3ec7b0d325c4b6e513d4cdbb08f7f4d505aeacb301e4e49101e2eac1018ce3e72ef6cd2c8dd51c93fb12f3c909b1a904a28702c7d101abcf3b0006028901cd01001c028901fd01010000000fcf6fbf098666d1afdfcbc9833dcab69fe0c5b520a0f1dfefc2eb0ed4e29ff8c1a508e687dffbc0e302f7ad9ffec0a101eadcc4fffbb501e8fac2b5b48701e6fcabacb6d74e9eecaad3e74dd3c0e791ad2ef8f499cbf15d0007028501d2fc88c3fb078eb8b2b69504a2a1eb86f3029e91dcd2ed018288879a834e84eadcb51a81ce9ee719e8c88aad1092bc97b105b0e9b2bb05aaf9e8cb039da5d1bd40000602850189e1f0bf3ecfb39125c99ed713d7908908f987a705af84b101e581bb01e387cb018cf5ed2efccf2c8dd51c97c912f3c909b2c304a2cd02c7fb01abe565e32c2ba50fcf43001c028501fb010100000ff702000fd36fc309863dda99949d97a120a993a2fcffff0ed8c2f8d08bd108e8a89596ba9702f88db1dce8dd01eb98d49ff5a101e9b697e3b6ab01e7b7bfcda6bb4eb2f1b5a78b4de7b2cbe7b92f84f79ffded59000701fe01d6fd8ad4cf0790a1cad58104a3addfffe7029edb81c2f90182a9af9eb74e98e992a11a88a3868b19ef96bcb91096cdbbad05b299e98f05aca8dedf039e8fbf8940000701fe018595833edfb88d25d2eebb13dc95a508fbaccb05b0b4ad01e5bc8f01e3c1df018d99f92f88d32c8dd51c9ee512f3c909b4f704a3d902c8cf01ac9165e32b2ba50fd342001c01fe01f6010200000fef02000fdb6fcb098620b9d6a997faa70ee084a9ffa0a908ece8ffccacff02f9cdd599b9d501ec90f2dfe8f901eaadc2bfbaf301e8ade88f86834edafbcacdd34e8f969593d12f9cfdace1e51efddbd2c5ab0fdeff8ef5f70793f3fb92d904a5c5c9f1cf029fedcba3910182ebffa79f4ec0e5fdf91a95ccd4d319fcb3a0d1109ef083a505b4fad6b705af86cb87039fe39aa10292eaa4ad018acbde8b3effc28525e68e8313e69fdd08fff79305b394a501e6b1b701e4b687018de2912fa0db2c8dd51cad9d12f3c909b9df04a5f102c9f701ace965e32a2ba50fdb0ed50ec50eb70983038101e701a5694d372321150f0b07050301150fee01020281003d0101000100
      (by decide) ⟨939, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1847component_02Block14 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1847,1,true⟩,⟨1861,1,true⟩,⟨1873,1,true⟩],1877,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 4854 0xed56ec1098604fad9b4b792b4d902a0bff4f69480d701d3c8bc92b0e6f36095a6fcdc809d39d9cacaeab3ab1e9cd1de86fcb50ddebcb6b1dbbb089f8ad3ead0bd02dfd8f1a3c5bf01dbf6e4d1bdab01daa381cbec9901d8f081c1e5ad49a7cc9b94b948e180c3f9b32bfe9490a5ef13ff94e4bfe10ed4dc85b7a506d586f6eacb03ffeac7a6ad028c8d9387f379eeda8f9d498f9cbcab18afdee9b91898a2e0b30f909beaaf0585b3f8e50581a2d4e903839f95a301b082c3ed01818ab1e13ad696cf239a8dc912b8abd708b0f0f90583ddaf01d6c9e501d599e90184a8ff2c8dd52c81d11abbb30c83dd08e99104819f02b3f901a1a701f8000602a001d501001c02a0019101000602a001d76ec3098604fbaffce2ecb0c302a0e7a1b8c8c4cd01d3e5a9cbcee5c160a2b5e89896ef39e1b9f1dba7a91ea0e1afafe9f70de0aca195ded908a09ac78d85cf02e088ed84acc501dc94e487f5a901dac0e4919b8301d98dcbd29d9f49b1cc82d1e348eaf6db89812c849481cad51481f1e9b99b0ed6dc80c3c706d5fba393890480b0aed89f028cb1dbc0c179ffa9cbef499998faa918b388a8e3189bc986810f92a3f49505868bfc870581fa8ff30383d3fdd101b09ac4df01819bff9b3ade96f5239ef49312baedcd08b283a30584b59501d6e78701d5b6f30184bb852c93d72c81d11abf810c85af08eaab0481e502b4a301a1bd01f6000602a001d701001c02a0018f01000602a001e16ecd098604fee0e6bdae9bd502a2ac8084cf989b01d4f5cce9e4dec760e48081c588893a88e6b48feb9f1eb5afc5fc8dc10de9dbb789eeef08a5ea87b98fa902e1f8d7e8afe301ddaae1988d9f01dbd5d0ec859501daa1bea4b4d949e3cb8884b5499cc5ced7872ca293b882d3148fc38298bd0ee0dbe880f106dac180ddbf04838db3d1d9028de8c5dbc77ad2b6fb8949cb87b09f18c3d7e5b518ac88c2870f9ccca5930589c48cb10585afb7a50385dc87b701b192c9990181f482bd3b8698b323b6f58512c7b79b08b7def50587ec9301d7f9b101d6c8a5018595a32cb1e12c81d11ad1870c8dc908f0ad0484c302b5f501a2ab01f6000602a0011c229601118102000511d8010eed6ed909860582e898c3ca82d102a4988b938aafdf01d6a2ddc198d69b61b2d986ae8ff53ab8829db5a3931ece8dadf19ecd0df4fab7e282a308acc9bb87ce9502e498bead9a8701dededddedd9301dd88a08c9e9101dbd2fb8784854a9fc9f4f4b149d88ad9b4db2cc692dfdfb7149ff19ff1990eecdbcacabd06dffb8ad0b30486b09ffd85028fc3f8af9b7bb693e6f54a86f2a49318d7d0e1b118bfeea3db0fa8fcdff7058dd49ffd0589bc99e1038898f9cb01b2a2cec50182ddd3993bb69a9723d3dcc112d6c2df08beccf1058bfaf701d9a8fd01d7f6e1018681c72cd5ed2c81d11ae6db0c97b508f7c90487e702b7f101a3af01f7000602a301ed01001c02a301f10100050b8c01eb02000ef36edf09860584ebf1c6d7f68f02a58e90daa7fbc101d6f9a5ecf2d28561da85c8e2d3eb3acfd09287ff8d1edabca1ebe7930dfac9f88e8bfd08aff994eeedcb02e5a8b1cfcf9901dfb8dc82858d01dde1c7dcaacf01dcabd9b8abdb4abdc9abacaf49f5ed9ee3c52cd892b3cde914a888aeddc70ef2dbbbefa306e2d88fc9ed048881d692db0290b1d1d9857be8829ceb4aa4e7de8d18e1cd9faf18c9e194c50faf94fda9058fdca9e3058bc2caff0389b7b2d501b2ead19b018392bbc73bce9b8923e2909f12de88c108c283ef058e82a901da80e301d8cdff0186b7d92ce7f32c81d11af1c50c9cab08fb970489b902b8ef01a3f165812f2ba50ef30281001c029b01ea010005029b01e302000ef96ee5098602a68496a1c5c7a301d7cfee98cccdef6281b28b9797e13ae79e86dadb871ee6eb95e6afd90e8099b8ba95d708b3a8eed68d8102e6b8a4f284ab01e092daa5ad8701debaefacb78d01dd84b7e9d3b14adbc8e1e4ad4a93cfe492af2cea9287bc9b14b09fbdc9f50ef8dbad948906e5b594c3a70489d38ca8b102919fab82ef7c99f0d2e14ac2dd988718ebc9ddad18d3d485af0fb5ad9adb0591e4b3c9058dc8fc9d038ad5ebdf01b3b2d3f10183c7a3f53be69bfb23f0c3fd12e5cea308c5baed059089db01dad8c901d9a59d0186edeb2cf9f92c81d11afcaf0ca1a108fee5048b8b02b9ed01a4b365812e2ba50ef901f9001c029b01e2010005029b01cd02000f8b6ef7098602a8e6a6f79eaac901d9d3c79bdac1ad62f7b7d2b4e3c33bae87e4d2eef51f8bf7f1d689ab0e9187f9beb2e508bdb7fc8beba302e9e7fed9a3e101e2a0d58fa4f501e0c6e69cdcc701df8ed2fdcab34bb5c7858ca74aecf7b49eed2da0918387b114c8e4ea8eff0f8adb8182bb06edcca3afd5048ec7aee9b30293e8b780ad7dafbbf4c34b9cbdc5f51989bf97a718f1acd7ed0fc7f5f2f10597fcd0fb0593dc8ff7038eb196fd01b58adbf30184e5dcff3cae9ed1249bdf9712fc9fc908cfdfe705969ff101dcdffb01dbaaf7018890a12db08b2c81d11b9ced0cb0830989cf04908102bce701a5f901f20006029b018b01001c029b01cc0100050d8401cb02000f8d6ef9098602a98dd3b9d2eebf01d9f0b4d4f8bffb6384c6bdf0fa953bb5f78bc3e2f31f9087c2fef6ed0e92f7e4a2b68308bec7efaea0b502ea97faba8ae701e2bed4c5dcf301e0e4c8e28bb101dfac9d8e82a54bbfc6ecc9d14af6edcbaebb2da690f4ac9714cbc1ef88b90f8cdafc8edd06eec0cfd893048f8d969ba502948cffb8fb7dc08bb1954ba6ba83f3198ce8d6d118f4d2fdbb0fc9fdfcd70598d4d49d0594b3cb81038ee5ffab01b5a2dce50184f7aab93cb69ef724a0c5e112fee1bf08d0f2910596f7d701dcfd9d01dbc8810188a2a72db68d2c81d11ba0bb0cb1d5098ae90490c702bd9101a68f01f200060298018d01001c029801ca01000604b3019d6f89098602abc8b7ccf78def01dbd7a09ee8b4eb63edbd99d2afa53bf4f1c2cb82e31fb184cdc5e2fd0ea1f6bac2cff308c7c789c1c9c502ed97d8c0c39701e4aecff99ce301e2d2dd8d828101e198ee91c1b54c8fc5a8b4a14bc69f84abab2dd68ffed2c714e1aa96d4890f9cdad4f0ed06f5e3b29c830493bbd1aab50296b1c2fdeb7ec58796a54bf69df3e319a7b4d1a1198f85aaab0fdabecb87059e94eead0599efa3d103928cc29b01b6e2e3f501868496893cf6a1a724c6fab11392f0ef08da84e1059cb68701dee7ad01ddb0d10189b2d72de69d2c81d11bbdab12ccf30994b90494f702bfe101a7bf01ee0006029b019d01001c029b01b701000506bd01b502000f9f6f8b098602abefe48fabd1e501dbf48dd886b3b963facc858ec5f73bfce0e9bbf6e11fb5949eeed0bf0ea3e6a5a6d39108c8d6fce3fed702edc7d4a1aa9d01e4cccfafd4e101e2f0bfd2b0eb01e1b6b8a1f9a74c99c58ff1cb4bd0959bbaf92ddc8feff7ad14e4879bcdc30f9edacffd8f06f6d7dec4c1049481b8dca70296d68bb6b97ed5d6d2f74c809ab1e119aade90cb1992abcff90fdcc6d4ed059eecf1cf059ac6dedb0392c1aac9028eb883ff018695e3c33cfea1cd24cbe0fb1395b2e508db978b059d8ded01df84cf01ddcddb0189c4dd2dec9f2c81d11bc0f912ccf30995d30495bd02c08b01a7d565e32e2ba50f9f01f9001c029101b40100060ace01b56fa1098601deb1c1cdd0a493658aefa3a4befd3cd3a99595f2cb1fe2c09db085950eb8b4bbf2f6db08d585f0dec79d02f1d7a5ca97df01e796c986bccb01e5b7fbcdb3f901e3fbe7d6e08d4d87c38294994cbda999e6d32e9e8ece8c8f5e0007029101b4da9a84850780d7c681eb049a81aa818d0299e8a8a59301808cc0edfd4cedf3dbcb19cfa6c99919b6d0edd30ff39fc0cf05a6b595c505a288e8c9039786a6c30290979ee30187d7b7c13dd6a4ef2580c9a913b187f708e7e0d905a4d3cf01e1c6c501e08dc9018b8b9f2eaeb52c81d11be8d312eeb509a2f1049bbf02c3d901a9c701820006029101b501001c0291019b0100060ac601bb6fa7098601df8889f9aa9ffd65b29be5d982f33ceaf789e8cec51feeef91aacddb0ebe83fc9f80b508d8b5cac5e6d302f2e798ecccf101e7f0c7a9e4c501e691a39dc0b701e4d4c68887e34da5c2b8cc974cdb8bdf95bd2eb08ea1fac15e0007029401bada8ba8eb0783b4cafba5049bd2e096e3029ad681cefd0180beafa3f34d8be995c519d9a3879719c0c3debd0ff9b7de8105a8bd9fab05a48f99e70398a4dfcd4000070294018c9fef3deea5e1258efd8713b8cdd908eb97d705a6db8101e29eab01e0e4e7018bc1b12ec0bb2c81d11bf3bd12eeb509a6bf049d9102c4d701aa893b0006029401bb01001c0294019501010000108d02000fc36faf098601dffbbfdea29ab565e6d793c9ddbb3d8ab4a5ac9ebd1fffadd6ce83e30ec5c3a7af8dad08dcf597cfbb9b02f4a787efe98901e8e8c583c4bd01e788adb2fbdf01e5caeec9e7ab4dcdc1d6c1bf4d82e4bbd3f52ec88de78dd9680007028c01c2d9f7d9f3078785fc9d9d049de9fddeab029be8a3b1b5018180ed96bb4db3db8dbd19e6c984bf19cddcf4f51081d8859905ab9dacb305a6ed868f0399f88185400006028c0188d2d5d73e8ea6f925a297af13c2d5b108efe0ff05a9ba9901e393b301e1d98f018c89c92ed8c32c81d11c81f512eeb509aba7049fa902c5ff01aae165e32d2ba50fc343001c028c018c010005028c018702000fc96fb50986668e83d5fea1b13da28299fefab7208bdccac8cca90ecb92e7db978708e0a4f1b6dad102f5b6fb929e9b01e9c2c3a6ecb701e7e1d583889d01e6a3ccfb8f814debc18cf9bd4da0c78182df2eda8dbafc8b5a0007028c01c8d9e8fed90789e38196d7049fbbb3f481029cd5fcdb9f0181b2dbccb14dd1d0c7b719f0c5c2bd19d7cfe5df1087f0a2cb05ada5b69905a8f3b7ad039b96ba8f400007028c0187be853ea6a7eb25b0cb8d13ca9b9308f397fd05abc1cb01e3eb9901e2b0ad018cbfdb2eeac92c81d11c8cdf12eeb509aef504a0fb02c6fd01aba33b0006028c01c901001c028c018601020000108302000fcd6fb9098666a8a1acf6ced53db1e0e7e0e2b32093fbed9aa7ad0ecef2bda39dc308e2c4d7fbc4f502f696f2d3eca701e9fec293dcb301e89d9a8de5f101e6dee19bfee54dffc0dbf4914db4b3afa1fb2ee68d9dc5d7600007028901ccd9df979d078bcbd9e7d304a0c782d7e5029d9f8dccbb0181d3fac5d54de5c9c3b319f798c19119de9cb0fb108c80b69705aed5bcdd05aaa2adc1039c808aeb400007028901aad8f93eb6a8b725ba98a113cf9eff08f5bcd105acf19701e4a5dd01e2eac1018ce3e72ef6cd2c81d11c93fb12eeb509b1a904a28702c7d101abcf3b0006028901cd01001b028901108201020000000fcf6fbb098666b5b098b2e5a73db9d08ed1d6b120988bbec394ef0ed0e2a887a0e108e3d4cb9dfa8702f6c6eeb4d3ad01ea9cc1ca94b101e8bafcd394db01e6fcabacb6d74e89c0c3b1bb4dbea9c6b1c92eec8d8eeabd5e0007028201ced9daa3bf078cc086909104a18cea89d7029dc3d685890181e4ca82a74defc681b119fac280bb19e1c2d6c9108e88bffd05afadbfff05aaf9e8cb039cb4f399400007028201bca6b33ebea8dd25befeeb13d1e0f508f6cefb05adc8fd01e4c2ff01e387cb018cf5ed2efccf2c81d11c97c912eeb509b2c304a2cd02c7fb01abe565e32c2ba50fcf42001c028201ff010006028201d36fbf09863dc9aedcb3bead20a0aae194eff30ed4c1fdcfa79d08e5f4b1e2e4ab02f7a6e5f6a1b901ead8c0b784ad01e8f6c1ddf2af01e7b7bfcda6bb4e9dc092ac8f4dd295f4d0e52ef88cf1b4894f0007028201d2d9d0bc83078ea8dee18d04a298b8edbb029e8ce6f6a5018285e8fbcb4e83befdad1a8194ff8f19e88fa1e5109298d3c905b0ddc6c305aca8dedf039d9ec3f540000602820189dfc1a73ecea9a925c8cbff13d6e4e108f8f3cf05aef8c901e4fdc301e3c1df018d99f92f88d32c81d11c9ee512eeb509b4f704a3d902c8cf01ac913c0006028201d301001c028201fb010006028201db6fc709863de8ebf7f78ea520b0e9a6b8a5fb0edc81a8dfb49508eab3feecb8f302f8e6d4f9bdd101ebd0be90e4a501e9edcbf3add701e8ade88f86834ec5bfb0a1b74df9eed18f9d2f908cb6c7a14f000701f401dad9bced8b0791fa90838504a4afd6b583029f9f88d8dd0182c8a6ee934eabb0f5a51a8ebafcb719f5a8b89d109ab8fae105b3bdd3cb05af86cb87039ef1e5ad40000701f401a5f78f3eeeaac125dbe6a713e0ecb908fdbcf705b1d7e101e5f2cb01e4b687018de2912fa0db2c81d11cad9d12eeb509b9df04a5f102c9f701ace966b72b2ba50fdb42001c01f401f301000501f4010fe16fcd09860ee1d0e98bbdef08ede3d8d3d8a902f9f6c89bf2e301ecaabcb48c9f01eac6f3c3ba9501e986c6c0add94ee3bee6d9b54e97d196be872fa28c8ab5d31ef5a1f2b5af0fe0d9ae91f10794d794fcbf04a6818ccad902a08ce282c70182fa95a4894ec9a6af9f1a98b7bab519ff9ba98710a0d1989305b5c5ddb105b18cfca503a0909eb702929fa8c9018adadfbd3f86abb325ea9a8513e8b29b0980f3f505b3df9301e6cab101e58da5018e98a32fb2e12c81d11cb88712eeb509bdad04a7c302caf501adab66b7292ba50fe10ed10ec50eb70983038101e701a5694d372321150f0b07050301150fed010101f100430101000100
      (by decide) ⟨938, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1847component_02Block15 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1847,1,true⟩,⟨1861,1,true⟩,⟨1871,1,true⟩],1877,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 4872 0x119502000ed56ebf098604fa82d4b6c4f2c702a098bdd2fcb48901d3abc6e7c1d0ed608894c6a9bc8339d1d990cc8ab51e98c0fcc09deb0ddccc8a85f6a5089dfab99d93e302dfa8e8b4b1a101dbd8dd81c0b501da8596f4eb8701d8f081c1e5ad499dc9d5eae748d787d1cead2bf892cd8cf113fcb78091bf0ed2dbc4aefb06d492aadb9503ffa4cce9f3028be8c0cfed79de868d8349859da1b518acb4b5e71894fbc7ad0f8e9398b10584dbddbb0581a2d4e90382ea9ebd01afeabcb30180f8dfbf3ace94912395a5d712b5e98908afdea7058385b101d6acbb01d599e90184a8ff2c8dd52bfbcf1abbb30c83dd08e99104819f02b3f901a1a701fb000602a001d501001c02a00194010006098901d76ec1098604fad990f7e58b9d02a0bfe4e4ffb3d301d3c8b0a7f783df6095a1ccaabbf139d9c7ade6a3f71e9cd085da92e90ddebbd48688c7089f8a98ea859102dfd8ddce81db01dbf6d8ab95f701daa2f5b1b0dd01d98dcbd29d9f49a7c88eb1fd48e0fcbb909f2bfe91d5b7cb13ff93d5b0c50ed4db9cbd9906d586c7909703ffeaaad6c1028c8d8488df79eed3a6f1498f98b0f718afddbafd1898a1b39f0f909afe8b0585b3d4d90581fa8ff303839effcf01b082ba8101818aaac53ad693ab239a8bcd12b8aad308b0f0bd0583dd8b01d6c9d901d5b6f30184bb852c93d72bfbcf1abf810c85af08eaab0481e502b4a301a1bd01f6000602a301d701001c02a3019101010000118502000ee16ecb098604fe89bfbe8686cb02a284a8bf8eb1c501d4d8bfea82829960d6e2eaafbb973a80eebfe9a3c11eb19bb3dbdbdf0de7e9c686e3f108a4d8f6eabbf702e1c8a7ce93fd01dd8cc0fbc1c101dbb7cde08d8b01daa1bea4b4d949d9c0a995eb4992c4cad9d92c9c8cff8d8d148ce2ffcbe30eded9d584af06d9cbd599a10482c6fff5c7028dc3d5a5997ac1d5a89749c0fffec118c0aad4eb18a8deced90f9ac1facd0588eba8ef0585afb7a50385a6e5a901b0faae870181e2a1e33afe8fad23b2899b12c4f2c508b6cbab058793cd01d7dbef01d6c8a5018595a32cb1e12bfbcf1ad1870c8dc908f0ad0484c302b5f501a2ab0280000602a3011c22a301110100061a8e01f502000eed6ed70986058290aac5c79acf02a3f093aba0af8101d685b8ecc2b3c561a5b18eb5baab3ab083ef86bccd1ec9f5eaf799d30df3878287d1bd08abb7b4b7e48b02e3e7e6e7f6d901dec0a4f5c2cd01dcea84cbaf8f01dbd2fb8784854a95b6fcc0ef49ce81c3e5852cc087b18da9149d8eff86870eead7e5d9e306df84ffd7ad0485e9b3819b028f9ee9fac57ba5a4c3ab49fce2dbcd18d4a0f3ef18bcc1d6850fa6f0dce9058cfaf4a30589bc99e10387e3ac9501b28a9fdb0182cbe4873bae8ac923ceecdf12d3fc8108bdb8af058ba1e901d98ba301d7f6e1018681c72cd5ed2bfbcf1ae6db0c97b508f7c90487e702b7f101a3af01fa000602a301ed01001c02a301f401000515df01ed02000ef36edd0986058493e089a7e4d102a4e688e1a9addf01d6dbf5ade2cc9b61ccd8a0b8b9f53ac7cec6d589931ed6a386c4f8cd0df8d5e08888a308aee6d39eb89502e4f7c6b4e88701df9a96f2c39301ddc3a081809101dcabd9b8abdb4ab3b2a696b149ebe080aadb2cd284ca8db714a5a4fee3990ef0d6ee84bd06e1e1d4f6b30487baccc78502908cb4a59b7bd78c90f54a9ad48a9318de9c83b118c6b399db0fad888df7058f82d9fd058bc2caff038981cfcb01b2d298c5018380c5993bc6889723dd9ec112dbc0df08c0eef1058da8f701d9e2fd01d8cdff0186b7d92ce7f32bfbcf1af1c50c9cab08fb970489b902b8ef01a3f165812f2ba50ef30281001c029801ec01000506cb010ef96ee3098602a5dbfe97b2acbd01d7b2b1ef82e4f161f3ffb2bbb9bf3adf999ea3d5d91ee2d0a292d7c70dfea4be88bf8908b295f2858c9f02e687a681d9b501dff488efc3d901de9cbbb6d19301dd84b7e9d3b14ad1adcfebf34a89bebcf0b12ce481e38dc514adbafec0ab0ef6d5f6af9706e4beaa95b904898be68cef0290f9fecff17c88f3debf4ab8c5b8d918e89792f318d0a4ddb10fb39fbf8505918abfd7058dc8fc9d038a9ff38101b39a91af0183b5a6ab3bde85e523ebd0a312e385bd08c4a5b3058fb08501dabad701d9a59d0186edeb2cf9f92bfbcf1afcaf0ca1a108fee5048b8b02b9ed01a4b365812e2ba50ef901f6001c029801e501000606cb018b6ef5098602a8bddeb9cda8d701d9b5e7b2e3aef362e9f4e8c4b89d3ba5f9a58fbbab1f87d7f4fbf4b50e8f90d889e3bb08bca3ceb988bd02e9b6c4e8adbf01e281dee6c5ab01e0a88dd7c49901df8ed2fdcab34bab9fccecb94ae2d9f2c1b32d99f9ae8def14c5fcfdd7e10f88d38fafa506ecd4a9f2cb048dffb2dead0293c2ddcff37d9eaac79d4b9299c4ab198688c1b918edf9a8b30fc5e5d2af0597a1f0e50593dc8ff7038dfadda301b4f1fbed0184d3c9e13ca5fecf2496e5c912f9d3d708cec8f90595c5af01dcc1e501dbaaf7018890a12db08b2bfbcf1b9ced0cb0830989cf04908102bce701a5f901ee0006029b018b01001c029b01cf01000506cb01cd02000f8d6ef7098602a8e585cbd0a8a101d9d2d0f398e1e562f781eec5b88b3bade7c2a9d4ed1f8be6fe95e9b30e9180a289f5dd08bdb3ae85f9eb02e9e6ba81fdf901e29fda909aed01e0c5ec9489ef01dfac9d8e82a54bb59e85b3cf4aeccedc83a52d9ff8b6b8c914c8d9d2f6e70f8ad2e7bdc306edc8c6a7cd048ec590cafb0293e7a188e57daef7e18b4b9c94d3ed1989b1c6cf18f19f94a50fc7edb8890597f9e8830594b3cb81038eafbeb501b589f9bb0184e594e73cadfde9249bcbbf12fc95a108cfdb8f05969d8901dcdf8301dbc8810188a2a72db68d2bfbcf1ba0bb0cb1d5098ae90490c702bd9101a68f01f200060298018d01001c029801cc01000606c3019d6f87098602ab9fbedbe8a4f101dbb99cf6c3f8f563dfea9ecdb6fb3becd9abfba0fd1facdfc7e591a30e9ffcf28b87ed08c6b1aaed84db02ece5e3cf81c901e48fb4ddc6fd01e2b3dff8b79f01e198ee91c1b54c8591c9ecff4bbbf5a892b52dcff0f98e9914debefcef970f9ad0a8afb306f4eaa9cfdd0492f2ffafeb02968bbccff57eb3e1affb4bebedcffd19a3f9efff198bcdf3b50fd8abe5d9059db9a1f30599efa3d10391d5c7c501b6c9e6ab0185f1ed973cedf7b924c1faef1390a1f108d8ecbf059bdad901dec8f301ddb0d10189b2d72de69d2bfbcf1bbdab12ccf30994b90494f702bfe101a7bf01ee00060298019d01001c029801b901000606bc019f6f89098602abc6e5edeba4bb01dbd686b6f9abe763ecf7a4ceb6e93bf4c7c995babf1fb0eed0ff86a10ea1ecbc8b9a8f08c7c18ab9f68902ed95d8e8d28301e4adb0879cbf01e2d1beb4fcf501e1b6b8a1f9a74c8f9082b4954bc5ea91d4a72dd5f081b8f314e19bd28e9d0f9cd080bdd106f5dec684df0493b8dd9cb90296b08088e77ec4aec9e94bf5e8dfbf19a7a2f595198ef3dfa70fdab3cbb3059e919991059ac6dedb03928aa8d701b6e1e3f9018683b89d3cf5f6d324c6e0e51392e3bb08d9fed5059cb2b301dee69101ddcddb0189c4dd2dec9f2bfbcf1bc0f912ccf30995d30495bd02c08b01a7d565e32e2ba50f9f01f5001c029301b701000506b5019f02000fb56f9f098601de938efbc4dbcd64fd86e6d9b5a33ccb848ab5d3951fde94b69c8d8b0eb6b7ea8ce38508d3eea687d58302f1a4e282c78101e6f6fcd1c99501e598cdcefba701e3fbe7d6e08d4cfcfef0c3874cb2ef9aa98d2e97e5dd8ed1620007029001b2ccc9da9b06ffdcfecbf50499b7e5c7930299c1e5facd7ffaffe6a34ce3b38a9519cbe6ae8719b394828d0ff189aa9105a5d8b8db05a288e8c90396ced59d028ff284fd0187c4f1df3dcdedf124fbc1f713aeb4e908e6c6c705a3f79101e1a7db01e08dc9018b8b9f2eaeb52bfbcf1be8d312ebeb09a2f1049bbf02c3d901a9c701810006029101b501001c0291019e0100060cd201bb6fa5098601dee9cbbce4f4a365a4adf8dcb4ed3ce2cee2849fdb1feac1d1e9ec850ebc86c88d99eb08d79dc4eea98d02f2b4c1cfb8af01e7d0eecec9db01e5f1e984cca901e4d4c68887e34d9afa9a98c94cd0cdd6eee32ea9e2f68edf5e0007029101b8cbd284f50782b9d3eafb049b88ff8cfd029aafb0a5a30180ace7b3ed4d81a4b8db19d5e1bdc919bd85c5e30ff7a0db9f05a7e09eb505a48f99e70397ecf8d340000602910187f9d2f13de5ebbf2589f3d913b5f9c708e9fd8905a5fe9f01e1ffb501e0e4e7018bc1b12ec0bb2bfbcf1bf3bd12ebeb09a6bf049d9102c4d701aa893c0006029101bb01001c029101970100060cc301c36fad098601dfdcf1bebabfeb65d8e290e0b4a53d8287d6ed85e31ffafdf6d1bffd0ec3c4f08de2f308dbdcc3a1eec502f3f496b5fa9701e8c8dbf59fe301e6e8e2f6e38101e5caeec9e7ab4dc2f3fcb5a14cf8a0fcf6ab2ec1df97b9c75e0007028c01c0cab2bded07868ac5bf83049d9ff6bfb5029bc1be88eb0180ef9c9ba54da990f6e319e385d2a119ca9cf5ab0fffbff28705aabffbad05a6ed868f0399bffd9b400007028c01bfff893e85e8a7259d8bb113bfffef08eec5e105a8dd8701e2f4ad01e1d98f018c89c92ed8c32bfbcf1c81f512ebeb09aba7049fa902c5ff01aae165e32d2ba50fc342001c028c018f01010000108902000fc96fb30986668089a2e3b3ef3d99d2aebbd2a92087ab929f9ef70ec993ce8e99d908df8be288c2cf02f583f682ebc501e9a2cdf2a0a901e7c1feacb48301e6a3ccfb8f814de0efa68ae34d95ffb9bc812ed3dcb0b9d5600007028c01c6c9bae8c70788e79ade89049ef190859f029caf88b3c10181a183e8ef4dc782a5a919ed80e1e319d48eb9811085d7a39505acc7e18705a8f3b7ad039adea0d1400006028c0188f4e09b3e9de5f525abbd9313c7c4cd08f1fca305aae49501e3cc8701e2b0ad018cbfdb2eeac92bfbcf1c8cdf12ebeb09aef504a0fb02c6fd01aba33c0006028c01c901001c028c0188010005028c018502000fcd6fb70986669aa3aee5b3cb3da9aee8f085ad208fc9a4d388f30eccf2e28ebe9d08e1aba1a2a5ab02f5e3e0b68cb901e9dec4c5cbad01e7fdbba5bfaf01e6dee19bfee54df4ec97998f4da9e98cbfe52edfdac18f895a0007028c01cac8eb8583078acfd3c88d049ffccbdebb029cf88fa5a50181c29e9ccb4ddaf8c4ad19f3d2ec8f19dada90e51089e6eec905adf7cfc305aaa2adc1039bc7e2f5400007028c0197f6a73eade4a925b588ff13ccc7e108f4a0cf05ac93c901e486c301e2eac1018ce3e72ef6cd2bfbcf1c93fb12ebeb09b1a904a28702c7d101abcf3b0006028c01cd01001c028c018401020000108302000fcf6fb9098666a7b0b4e6b3b93db19d868a9eef2093d8adecfdf10ecee2ac8ed0bf08e2bb80ef96d902f693d5cfdcf301e9fcbfefa0ef01e89b99e2858501e6fcabacb6d74dfeeacfe0a54db3ddf681d72ee5d9c9b9e3600007028c01ccc8c393a1078bc3effd8f04a0c2a9cb89029d9cd2de970181d2ebb6b94de4f3d3ef19f6fbf1a519ddfffcd7108beed4a305aecfc6e105aaf9e8cb039bfcc487400007028c01a9c1ad3eb5e3c325b9eef513cf89ab08f5b2e505aceba301e4a3e101e387cb018cf5ed2efccf2bfbcf1c97c912ebeb09b2c304a2cd02c7fb01abe53b0006028c01cf01001b028c011082010200000fff02000fd36fbd098666c1cac0e8b3953dc0f9c0bed1f3209bf6c0a0e7ed0ed2c1c08ef58308e4dac088f9b502f6f3c082fde701eab8b6c2cbf301e8d6d6db90b101e7b7bfcda6bb4e92e7c0eed14dc7c7c985bb2ef1d7da8f97610007028201d0c7f3afdd078daca8e79304a1cde5a4a5029de5d9cffb0181f485ea954df8e9f2f319fdcdfbd119e4cbd4bb108ffe9fd705afffb59d05aca8dedf039ce686ab40000602820189ccd7b93ec5e1f725c3bae113d48cbf08f7d79105ae9ad701e4de9d01e3c1df018d99f92f88d32bfbcf1c9ee512ebeb09b4f704a3d902c8cf01ac9166a92c2ba50fd343001c028201fe01020000000fdb6fc509863de0b2b5a7b7fb20acb2e588bbe50ed9ffe88fbe8b08e999bebcbeed02f8b394e9bfcf01ebb0a3e9a1fb01e9cdd0cda78901e8ade88f86834ebae1a38ba94def9aef8d832f89d3fbb9ff56000701fb01d8c6d3e8d50790fd9abb9b04a3e4dcd6dd029ef7e7b3c30182b6bad1cd4ea0d6b0fb1a8af290a919f1e3848310989db6bf05b2df929505af86cb87039eb98af340000701fb019383d13ee5dedf25d6d2b913de92e708fc9fe905b0f9bf01e5d39501e4b687018de2912fa0db2bfbcf1cad9d12ebeb09b9df04a5f102c9f701ace966a92b2ba50fdb42001c01fb01f501000501fb010fe16fcb098620b8e080d69adf0edfcec68ff4f108ecc8dda392f702f9c2f4b6b0fd01ec8a95e6a2c101eaa6ec82f88b01e986c6c0add94ed8dccce0eb4e8cf9abd2d92f9bd194ba8d1ef18582adb10fdec5dc93af0793d9efdaa104a5b5f69cc7029fe5b1de990182e8a29f974ebec7dfc11a94ed9feb19fbd4c7d9109eb4e7cd05b4e6f7ef05b18cfca5039fd7aea90291f9ead7018ac7e4e33efddcad25e5849b13e5d7c508ffd6ab05b380cd01e6aaef01e58da5018e98a32fb2e12bfbcf1cb88712ebeb09bdad04a7c302caf501adab66a92a2ba50fe10ecf0ec50eb70983038101e701a5694d372321150f0b07050301150fef010101f800430101000100
      (by decide) ⟨938, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1847component_02Block16 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1847,1,true⟩,⟨1861,1,true⟩,⟨1867,1,true⟩],1877,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 4879 0x119b02000ed56ebb098604f8d594b5a9eea3029fc9cf8ccd9aed01d2f1dc91e3a4e15fedefd9c4b3cf39c1f69c8fb8c91e909fb9b2e0d70dd8ebb1aeabf9089bda84829aaf02dec8d6d688e501db9ccde1c6c901d9c9c1c6e8e301d8f081c1e5ad4989c4cb97c348c395ecf8a12bec8fc6daf513f6fbb7b4fb0ecedac29ea706d2a992bca903fe98d7f0ff028b9f9bdfe179bcde88cf48f19eebc918a5dfcec3188ead95a10f8a81f4b50583aba6e70581a2d4e9038280b0f101afbaadbf0180d5bafb3abe8f95238bd5f312b0e3ed08adb9830581d5b501d5f1e701d599e90184a8ff2c8dd52befcb1abbb30c83dd08e99104819f02b3f901a1a701fb000602a001d501001c02a0019a0100050dbc010ed76ebd098604f9abb9a1d6c0d1029ff0ebbded91df01d38ebde0c7c09b5ffaf994cf85f539c9e2a5fc9d931e94adb2aee4cd0ddadab9e6dca3089ce9bca4849502def8bee1ac8701dbbac0f1d79301d9e797f1dc9101d98dcbd29d9f4993c0a5f2b148cd87fb9edb2bf28cfd91b713f9d7ad9f990ed0d9d4b0bd06d39d8f8ab303fedea2d385028bc3d5999b79cda6dcf548fb979e9318a987dfb11891d28ddb0f8c8991f705848385fd0581fa8ff30382b583cb01afd2a4c50180e781993ac68c972390bac112b3a4df08aecaf10582acf701d68efd01d5b6f30184bb852c93d72befcb1abf810c85af08eaab0481e502b4a301a1bd01f7000602a001d701001c02a00197010005189f010ee16ec7098604fcdaf1bfb5dcb702a1b4f9b48ce49901d49ea5eabcc9bd60bca8bc84a1b339f0fed79c94851ea8f38f9af89b0de485e480cdf508a2b6d5cd959302e0e7c799dcb101dcd080c2aa8501dafbc7c89cf701daa1bea4b4d949c5aaebb8d748fec2c2defd2c90808da2811487a2fab2af0edad5af8bab06d7e0fe90e50481ba98bda3028cf9f4b8bd7aa09282b349acf19b8518b9d0b3d718a28ae7fd0f96ada5c10587b9e1eb0585afb7a50384bca18d01b0c9f7e30181bee0af3aedfda123a8b1c712bfe99908b4a4970585e2c101d7a0eb01d6c8a5018595a32cb1e12befcb1ad1870c8dc908f0ad0484c302b5f501a2ab01f7000602a3011c22a90111890200050b9401fb02000eed6ed309860580e0cec9c1cacb02a3a0a3dbccadc501d5caefc395ee99618ae19ec48f973aa08792a8efc11ec1c6e5838fdf0defa096d2eff108a993a7988ff702e386b7ddaffd01de83b3a38dc101dcadcdc9d18b01dbd2fb8784854a81918bd9eb49b9ef98c5d92cb3f0d3e98d1497cabdafe30ee6d09bf8af06dd98e9e5a10484dbd989c7028ed4cd91997b83c5fc9749e8c3cac118cdc198eb18b5e8bad90fa2d8d6cd058bc89cef0589bc99e10386f891a901b1d9c2870182a885e33b9debad23c58d9b12ceeec508bb8fab0589efcd01d8cfef01d7f6e1018681c72cd5ed2befcb1ae6db0c97b508f7c90487e702b7f101a3af01fa000602a301ed01001c02a301fa01000502a301f302000ef36ed909860582e3bd8ec7c1d502a495f8efac929b01d6a194afc2c0c761b1fdcfe486893ab7cbafef9d9f1ecdf0cff79bc10df4edaffc80ef08acc1cffdcda902e495efff99e301dedd8cd3bf9f01dd86d0caab9501dcabd9b8abdb4a9f849beab549d7c5c3b9872cc5e8f78cd3149fde9eeebd0eeccdd2aef106dff4dfcfbf0486acb9afd9028fc1f9bdc77bb59ff9894a86ace29f18d7b9cbb518bfd7a4870fa8eeaf93058dcfbab1058bc2caff03889689b701b2a1a7990182dcd8bd3bb5e2b323d3bb8512d6b19b08bec4f5058bf69301d9a7b101d8cdff0186b7d92ce7f32befcb1af1c50c9cab08fb970489b902b8ef01a3f165812f2ba50ef30281001c029b01f2010005029b01eb02000ef96edf098602a58bce838bf6f101d6f7b99bef92f561d99a8183fcfb3acf8fcdb5cafd1eda9abaeba7a30dfabac9a591ed08afeff8e38adb02e5a5a8a183c901dfb6e683f0fd01dddfd3cb859f01dd84b7e9d3b14abcf7abfaff49f59beeacb52cd7e19ab09914a7f280ad970ef2cb88e5b306e2d0d5b9dd0487fd99d5eb0290afa5e9f57be6f9f5fb4aa495f9fd18e1b1fdff18c9c68db50faf8487d9058fd6d7f3058dc8fc9d0389b481c501b2e98cab018391ab973bcdd9b923e1e8ef12ddf3f108c1fabf058dfcd901d9fef301d9a59d0186edeb2cf9f92befcb1afcaf0ca1a108fee5048b8b02b9ed01a4b365812e2ba50ef901f9001c029b01ea01000506ce01d502000f8b6ef1098602a7eccdbeaba4f301d8faa7e0f589ff62ceef94e3e1d13b95dca688d4971eff97fbc7cac90e8ba295a0c4e708b9faf393c2f102e8d3d186c0fb01e1c3f295869701dfeadccd93bd01df8ed2fdcab34b96d0dcacdd4ace9eef86bf2d8dca849aeb14c0ada4e9a50f84c3ac88f906eae4b6f8b7048cefbac8a10292f7aaeeff7cfc87ecd14afdd1c19718ff9b95dd18e792c9bf0fc1c591ab0595ecb0b90593dc8ff7038d8de9ef01b4c0bbe10184afa3a53c95becb248cf2ad12f4bbf308cc9b9d059490ab01dc85b901dbaaf7018890a12db08b2befcb1b9ced0cb0830989cf04908102bce701a5f901f200060298018b01001c029801d401000606ce018d6ef3098602a893e9efcb9be501d99789afd9a5b962dbf8cfeeb3f73b9dc8aff5b8e11f83a5f4c3cebf0e8d919dd8f59108bb8aabb5acd702e983b991e49d01e1e1e5a596e101e088b2f886eb01dfac9d8e82a54ba0ccb787cb4ad890fdacf92d93c7bad1ad14c3899ad3c30f86c2be9b8f06ebd8b3c6c1048db585aaa702939be4a8b97d8cd0c0f74b87c9f3e11982c3a6cb18eab7c1f90fc3ccaeed0596c48fcf0594b3cb81038dc2bcc901b4d8b2e70184c0e9c33c9dbbcd2491d6fb12f6fce508cdad8b0594e7ed01dca2cf01dbc8810188a2a72db68d2befcb1ba0bb0cb1d5098ae90490c702bd9101a68f01ee0006029b018d01001c029b01d101000506c601bf02000f9d6f83098602aacdccf9cad2f501dafd96a5fb818963c4c4a8c3c6a73bdca8fedbddb11fa495bca3edef0e9c89e19bf7e108c485edc3fb8702ec81f9ebfead01e3d0fea69bb101e1f5e5cfa1db01e198ee91c1b54bf0aa8cdebb4ba7a1efe0c92dc3b2ee85bd14d8e8c9a5b30f96bbcfacbf06f2f898b7910491e1dbbad70295bfaff4897e9195e3a74bd78d88b1199d84adbb1984df85c90fd4869afd059c8288ff0599efa3d10390e7d29901b697eb970185cd9bb33cdda3dd24b7fbeb138b83f508d6bbfb059aa3fd01de8bff01ddb0d10189b2d72de69d2befcb1bbdab12ccf30994b90494f702bfe101a7bf01f20006029b019d01001c029b01be0102000010bd02000f9f6f85098602aaf4e9aaeac9e701db99f7f4df9cc363d1cde3ce98cd3be49588c8c1fb1fa8a3b59ff1e50e9df8e9d4a88b08c595a5e5e4ed02ecb1e1f7a1cf01e3eef1b6abfb01e293bbfa958901e1b6b8a1f9a74bfaa5e7b9a94bb193fe87832dc9b0a4bbff14dbc4bf8fd10f98bae1bed506f3ec95859b0492a7a69cdd0295e3e9adc37ea1deb7cd4be185bafb19a0acbea9198883fe830fd68db8bf059cd9e895059ac6dedb03919ca4f301b6afe29d0185dee1d13ce5a0df24bce0b9138dc4e708d7cde9059afbbf01dea99501ddcddb0189c4dd2dec9f2befcb1bc0f912ccf30995d30495bd02c08b01a7d565e32e2ba50f9f01ff001c029001bc01000604a401b56f9b098601ddd6a9d7adcac164e1b5edc3a1ef3cbab9f4f594a91fd5bce7f49cf70eb2bec6c0bbd908d1bf90d9f0cf02f0bfdaf3a5c501e6b7e3e7e2a901e4d9f1d28a8301e3fbe7d6e08d4ce7f6cda0e34c9dfb9bae812e8b93fb93d55e0007029301aeb1a986c706fde7efe0890498a4dcd39f0298f4e1a5c17fd7fdd6ef4cceb1e7a919c4e5f7e319ac9aab810fecdcfd9505a49eff8705a288e8c90395dfb2d1028fa7d1b101879fe69b3dbcfff524f1b39313a98ecd08e492a305a2be9501e0ea8701e08dc9018b8b9f2eaeb52befcb1be8d312e6d709a2f1049bbf02c3d901a9c701810006029401b501001c029401a30100050ac0019d02000fbb6fa1098601deaccec3da9cef6588d29ee398e13cd1fe92bbc2871fe1e6d2e8a8d90eb88bdfe9ccd708d4edb9bfae8102f1cf93958fab01e791bd98948701e5b2f4d2e48d01e4d4c68887e34d85e9ddb1ad4cbbd1c6a1af2e9d8c9eb79b620007029101b4aedfbd890780c3e5caa70499f5bcf9b10299e28dd1ef018089d7d3e14cec9aff8719cedeaaad19b68994af0ff2f2d5db05a6a69cc905a48f99e70396fdaadf40000602910187d4b8f53dd4f6fb24ffe0fd13b0d1a308e7c7ed05a4c4db01e1c1c901e0e4e7018bc1b12ec0bb2befcb1bf3bd12e6d709a6bf049d9102c4d701aa893c0006029101bb01001c0291019c0100050ebb010fc36fa9098601df9fd4feeb8ad765bcf88b8de1f93cf1aeb9eed4af1ff29eb6d8b8b10ebfc881cb8dff08d9ab9ac6d59902f38eb3c29cb301e88989d8d6af01e6a9cdfeb1c501e5caeec9e7ab4dadd8c89ce54ce399ffbb972eb581f891a35f0007028901bcaba885e1078493d882cf049c8be881c9029af3f3b7d70180cbfaa4f94d93fcc9af19dbfeede519c39cf6970ffb8fcbe305a98599a105a6ed868f0398cff5c74000070289019ad1ed3df4eb832592f3b513bad4eb08ec8fa505a7a2e301e2b6a101e1d98f018c89c92ed8c32befcb1c81f512e6d709aba7049fa902c5ff01aae1668d2d2ba50fc342001c02890193010006028901c96faf098665e494bcadd8eb3d88f2d7b5828d1ffec8a1ccc4930ec5959af49efd08dcd9c3ac92cb02f49debe4869901e8e2e389888d01e782d0ff8bcf01e6a3ccfb8f814dcbcbd8adaf4d80f0aaaec52ec6fa9bb4e9560007028901c2a8debca30786efcdeced049ddcc8a7db029be19fe4850180fdd4a1eb4db1e5e18d19e5f7a0af19cd8bdfc51081a5a4a905ab8cb6e305a8f3b7ad0399ededd5400007028901cfa4c73e8ce28925a1a19f13c297c108efc4ef05a9a9a901e38de301e2b0ad018cbfdb2eeac92befcb1c8cdf12e6d709aef504a0fb02c6fd01aba33b0006028901c901001c0289018d010006028901cd6fb3098665fea7b2c2fdb73d98caeb8ecba12086e493c4cbff0ec8f3abe4ffd108def8b3efe69702f4fdbbfaccdd01e99ec9a9a9a101e7bdfdd4f2ab01e6dee19bfee54ddfc38de38b4d94d4c6fbb92ed2f588a1ed560007028901c6a782e0cf0788d7c78981049ee7ddebe7029caa92d6f901819ee5cab74dc5d6c6a119ecc7c28b19d3d5d0b91085b3dfad05acbbf58f05aaa2adc1039ad7938940000602890188f2b1833e9cdc8d25aaeabb13c799a508f1e8cb05aad8ad01e3c88f01e2eac1018ce3e72ef6cd2befcb1c93fb12e6d709b1a904a28702c7d101abcf3c0006028901cd01001c0289018901010000000fcf6fb50986668bb0edcdcfdd3da0b6f4fbafeb208af28cc0cff50ecae2b49daffb08e087ec91cffd02f5ada485efff01e9bcbcb9b9eb01e7dbd3ffe5d901e6fcabacb6d74de9bee8bdf94d9ec6d5a1f32ed8f2bed8af5d0007028c01c8a694f2e50789cbc3d78b049fada8cded029ccecc90b30181afae9edd4dcfcef8eb19efefd2f919d6fac8f31087bafcef05ad93d4a505aaf9e8cb039b8be5e3400007028c0183f7a13ea4d98f25afcf8913c9da9708f2fab905abafef01e3e5a501e387cb018cf5ed2efccf2befcb1c97c912e6d709b2c304a2cd02c7fb01abe53b0006028c01cf01001c028c018701010000108302000fd36fb9098666a5c3e3e2f4a93db08f88d4f8ff20938dfeb8d7e10ecec0c58e90cf08e2a6dcd5a3c902f68cf49cb6c301e9f8a2d9daff01e89780d5ccb501e7b7bfcda6bb4dfdb69df3d54db2aaf1eee72ee4edabc5b3600007028501cca4b99791078bb3bcf39f04a0b8be91f9029d97bf83a70181d0bfc7a94de3bfddff19f6bff4d519ddc4b9e7108bc9b7f305aec392d105aca8dedf039bf58b97400007028501a783dd3eb4d39325b998a513cedbfb08f59e9505acdef301e49fd101e3c1df018d99f92f88d32befcb1c9ee512e6d709b4f704a3d902c8cf01ac91668d2c2ba50fd342001b0285011082020005028501fb02000fdb6fc109863dcfbfb0888ba720a3c5e2a8e7b90ed5fce6efd1f708e6e4bddccae102f7cc94c9c3cb01eaefef9a9da701e98dda8199ed01e8ade88f86834ea5a588df8d4dd9f3ab88cf2efce3859fbb53000701fe01d4a181dfe9078f83afabc704a2cee99a91029ea9a4e98f018292e298c14e8ba1a8a71a83e0b88d19ead89bcf1093e6adfb05b1a28fa905af86cb87039dc7d5ff40000601fe0189ed9cd53ed4c79b25ccaadd13d8dfc308f9e5cd05afbcfb01e594a901e4b687018de2912fa0db2befcb1cad9d12e6d709b9df04a5f102c9f701ace9668d2b2ba50fdb43001c01fe01fa010200000ff502000fe16fc7098620afefcd9cf39b0edbca8098e2f508ea92e6c2889302f8dbccebadb101ebc9c8cacf8501e9e6dd81f3f701e986c6c0add94ec39898efd74df7c9d5fbfd2f8edba8c3811ee8cba29db50fda9eb896ab0791dfa595e504a49fc9c0a3029f96d195bd0182c4bc95b34ea98ac0851a8dd8ead719f4c784fd1099fc86c105b3a9aceb05b18cfca5039ee5ce8d0291aeeef3018aa1efaf3eecbea125dad8c713e0a29908fd9b9705b1c3c101e5ebeb01e58da5018e98a32fb2e12befcb1cb88712e6d709bdad04a7c302caf501adab668d2a2ba50fe10ecb0ec50eb70983038101e701a5694d372321150f0b07050301150ff40102028100430101000100
      (by decide) ⟨938, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1847component_02Block17 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1847,1,true⟩,⟨1861,1,false⟩],1863,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1847component_02Block13 (.cons fangEightIntervalAt1847component_02Block12 (.cons fangEightIntervalAt1847component_02Block11 (.cons fangEightIntervalAt1847component_02Block10 (.cons fangEightIntervalAt1847component_02Block9 (.cons fangEightIntervalAt1847component_02Block8 (.cons fangEightIntervalAt1847component_02Block14 (.cons fangEightIntervalAt1847component_02Block15 (.cons fangEightIntervalAt1847component_02Block16 (.nil))))))))))
      34 2871 0x11a302000ecf6eb5098604f6d2a5f0a3f799029ed3f9f8edb69701d29bb7a5b6d2b35fc6d3a8a4bcdd39aab1fec98aeb1e83f5cebed4f50dd39e98859afb0898abdb9cdcfd02ddb99eb49eff01dac2f4b194eb01d8f0bec68ed901d897a390bdd748ebd1bb86f948a5bfc284f32bda97a3b7af13eee7d5f6a10ec8dd8be7e506cfcd9cd28b03fcc7f7caed028ab1efb3b3798b848bdd48d3b5d3eb189be79bf91884beabf30f83ec9bef0581a489a504ff9ca3cb0380e2b8e301aef2c8ad0180a0e8a13aa6988f22fda88912a9a19708aa83b904ffceef01d59aa501d4c2cb0183f2ed2bfbcf2befcb1ab0c90bfee708e5c303ffcd02b2fb01a0e501fb000602a001cf01001c02a001a201000504cb010ed16eb7098604f7a8cadcd0c9c7029efb96aa8dad8901d2b898f49aeded5fd3dce3af8f8339b29e88b5efb51e8883c7bad8eb0dd58da0bdcba50899bb93bec6e302dde986bfc2a101dae0e7c1a5b501d98e94f1828756000702ab0148f5cd95e1e748afb1d0abad2be094d9edf113f1c3cbe0bf0ecadc9df9fb06d0c199a09503fd8dc2acf3028ad6a8eced799bcce08348ddae86b5189f8face71887e3a4ad0f85f3b9b10581fbe8bb4e000602ab0181978bbd01af8abfb30180b2aebf3aae959123828cd712abe28908ab95a70580a6b101d5b7bb26000c02ab01efcb02001a02ab01cb01001a02ab019f010103000a13de01119b02000ed16ebb098604f8d5dbb484c19b029fc9efaef6b4f501d2f1f3e6d6eb895fedfabaa7bca739c1fcd697d7b11e90a2ea8cb3ef0dd8ecf685d1e1089bdafa83b18702dec8fe8190ad01db9ce6ae95b101d9c9d9fbdfdb01d8b4eda0f5c94989cce4dcbb48c39dfecac92bec94bcb7bd13f6fdd5d3b30ecedc9492bf06d2a9f1f19103fe999190d7028b9fb9de8979bcebd9a748f1a782b118a5e2abbb188eafefc90f8a83ccfd0583abeeff04fff3ded5038280dc9901afbac1970180d5c9b33abe95dd238bd9eb12b0e5f508adb9fb0581d5fd01d5f1ff01d4dfd5018484f32c81d12bfbcf1ab4970c80b908e6dd04809302b3a501a0fb65812f2ba50ed10ecf02840019029f01119a010204000911b3010f8b6f9f098602af91d0c7f2d0b101dea6c3cea9b2b56585f097fbc5bb3cd0a9db96f6bd1fe0f7afe1abe30eb7d995dae5ad08d4cf8d83a39b02f1c584abe18901e78b93be9cbd01e5acd184c3df01df8ed2fdcab34d83dbea89bf4cb9c5d6ebf52e9beaa685d9158181e2dfd70fb3f8e281f30780aba0f59d0499e6e0c6ab0299dab2c9b501808696febb4cea8de5bd19ce84ccbf19b5b08cf50ff2bafd9905a693d4b30593dc8ff70396f2998501ae0007029401d0ddd73dd39ef924fedfaf13b08db108e7a8ff05a4b29901e1bbb301dbaaf7018890a12db08b2cf9f91b9ced0cb0830989cf04908102bce701a5f965e32e2ba50f8b42001c0294019b01010000109902000f8d6fa1098601dec3fff7f39bb36593a2f0d7a3dd3cd8aec3cdfbeb1fe592a3b583f50eb9ce908cbbfb08d5e289d4a3fd02f1f6839c8bff01e7a9e4f485eb01e5cb84faa9d901dfac9d8e82a54d8df6fc81f94cc3d6fe8df32ea1facab4af1583e6a1e9a10fb5fe98e6e50781a28ba38b049aae86e1ed0299ffdefcb301809793f2dd4cf4a5c4eb19d1b796f919b8dfb4f30ff4c8d8ef05a6edc8a50594b3cb810397a891e301af000602940187e2dba13ddbb58f2583d38913b2d69708e8beb905a58bef01e1d9a501dbc8810188a2a72db68d2cf9f91ba0bb0cb1d5098ae90490c702bd9101a68f3c00060294018d01001c029401980100050294018702000f9d6fb1098601e0afe2c4c1e3a365feb8b6b595ed3d98d58786a6db2086e9c0d2c5850ec8f5e399f0eb08def9eedcaa8d02f4fdfa9ee3af01e99ef0a2d0db01e7bea4a8d9a901e198ee91c1b54ddfd08bc5c94d94e1b89de32ed2fceda9df159a8a9ab5f10fc6a9cf8df50788d8de91fb049ee8b8bdfd029caac294a301819efb94ed4dc5e3bfdb19eccbeac919d3d9f4e31085b6b69f05acbce7b50599efa3d1039ad7d7d301a9000602940188f2c7f13e9ce6bf25aaf0d913c79cc708f1ea8905aad99f01e3c8b501ddb0d10189b2d72de69d2cf9f91bbdab12ccf30994b90494f702bfe101a7bf3c00060294019d01001c0294018601020000108502000f9f6fb3098601e0cd9eee8bcca1668beb8f90f48f3da0d9efbdac89208b84b4a69d970ecaeaddcbc7b908e08cebadaaef02f5aef98f8ea501e9bdc1d8ba8901e7dcd89ebfa301e1b6b8a1f9a74de9eb9dbe834d9ef2dfbfe12ed98d91d8b5159ceed9bfbb0fc8af85f2e70789cfc8bfe9049fafded9bf029ccfeec7a10181aff8898f4dcffb9f8919effeb58319d7899ce11087c491f505ad96dba7059ac6dedb039b8dd0b1028eb883ff018984c5bb3ea4fcd525afe4b313c9e5ad08f2ffc305abb2f501e3e6a701ddcddb0189c4dd2dec9f2cf9f91bc0f912def90995d30495bd02c08b01a7d565e32d2ba50f9f01f8001b028c011084020005028c01ed02000fb56fc90986679f98df8281853df98eec9ae78320b9acacbee6dd0edff19fee809308ecddc6a8b3a502f9c9ece2e6b701ec8ec1a8c18301eaab93aea0e101e3fbe7d6e08d4eda95e2eb814e8eb18fb5cb2f9cc0a1d9e75a0007028c01deeae0c8cd0793eadab8a304a5c0838895029fead6f88b0182ead688854ec080b8831a95aae88119fc91d4cb109edb82a705b4f3d68d05a288e8c9039fdf80bb0295ffa2db018acaaae93efef0c725e5dd9113e6868f08ffebc105b38da701e6af8d01e08dc9018b8b9f2eaeb52cf9f91be8d312def909a2f1049bbf02c3d901a9c701820006028c01b501001c028c01ec010005028c01e702000fbb6fcf098667c7b0e9959beb3e919da5bff78d20c5fd87b9ef930ee5d08f8383fd08f096bc9bb5cb02fadce9b3e79901eceab5c9fd8d01eb86af8fd2cf01e4d4c68887e34ef8e798d4af4eace5859bc52faef18ee5e95a0007028501e4fb84f7a30796cf99c1ed04a795f5dadb02a0dadc918501839dcce4eb4edec7d68d1a9fc2c7af1a869fccc510a58495a905b781b1e305a48f99e703a180ead540000702850180a3c73f97b38925f4b89f13ede0c10983abef05b59aa901e788e301e0e4e7018bc1b12ec0bb2cf9f91bf3bd12def909a6bf049d9102c4d701aa8965e32c2ba50fbb42001c028501e6010005028501df02000fc36fd709863eb1b0c79c8cc520d6e8d688cfdb0eeda3f8c9deb508f4e2aedfb8d302fca0e4f592f101ede4fba1a2c501ebfffee6eab701e5caeec9e7ab4fa1d3e0b6974ed5aaa2a3bd2fc7b2a0a0c153000701fe01ed90e08aeb079aaac2f9a504a9b38ec8e302a1f08ddcfd0183e1c0b5f34f87a6d3c51aad8cf1971a93dcecbd10adbb848105b9e981ab05a6ed868f03a2d8cdcd40000701fe01c899ef3fb88be12688878713f883d9098881d705b8818101e880ab01e1d98f018c89c92ed8c32cf9f91c81f512def909aba7049fa902c5ff01aae165e32b2ba50fc342001c01fe01de01000501fe01d902000fc96fdd098620e3b9b183d8910ef382e7dee29f08f89ba4d2baf902fdb3e1c693d301eec0efc2decf01ecdb9ac89ca501e6a3ccfb8f814fc0a5969fc54ef3de9889b72fd9e38dacc31fc9e3b3d5870ff3a184b9c1079d8f8282ef04ab89819ba902a2e092f5f7018494b792d94fa5edf1cf1ab7a4d0c51a9deae4b710b3e4978305bbf6dd8105a8f3b7ad03a3fab7e702988cfeb1018bfe92cd3fd0cea32696e29513ffde8b098bc28505ba8e8301e8da8101e2b0ad018cbfdb2eeac92cf9f91c8cdf12def909aef504a0fb02c6fd01aba365e32a2ba50fc90ef90ec50eb70983038101e701a5694d372321150f0b07050301150fd8010200000fd5020801030101011a04031906011c047e1b03020108381e030118050fd3022504261e1e1206020402010101013a06040204080404060218050402b800410101000100
      (by decide) ⟨931, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1847component_02Block18 (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1847,1,true⟩],1869,4⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1847,1,false⟩],1849,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1847component_02Block17 (.cons hcut01 (.cons fangEightIntervalAt1847component_02Block7 (.cons fangEightIntervalAt1847component_02Block6 (.cons fangEightIntervalAt1847component_02Block5 (.cons fangEightIntervalAt1847component_02Block4 (.cons fangEightIntervalAt1847component_02Block3 (.cons fangEightIntervalAt1847component_02Block2 (.cons fangEightIntervalAt1847component_02Block1 (.cons fangEightIntervalAt1847component_02Block0 (.nil)))))))))))
      34 1800 0xf8b6fa5098601df82a2a1f880db65afc9e0f0ddb53ce9aca0c3d1d31fee84f2c8808d0ebdd3d6fde8e308d898cde58bd502f2ddc4ccaec701e7eac2a08bd301e5acd184c3df01dfeadccd93bd4da3c0e083f14cb9c5d6ebf52eaef3d39bf71589d7bd8cd90fbaa6c6b3fd07839d94aef3049bc4d982c5029aced399db0180bb82f4b54d89e892d319d8cdb0f119b5b08cf50ff2bafd9905a693d4b30595ecb0b90396f2998501a70007029101d0ddd73dd39ef924fedfaf13b08db108e7a8ff05a4b29901e1bbb301dc85b9018890a12db08b2cf9f91b9ced0cb0830989cf04908102bce701a5f93b00060291018b01001c029101930100060291018d6fa7098601df9feae0a492bd65bd81fd9c88b33cf1b4b1c485851ff2a1c4cea79b0ebfc9b6baeef508d9ac8789dc9302f38ed7d8c9b101e889a0a89b8501e5cb84faa9d901e088b2f886eb4dade08db3d74cc3d6fe8df32eb586bb9f81158cbd8fa5af0fbcace98aab078494afe1e5049c8c9cd4a3029af48f81bd0180cc86e9b34d94848c8519dc81aed719b8dfb4f30ff4c8d8ef05a6edc8a50596c48fcf0397a891e301a5000602910187e2dba13ddbb58f2583d38913b2d69708e8beb905a58bef01e1d9a501dca2cf0188a2a72db68d2cf9f91ba0bb0cb1d5098ae90490c702bd9101a68f3c00060291018d01001b02910110910200060291019d6fb7098601e18caed385a0cd66a8c3dff6e0a33db1f5b9c7a095209486d580e08b0ecef7b2a3a08508e2c7d1aee08302f697f0baa08101e9ff90e9969501e7bea4a8d9a901e1f5e5cfa1db4dffdaf8b2874d94e1b89de32ee69cfbb7d115a2eaa0eadf0fccdefebd9b078bce8af8f504a0c8b9e293029d9fedbfcd0181d4a691a34de5e3d79519f7a19d8719d3d9f4e31085b6b69f05acbce7b5059c8288ff039ad7d7d301a5000602910188f2c7f13e9ce6bf25aaf0d913c79cc708f1ea8905aad99f01e3c8b501de8bff0189b2d72de69d2cf9f91bbdab12ccf30994b90494f702bfe101a7bf3c00060291019d01001c029101ff0100060291019f6fb9098601e1a9f791b1b2af66b5fbfca28ba13db9fdcac7d3c72098a3a78787990ed0ed91e0a69708e3db8ad3b0c102f6c983c6baeb01ea9deef1a5c701e7dcd89ebfa301e293bbfa95894e89faa5e1ed4d9ef2dfbfe12eecafe3badb15a5cff383b50fcee5a193c9078cc5a6abe704a18ffdb3f1029dc5a9a7af0181e5aa86a14defffd0c719fad59aed19d7899ce11087c491f505ad96dba7059cd9e895039b8dd0b1028fa7d1b1018984c5bb3ea4fcd525afe4b313c9e5ad08f2ffc305abb2f501e3e6a701dea9950189c4dd2dec9f2cf9f91bc0f912ccf30995d30495bd02c08b01a7d5668d2d2ba50f9f01ee001c028901fd010006028901b56fcf098667c9e6b3fee48b3e92d785cc88ed20c6deadccb5b30ee5fcabffe9dd08f0b180e6a5eb02fae5d5cce1f901eceff9caceed01eaab93aea0e101e4d9f1d28a834efad398efcf4e8eb18fb5cb2faffedbdcc9560007028201e5aa9ec9c30796e4d3dbcd04a7a2e5b6fb02a0e1bb9ce50183a0d58d8b4ee0b387ed1aa09182cf19fc91d4cb109edb82a705b4f3d68d05a49eff87039fdf80bb4000060282018acaaae93efef0c725e5dd9113e6868f08ffebc105b38da701e6af8d01e0ea87018b8b9f2eaeb52cf9f91be8d312e6d709a2f1049bbf02c3d901a9c7668d2c2ba50fb543001c028201e5010006028201bb6fd509863eaaefb8cda38320d3b4a3dfaadd0eebddcab6fc9308f3ebacd497a502fbf98ef1b2b701edcc93e2fd8301eb86af8fd2cf01e5b2f4d2e48d4f99b1a0ff814eace5859bc52fc2b793e5e74f000701fb01ebbd86cccd0799caa5f4a304a8f9b0ac9502a1d1eed48b0183d3e0ec854eff86f4831aaaacfc811a869fccc510a58495a905b781b1e305a6a69cc903a180ead50295ffa2db018b80a3c73f97b38925f4b89f13ede0c10983abef05b59aa901e788e301e1c1c9018bc1b12ec0bb2cf9f91bf3bd12e6d709a6bf049d9102c4d701aa89668d2b2ba50fbb0189001c01fb01df01010000000fc36fdd098620e4a6ebf8c7950ef3b4c8ab94db08f8b991e6d99d02fdbddba29ddf01eec78c83bacb01ebfffee6eab701e6a9cdfeb1c54fc2aed6be994ed5aaa2a3bd2fdb82b3f28f1fd6e7afa5a90ff3d691a685079da793bfeb04ab97bef38d02a2e7ddf393018497f0bffd4fa7f6d9cb1ab7fcf3991a93dcecbd10adbb848105b9e981ab05a98599a103a2d8cdcd029980ca9f018bc899ef3fb88be12688878713f883d9098881d705b8818101e880ab01e2b6a1018c89c92ed8c32cf9f91c81f512e6d709aba7049fa902c5ff01aae1668d2a2ba50fc30ef90ecb0eb70983038101e701a5694d372321150f0b07050301150fd7010100000fd102060204040101160b5d021d5d0402011d02720f0114050fcf02060204271d020108090b010370141b410712070114050fcd020502b600410101000100
      (by decide) ⟨924, rfl⟩ (by decide +kernel)
end

theorem fangEightIntervalAt1847component_02_closed (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1847,1,true⟩],1869,4⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1847,1,false⟩],1849,4⟩ : Box).ClosedBelow (10 ^ 21) :=
  (fangEightIntervalAt1847component_02Block18 hcut01)

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1.H1 := by
  change (rawFangClosedBelow [(3, 1, true), (5, 1, true), (7, 1, true), (11, 1, true), (1847, 1, true)] 1869 4 (10 ^ 21)) → rawFangClosedBelow [(3, 1, true), (5, 1, true), (7, 1, true), (11, 1, true), (1847, 1, false)] 1849 4 (10 ^ 21)
  intro hcuts
  have hcut01 := box_closedBelow_iff_raw.mpr hcuts
  exact box_closedBelow_iff_raw.mp (fangEightIntervalAt1847component_02_closed hcut01)
