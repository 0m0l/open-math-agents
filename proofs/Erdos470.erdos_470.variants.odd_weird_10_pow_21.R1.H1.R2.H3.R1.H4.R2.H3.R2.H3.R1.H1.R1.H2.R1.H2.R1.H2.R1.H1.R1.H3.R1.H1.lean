import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
  private theorem fangNineOnceNoAnchor1component_139Block0 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨13,4,true⟩,⟨17,1,false⟩],85,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 225 0x4cb2b9df03d09086c30206b7c919be0f000c260106fbe6a19710968492a50598e4e2db0eb382d3e90405e8f018bd030400891e000733010601bd0109290103b18bdeb50388c6ecf10220cf05a203040089130007019e01050194010700040307050011018f0101c8d1db9b04fecbbedf0205c7d017f7030400890595c8d0c10184a8908d02059fdc17d92400054a01d2f1cf9504b7e9be810204fadf179f030400890104008117000a3e010828010c85d9fcff0e9ec8fbcd069ae2a8a308b3d1a6f10404ebc916e107bc0304008920000604010600040304030600170101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block1 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨79,1,false⟩],91,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 181 0x1aba4f3f902cdbec78502079fe81b8710000c260102c7b0ddf104e081f5930fdb97e9bd11f3e980df0406c79519fe030400891e00086b0118acb3a50126f205d9090008320119a4e2d3ab4c97bcea8f0246ce07d70f00061b010701000534010582e8cf8305a0b9afe70224e005cc0f00083e0104033299bfb364d7fcd70204f0e4178803040089000016000824010403040307000403070078d7f0d102b79881dd021def05b80304008904031e00190101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block2 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨73,1,false⟩],91,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 224 0x2d38ab5cf01d9b7a2d30207ec8a1c9210000c260109e5ecabf7079cc38ff50dae86d09b0ae4ddb49904078c911b84030400891e000870010388ad93012a8b05f709000832015df8f6f6fd429ab397d9024cb507ff0f00061b01070100063a01ddc6898502f4d3ff810227e205e80e000843010403018979008216e8b6d52ebeb5910205a49217ff1500064b010824010403040307000403070054f2bb870195ded5db0220a905d40304008904031e00062b0106b585bce90288b094db0fa0fe8c950af4a8e487041bf005ab0304008900000000010800812500190101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block3 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 180 0x56a018004030403008002c10c01c22b64029f3c4410100f020c0018000e018d0103d50201b37f01b0340a01c001a021080503d30201c501e8019d019502cf205917101010010c0503cf0202c001d0450a0501aa6d01ba7010280701010e0506000004030000000002e3025b018c0c02a24f20019f02080502e102035b000906010701000a0601010800810400080c01018d020104000d010105040104030900010700810403090b000a01010061020100000600
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block4 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩],85,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block3 (.nil))
      13 171 0x4030403008000000000029302010e000a019d010105008100007f020109000501010504010403080001b89dabb909fdd3a4cb0982eab2a506d2e2d7b7043a9106e2030400890403000011f2d1c6ca8103ca90a7dbcd020dc403a20304008939b7f6c920b9c6b50207dca91bf6480006200104030000000004037b6f008210c6e1e103a7e0ad02039de512881a0006140168e9c6b14ef8c1fd0236fac44ac00304008912000f0101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block5 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨73,1,false⟩],81,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block2 (.nil))
      18 219 0xbebd5fea708c68deef504f8ac978b01d2e487d9040c94a320f2030400891e0006040107000403040300800000000001c702130f06955e018b484801c927010a05021f0006120104030903000d160109000108008106000d01010504010403080001c4f2daaf02e1e881e30233cd06b0030400890403000022adeba8d7e7208c82cdf7bb020c82038a03040089628bb9df28caa0d30206eda31aa73e000620010403000000000403696700823bb8e78727eba89b0202efa611831a0006160101f2efebb701a4c3ca8b0230e4914698030400891400130101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block6 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨13,4,true⟩,⟨17,1,false⟩],75,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block0 (.cons fangNineOnceNoAnchor1component_139Block1 (.nil)))
      17 320 0x19afe0d10ba8c8fdc302cea4c4ad6fb6ec8f040b9e891fcf030400891c0006040107000403040300800000000001a5020100000108008100170005040104030800019f968ba902f3e1ccd5022fd706910304008904030000040363e8ecb957f9c3a50206aad219a5030400890000040333001401cb0103bff48b870984ac8d850afeb6acdb03d4e7b9c90409939b1de51a00055a01b78ad2af0298afdefd07b784f2c30b86b0f4a1040888881cc40304008908e88aa9d305f6998bf904aae9ecc701b8f8ceed0407cbf81bfb030400890ab1f4d98906b7b0c6eb0caee9d5f508b4a5c3d7040795b81bd8030400890bc897ba8d0af0c7feb707babad48906e2eb98b30406e2f81b957300051d01f4f4cbcb0ce6eb84f102fa98d9df7e889df50406b4f41af5030400890104008120001301010504010403060300080101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block7 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨71,1,false⟩],91,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      17 221 0x58e97e4b105d9a6a6fd020888ae1cc510000d260197c5f1b907b6c8cfbb04d1c4d99507f0c7b7970407a5dc1bb4030400891d00077301056901000038c2c9f1b30ba6f596d7024ec8088d1100061b01070100064801c1ae9dab01edeca9ef0228f205f30e0008510129cb88bcd6cd2ec0f19095a90209e502f103040089199bb2db429db5df0205b79718aa030400890000040300002d00063d01040307030005370103cee3a5895cc787b502219d05df0e00061b0106220103d5d58c87038080cf9b021cd505b5030400890403000000000403071c001e0101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangNineOnceNoAnchor1component_139Block8 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨71,1,false⟩,⟨79,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 162 0x52901800403040300800700051501cf040103000b7501bb010005080104ba04020000040700051c01039b02018e48120501890190700b052e01020c050399020300001a00095001a701871f029602811f131d180288302f01010e13000501010e3b01152e01fe02a6115102b02e02010a0e000a0101092601080c010195020104000c01010a0e010107008100050005040104030903000801010065020100000600
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block9 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨71,1,false⟩,⟨79,1,false⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block8 (.nil))
      13 223 0xa4601059f0200000403059e04020b00080101064701000001ad02010000010800810c000a01c4016f020103000a3601057601800000000002b50202a5018b33019e07410701080502b3020300000105008101850201230005010106040103080004c7d1b708feb6850c9f8b8b10d5efd9043be306ef030400890403000012eea29b98a118fec7cbf8ed020ea703ae0304008929f8c4bb0107f8941ca8030500890000040300000000040301827100823bab958f42a0e1830203a9b912a9600006160101b9ad82ff028cfd83b30238c0d84bc5030400891400130101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block10 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨71,1,false⟩,⟨73,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 115 0x2000c04010403008004000601010652010add0401000004030000000005c5020000040305c404021700060c01072901052f01071901b70264018c01de241c6803e20630110a05021200071801080100060c0104030900010700810800080c0101b1020104001501010071020100000600
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block11 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨71,1,false⟩,⟨73,1,false⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block10 (.nil))
      16 276 0x10e7020000040310e604020b00097b01d30201000002c6223d02ae4942487c16010a00000001ff5f02ca038c440191722208220008510108008103000843017d01000c550105019b01800000000003c30202b7205501831801a902a018080503c1025804a82f2501a901cb795e19190a050429000a01a401019b0200060f010901000701910167020100040006040103080004dbbaf106b590b30ef5bbfd10cf91bf043d870792030400891c00062f0102a5e7d481b707808db1eccb020fbe03bf0304008958d2cbc14ef5a18d0208cbd71dba2300062101040300000000040301967800820c87e69938e6be850203ccb513871b00061601018986b5a90283a8c0d5023d93944ecb030400891400130101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block12 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨71,1,false⟩,⟨73,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block11 (.nil))
      15 113 0x80180010a8ff90405889302010004030587fc040300001300060401008002000a3b010e060101f50201000003a97503373101eb455801983018182f020e18000a0801082e010c2a01e9020103000701010b14010403040309000403090900050101060a01018502010400050101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block13 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨71,1,false⟩],73,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block12 (.cons fangNineOnceNoAnchor1component_139Block9 (.cons fangNineOnceNoAnchor1component_139Block7 (.nil))))
      18 212 0x3ebf4b0c909aabdb68b0b879ce7b503d7def7e7040cc08e21ad030400891e0006040107000403040300800000000001d7020110000c01a301710201030005010105040104030800039fd982a103eb86deed02358706bc03040089040300001e93b1dc88c70dfea29ced9b020cda0395030400891ea890b157d2cebd020785fe1ad63e0006200104030000000004036d69008225b29e893deefcb50202f9d311a11a0006280156dd869f01f9a09dd3025ab608b9030400890befbe839902aff2e7850232948347960304008926001b0101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block14 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨61,1,false⟩],103,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      18 265 0x29d7e2c70132af06be0900084a0176a8a9609795025bb908df030400890f00061e0105a183bec320d4f0eaa70207edf71cff030400891400084101000001ebb2faf102eb9b9bfd022fcc06ae11000a3e01328dbec11bcae0cd0206a9931a9f0e000a3e010a019e010403070054eaa7ab02ded4dfaf0226d706981200083f01040307e7f39b139084df020591cc19c50304008900000403180006700103e999c3c50995a9cfef06cf98cdc10bfba8d9eb0421ae05eb19000a3d0101d8ec8680b106cf84e6c4d32baf9ae6bd05a1c7fbaadf042c9306ef030400892000051f01d3b4f4e304c4f0ccc7021d9305d003040089040300000000040304030700010200812200210101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block15 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨61,1,false⟩,⟨79,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 130 0xa19012fcf02000508012fce0402000004030800061601071c01ef020103000d6101056d01072601eb0201d102e23302e51a204301b00e030a11000731010e510106008103000b4301e102713501fa08100f01e401ee08050210000d01010504010403090001080081080005140107008104030906000c0101000183020100000700
      (by decide) ⟨45, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangNineOnceNoAnchor1component_139Block16 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨61,1,false⟩,⟨79,1,false⟩],85,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block15 (.nil))
      13 225 0x4030400091f018104020005100108540101bf020104000801010504010403080007acc9b3d50593869c9f03a6a4e391018ce1cbdb0437aa07b4030400892100081c0124dedce507acc5e102099edf1ec60e00061d0104030200063d0101ef85b4f169e4bebd02018a800ab70f0006240117b7d5f90103ef9913e2030500897497bb9dad179ea5b9890241e2b051c01e000848010403069bd89ac105bf82f28d0212aa8d2b831200062e0102a2e8b6f305b2b6f897020e93c625e70304008903baf7a7b0fd03e3e0ac90990208de88b902d085030400892c00110101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block17 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨61,1,false⟩],81,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block14 (.nil))
      16 289 0x4bcc6b4ab05cbd7c5c10b97ad9baf0ca6beacc5040ec6b623fe1a000c01f30108019b0103a502044f4201e15e02a26001f001ef020a0503a3020317000901010730010197021d02f17b02e9340196601701010a0502000001c6125202ac3d5a01a4010d0a0a23000532010900010500810600066f016502010004000504010403080003f3c9f303cec0d7023aa506fd030400891500081c011ad8c7a34bcbc587020899ed1c0d00073101040300000000040301ba909bf701d393ee8b027abf09ea170006140135fab69b39d08d9f023ab0bf4ce40304008912000c4c010187feb2b31b99a3d70209b1cd1ee50f00082601052201c7bc898b059be8b7d108c1c6a0af0995f2cef50408bee51dc903040089040307000403072400100101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block18 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨61,1,false⟩,⟨73,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 105 0x50a010002bd02010500082d010901010a2501b7025b081202c24301c201cf2c40410a05020000040300800403091b00090d0102a502010400060101111c01080081030005140107008103000f0101000197024b085c100801881007691010100f020e050200001800
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block19 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨61,1,false⟩,⟨73,1,false⟩],85,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block18 (.nil))
      14 229 0x200086801050801ed0201000000000108008100000106008111000a01010504010403080001a2fee3e304bebd938903d1e8d0c706eda6ffed04338407da030400892100081e0113a7d3934a8ec7b70209b8971fe30e000a47010641010286d4c7a76ec18efb020195ac0aed0f000628011ec8fd9b068ecc9f020497f314c803040089748ee1efcb179cc6e38f024796a654e42200084801040308abebb19703d18ed3eb0213eaf72ce11200062e0105b0e882a3068283d4870210c9c928f50304008902dfd6b897fb01c096e4a3ff0209b9fb8f02ddca030400892c00110101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block20 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨61,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 116 0x40304000a170104a5020005080104a40403000513010080040300000600071101f1020000040303f004020a0006240103ce31170803029502c32401010a00000004b201dc46630f6c520e140d0a1e000f1c01000001c70201060013200107008104030906001801010001bd020100000700
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block21 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨61,1,false⟩,⟨71,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 143 0x40302e90203964801fc018701f80e4009080502e7020319000742010b6c010b4201df0201f501c92f018d580297100185080502dd021b029c023902ed7e4c01bc0194010a050400000403008000002d000534010f3d0102c90201000000007332018202814b700a0e30190a1500060101060e010504010403090001070081080011010100019f020100000700
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block22 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨61,1,false⟩,⟨71,1,false⟩],85,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block21 (.nil))
      16 208 0xa6f010a01db01028502019a01ec019202a0075101f81206010a050200000106008100000000018d02010024000504010403080001d0e7cbed7081dfc90233e307e8030400891600081e012595d5bd3c8fda990209c3b6209c0e000a4701064101019fe9a0a91ffbb9d5020199c70b800f000628010fe1f2b531feb2f10204a6ff14ec0304008949f3a3b0856383c0bf81024996f655fc22000831010403049386e5f96a9afae50214b2ba2db1110006180107d8f2b2d508908082910209dc85e602e2bc0304008916000f0101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block23 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨61,1,false⟩,⟨71,1,false⟩,⟨73,1,false⟩],259,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 192 0x601a3010080020006510112dd04010400051d01800403008005000834010ceb02000508010cea040200000403000005be01ed4a061001fe473017020a000000216d7f05ae601727030800000028000e20010108008104000b1c0195020103000901010f610102910201b621544a5301ee17019f3c0a01020c05028f0203000004031c000833014502c71c2101b001e61e08080c00061a01970124124a44267e240d0301ec242445020101120000000018000504010403090300120101000100
      (by decide) ⟨129, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangNineOnceNoAnchor1component_139Block24 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨61,1,false⟩,⟨71,1,false⟩],73,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block22 (.cons fangNineOnceNoAnchor1component_139Block23 (.nil)))
      16 191 0x2830203cd4c67610101be0a0610010a050281020315000629010a170105b5020005080105b4040204000665010403020006010106550104e304030005018d010900010700810600053901d90201000001f01c173701b9018835010800000001fb01bb70057502b2480201cd5124250c25000701010d1e01cd0100060e0104030080000003dd020100000c000b2401ae130198029701d802ac01ca03080e00080e0106008103000a170101bb020100050005040104030803000a0101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block25 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨61,1,false⟩],63,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block24 (.cons fangNineOnceNoAnchor1component_139Block17 (.cons fangNineOnceNoAnchor1component_139Block16 (.cons fangNineOnceNoAnchor1component_139Block20 (.cons fangNineOnceNoAnchor1component_139Block19 (.nil))))))
      19 167 0x403665400820403040307000403070f00066e018000000395020301947b27039955483602d02f01010c050391021a00065201906e01a50a018301eb160602010a0e000936010901000c4b01af0201c83d37710414301301951830010c05021300144d01040300000000029f0202c503f8774f01d9187731080502000000001b000912010800810000010600810900081501019502010005000504010403080300120101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block26 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨59,1,false⟩],109,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 211 0x601ba010403070024f6b38d03b5faf7e90227ff06a6120008480117b6c1accb870bd587f8c9db020bc303b00304008920ecf5dd17c8c2f90205a7f119fc2300063b01040302000737018b94dbc302c0e192a70222bf05f80e000850010403018f0188008229f8e0f32ab0ea970204cabb18bf030400891a00065a0103dea097ecd702dee4efe8ab022dd306fe030400891500051f0190cbf095019f9cdad1021e9105dc0e000a1e010403040307000189f282891bca80b50219c105be030400890403000000000102008122001d0101000100
      (by decide) ⟨54, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block27 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨59,1,false⟩,⟨89,1,false⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 251 0x5019f0180010008100104a10401040006010107018b0105008103000d01ec016e01d5038d7b01ed01ee332225010a0f000501010660010901000901c4016b0201000400050401040308006df3c5850294f6cc81023988078c030400891600062f0107a590ddd4ef06fbf4c2bba30212b203e70304008953dcc8d521deed910208bdb81da22300062201040300000000040301a17c00824091b1c70180e3f1db020182f90a951c000628010e89f98d3091e9e90203c6ba12f70304008973cfc8f0dd68d3d9faf9023cade64e8922000825010fceea8b0111b28929f40305008901f3d7e7f530deaeb1020bc3db228f0304008921000d0101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block28 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨59,1,false⟩,⟨79,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 118 0x901010e270195020100000403040309001b02bb210388086801f86018190a19000e2f018f024d4001955f0288341020031c01010c05028d020300000403000000000403090022000c1c010281020100000106008100000107008110000b010100018d0201c85c1c0f262d262070310a050200001400
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block29 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨59,1,false⟩,⟨79,1,false⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block28 (.nil))
      16 338 0x501e20180000002d3020181555901ca6e1e0499018730190a0502d102031a000c7101090001080400075e01084e01a1020103000a5701129b0200000403129a0402000001d502029e01f76201d36f018130301812040101010e05022500051701940e33164e019b482702882712010c0f00070b010106008104000a01010504010403080002a9dcc0b301878ae1d702358307c4030400891700062f0113d2b282c5f912cfd1b2fee50214dc0485030400891382d0e314e6bbc70209c6eb1f882300062301040300000000040301d20188008239c9e8a101b9b8fdad020193c20ae41d0006280127c3a2eb1ec8c9af0203fffe148c0304008979d48e9a9b69ee9b839f0243ffdf52ef22000840010fd6a6b110ddd8bd0213cbee2cbd0e00051301a5e1a7c53ae0a1c1020ed0fa26b8030400890284fcf2ebcb3498fdaf8f020983fbdc02d5d8030400892900150101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block30 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨59,1,false⟩,⟨73,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 156 0x61f0100000383024c029f7c01bf01b502882a3648010a0502ff02031900061601061201073701f502010000040300800900086c0101dd365f0801e5120402a0302f01010c00001200133f0102dd02594301d5340f01e101c01b05110a0502db020316000816016e01a81c01bc019c25042b18010a0e0012010105040104030903000c1c0107008100000108008109001101010001a3020100000700
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block31 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨59,1,false⟩,⟨73,1,false⟩],85,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block30 (.nil))
      18 306 0x4030400095501c605dd115c4701ca02fd4d184818010c10001102ab01028f02049d7002c201e1404602010805020000040283144c552b02ec760c0806010c2200060c0106008103000801ef01019102010005000504010403080002b1f2c9d5018386e69102328907eb03040089170006310115a8c8d1cadf11edb58686d302148604100005610148fc95a541cad3a102099ee820a80e000a4f0100000200064701028c0192008201d19e9af729ecb8cb02019fd20b9c15000628011585cbdd1aefb7f90204aa8814f403040089558fc1a3ad7dddbeaf890249cb8f569a2200084a010403018e76008208fe9189a705dd8fafbb021599fe2ea31700062b0102ab888d953be882d1021191bf29cd030400891397dcfcfd79dff9a4990209e2fd8f02e3ba030400892900110101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangNineOnceNoAnchor1component_139Block32 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨59,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 167 0x61301000006cb0400063501ca01000a350104f34008018401c403251801b40c4040401010011015000d3301068f0200050801068e04030005130100800403040008130105a9020000040305a804020b0012650104030903000538010b5801e102643d018c541501c602030805020f00061101633501871801a8112018080b000a2e0107008104030900038e0e02933801f802c6243314020a16001601010001d3020100000700
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block33 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨59,1,false⟩],75,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block29 (.cons fangNineOnceNoAnchor1component_139Block27 (.cons fangNineOnceNoAnchor1component_139Block26 (.nil))))
      18 250 0x8aa9fb2fd0289d496f709b0f0ea890390a5ce83040f85c724cb1a000c1c0102d7bbce8501daa7c1910209daaa1fa710000c260107f7bce08d12a3ae92970cfeb0a7b904aa908d930408e3d01e881a000c3f01019dd89101348906cc090008470175f0b3015ec608f1030500890c00061e012ca3fafab528bbef8ff1020890831dbe1000061d01070004030700000001b1fe86f702d5c48ecb02319a0616000519010403000008d8a8e9b8c50efb92d4b8c1020e9603bc0304008933afcae71ba2d3fb0206c4ca1ad827000620010403000000000403716f00824dddad8d0183bff0e90264f609a20304008900000108008124001f0101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block34 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨59,1,false⟩,⟨71,1,false⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      17 285 0x403040306000801010e02a20102af0201040005120108008100000106008109000802820101990201a501a83d5928018301990501010a05020015000504010403080001cbccabdb28dc88df0231cb07f903040089160006310103bcc68e9ff109c1aecf9bfd0212ab04a2030400893dedff8b0cafcccf0208ba8920e223000a51010000020006490102aa0197008201efd0a3990297eabd850201a4920bb0160006290134e0ecd3219ba4f70204b9d61599030400890187aedbc38351b6c4c7e7024bd4b957b52300084c010403019779008202a097e3e939d1c7950215e6b72ef61600062e01059081a0b5018399ecf102128ee82ae30304008903a3d397b1b3049eeacbd6d7020a869bd802e8b6030400892c000d0101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block35 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨59,1,false⟩,⟨71,1,false⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block34 (.nil))
      15 237 0x81301058702000508010586040204000622010f01e101d10201000400050401040308000000060006280103c50201b9019e1f01bf01f43430181b01bd30302c050e0503c102031c000a3f01054701b302581401cc391f0f01eb0e3001d030301e030e0503b10201db0301ad68080180067a400280201010010e0503af020500003200080401040300800400082f010391022101c218103302b34a310805038d020300000000354807290701d826028801a82f01190c270007010107140105040104030903000706010107008104000801010a1a0101af0278281701a801861801020805021000090101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block36 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨59,1,false⟩,⟨71,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block35 (.nil))
      17 190 0x61301000009d90205000501a701d801000a3c0104031e018201a302b3400802c84001f20e4040180501031018001101880108db020005080108da02000a1b0108640107970200050801079604020000040300800403090d00085201f7020100000403070008320101c47a3406157f260294020b0a00000001080081000002a601ca03fc01eb53180c0c18010a00000000290005040104030903000b0101061b0101e702019c034f4a01d610070801010a0501e502031500050101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block37 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨59,1,false⟩,⟨71,1,false⟩],73,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block36 (.nil))
      15 106 0x127d017dc102000508017dc00402000004030080040300800e00051601c9020103000928010a5701c1024401b56501d5452401d81701010a0502bd0203001600080c01090801040309030005110176028b4832492d323018010a0c001a01010002ad0201000000000900
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block38 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨59,1,false⟩,⟨61,1,false⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 283 0x62a0107c9040104000501840180039b62591226019a01842401fb2b390801010e1400060801076a01090002000e01f70101e902010005000504010403080049d590810edde9cd0223e308c903040089150006310108ddaee5f9e301dfbcc7cbc70211a204cd03040089488083910eb39a9d0207fae623ac03040089270006080100000200054001030898b5db0dacb1df0201bf860ca30f000628011b8afced32deeac90201b8e40c89030400891a97efb3f9109bb4b8e5025888885ea7220008550104d1ace70ec38cfb02359f06bd0304008901c5e4d48b03cd88d9cf0219aff132cf2100062c0178c3e6bd04fbfcfbd90218c5b231e4030400890298c2a1bb89388da0a5b5020bd989920384ec030400892a000d0101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block39 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨59,1,false⟩,⟨61,1,false⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block38 (.nil))
      16 186 0x20006490104030200084701038b025702c501a970253d2e0108050200110005040104030803000847018ff10200000403028ff0040187f902010004030187f80404180005160180000000000500086a0123bb0401000004030000010800810e000f4201b9027101bc752c038d132d1703020a0502b7020300004e02e14f41019101b401b408444401902424010e00002c000822010e1e01b70100071e0105040104030900000006000a0e01029f02010400090101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangNineOnceNoAnchor1component_139Block40 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨59,1,false⟩,⟨61,1,false⟩],73,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block39 (.nil))
      14 266 0x8019401008001b4029a411f0101bd4e02b540010a1100051401390389184a2b4b4a1e2001c020610e00100191010a9702000508010a9604030006019501e60290011f1f01c120190e37020d000d630109f9020300050a01f804020300062301098302000e019b0107b9020005520107b8040204000935010304984201835702881c1d21020d00054b0175018606019d01ef202201f909051f010c0000000015000e4301ad040100000403000004a9020c00053201a8040200006e1901d401e302a04801ea2757010a0000007d029601b71a02b601ea20410824000b1101040304890401000000000a00081d0103e102018d3f5501aa01010f101c050a0503df02031500070101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block41 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨59,1,false⟩],63,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block37 (.cons fangNineOnceNoAnchor1component_139Block33 (.cons fangNineOnceNoAnchor1component_139Block32 (.cons fangNineOnceNoAnchor1component_139Block31 (.nil)))))
      21 142 0x403695500820403040307000403070f000532010080000004870600057201048604020400073801b101c3045601fc02ca1e01b4484824010c1100092a010403090000001613018376127502b901c6144701010c160008100106008103000c310101c1026d018f490c0201ca1818073141171818180c06040102140502001d000504010403080300120101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block42 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨13,4,true⟩,⟨17,1,false⟩],61,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block25 (.cons fangNineOnceNoAnchor1component_139Block13 (.cons fangNineOnceNoAnchor1component_139Block6 (.cons fangNineOnceNoAnchor1component_139Block5 (.cons fangNineOnceNoAnchor1component_139Block4 (.nil))))))
      21 101 0x5c89ac9cf18ad775f1da97a3e0ab02554e4c030400890403040306000403061f00062101800100051901970200000403049604020a000e3a0104030200070e01a3020103000a20010106008104000612016b02010004000504010403080300140101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block43 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨53,1,false⟩],115,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      19 212 0x29bd7f8cd01a5c1eba90226b306a20f000a4c0115999ddd22eacef902058ced19ec0e000c4c0101daa4bac0d903848bf3a0a50232e807b003040089150005019d0195f2fa9b0288c3ea9f0221c606840e00083801040331e5fecb09fae68f0204baaf18f10304008900001600086601040307007ae2afe70496b985fb021cb205e412000b480189e5f1c501e9c489c1021af905df0e000a1901059cadb08f0185d5f0830218fb05d10f000a160103c2c8b15a8ebd0217bc05c40304008904030000000004030700010800811e00210101000100
      (by decide) ⟨57, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block44 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨53,1,false⟩],91,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block43 (.nil))
      15 273 0x598d297ab04c5e3999f020ae6fd218410000c260106d78cc0c309cbc1c7990591b99c970885eea2ed0409e2ea1fdc1a00082301061f0106520171decb88912ebab6a7fd0269a009b00f000e1e0141d98cdbfb4caeafcdff020985e21f8e030400891400080180010000019dded901f98d850234eb06ea030400891300081c011db9aca94389e7d50207a3a41c940e00087d0106410101dac1b3ad019fd3f289027d880aa80f000624010aad8ecd010385f5129c0305008918e6bcbc9104faf2bf9d0233e4ca4b900304008922000840010403040307000403070002d9e0fce34593b2c7022cc206d203040089040300000403418e9b931ca8e9f70205f4ed1bb303040089000004033800190101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block45 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨53,1,false⟩,⟨79,1,false⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 282 0x501970180000002e302019a018c01c92003ab01c01603080502e102030000040309002f4802eb522b1d5f2402ba1c12010c2e0006100108008103000c01ea0101a502018b390c430189184b5d1829020517020e05020017000504010403080001dca0dddd01f88181f9022d9707f903040089040319000618012fd0d9ed09c3abc90208bacb20e30e000a4a010000020006420101e9c9fdc10296cfcf8d0201b6e80c8110000628012083c8a510cd9ea10204b9f9159a030400895390aae6f541c5c593b1024bd98a57b72200084701040304f9eeead17ee2fbdd0218a3e831c21100062e0106d2b09fab0788a8f7ef0210a4fe28c70304008903f094c6f3c502c8d7bebdc1020a86eaaa02e8c1030400892c000d0101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block46 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨53,1,false⟩,⟨79,1,false⟩],85,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block45 (.nil))
      15 125 0x50701d90100060801d801000e170104a50200060801a4040200051301040300800400081d0103f1020000040303f004020b0006280101cb020104000d4701f31b0d018901cc220e01f1080c00083301070081040309005d03da61120e5a01ee1a01e224481211020e1900130101060a0101bd02010400050101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block47 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨53,1,false⟩],81,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block44 (.nil))
      16 255 0xbf8cb83e306f5e9ecc907c491e2e702c1b0cbcd0410dfc626cd1a00064a0107000403070500092301060a0101ed020104000811010901000d01010504010403080074dde0ab63eaa3af02309707be030400891500081e0148add39b0ebcaa9f0208f4c81ef00e000a53010000020005170184b5dbe754baf9bb0201a2a20ba80e00074d010301e1018b00821482ff92e30b96b3dec70203f9f413fd170006160178c0ece79330c7dabab7024398b552b01000084601040302c3f79e9740e4d2eb0215c6cf2ed31100062d0104b7cb9cfb059899daff020ceae324800304008932bcd1f1c3038da5d0a4a70208f69f8d02d3d4030400892b00150101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangNineOnceNoAnchor1component_139Block48 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨53,1,false⟩,⟨73,1,false⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 274 0x57c01800100065c0104ab04030005330102bd01946f4a271201880801b4247a018224242401101600053901090002000e01ed0101c502010005000504010403080002979c96db02b3b281df02279f08a2030400890403190006180137de9e8b29dee8cf0208aeb6228c03040089120006080106019e0104030181d6b5d70281ebdaab0201c5eb0cbf12000628010ca7c49316ede0b70204e8e516870304008933b6f399c33b9a86eaa70251f5b85afa2200085a0103eb82858ecf05a0939f88c3022e8906830304008901a3fbca87029cabbf9b021aa3a033c12500062d0150ee85db04b6edbcdf021389e82bf203040089039be6ebeaf302a6cd9b9a97020af0ccbf02f784030400892b000d0101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block49 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨53,1,false⟩,⟨73,1,false⟩],85,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block48 (.nil))
      14 118 0x40304030000000009e5020d00052f01e40100071d018004030080050008220107f3020005080107f2040200000403000001080081000010000c2e0102810201040011010105040104030900010700810403090b000b010106170101eb0201ae0292202e7701910a010805021100050101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block50 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨53,1,false⟩,⟨73,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block49 (.nil))
      19 180 0x20006019001010800810000000003910201c64b012901ed5a01ae018808010a05038d020300000403000002f902231601e64a01ec300a020c010a0502f50203000002f5025901800b01ae55301b01900e010a05024f000d5701df0201f3084c2c28070189010d030a0502dd0201ec6a241c2005256610010a05040022000717010199df040400052c01040309030009080104030903000c010109160102af02010005000504010403080300080101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block51 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨53,1,false⟩,⟨71,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 182 0x403040006170112d9020005080112d80200061d0100800403008006000860010ce902000508010ce804020400077001084c019d022d0921503e0701e018018a4e10090c05029b023607184201ff302e038908010a05042400072101c6191201861e7c241856018e2448220101011013000e2e0191021a02940a301101a301a52730310a05028f0203000004030403090004030920000c0101000283020184670a018f090190180701010a050281020300001900
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block52 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨53,1,false⟩,⟨71,1,false⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block51 (.nil))
      14 267 0x66301061c01000002000501b6010c2f01065d0180000005c1050005080105c0040200000403010800810c0006460101d70201000500050401040308000294d685b574c2dff10225d308b1030400890403180006180125f59fc544e2cbc1020882db22c903040089120006080106019d010403488af1f90182afb1e50201cbb40cd5110006280128d4fabd1cc3d1d90204fa9516af0304008919a8df908d35fdcfcee902549ce75c9d2200085a0102f4f48e84af01d2aef8a0a30230da06990304008901dce2cd890495d39fb5021b81ff349e2500062d016ce4aebb05f48094bf021495a82d900304008902f0d5a7bcdd02ffbf87e8f9020b97e9d802fca4030400892b00150101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block53 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨53,1,false⟩,⟨71,1,false⟩],73,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block52 (.nil))
      13 218 0x865014301826301d001b77923242002a020010c00120010350107950401040005130180000006a5020600050e01a40402000004030700061401069d04010400080101080c0105b704010000000700054e0104030200056e01d90201bc244f1a3518038c5418190a0503d3020300000403000003b9023906371101df3002e8300a0f0a0503b70203000003b401b71901e14b01be03025d2448010c00000004030900000003b102019a44047921567b28051818190c0503af5f00061e01081a0103950201b91d20191e7920110805039102031200070101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block54 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨53,1,false⟩,⟨61,1,false⟩],89,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 283 0x60a010a01980106a1040300056001018f01b576341001f82802892e2702010c1100091e0105ef020300050a01ee0402030006230105a704010400060101071101f3020200050c01f204020300050101051a010801d401039f020100050007040108000403040306000618012ed1ebdf27f5f89302069ebc25a6030400891200060801064401040335c882bb2290cebf0201dbb00dd51000082a011dc1af8324bfb8e70201c2960cde030400890eee90d2b711e59cd88b025cc4c263c022000a580106a190c704d3aadb0241fd079b030400890883d3afeb0898c6ceaf021fb8f038ad2100062d01038fda81b30287c09cd7021ba98334c30304008968b89dada702f8c4e6bfbb020d82c6c7039aa2030400892b000f0101000100
      (by decide) ⟨44, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block55 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨53,1,false⟩,⟨59,1,false⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 230 0x71001030080000000000700084601049904010005000504010403080001d780988301c3fbf1e70201a8811ec01400061601040331c291f9478bc8e50205ddb925f603040089140006080106440104030af9dabd0298abd90201c2d50df2030400891400052c018df5d3209bc6f70201c4c40d0c0005140114bbfb93a108efeeb7ed025acbe5659610000a58010886ddd708b4aeab0246c307ba0304008901ba95828d259de6e90220c1a839a62000062e0105eddc848305bcd0a2e7021d9a9036a70304008902c48880c3b10196edd5b5bd020dbb85d903a195030400892c000d0101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangNineOnceNoAnchor1component_139Block56 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨53,1,false⟩],61,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block53 (.cons fangNineOnceNoAnchor1component_139Block50 (.cons fangNineOnceNoAnchor1component_139Block47 (.cons fangNineOnceNoAnchor1component_139Block46 (.cons fangNineOnceNoAnchor1component_139Block54 (.nil))))))
      22 148 0x9019c01e487020005180101e486040205000c7c0128cd020005510128cc0402000000000800064d010c1a010bff04010400117001051201755a008204030403070004030700000004030080000007a7180005080107a6040300053901040309004f71028701be019a241c090f00142e0101e7022302b243790f01c31617250d0a05020013000504010403080300140101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block57 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨53,1,false⟩],55,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block56 (.cons fangNineOnceNoAnchor1component_139Block55 (.nil)))
      20 153 0x838014ab102000508014ab004020005000504010403080300051c01060201040301c5018401de0f372025613a01810a00001300114e010b9102000508010b900402000004030080040301c16b02833602c040083b1d018020010c1d0005190102d40c20100c028420340101ab0606145c0203100000001700101e010a9504010400061401080100111401040307b7040106000d0101000100
      (by decide) ⟨27, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block58 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨13,4,true⟩,⟨17,1,false⟩],139,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 220 0x4030403060043dd89c7029ee5d2a50dddc6e79b0fae95c99f0401a5da0ea01f000620010992a2809508a2d5d9cf0b89a1b9f10fa9ecafdd040199c10dfd1a0006200106ba8d84eb15adbaf49110b5ddecaf10f2bd8fe3040190a80ddc1a000a5601010802001001820113b9c9eaaf05d6e0aedd14dffec6e315eef2c8c7040197bc0df11a000620010feac9d79108f98dbce30192f4d9dd04e9eaf7f904018eb30dd01a0006300104030703000d310106fba2eff30ae59bfca903ac89ec9705b9a680ab040188fb0daf0303008900000104008124000f0101000100
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block59 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨127,1,false⟩],129,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      20 382 0xf9db0d09aa305b8818afaf906f9a1cfb2c70e92ddffc3db0421a905fc1d000517010307000588f1a0b104a2e0d6bd0222c906901200055c01c1958f06a4ada30201f283109b0d00075c0189fba880f701cbc0d8c6cb0253fc09c6100005018801b99dc6c106b3a6d68d0204cbe419a10f000a5b0104030403070003f6f7ec9504a9e9c5d1021da105f01500052801e3cc9b02a6c6a70201cced0fc503040089000001d8f89694b32bb1d19dd702478909940303008904eaa1e6e504f9c5dde10203f1bf189c030300893b000601af01068ee9cbaf0bfeb482a3021be305eb0303008905ceafcd0101c2b50fb803050089000000000a93fcf70ac0c79512cbcfab07b9aadf0401b48d0f923b000620010d80c4b1f90cfc9ef09b0cf4c1e0a506ba85b3a10401a9a80eee1a00062401040307000e91d98697089c809e95128cf6f9ab03cfb1b1ef040194ea0eb61e0006200105b8dbbdc905c2a7d18b0e93ace7b50fc9f6a7f104018ea00e97030300890000020100812400230101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block60 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨13,4,true⟩,⟨17,1,false⟩],165,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      18 290 0x30301c2f0bcc526fcf2c10201a1b20f8d1100074f01f2def6b172a2a2bd02018dec0ecf03030089338aa9c74ccfb083020189c30ec620000701c001c5e5fcd90185cefde5027cc40ea903030089029ea3b0e502dbc286a1026f900df50303008925000e01ec01146301558389ef1180cee30201898c0eb00303008944aed8d10dd691dd020184f50ea6200006520101ee989ca702848bf0fb0278ad0e8a030300893882dfcb01ecb485af026bb30dd603030089250010018101096901c5ee94dd02ccd598f9027cc80dec03030089030302f5c1cdfb02f8ee95ff0270e50dd123000a350108330103fafee29d04e9f78df105d8efb9c50690abcfaf08a5d8bcc108dd94d2ab066fd00dc80303008927000a0c010303010400810600170101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block61 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨157,1,false⟩],159,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      25 281 0x52fec2dd028c82979103c585ebc504a1c7d5df01f3c3e3b102d085cdcb0601d3d510cf2300072801b0b990bb59afbc970201ba881090030300891bf3e99501adb5e8810201b1eb0fed21000701c1019cf1e1815b86f4cd02019ca70fad0e00052801c582a28701b1cdf1fb06a6d5b78701d8dda4b506f4f49bfb02a6fc89a9060197c50fa2230006500103d3bcc0c102b18bd6e5018edaed893dc2b89b04cc80eed503fae8b9e70601899c0f8503030089049bc2e9bd04e9cafbd105b7d38de505ded796ef07a1ebc4a107c8efcdab067aba0ecd4a0006340132f686c55186b391026eeb0e8a030300892bb7d1eb23f0dfb71ca9ed8318c6b3e905d595e701f1dccd066bfe0e820303008903030104008138002f0101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block62 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨151,1,false⟩],153,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      27 308 0x3030795dab7df15aed9d9d30221b806c311000501b401bdd3bd0101ea8c11a209000614010000030311e481cb0101dc8a10f803050089000003030191d2e8c9519490d50201c1ba10b9030300895de18b9701b49bebab0201b8f410953800073e0194a1f4eb0190bcc7af0201a2c20fd30303008901c897e78d04ebacbaa101a8b1cbd502f9fbf59f04abe083b105fdaaacfb06019dc80fc9370007018b01b6a5e0eb03cecd92b705e6f4c48306f3889ce905aee6c9e706bafaa2cd06018ed60fab0303008902d8efccff068cfefc9b028aa181f703e4a8d9c504efe1e68b06c9e9bdd9067fa90ef24a00063a0105aabaa7459ee8fb02739f0ead0303008906ab9af28904c4b6d1cd02ddd2b19101eaa0a0f305b0f0e0fd04bdbed0df0670a30ea5030300890303010400813e00330101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block63 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨149,1,false⟩],151,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      30 334 0x7dfaefda9103c7beacde9d020f8804a61000053e01e8c3d7b715d7d8d3cb0224ca06d90303008907b1a8a903bfb4a10202808c11dc20000a5d0107c6e997c50888c7f0b10221f206c8030300890dcb9d86f6e902dbec9afe950215c8059e2400065a0100000200062b010ca8b5cabb16f0bdb99f021fee06b90303008904e69ab10781f0a10201df841187030300890000000003035b8eb9db129cbedf0201c48710c7030300890996fccd01d6a59de90201bbb110a34c0006280101acbe9ae90193e79e950201a4d90fe1030300896d82f9c74f86a9e302019fd70fd6220006270164e4a2f1149486fd020190cb0fb8030300894ab88bfd02898eb1d9020181830eff210006280102a8c29b8d01c1edee890274e50eba0303008902b0c0eba302ccafc7e70271e40eb20303008903037ef0e1d902b4d391c50269b30e8b03030089010400813e00390101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangNineOnceNoAnchor1component_139Block64 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨137,1,false⟩],141,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      33 416 0x2ffb189939f4cd6ced0d30211a104c1030300890fe2d3ac9914aad1eaf50229f607842300056701bebe87038eebe70202a5bd12cd0d00083c0179f5aeb8fd7bacfafdf90210b1040e000525011cdfc38cab05dff3e8ef0227e506fe0f0005029601f08e8d04cea881020296c312bd0d00083e01019ff7a58aff03bbbe80be93020f9604b20303008905d6eda6f10191afbafd0224ee06ec2400052b01e2eca30a83c6b70202828212900303008911000632011eb9f1a3ff18efdbedd30222d306dc0303008909d5b1acdc8b0d8af7e0fccf02168605ae24000634010601c401030303030fcc978f1be1e2a30201d59d11a203030089000001d5ccd8a901ee96eb950201cbe610fc2800062901398abbf501a7e4a0b10201b38f10b70303008901a9b0fafb018b9abeef0201add510ac2300074e01c285abdd26e7bbf902019da0108c030300897483aff950e0f29502018caa0fd1200006270163eafcd9018fe0fca5027f820f890303008902aca291e701b8f6ffcb027be00f81210007150190a6c4e502a1bcafe10272d10ed80303008903030104008118003f0101000100
      (by decide) ⟨70, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block65 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨127,1,false⟩],153,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      34 478 0x1abffa9f2a908b3c4e5f0ad04a3e498cab1029bf3f1f7b3038be8b9fcbd0183f893a9bf0610af04c803030089189fb8d2f704ecd890cb0227e1078e0303008909eafbdecce309b8bd99fac70219a605d651000601cd010603870109faa4f4ed970a9f8682a1930ac3e78fd58f0ad697d6af8d0bb28ab7f1830bc4bafecb81060fb20428000525010af2c49dc90296f485f50225b0060e000501850108e7b99b03e3eaeb020285d612bd0e00061e010000030303030700030303bdd8b119abd5dd0201e68211f7180008160107c0fb9f1affc0930201dbed11d0030300890000030301b5a3e8e301b5a5aec70201c19d11880303008905829fbdb50194a0d4e90382ffe09d018c80abf702f2bf8eb97bbfda930601bbab10fd4d0006500104d28981e305d0d4898f5becc0bb0494ebac9103d7cdd6bf019d99f2950601a9d110dc03030089069197d1975bcdf59301c6e0a18f058cd7bb8d048897a58301adb2b781060197b0109e4a00063d01358cc4bf01f0a1a0f3020189830fd4030300890484f3e0d105b3b2ddf506e1f1db990486e48beb0488d4b78501adc6e7d7060185bf0fcb370006150101f7e49bf301e6ecff97027bd50fa10303008903030303738fb5dd01d9f5a1f90269b10edb03030089010400812d00410101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block66 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨13,4,true⟩,⟨17,1,false⟩],129,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block63 (.cons fangNineOnceNoAnchor1component_139Block62 (.cons fangNineOnceNoAnchor1component_139Block61 (.cons fangNineOnceNoAnchor1component_139Block60 (.cons fangNineOnceNoAnchor1component_139Block64 (.nil))))))
      32 227 0x50e010508010700000003030303060003036fcee1954ebad6a10201b39b0fea030300890293aa83fb01ab9acbbf0201aba50fc82e0007018c0196cda6bf1e8fbaf3020196c60f88030300890681fd91c906f0fd82ed3594cbc16cd4c4930382949fad03b9d497ff060191fb0efe340006510105d19d9fbf05a7fad5db04fed88bf704ea86e7850482f0aecb03ee9f89d9060184960ee10303008905cfebe68303cceb878f01c9eaa89b04c9a4f5f103c2de85df06c298d3b50675f90eaa03030089030301f2ace6cb028d91f4af026ae10de9030300890104008168003d0101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block67 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨11,1,false⟩,⟨13,4,true⟩,⟨17,1,false⟩],127,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block59 (.cons fangNineOnceNoAnchor1component_139Block58 (.cons fangNineOnceNoAnchor1component_139Block66 (.cons fangNineOnceNoAnchor1component_139Block65 (.nil)))))
      20 427 0x63e0103030c9703e7008207eae99ae3109cfbe0c70235b707cf03030089069df6bccabf05ccd297fef30222800689030300890303000034000501f6010303030700748db4fd9971e7cda5850212cf04d7030300890ef6adf0cf08a5f6dec3022d9d07a6270005019701bcd2990102bccb13a903050b000654010abd9ee7e5a31eafdc9acf60b9c19ffb06b1faec8ad102a6d6f0afff07f8989b9ad50611d604d30303008914ef95b4bd09c793ddd9022af607a00303008908c0dd9b07e0e4830202acba13990303008950001601ec0107eeeed4f503e480a38f05ffc1b6e904b1dcc0bd041eb905e003a403030089040306000403040307000d81be88d306b5df94d7021b9005d40303008902e19ead04cbaba10201bdf30efb030400890000000003bbf8fb03f4dc810bf1bcbf0d9291b30401b49c0eef680006200108ff89eb9113889afaa30582fee2dd0180ccc6f90401a6fa0eca1a000620010ef7c39b8f0b89a1c4bd048fcba8c311c2c485a704019cfa0ea71a00062401040307000ab88eabc103f7cdb2f3018ae0948d0989b4bea9040189fc0df1030300890000010400812800230101000100
      (by decide) ⟨63, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block68 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨113,1,false⟩],139,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      20 395 0x403020005028d01f5e695db07a5a4f89f0220f1069d03030089040301df01b400820cfe9df9c90196b991930fb592c8ed06a7db96e10401e69d10bd3400082d0101a0cfb4859d01cab5e1d3f9024ff009da1100055601a8a39acb04b992e88f0204af9119d70f000a550109f2a085e108afabfaad021f9b06980303008903a8cddf04d9ceab0201dac010af0304230005019601d0f5b9dbc701d6ace7dadb024be709d20303008902cbdfc6f142acdafd020492d219c123000a2c0108acfee505b39ad10201cab510870304008901eab88cca956ad78cc79102469c09ba0303008926000601aa010ba4ea970adfb2f509e2b5eb09d994ef0401bea50fe016000a400104958af90bc3e5bb0cbbb3950ee8aca10401a7a30fa51600076401e181a3a7078f91c9c505b4fcdcbb018acc92bf04019ff00f8419000624010403070013caf396fb06b48a8281138281e7bf13f9c8a7f304018cc20ec71e000620010292c096850cf0bc87bf0be79fdba106b8a9a08d0401889e0ebd030300890000010400812400230101000100
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block69 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨113,1,false⟩],175,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      35 321 0x30315faf1e5b70a88e386eb0223a607881100052e01e7a996a10ddbbab6ad0201f78b12d80f00082e010501c301dad297eb2bdd9eaf021f8306eb030300890bfabfa6ed02b28cd4c90201d995128c210008460103030fcba99b038f889f0201d2c612801000062e01030303031283a4bcc316c3b8e7e7021b9e06d9030300893f8ddaa0d50baad6c5a6910201bed311dd030300890000000008d8ccd101bff4b19d0201aa91119b3f00062601048dead1678ad4bd02019a80100d00053f0113f2f1d737c7c4b30201968410c30e0006160101aff9eadd01c4d3feb902018afe10961000061701030301ecf9fbfb0296e9cadf0276b80fcc11000613015586b1cf4dc7d1ab026de80f9f03030089030334eedff70283f9abeb0266ec0f832100051301b7fe9adb01e2c2bfc70264d50ef503030089010400811600430101000100
      (by decide) ⟨87, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block70 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨113,1,false⟩],127,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block69 (.nil))
      20 333 0x30309ab05af008210d18da6ab0bb399eaef02348608b117000502b801b7eddca3a706f0d1cff5bb02218f06d810000801d3010e35010ab104fe00821195aaacfd14ebd8ebd902359508890303008904b099d70102f49815ae23000666010c01c9010bdf049900820bf3e3aae115a6defded0232ea07df0303008909d8aca703fab5870202e3e814be03032900092d01ed048d008208e09fbeb314f6aa91d702309e07d814000565019798e50102d1d714ad09000a65010bf903ec0082148bc0efe909808bd6e5022cd807c50303008906a7e0f1d6cd07f5ccd2cd99021cb8068203030089030300003200062d010cb303d1008205db97f8870bbea0f0db022a8107b30303008908b985e90102a68b13cb0305250006310103030303070003030ffda3fed91992c7e7850224f70797030300890788819705b9bf83020282c21381030300892d00250101000100
      (by decide) ⟨63, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block71 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨107,1,false⟩],151,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      19 365 0x690f9e5b30aa7c5d0d70220fb06ad0f00052f01bcd1e104b8d6a304e9b6e506acb4810401e6e010e915000629012faaa4f2c53ffafdb4c102508709f40303008906c2e9dbe303faf2a9c70204b0b31a9b23000a6c0105cef3d5d9018fe3f7c5021ec4069e03030089040301cf01b600820cf3cdfa8b04dfc5a69909b6dc8d8f0bc8cc81cb0401d5e110bf3500082d010280b497aa8f01a4c9aecc83024a9409100005140105ece5c1e902bfdcbf950204879219db10000a2c0106ab8db110e0b0bd0201c8fb10980304008951d187b9b101c0dbe9fdbd0245dc09c4220006240100000200063c010ca2a28b0f8788d11489a7cf14b8f1830401b0d30fdb1600061c010bd5eaa504b2c29f08a5d8e10a948ded0401a8ec0fb916000a440106f8df95a10dd094a1931280f4e3ad0b9ffce789040194b30efa1a0006200101c2f0b59f12b08baead0a898ee69305f0b5c5f704018ff00ef003030089000004030700010800812800210101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangNineOnceNoAnchor1component_139Block72 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨107,1,false⟩],169,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      38 326 0x3030bf603e1008215cea6bb8b0edc8a808f02278007b10303008906e6998909b7b5e50202918113c52900061801000003031ca2c7f31f9382d7020284f9139a120008180103030ec39d9709da87eb0201e5ac12cc10000816011990cab920c0b8850201deae12bf030300890000030305ccf4bf03d69f8d05ebd9b303f584810401c9ac129b0304008901b89c94b351f19af70201b3d611d83f00072901b8f5c9c301b6a6e3870201a2d111870f00056a01c89182952883b3d102019eb910fd0e00072d01a3ca9ee701ecd68efb020192e310cf0f00061701030301c6a6c3c901cc8ceca5027d8a10841100071501fbebcfdd0297e8f3b90273fc0fd503030089030301c7aca495019dffa0b1026cce0fb82300052401abf3f9c122b0e58d026aa80faa030300892a838ecb01f9e0bd8f0265fa0fa303030089010400812700490101000100
      (by decide) ⟨84, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block73 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨107,1,false⟩],127,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block72 (.nil))
      17 288 0x303088505c200820ad09de1b10dccc4c3bd0231e508cf170005720196b7eb06f1f6930202dcc416e70d0012390109c905a8008212e9ccc6f710919196ab0232fa08a603030089069d92ad05a48fa10202e4da15fa27000639010901cc01063301ec00820a99b78ff30b80abf4d70233d007fa0303008904c9c8b508febfa10202e9b3158624000633010631010add04db00820bc5a9b6890ff7a5e5b50232f907f31500056201ba9abf05c3c48b0202e4cf14f50d000b3101a204b0008208d7849bdb01de9ab8df022f9807e00303008905d0a3dd07978bdd0202caae14c126000a31010bcc048e008209d0fac5a506e9e18ce1022caf07cd030300890793d49303b9bd830202b6ca14900303008900000000030303030734001e0101000100
      (by decide) ⟨63, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block74 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨11,1,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨107,1,false⟩],109,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block73 (.cons fangNineOnceNoAnchor1component_139Block71 (.nil)))
      17 542 0x603dc010303030313e008b2008208f3e5c90102c6db18960305160008700106a4c9d4a503c3c6ece10236ba070e000501ae0105c897df0102fd9813b903050c00080393016bb79fe371a294c70201849f0bba0e000615013795d1b501b4ffdbf102079ddf1ea70f00061c014590b38f61c489dd4bffeed357ee80a70432d09f509716000a01a6010bb083d1eb09f699b0af022efc06f70f000501b401f0cdfa8ad104e280abd3a302b7cd899d0191e796fbb90413ab04b9030300890b8fe0c5910781b695f3068898eaed019b9ec8c90402c8e812ac39000901b301e0a694fdcd01b6c3f38ca902728a0ae70303008901d1d7bb9b02fdeed69f02069ec61ccb2400062201040320add9a1b144c2d3bb830b80a5ecfd3fc0f2e0d9042bd5ea4bd11c000664010501a201f6f4f8c5b70a9caea4eeb503cd93bac48b068d8d8e818f0427c706c01c00061701070008c5c085ed079aacf6c902298406d603030089040302e101c700820e99abbcef01b7d2fffd07c0e0c2bb07faa8d0ef04029fa211d437000801940101eed6b097db01c494d399df0263d50a100005440158f6c0fd048fd6d6990205b9d31bc30f000668014ecca6eb58b0bedf022693ca48e9030410000654010403040307000bb7a7ccc102a4d4dc8d0222de06b3030300890385eca30101f39210f703050089000001e6bfce90a72e8cdcb6bb0254ad09fc030300891383a4910481d99d9d0204cebe1ab20303008950001f0101000100
      (by decide) ⟨54, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block75 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨103,1,false⟩],139,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      25 126 0x844010c120109ee05940400091201061001c104ef03000c10010ae804c5008206000c1001070100130a01000002000501010306000303128d8bf51f8cc5910201e6ff12ed13000a2e011b98a7d305b887f70201d19512c80e000816010ce8b4e720cbc4bb0201bad31284030300890000030303030519002e0101000100
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block76 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨11,1,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨103,1,false⟩],105,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block75 (.nil))
      16 146 0xc380106b2e1a2dbff03d6eccaf88d39fe8ed0d301e0fce4cfd70450b508a31c000a390104030403000f4b0101dbe7ead59505a59582b6cf0899f7dc8db10594b9e3c1dd0441ad08861d0007520105120106f705d0008206000912010506010700020005010111300103edc6ebf509e2d5e2b754c7ad910884bdc0bd0438b007cc03ed0303008904030621000e0101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block77 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨11,1,false⟩,⟨13,4,true⟩,⟨17,1,false⟩],99,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block76 (.cons fangNineOnceNoAnchor1component_139Block74 (.cons fangNineOnceNoAnchor1component_139Block67 (.cons fangNineOnceNoAnchor1component_139Block70 (.cons fangNineOnceNoAnchor1component_139Block68 (.nil))))))
      19 439 0x399a9c953095e2d1029cfae2890293f6a8c501d6dc8a8f0199c1ebd90292f5e9a10291f5a9fd5ba78dff0958c108cd0303008928b9f2f89f0abdff9d954c9feacdcb31b9e898ff0453d108b84c000601f201298fbdcda941e5ef85c33887afbde941aed59fd10443fc089b03030089030305d3e7a2cd619f96b7079391f0e90983f181f5043ad007df03f339001302bb0107040106000403040306006fa0f4c90af88bf0f5022cbd06df03030089058e83870587bfb30202b7ad11ec030400890000348ba8c49f6ba684cdd3026c820ac103030089218cc5d902dac68bc50205f4921be8500006220104033082cacbeb14f6d489b13ab8d39caf21a198fbc30429ad8349cc1c000a01af0109bfc0a0c1ad038da39b87b705e6a9b2abd909d796efecb50425ba06aa1d00061701070008fcde8d9f0abfee9ab30226ee06bf03030089040302ac01be008203f09bd6cd09d282f0df078ddee5b90b8d99aced0402908211973700084b0117ef86be9904e381a685025eaf0a8f0303008902b5e8fbaf0391f296a3020594ce1ae423000620012ef09df18d33d6d3ecb71196bdf8a92ec9e9ea95042490a346ee030300891e00250101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block78 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨89,1,false⟩],165,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      22 359 0x2c2becdeab69d0294aa96c5bae73ea28dfdd6f9018fb6f4d1caa504179605cc03030089040307000acc97e104f99ba30b9af18d06acddd90401d4b1119d030300891dc2fdeabd01a1ee88cc990249d70a930303008903c0b287ab0283d299ef020483e41aed66000a460103a4fbaf07b7a49d06b28ba305c3c0a70401caff10f80303008901a5d6dee32191acc70246b60927000501d00102b5f69db501e7f9b7f10203ecfe1ab31000085b01063c0115fc8cc308dac9d9158c97e711e8bbfb0401b2b410b31600061c0116c6b8cd08c298870693eed913c6a9850401acfd10a816000a3c0102cad2c1aae918b3becb97950216b006891100062101000004abf0adef0488a9cd9d05f6bae30e8ae6eac704018be30fcd1b00062101040307000ce5afe9df08bdb9cbed5bfeafd312b2eff7047ec20f851b00061f0108ecece2f90aafbdeefb09a596d88505d6bdd7e1047ba10efd030300890000020100812300270101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block79 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨89,1,false⟩],129,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block78 (.nil))
      16 557 0x9b0acb2a3d505aaedf2d8bf02c5b8a4a4d102e08f8cbded042fc707911d0006029401070004cad0c88707e4f1edfb0231ab07a8110005019401ddb58ad5e563cdddcddf29d19cec81039080fcc2ad0414a804d9030300890c96a6fc853aabe8cf01f9ff98c906ec9595a50402d9af13ae37000901e701fbf5df91029cf7cb9d0277e90bb40e000501aa01dbb7d4d702a2d3a9ab0206c6e01e970f0006470149ccb8bd012defa24fec0a00086f0104030403070009d887b2c301f881bda70229e107821500052f01faa2a105a4bff3048cb2cd03c1abb90402a4a812c8150006280155e2d0e0951193dcf9d10265b50a0e0005130102eecfbd9349a9bfb70205c5f51cf80f00064d014fee9cc10126e9b34cc8030500890e000501c801c2bba3b9079393f8a50227d006fc0e0005019c0103039801e200820dce8da89b01cbb2b5e90fb9d0f59706a8ce8683040295b612b921000801890101c191eee1af5485928ea302609f0aee030300891ddbd5c905ade6a5f50205a1de1cdf2300065e014bcc9bb30124ec984c8703050c00064e0109c6cdf78b0cb39eafcf0224db06eb030300890394c0b1010280ff128b1d0006500115a9b6868d01c18ae1e0e90259940ad3030300890499b1f49b6bbd979f0204f0911c9823000a50010ab1b9e59507c2df87d10222c206da0303008905b884bf0101f1ce11e003050089000001ce868fc0f35a9abfb5970253e90aba0303008925faaaa505afb99da10204cae21bd5030300894a001d0101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangNineOnceNoAnchor1component_139Block80 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨89,1,false⟩],201,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      39 251 0x3031a9bf8e9059f98950201d88213b310000618010501a90186f1a90a8ae1850201c3c312da0d00081601098cb58f22b2d5a30201bebf12cf0e000a180129fd8bd521f1f6d10201b0bb129d030300890000030303035bb4abaf010196b011c903050089030331a1b7b709ed8b8b02018bb6119736000639010180c0e5b701adade0c3020182ca10f703030089379aead36ef2d4a7027fe810e7030300894dd28e8101d8d3c08d027aca10e0030300893700070101030acac4b2a311e09de6e70266b80ff60303008907a4daa8c709aff9e3eb0260ef0fe9030300890382accdd119b3acb8bd025b8f0fbe03030089010200813e004b0101000100
      (by decide) ⟨100, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block81 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨89,1,false⟩],141,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block80 (.nil))
      22 299 0x303030314ac07b2008209d980cb0a81cabf0202b1f3178a03031a000c1e011585078c008206efd3f90102adec16f70305008914000a580116ce06af008208ee80af0102b2e916be10000c6f01078505ac00820e9985c9af0b80d7fbe3022e9408ab1500051501d1ccefdfbb08808990a8bf021daf06d31000055a01030000000005000c660107ef059800820580bbc7d112aa8fe19d022eaf088c0303008906bbc39b0102c4cc15b603050089000029000631010895058c008206f7d3b89f0aace4e393022ce807fa0303008903c0bee906e0ddf90202b9dc15872700061e01063201070003030afc92e508ff85e1020293dd14b112000816011fafa8f306a3889702028baa14a40e000618010303030322d396ed1c96bae90201f28813fc030300891600290101000100
      (by decide) ⟨70, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block82 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨11,1,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨89,1,false⟩],109,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block79 (.cons fangNineOnceNoAnchor1component_139Block81 (.nil)))
      14 365 0x403040307002d8384b31d9887cf0201e0a71ac1140006510114a391cf07ccece0c30237e608870e00051f0195a2b39d02d082b5c7a7038a8ad4e9994ee8c495850416fd05950303008904aafcf8c507b48a89b70cf7d4f4d102cb90fddd040386cf15a938000627010501de01acdcf5010193b20cc7030500892f9db3ff01b3b4bcb3020887de219d1c000830016fe3e3c9779e90b5023ceeee57f5030410000a3c010899d6a513e2c1a1020291931980030300891200092401051e01108a098b008206d8b3d70102a7ca188910000a01a001030303030705000d0195012abba9e10298b7d8ad0238bc07cd0303008902d6de80b8d30183fae4e88901ecfb87fdb702a1cbd2b98b0417a004f003030089579c8dc30da9c1bde14ac2d48f09e693dccb04038ba8148e03034d0006390101e0c5a70199d7db020189930bec030300892a82fdf105b0a1adfd0207c0861fac03030089000065a9b6ab0134c0ae52f70305008935000f0101000100
      (by decide) ⟨54, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block83 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨11,1,false⟩,⟨13,4,true⟩,⟨17,1,false⟩],85,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block77 (.cons fangNineOnceNoAnchor1component_139Block82 (.nil)))
      17 472 0x17a2cbcd0b9cd0af40acbec10cefa68d0475d309d115000c3b0101f3eab5a30182f2f4930183d4c6fb12dd85eb5ee3d9b301aaeaacfb01d0edd6df5efc8e8d0184ffb7f1096ab409a02f000c2901030300000884bdc0bd09b7bd80af07fff1a4b907c3ba8abd0460d709891d000702b1010004030704000552012ac4bb9141efab8d0201bced1b9e0e00063b0106a48fa49d08b6d0c8b90235ef08a40f000601fe0115d302c7008208e6ca8fff0499fca4d508eae7d18304ff9fb1ff0402f98b151f000520010802a60101c301ae0082448ac28b33edeeef02018d9c0cf4140008180102c7edd2ed05e9b6d8c90207e9eb22931000083b0130fb83af73bad0ed59ead4e372eca787046bdb09c9030300892cb9d19bc704cbe8f9e52383a497db4b8fe7c9df044af2b85aad33000601a5011401a3014082c5cf19d0c89d44debeef3393b2c70465d4098503030089279688a1499fe5d52989d59f2dcf9db7045ffa08fa0303008941cb83d0af11e2c5b98549dbfa90ab4deeb6f5cf045ad608e403030089040307e192d5b933f799e0833094b2c4811aa4f39c910449d808c603030089030304bef2d9a507e6f3f0d706e0b6f1d1038da7c7b5043fc80888048103030089018f001301010504010403060300080101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block84 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨79,1,false⟩],181,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      25 365 0x4030403070008dec581b701dfdacd8b021cdb06ca0303008903ae8ac4c504f9b8c0bf09e9ead28101fbc8c3cd0401c8ff11b4330006290101f1e2d4d5e163abf9c4ad0245dd0aa00303008904dab39aa778bdb8bb0203e8911b9023000a4801099698ab03c189f1109ae7bf07e993830401c2f011a8160005140180a6fc8d9f19d4cc82d30243ce0a990303008901eb8c86d905d6effcc50203d9a21afe230006240100000200063c010fa6eeed11a79df70bbc888902a5ceb50401b0ba11871600061c0111bbe9f9069eb5bb0685b0e5109cb3c104019dbb1015000b67010ded8cf1890ce383dfcb0e9989e0f50699fee7b104018ec40ffc1a00061f016582f5df03e1e6c5ed02aabfd3d307a0b3dff704018aee0ff319000a24011084b9b4b50c9ca89a8f0cb892e4b10d8e928abd040180d10fc81a00052701050401040307000990f0d0fb10a8e0c88111eaeba3bf07afe68df3046dcf0f810303008900000201008127002d0101000100
      (by decide) ⟨90, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block85 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨79,1,false⟩],139,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block84 (.nil))
      18 544 0x4030403070008a78dbca5068b95bba1022f8507b915000601fa010b90029100820ea4cbd3cf0cf592b1e50dd6b5fd8b05fb95bae70402c9a813da20000801ad0148eaeda3018e858ec70272a00bce0303008903fdebfcf5068de9c7b102069fe31edb22000661016c81d8a34685b6a7022bdeb851a20e000801f8013490a7df02a9bcf393022cd307b30e000502ba01d9dcf50102b8c513ca09000601960102a7dffcf902bdbfb1e5026cb70bc40303008906bdc1bdcf05a3e5d5c30205f7831ec12300062201040333f7d0f58d26d78fef970ee9b4b1a93fc1ebbed50429c19650dd1c000a01f5010aa3e2bff5d308a1a7a3d68907be899cbbb70a89cdef808b041fac06a81d000801870158ebc5e302c7bdbbc70226f1078f0303008902e782810102909812ec03050089000001c4fdf9d39501d5ce88b0d1025eb70b8c33000501b301848a9302e2f7ccb7020595851daf0e000601800175a7cf852fd7a291022493a44dd903041000066c010c89eecbd2db05bb9ae4b3a106bf82ece89f07e28cea8bd3041a8d05f81d00057a01030700108ca1f71490e6e502e0858b0cefd69f0401efa212a50303008901dfae93e4bb01e5c182aabf0253810ae30303008905fba9a59d0198d587b90204c5891cc042000a470113c99b990d9ba89b12e1eb8514dff4810401e4d811fd030300894bcac1d0a56edca7d3a1024fab0acb0303008904c9e88c8304f386fee70204abb21c83030300894100210101000100
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block86 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨79,1,false⟩],225,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      39 255 0x30318d2d2d30101dca313ed03050e000616011ff2ef890ec382bd0201d6cd13e10e0006180105019e01b4f5e312a3dcc70201c6e613ac0d000c0182010dcccf851e9097890201a9b412d40e000868016ba284a10194f6c6ad02019d8a129e0f0007019401e2bd8db1018de3979503c9a99eb904e78ca28b5bbbb9a501f99ebcf70601938e11fc030300897997bff570ffb9b102018fff11eb34000659011ab8b0989705a4f084eb02018a8c11e303030089000016000701010306cbb3dfd50f9bd1c9910273b410f3030300890c94e1c5f102b7ad8dfd026d9010e6030300891aae9bb2a722d4db98bb0266d310b803030089030303033e004b0101000100
      (by decide) ⟨112, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block87 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨79,1,false⟩],141,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block86 (.nil))
      25 218 0xfb5e8f918aa98850201f5c418c010000620010901e701820be4a0c4db07939ca29f0201f78118ab11000620010c1e011cb7bdef05d7f2e30202859317b60e001036011ad3e8d10bbeffc5020287da16de0e000a18011895f0af11cab783020292c716ad0e000c1e010700030306aae7d30eeecbf702028ceb15d203030089160008230112f00781008252a5edf50caed6d9910202999815c31500061c01061a0103031bb0f6cb13d1f7cf020290da159910000618010000030319a1b5df0cc7c6830201f3ae14cb03030089000003031a002f0101000100
      (by decide) ⟨70, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangNineOnceNoAnchor1component_139Block88 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨11,1,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨79,1,false⟩],109,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block85 (.cons fangNineOnceNoAnchor1component_139Block87 (.nil)))
      15 555 0x4030403070002c7f690bd088ab0c6d9026ea21c91150006530107e1d6fd9904f5a7ed8502318508c60f000503e801fffec7059ea4f30202d7a616d1030400891100054601bba6baaf01b6e3e08302018bc70daa0303008901ec8aaca904ad8debd50207d0f72322000901d9015fa2d48f73f7c0c30244c9865da8030410000a03ca0101d793bbfb2eae9e8701b3dda0935faad1990295d686b701c1a3b7bd0601b9921ac522000c1a015a96a4c51284bac10201da9d19c60e00064d01030303030705000d02fb01079dd0a5f703aaed87cb02339008880f000601b901158602c40082088fbb99e501f8939df703dc8fc6910ab6bcd9e50402e5f615ac20000a6d01028ad495a101d8bfcded020187ec0c0f00057901068aead4e703efd8f4fb0207b6f521a21000083f012bdcd6da9b67e9a08fe15af395b9df129784a593045feb09f3030300892192a5a2d50ccef5caef42bf97d5d11cb7e9e4dd043b9385588337000a7a0108a7d2c1fc9305a4b984b0c903e9e1d280f761f9f6e6cb0435c907c9030300890403070001fedb8e8132f8cfcd0233ed07e20303008902fbefd2f5b303fa8ce6e8a9028d8ca2ef970391fdb4e5eb0415ac04fe030300890e8fecb8c308a39c83897ce2de9f03b684e7eb0402eafc14c770000a4e0153b3b38710d78a9b020186fe0c8d030300890587c6889104ffb3b19d0207b0f620842200062201040324e6bff49323b9e4acc93fa689d2f72af7cc84cb0433d6bc54e0030300892000190101000100
      (by decide) ⟨54, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block89 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨11,1,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨79,1,false⟩],81,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block88 (.nil))
      18 428 0x1a4bae2a901c9bfe5fb01b68ec7b70db2dcb725f3e0ad3eb4e4a301b1c5ddc70187f7f0852da7fad70901cdb80bf92f000d01e9010701e7010698fe8b0101f78419c003050c00062b011b91bcd5f71daa85fbcb026baf0f820f0005770187ae81c1068fdd958d0205efcd27df0f00083f013eebb5c08d4c8cdbaf9752f887b98943d6c9df95046df40bea03030089368cb7baa3178dc6fcf92b818fb0c726f099fddb0443ead46993030339000c028c01209196a905c5b6953397f4eb2fd28a93040184c50a9d16000c3d0102a5f883a7018fcf999b24dcea9b01beb699d501b7df86dd01b187f3e501addcaaa9019d82bafd0199d6f1c10977f009e93100082b0104030703000662018201b6a7f3c301bff2cfe101d192dc97089db2fd8b045ad009d0030300890403072100053b0103033f9b1a9b0082040317bf06c80082040312a203aa008208a483c9e909ebd79cab0ff09285ed0396b6e7c90402c89717a10303340008420139e98f9d39ba96f90201869b0dd90303008906b594c58b02ce998ccf0207abbf249f0303240006160149b9d69d57ace1e90248b59b5ff30304008912001d0101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block90 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨73,1,false⟩],201,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      27 266 0xaaadbff10d8b5ad038e999314d1f8b70401aab4119d030300893e89fca1f30cb598ed97023b8f0a9329000634010000020006300110c483e701019a9f10ce03050089000005c9a1b90bf6ffab0cc1e4e502c0ade1040196a310c526000b4b01b6b3ff830bdd98df990c8cb1cea702b5d6dcbb04018b9a10981900092701052301118cc2ccad03cfadb3970b869fd2a905ddc4e2f50476d00fce19000a230102e4d1c6e10fdbde80f30d99adfb8d0dd8e99c89046dff0fa1190006230104030700018597bbf90e8f89c9bb07a78aa3e510d1c1ffe10467810f841d00061f0108faf1b79512f4e4d1af11cadfaaf112f4ccc7fd0464ea0ef7030300890000010400812300310101000100
      (by decide) ⟨100, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block91 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨73,1,false⟩],159,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block90 (.nil))
      19 640 0x7befeb2e5089b9feba1022a8a07b40f000601860108f202a3008206dbe597ef018185adf503d283c3930ab4baa5ff0402a6c813cd20000902b601b0e3e1e30182d288870266990bc60e000502f80197a29bf502aecf84b10205cbaf1ec60f000601860135a19f9701278fce50ea03050c0006019e010698c9afeecd0790cf89d7f70ee6c099afc905f9e6d5d6c5041ca006961d000801fd0102dbb1e9eb02f5b7878f0224fe07980f000501e601e3f89d03d2ecc9020282f713830304008900002bf486db8d08e481abe90259ea0b9a220005039f01a2cec3db53dcc0df0204f4eb1d0d000703a001040301cb01be008236f1a790f118caf1a4a328878a909d2481fab4f90422b1ed4eba22000a01ca0112ecfe930ca2aef70201f7be12da03040089018990a4e09301cca5d4cab70255ee0b22000501bd0106bfeee58501a6afe1810204d9851d931000061c016cb197ef74e0a4ed3b93ebd36cdaf8b70420efa64d90030300891a000501b7018097a589fce5118ce4f0f3ff5cc493cd93e10190f9e68bafed0415e405d91e000801b701159999f305d38be90df685d702e4b4ab0401d9c2128e160005480194c9d68bf71ddbc4b5cb024bbb0ad50303008905d1e1adc1058e9f9f8d020490a11c9c23000a48010ef98c9d06a797e70989a5f90afcd1850401d2f212820303008901e5d0b3c1c95dcabebcb50249950ace0303008902f2eaa9bf039e8c85f3020480951c893e000a660102b585e6b3efe51c9e9deec8df2ee6cc8bc6c1019f8aabe58bcd0411d3059e030300890403070008edb5cf0b9ba8c30201befb11df030400893e8f8db2ef6ed7c797e30242a00ab90303008903a3b7ea8904d1e3deb50203cfe21bd3030300896000230101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block92 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨73,1,false⟩],129,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block91 (.nil))
      14 518 0x19fe4e3a4a506c392f0968f06e6e4a58bb101ae9487b5bd0439fd07f01d0006038c0107006e8b96f702878ad0eb0230aa088a100005019a01db839906a9c3a50202d2a815b10d000802cd011e81cb810680a8cd020186bc0ccc0e00053501a5beb6c70585b1eddb0207ada921a90f00083f0133d3f689ad4ce4c9ab9711c996cb8903c1eaf5b50462870aa80303008905b6faaf9511e18dfeef43faa9d9d11bcbf7ddfd0437f690589537000b7e010304030700069ab9ebd309b7809af70230fb07df14000501dc01a3e9c90102d6e214c003050b000651010293a2bcc576e595a1027bd20c89030300897982a4c301c295b9a70206e1c11ffa2100062801040302d301d1008218a0eea4a924c499ebeb2cd0ac86f508f6bc81b1042faacb54c5030324000801e10104b7ccbac971c2bef50230a807d90303008906879e87059fdeb30202d29d14af2000063c01018f8dfd9f019de5d8d30275ac0bff0f00057a01d2f3e9d943e3fbc50206b5b41fde0e0006510145a99eaf3ea6f7c3022cf5ef53fd0e00087b01078f97f6fb0a869fddff022ce107c60303008904030fd302ad00820ea2d8b3b904dfc99dab06fbd4a6d50ea6d58ef10402b9a913fc03033700063e0101f6e1dc9d31ad92b9026cda0be103030089029ad39ccb05e0b1b48f0205f8f81f9003030089000051aa81fd7192c9d90229cec852ad030400893a00170101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block93 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨73,1,false⟩],231,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      40 286 0x30303030c96f7e51bf78ca10201d79214901200061a01060196011d8de7fb219d9c870201b7ab13b40e0008180103030dc8b0af15eae0f30201a9fe12fc10000601d601030301e8f1e09f0497beea8301e787f68f4eecbc950493eb95e302fbcfdbe906019f9a12d803030089018aaebdeb1bd68caf02019bea1237000501980104b1bccb8902fef897dd01ccb3e4b103a99a889302a0f7c59d03fddde8ff060195b912bf0303008928000701010304c08ffaf307a9ff81c7027cf211cb030300894db9c4c70d91fea7fb02768c11bc030300890bede3f7a102afc797ed026f8b118d350006190103030f8eb2e2b1d109af809dab9d0266a910da0303008903030adaa58ec8db08cc97af95bf0261e410c7030300892e004d0101000100
      (by decide) ⟨115, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block94 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨73,1,false⟩],141,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block93 (.nil))
      29 295 0x26f5dc8f5f9099a30201b4b419be0e00072601a29ba0c5018680a0b969e5a0ad5bd7e0a71594a0890786e0830601b9a019a91f00072801a8d9a9cf01d6ae8793028482e4d76eacf8bd3480c7ab01f7ab91890601c6e818ea210006260101e0e0b4d17bb1beb51682c89902c9b8c09b4c8398d519abddc70601cf9318af0303008924000832010000139893f30101d8b317d30c000a64010be096c90f8cbed50201e1c017a00e000d36010003030ea78eb51e878af10201ea9c16c111000a180115a7a6c3128082d70201ecf616b20e000c2e0107d68ed90101ece3168703050c0008180119a3f7890cc886a50201f3d815b50e00082c010303030308b69ac50101eeb114d3030500890000030314c9b7e71cc683930201e89f14c7030300892800370101000100
      (by decide) ⟨70, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block95 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨11,1,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨73,1,false⟩],107,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block92 (.cons fangNineOnceNoAnchor1component_139Block94 (.nil)))
      14 486 0x4030eb40991008204030ff404a1008202ff9ddec703e68fd1d5059fa9babb0addc1f18704029cf718992c000a6b0107beb0a19b36c7b7ee9f0274cb0ea00303008961858fbd05bba1e4d90206b08d25da2200083f012adf88fedf18f284a0ad36889a8e930ae8859cb704758f0bd60303008918cf8a8f9713bbd6b295189982a3cb3cecbe848f0442e5fc63e137000e02f30104030403000801b30182040312c408bd0082040311a803e0008206ead5c69d0495b689d705e9acad89019588efb50402b0c517c52b000a01c3013facc2b9019dfec885027cfb0def0e0005018501ae94c2ef03c3c7d7e30206eae224d80f00080197014cc7c5997098bdc50247f8b5618a0304008900001400077f01d4dba1f50ae89080b10263ef1bce0e000c1a0143e697db21d380b702018fac1aca0e00064c01030303030705000d01b10103f2e6a4f163e1a0fd022f9c08b203030089040312ed0386008204e7cefce30995f7caf107abd3f28f0eb0a1eae30402cac7169a34000a6c0101f092e0b73083e08b020183950d8a0303008906bf9aa98105a49184cd0207969322ce2300083f0153a2ddbccb5ed4d8f8f112a4bad8cf03d48bdec304709e0adb0303008945a0a4d4e318d5db99d92ab7e2dda740bfb7dcbb044081a85bc9030300893b00130101000100
      (by decide) ⟨53, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangNineOnceNoAnchor1component_139Block96 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨11,1,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨73,1,false⟩],75,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block95 (.nil))
      15 350 0x4033ac81b880082409adaccd120bf9ad9dd0202c89c2bf11a00062801040355aa04a2008239a2d494f318cbf78ec93fe4f4fdf728e1c2fe8b0433a0dd748d0303008926000a02b2010184f0c0cf09be83b916aa99b568d8caf101839bba8b019ddea9a5448fa9c91fc688a10193d7f7970901dea90cb72e000e01cc01058591d89564f0a38f01dddcd7b101c9c7efdd0401b1801ac3190006320140d2d3bbf14fa0d0edbd0255950fd00f00075301c604ea00820185969cea971ad19faeeb0204d49729ac0303180008140165d0819d013ed2eb6db1030500890e000801890134dadbbb37faa1893de69eaf1f87f2d504018fb80ad116000c3d011ac9b6bd01a7f5adef349eb4ef01c1caaca101baacf4d901b38fbd9101afc0e1ad019db796b90199e8bad5090181dd0a9b3100082701062301039593c9a503d3bec48f06c0caef8905a0a6cbc504569d0a820303008904030720001c0101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block97 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨71,1,false⟩],201,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      28 300 0xbaa99d109e1a2a310f8dedd12b3bcd90401af9b1115000501d5011bf8f8dbdd6af78593f9023ce40aa50303008904d5e3ec8b04f5b9abcf0203a9c11b9d23000644010000020006400118d7cd810cb7b69306c3bbad0c88f7c904019ecc10ec03030089010500810000188ac3b71a83f1e50d9fecdb18af839f04019ac110e236000a2001198dadcd049da9d711d2a4e90998eb9504018f9010b516000927010523010aeaaed6e30bfef79db90e8aad838702e8bc9a9b0479fc0fea19000a23010eccc3f4af0383f4fedd0af283afe30296e789c704718b0fbc19000a4201088ffcb19710fff7e7950ae9d686ab0295919aef0469f50f9f1900061f0112d8b8b0db03ac92b8a105d6e6949f08cffab7d30467d50f9103030089000004030700010400812700330101000100
      (by decide) ⟨100, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block98 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨71,1,false⟩],165,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block97 (.nil))
      17 539 0xdc9c4d7e0c30e9dcdf1b9d909cbeaba9ae70dc7e3d6d0fb041d8606a21d00080298010ae9e3ada5098caf81a102268407a50303008902f6bc9b03a3adaf02028a9c13a503040089000001baafea95a301cbd0a0c987025cae0bae38000501d801b288d4f50698a2bfb1020586c61e880f00097301dd01c50082040301d501c2008250bd9b8dc1bf20c5b1d4ef8d26edc0b6dab33faaa19cb5d70423adec4fc72b000c038501118d90b90101feba12fc03050089018cfedbefbd01c8a4d6ccd90258a40b961f000501d601d3d1b6ab02bad8bcef0204e9fc1dc70f00062801040301d101c2008235d1daf9a13dcaaba79315b0f98fad3ae2db87890421e5e84e9b22000b01ae0196f1d0fed1eb01c89fbbf2f3d12b84c088faef08cdd9cecbe30416b205e31e000801ae011487d1b90d89e8a50201dfd212ae0304008908a990cf9901b99cecc385024dcb0ae822000501a201d7b8d8af04a8fdc1a302049f911ccf0f000a47010faefe9313dab7d912adefb711b4c4bb0401d8ea12a20303008946f693d7e76af5f59bfb024b9d0ae10303008905d8b1b6d103e5cdbbdd02048ecc1cbb3d000a700101dc8181af9c8b0284b69292e3b172d4afbc858f16f7a38c818304129205a71f0005330103070013d885c505cffdbf128ab38116c092cd0401c4ab11fe0303008901e2b1dbb5a101ecbeaddded02448f0acc0303008904caed88e7029faae6fb0203dcea1c840303008946001f0101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block99 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨71,1,false⟩],129,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block98 (.nil))
      16 625 0x5dcc192d6fb03cbe5e7b18103ac94ac86bf55d0ef9af3043bce07fe1c000603fc01070007e3c0d1b90786e09fa5022d810898110005039001b88f0484fd9b0202bb8715d70c00083f014893b8af0eb78ba30201808a0ce20e0005028801f9888ac96581cef5020780cb21e50e000801ab0150f6a1df58ec8ac30239bfe159b30e00082f010403040307000885a4cabd07cad8fcd9022faa07ed150005028001cdfe8b0594a4e70202cba814e50d000801d80102bab8d6cb7ed080ef027f900c9f030300894cc6ad8d02e39eb9e90206f9f220b32100063d016bffcfcdc17de7aff9b32cab8188cd7ab2f68ea90457de0a96030300893d9eb8e6872af296bee5258efa93db3df5c1d4df0430d5a055dc37000a01e70108cd8af2a703dec7fcbb022fec07e70f000501e701b9c9dd05af9b8704aabfa9069fe8f50402cefa14d303031700073f01e581aaf101efc7e7fd0278d30c9503030089038caa899701f99db3eb0206ccc62097220006610178debbd148cb96fd022e97eb55930e000801f0010189ec82b51bc8e6f1022e8207d30303008905d5afdf0102c29314a0030500890000029ee7d0f30282e2bbb7026fe20bf70303008901dae5f88504a9d3ae8102068eaf1fc84500062801040302a701d2008209fac4cfef35a4fbcd9d31c5c78fa340b3d18787042ae4ce53c103032400087b0106bbaa828b0a80b6fbcf022ba207c10303008904030fd902b400820aa8aee5d90184d6d1bb06f6b5e6ad01b1a4ae890402aeee13f003033700063c0143ffa0ed01ded3e4890269890bda030300893bc68bbb0bf4b5bf0205dfc31efd0303008900006ad384fd5dfed1c902289cd651fa0304008938001b0101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block100 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨71,1,false⟩],243,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      43 275 0x303030307b4c7bd26838fb90201bcc013d71200081801030314d78a910dd994850201aee3139e10000601e60103030798a99906e3ceaf04dc889d04a7adb30401a3d812fa030400890fe1dded01a2f5cec90201a09c12e9030300892f000901010305d5bb92ed07b1cfdc89020180b411ea0303008913dd91cfe903f983c3950279b611dc030300891af9dfeaaf1febd0f9a302729c11ab370006190103030bb2da8dbddf0bc58089f09302699a10f7130006410108cf888baea504eec1b5c6e10264c510e50303008907d191c7b7f30ea6a2b083970260da10d3030300891086a2bbc68b10a28395f7cf025d8910bc03030089030302d0f9e2b6bf0ad1d1eda9f30257e3109a030300895600530101000100
      (by decide) ⟨121, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block101 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨71,1,false⟩],159,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block100 (.nil))
      28 213 0x1caee6b73490d18b0201b9d518db0303008912000832012ff0e9b953c1ae850201c8d617fe0e000816011af2bdf718bffd9b0201cd9017ca0e001036010ab392fb08f0b8ff0201d9a416ea0e000a18011380ccdd11c58aa90201d78416da0e000c3201070003031cab88b70101dac216ae030510000818010ff9b5f7129a81ab0201e0bd15dc0e000c32011dd4ab97269ce5ab0201dfcf14f80e000a180105d5c0a109a3c5f50201ddd514ec0e00061a0100000303030326edb3cb07e2d78f0201dd9a14b403030089000003031c00350101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block102 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨11,1,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨71,1,false⟩],109,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block99 (.cons fangNineOnceNoAnchor1component_139Block101 (.nil)))
      18 406 0x403040307050005029d010f8a0982008204030ffa049100820783a7a49307f5f2beb90ffea8e4c706b6acb5f304029bf017ef28000a6c01458aa3ac975fc7b88eeb0271c00e8703030089018382bba104988ca1ed02069ac5259a2300083f0169fde8e7c52f9deef7df1be29b9fc146a284e7ed047dd60bd70303008930e69182c326bcb897d92f9186bfe732a68d82fb0445daf362b737000e6b01030340e2188f0082080006190151c2f5fd37b2dcd90271a31afa0d00061a010303030307004483c2b10dcdc0bd020199c219ec140006140129c7a3831debc4e702019bfb19d60e0006140138faafe921e2c4b50201ade319960e000a45011201aa010403169006b600820403128c03a500820fb38ee4dd0cb196dfa740a9abc909e48ed4bd0402b3d316c229000a6b0101fadef2d9028bd9f0c5027de80da1030300890493b9baef0294a0bde30206f0dd238c2300083e0172f4f1ab5febe0ab9118c5b7a6af4dc8dbd1a30476d30b82030300890398bd86ed3d86a9c7b701daf196891bcbb886b50441e88e5ced030300893a00110101000100
      (by decide) ⟨54, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block103 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨11,1,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨71,1,false⟩],79,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block102 (.nil))
      19 510 0x74401821dde91979f1988dad4d30201f1cc2cbf1100062801040351b204e400820590d597fd0b86ffd9e715dbffb6d92d9bbee7c5042fa6ee75dd2200080189010702f20190f4ab359cacf91fd3c4d501a8bfebf501c0efb39d0bbe8bf317d5efc754cce1eb60e4c5bf0901e4cb0ccd2b000e01da012cbfe89b59d3e8e104f5ebb0df04c8efb793040192e61af3180006290156caab84ff11a8bbe7b3024ac80fec0303008901f2dec4f905d8b3d5e5020489fa29f60303008927000601bb01288a03ab00821de7e9efcb41d7d69df13e91ec92cf42f68bd4c3043aa79d6ef520000e02af0151ecfb830fb1b6a71ad4e5f91884b497040193bd0ae416000c3d0101f9fde3fb018ab28dd101fefaeef7018faf98cd0183d3cd8b77f881c9028a8ba8cb54e59f8301e6f8c685090185b10aae3100082a01062601039cb9e0efc303e999ad8a9902d6ebabbae744c8d5befb0454920a1b000501a40104030703000701a10104030ad609a1008204030ee104e000820cb2dde8d106b3e7d4f30be0e1f3f505ca84d2c9040286fb18c42a000a6c017af0b7b6b532b1e4d6f1026fec0eb90303008905c69ac8f302b880da9702068ef6269d2300083f013af6d8cdbf0de7a29e8d4bd1dcccf34cb7cac0d7047be80c80030300891cceeb8cf91acfed939b1784f0eba52dbda2a5a10444d6e86594030300893b00210101000100
      (by decide) ⟨39, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangNineOnceNoAnchor1component_139Block104 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨61,1,false⟩],241,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      32 325 0x4030703000536011194c1b904effeeb078fdd8513d986b104018dfb118a030300890296a8a18301a5a58a870202d8e31ace2a000d3a01e8b9e09d07fbf4c7a706d8d689b90accead585040183d010d80303008903cbe1c7ef03b490ca830202bfd61a812d000801db010403070001e6b1cbd504f8dffb8f07b6909ef104d4f39e9d047ba310b9030300890105008100002ba6c6810addc6e8f303d296988d5d9e84e90478d510aa3e00061e010e9ab6b09b0bcdd8afe137baaadf09ea87dbd30473dc10a318000677010502010304a7d288a1019f938c9306bfadb6cd04f1eaec890460da0fbc030300890df8daa88d06e5adaf970198c7bee907c1acc2d5045bb90fb00303008911f2e1a3ab47e4f6d112dab989ef0f90cec6a30456830f860303008904030d8db3d1e7d30dcbcd80c1f7020ba805c704af0303008970003d0101000100
      (by decide) ⟨120, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block105 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨61,1,false⟩],183,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block104 (.nil))
      20 598 0x1298d0ff010284a713e70305008947aac3d29b01acaacf9d9f025aa70bd51e000501ac01c98ef9bd069cf0c6d90204f8961eef0f0006220104031eb3d6a4d70ef0fdebd51691eaef8b1094b386af0422c99f51d71c000a0396010faea9d515b281d10201fcb013da0304008925aecaece507bcc295e10257c70bcd2100057401a593b1c301caffa2a70204e4f61e0e000701e9014c8facc10121c2bb51a103050c0006780103c083addcf102aaa79484a7830288bc8bc29a9d34f2b5c0b8b904158f05dd1f000801da0117af81d312eb93b70201e4c313b40304008966d1b8a5b366eda0d6d7024fa40bb721000501cf01b5c38de502f89de6e10204ab801e9f0f0006590139c6d3d35495e1a7021ead815083030410000661010ce3b7a31393d7b90fcf9ae71291c8db0401cbf712ec0303008926b4bb9da733a8a7cabb0246e00b8d03030089068baee69103efe6c59d0203efa21daf3d00061c014ed1d3e336ed88d954d99ef771e8e98b041b8af24ddb1600086e01268eb6adcde902d0cfe2f0fdcb019786c888dfb5028f96a1808f91040eb9058703030089040307000dddd0930be9bfe90de2fed712f3ae8b0401b8cc1296030300890197d0d7b0d71ea9dea3ab0240850ada5200053f01e3b48ee106bbdeb1ad0203c0a61ca80f000a3f0108dfb2b117bbddfd0201b3eb128b0304008973c38acdc175e3ecd68d023eb20ad40303008905feaccdc702c39df4db0203b4e01c9935000a38010403070008e4ddf706e3eab50ebfe28b19c7efcf0401a6cc11da0303008902c2c3eaad028cbb9e89020394cb1bcc030300893200250101000100
      (by decide) ⟨91, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block106 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨61,1,false⟩],151,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block105 (.nil))
      15 684 0x4030cd008b4008203cc90c1cf03afb5e3fd01af9ca3c30588cecee70401f7a216a42200082c010188e4fdd7a3799aecf9870262ee0d8f03030089019ae7b8f5049ceda1b10205b48822dc2400083f010fd5e9bbab5b96e2d79153a4c9d5af2db5c4bfa30470e60b18000502c6010dcca8a8ff24d8ef918d36e7b39fb322b6ac80970435e0ff5bef03031c0009018001a3d78d0aeec9870fe3b2a90aced9b50401fdcd15ed15000703a101888cb7b3a9019da5e192d50264bf0cef100005039e01b3e3869f5793e7d30205bfbc22860e0009029801fcff81c10191a289b39367c2c8c2ad32cced8fe90468bf0bc40303008931dcdbbad909f8f8d8c50231e6b55a8c03042f00080181010cd9ecb70e93e4eb0202818915b903040089000002b9aa8c9701ca84d1eb0267d60cd02300057b01e4d1c4a102a4bef2ed0205d5dd21b50f000840015ecbe28ebf4298e5eb8d6c9682fcf30191e1b88e9704629e0ba9030300891bacdff0a3318dda9299069399d7e718d8da8bbb042ee8db58b638000b01a001e2d1fb86b904b69dd4fcdb019cde86aca50aa2caf796e10421e706e11c000802880108cbcce5010286f014e803050c0005018701f19dd499309fc4850264e00ca10d000501e201f2acb4ef02a79defe30205c1a120b80f00083f0112dadfa6f131b2d2f38368d0efe2bd35eceabbb90456ad0afe0303008911a5b391ad1ba3fdd7f738ff87faa90bb381cbd5042993e555ea37000a6a010bb59d83049cf3d908a3eea70a93defb0401fe8814bb16000628010193d898871dc4eb9b0266e00c8603030089038cbaccf104cd97befd0205cfa31ff22200062201040336b2f1a4d301e5878d892fefdfa4b72ce2b8f1ab0427aafb54b003030089200006280156aaf0c9f163c79f92a309e5b1c3baad0dddb1b4c6c9041a88069e030300890403072200180101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block107 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨11,2,false⟩,⟨13,4,true⟩,⟨17,1,true⟩,⟨61,1,true⟩],375,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 353 0x7dcb7a3d0cd04b997c3f88902669411bd11000502b80195e8d586a107a6b0c98aed0263c4110f00076d010ce9e8d6da8b0edcdf83b98f025d93118a1100051501b181adc29f07b5b4e780f3025ab510ff0303008906c1bbd3edb70ad995ffb0bb0256c410ea2500072c01a290848b830aa9a695a0b70251dd10cb030300890e978be9b0d10cde82cda6dd024fbb10b2250008019d01069699acf78d088295e9e9a9024ac710960303008901ac8ca3adcf0aca9b9eb8b30248a210880303008909ead3d6d1e70ffaded4fabb0246b20ff63b0006170111b5abf18df10e8edcbca0fd0244cb0fe811000717018deff8e18108c6f2c4d2cd023fc90fc61000062c01068ce7838ebd10a0909d8ed9023cc30fae0303008910becbd9e8a50ee0c78fbe81023b8a0f9e03030089030303030ce1b8a3bbf712bffbffc68b0236b60ef40303008907ac92cdf3dd11bd90e08af90234b40ef10303008958005b0101000100
      (by decide) ⟨187, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block108 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨61,1,false⟩],239,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block107 (.nil))
      43 308 0x48cfddd12be5f49d027eaf16820d00081801030364fdb0d733d4ec93020185f0159d1000081701018db8dda33d9c86df020189bd14e00f0006290103031d8eb7a302e3deef9701ade3a98352e5c5f90188bcd4cf2dbef1c506018be414b923000614015f8d8df71382cfcb02018b9f14a703030089000005db8e8504b28f870695e8e904ece9eb0401b2ec149d030400892e00070101031fbbcbb70ae8fdffab020195bb139e0303008918fdc381cb04ffc0cd8f02018daa138f0303008909f6fbdbbd1388e3ebf9020184f912da380006190103030bdb849dcdad0cfcd4c59489027aba12a2130006410109b0cfcdbfef07a4a499cc83027582128e03030089069aefb6eec906deeeccabf50270c711fb030300890a82e8e3af910d9fd0aa829d026caa11e20303008903034100530101000100
      (by decide) ⟨119, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block109 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨61,1,false⟩],127,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block108 (.nil))
      27 175 0x606010501aa0182030326de19ef0082030335be18990082030339c9168c008203031b00060186010303030307000892cbdfa90face886d50258e91890150006290102d59384ad02dda2ce8102e5b297d502e9b9fcbf02fde0f4d10381e8d9bb0668b717b72300083e014b8de9f57ea0baf10275a416cb0d0006290101edde8f9b01e8fdb09701e49cd19301e1eca1d101d5fab48701d3ca84c50677d916bf03030089000003032b00330101000100
      (by decide) ⟨63, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block110 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨11,1,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨61,1,false⟩],109,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block109 (.cons fangNineOnceNoAnchor1component_139Block106 (.nil)))
      18 475 0x602f10104030700000003fdeba989068194ee8b01eaedfdb502fcd5bdb104018f9919e020000629015ce882a1f558f9e5daf10248840f950303008902bfd6bbb301e9f38ad70203f89d2891230008590175b6e08578aedcc10235b9df6a99030410000a02800108d79fbb04e181bf0201c7ad18a50e000602860102c386e4db1aecd98ddf0259bb0ea703030089069fd792fd059dea80990204f2a125ee2300087e016a92a59f013a80d7649603050c000801ab010f83e1fdc104e29d868b0effebddc50fe0ece8e10445b108cf1900053501030700098ce9e108e3c9c30899a98d0893e9890401e19b17b21900062b01018a94eee6fd018d9f8be4990260e80de30303008904f5d3e8ab03d1edf8ef0205a5d924ba2500083f0103f8e6bd9524adb3908f10aded82f11db18eae9d047caa0cac03030089268dc9fba118cd8bb4b30c83b8becd02b3f1d9a9043ba09460b937000c0186010403040307000ce0999109d0f4fd0201f4ef16b703040089000042a4c7af912c90c9c0dd0264980d9b0303008974fb8cb717b29c8b0205bdad22fa3b00083f0144f6b88ec958dfa49fab43d3d2aab50dc3f6eef10476ee0beb0303008927e1b7f3c529c29ac0df09bdf2fba10dd0b4d5cd0438d2b85cbd030300893b001f0101000100
      (by decide) ⟨54, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block111 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨11,1,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨61,1,false⟩],63,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block110 (.nil))
      21 383 0x3cf8c095a1359df8f9d327ae92aead26aacd91890402e1b40184901b000c2801040305f8ac96e7269aebad850e96a6f79b0ec8bf87ff0412f4e17f811c000e790103ededa7019fe1f7cd018a84a3db5897bfaf63d7d9856f97f2db0e87c89d0191d8bfdd30c8959f09028a870dcc2d000b64010a3701820403040332ad06aa008212cec6a1f79120a287848ba3208c87e89a9d16f5a48c93b90424e7e877d529001001ef0126c6bbaf52a5b2f9569c8b83119f9be70401abd40bd116000c370129e2b7c56aa0df9939c3eaf57a8292c901e8fd94f127f5fdd35fb3bee744e4eb857ca2ac9909019ba00b962b00082b0106270101d9dbd9949903b1ae9ec2db04c0c496aca502e8a5eff381043da10afa0303008904030724000764010ecc8281be8b04d7b2b0e0b101d3b7f88fcf2aa4e4e9c3046af11abc1c000615017dbbb18901d0d3d9b50203a283299f0f00062801040368c903dc008207909ce4bb119fccd2e12f98f3d69f1595e881b30434bc8e6d91030300892600270101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangNineOnceNoAnchor1component_139Block112 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨59,1,false⟩],241,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      32 362 0x4030703000536010e90c1df0de89ffd19b6f4d311a28f97040192e311ae1600056f01dedbd4950287e5fe910202e4bb1b880f000c36011dd6c9cb04ff80c11ed5efff0cc180a30401888b10fc16000501fe019fb3eb8904b7cadcb50202cac11ab90f000868010403070004bae2dc930688c6bbc90f8eb9fdf7068cd1fe8b047fba10dd1d00056301ecbbdd8d0102b5c51a8803050c0006340108b6a4b4e706feaaa4850ad285cabb0bbed3e8ff047ce010cd0303008902b89a9cdd3eb8b8f90202aefd19f02c000801990177f9989d08df849ac703f7f38bf90789a3aae50477d210c603030089010500810000040304030403039782b087059dcb8de505b9bc9c9b0884fcba9f0463fe0fde03030089039cc7ebfb0dcd8dca810491a082bf69ece6f3045ec60fd10303008907a5e6cccd0aceddbfd705c8f3afe9018ecaa3950458f80fa603030089040331959ed6e509ead2f7e1020bda05d304b6030300890195003d0101000100
      (by decide) ⟨120, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block113 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨59,1,false⟩],183,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block112 (.nil))
      20 632 0xfedc8b115fc8cc30aa7f7fd0b90a39904028d90149216000501e801a58c8cdd0380f9c8f9025daf0bee0e000502c301d886bd8b05d388bacf02058dcd1fb20f00061c0156ebc8e16bf4eee361b3dbad5c91fcb90423dfa05387030300891a000503f901c2d7bf16c6b8cd04d0ad830a8aec87040284f714850303008960bdd4eba360c9eb8d87025ac30be62800054f0192ebf3f506928392b10204f9d91f9d0f000673016685aca35d88d9b70222d3f352d0030410000601870175d285ffe09702a4e8a889cdd57ac693e8e8ab028ba6ace1b6ef0415eb05e91f000901de01efe2a10101eca313de0305008905889da98550d7be8d810251fc0bcf0303008902a0c0bda339d9d9870204bde81ee02f00062801040302b801fb0082199dbfe0891598b1878b2ffd93c9b52bd3e7a4b1041fb0da51af22000a0297011183b8f505b188af0eb9eaf111f3d8dd0401d2ec13950303008971e4c2ceb16b9acec8bd0249930ba503030089018f9ba6d702f0c985ab020480871def3d00067c013a93d7bd011c80b54f830a00087c011b8def8fb8bf01a6b8ecc5ef8d6aa9f99bf3b302cc97edab8ed7040ef8059203030089040307000996ff8516dbcedf1495dde10484acad0401beec12bd030300894ad5d2bb8169e188b4cd02429b0af10303008903bfcbbf870681afee9b0203cfbf1ce56400065401378fcbad0119acbc4c9803050c0006440112b2f28313e9978916b1a6c704bd87db0401b9f712b20303008978ff8ea0a773e8f880bb0240c10aeb0303008939de9f910489b89c9d0203c3c71cd53c000a2e0104030700159dcced1af49ec90201ac9f128103040089648fdb9b7a80b09f0203a2a61c88030300892800250101000100
      (by decide) ⟨91, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block114 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨59,1,false⟩],151,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block113 (.nil))
      16 615 0xb86fbb10101d68116d30a000601bb01248881869543e1c7cfd1025ae80dac0f000501d101bceec19305cdd0bbb70204fbda23a70f00083f0102d4f9d9fb50f8a2c2816ae5aec4bf328fa5bbf30478ca0c940303008909c8cce69916a4e892bb2d97ccc8c50984dc8ec10437ca9f5db437000b02e201d0a78f129fa6c30201e490169c0d000651016eebd0d8ff74c9fbceb3025fde0d8b0303008903dfad9bf903b3e69ce502059e9322d0230008500150bc8fe30133bec05bce03050c00063e0111dcf1e107b5a8cd0201e7b6150d000702910116f698e6c104caebae8d025ed80cec03030089018fd6ddc71cde92db020596ec21fd220008640144e8c3a156b6919d0230b3ee59f403041000064e0107df9598bfcf0796d89bb6dd06949dd3f3c3068ac8dce9e70422fa06ef1d000802bc0104030de807ff008258ddf0ab0390e6f7f105d8b3feff0191d799b30401eff915952100082d0101999a9783cf01a9a2a3b1c3025ea50cbb0303008905c198eaa9058af791d50205948620fe250008400176a8c1c9811cbf9ad09361a3ee8ced019793b3a1c9045ca70bae030300890fc8eee49b0c9e849ea11cf88f9ddf3399cbe793042ac6ae57a238000a7f01108fdc91149ca49d0201f28314e703040089000002badeb0913ef9a39d0261cd0ca0030300894ece9ff705b7ca81cb0205aba120b635000840014cfb8ad1bf050005280128d6f4ddf30190afd8839704589d0b950303008938a382c9c511c49984ff0ff5bbb5810397bf8acd0428d5d155e5030300893200062a010a9cbbf6a0f701d48ad59ab50696a39398eb019e8783ebaf041afa06ab030300890403072400180101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block115 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨11,2,false⟩,⟨13,4,true⟩,⟨17,1,true⟩,⟨59,1,true⟩],385,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 375 0x30307e2b0c3d4fd07b7fb97a9d90260a711af13000501c501b9c5c0e9c902bedad9e1f5025dbe11a410000501da0193a4f8cee109a992e3e48d0259bc118e1000062b0108eef7b38fc50e9ffdfc90c10254bf10ef0303008954e1b6f49703a9d4e6ceeb02529410d525000801af010dbf8fc9c1db05fdbeb6909f024d8a10b81100051501a1e3b3c6d903e3d8fe83e5024adc10aa0303008902dfbbf9ddf146a5cbc5fd0248e3109824000617010ec69ad7abf710d0b0f59dcb0246f4108a110006560107b1d293ace701bd90b788fb0241dd0fe81100055801e8df86c3df02c89381a79302408f0fd703030089049efd8da4ab0be182ece7af023eca0fcf2500055801a1d6cb9ae307d2b6a1a1c7023d8b0fbf030300890303030309f4f28df89105ebd1bd9fbd0238a20f94030300890ceae8debd8b0aa888a189cf0236980f91030300890adca9c8f5cd1295caf1d7a90233e70ef00303008901cfed87a7f329c981bb970232a90ee6030300896b005b0101000100
      (by decide) ⟨192, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block116 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨59,1,false⟩],253,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block115 (.nil))
      43 272 0x24c3fbf9449af0850269fb15cb0d000816017dcfd7dd0198ccbdb9026db3158d0e00083e01519daae50193bfbba10271d414e50e000613014dd2848130e884dd0271f414d20d00061501019a86af9b01a4f2a19f02748114c90f000601b3010701010321d2a7ed01019ac313c8030500890798a5fdcd11a2f0d0c90201929013b8030300891590e9decb049cfbc68f020189ba138233000819010b81b4b8c6fb09f5cccd83bf027ecd12ca1100062e01030306b7ded4e0df03f9abbfb9930274af12a2030300890aa3be90d0d704e3a0fdf9ab02708012880303008903030483959ecadb0c858b9fe1df0269d011e30303008909a893ed9fc704d9dda8dcdb0266f411d7030300895800530101000100
      (by decide) ⟨126, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block117 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨59,1,false⟩],127,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block114 (.nil))
      14 382 0x5db80bbf1059bf783830ac1c9bd02ecd8ced90401a38b18da19000629012786c0f69d3ae6a8e4b9024dd40ec60303008906bae4f9cb03f9a4c98f02049fcc26bf2300087c0163bd9cc90136a8f865ed03050c000801a90107d9dcd9af04b1dcc0bd0b97b3b6c3029ea3f1a70447de08e103030089040307000cffd8f708e6a9c50ea2fcab0ff1a7af0401c29217e437000629016aa3a4bf8b4c9d95a2cf0255df0e810303008905d382a1cd058ebfb6a90204d89d25882300083f0105e0b893e571eb8d86ff2fa289f4a13dd6d9bfad0478ce0ce20303008920f5d9998717dea2c1a51df4f1a0db33b2c5e7df0437cc86628937000c0188010403040307001097cff70dee84db0201d8f116e703040089000062fffda8976db6fbc3eb025c840db70303008902c2ca89a105e8afc9ed0205849e23c53d00083f0167f1bbef9906d7a393db57949391e52de89af3c1047a990c9f0303008937b4e8d88319a0baf5990583b2a5e72388a0d0bb0438a9df5e84030300893b00170101000100
      (by decide) ⟨63, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block118 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨11,1,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨59,1,false⟩],109,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block117 (.cons fangNineOnceNoAnchor1component_139Block116 (.nil)))
      30 215 0x403040307000403070000000481efa1eabf0c81a1c6a9cd0ba385a39df302a0cdedb99704648e1a982900061501019ac981e54fada58102038a8f28e80f00066d01040334e403e4008215d9b18fa331e09fb1870233af8a6bfd030400891c000a0101060601056f0182030323f119840082030327ee18f3008203032efc18d30082030332cb17e10082030300000303099d80bbb310fde592d70255e916fc36000615010d988ca3e511f49a9fe102578816ef0f000815014f959bd748beb8ab025fa916b1030300890000030303031700390101000100
      (by decide) ⟨54, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block119 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨11,1,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨59,1,false⟩],61,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block118 (.nil))
      20 285 0xb02c2018204d1979fd1368cb7baa31dcce1f79d11a2f8fcf9040ad2b50181921c000742010912011aef0de9008206000c01b70138b908ee00820299ceaad705f695aa952ed7c5a5ab2bb2d7d0af041e93c379d620000e01d5015ac9c3a917a2cbcd599298b511ea84f10401b1bc0bea16000c3a0173a9c5ff01f3eab5a3559fa2cd01d5e091f146eabdc501e7f782df01a0bc98c96b989fa123ddb58b0901a0c20bae2e0008290106250102efe085b1ef02ebd58affdd5794b38301ed9cc0a3a70438c90b92030300890403072200074b0104033c8b17fa00823eadcfc0df62c1fee8930202bdcc29f81800062801040360b904a6008223e49deafd1088d3dee703a4ccacd917aec0b9c5042ff59c6efc030300892600250101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangNineOnceNoAnchor1component_139Block120 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨13,4,true⟩,⟨17,2,false⟩,⟨53,1,false⟩],293,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      25 229 0x403040304030c90add8890f88c886cb04dcb497950aa9d6d5f1046fa710cd1f00061f0102fac3aae304dfc989f907fbed8287089ab2869b0463811092190006390103f7b3aba28b64d788d3cf020d8305fa04ca0303008907b2dbe9f1930683efd4fc8906d49eba9ff704b5c4b096cb045b990fe2330006630105acb2dcc7e105f6c1bcd9f303ea82d089ed6280c39bc90457930fd103030089028ef1e0999702a6b195f59502d0d6c3b4ab05a8b3a3ddef0453e90fc00303008905f7c8ea8dcf02eadaa6c9bd4292b5f68303af82e0bee70450d60faa03030089040363002f0101000100
      (by decide) ⟨146, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block121 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨53,1,false⟩],265,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block120 (.nil))
      27 325 0xd98e1d510fdd6bf04d784e107a7d19d040197bf111500052a0101e7e3dafbe15ee0ddb0ed0234c70ac61000055401c0a7a8cde7098d9bbfa9fb0202eff61bf41100061c014dd8f99534eef0ff6986f8b175f1fafd04148fbf49eb16000c01980120b0d0dd1292ec9712e3d0d90aa8dcf504018df111d30303008903ca8db08f04b48fbb830202d8cb1bc02a000831011cbe86c911e1b7db12b6fe8503d7e68104018af011c20303008957c6d4b30189aaf0f70202d1a31ba729000831010dfed6f30d8596a90baabbd716b0bdcb0401859811bb0303008916ddcea101f5f2c9ed0202c3bb1b9b2900062401000100080401061a01a3c4a69302dee082f702028ea919ef0f000a1a0103cdbfb49101e9afa0dd0201f0b919940303008900000403070002d8f9ace102ecdd86ad0201ddbd18c9030300890403010500813400330101000100
      (by decide) ⟨132, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block122 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨53,1,false⟩],195,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block121 (.nil))
      23 511 0x2dd1e1d1db9901c3fdb0ed95bb01f88abec7ecc531cef2f4e2c10418a706921f00080189010d81c9f70bc5ccf50496f6cb0efff7cf0402878314e916000502bd019899e589eb1eb8ade8af02499b0ca10f000501ce0191ab84ed50a29ac9020480bd20b90e000801f00146e7c4ab3eccff8f0222f7b655ed0304008912000a01dc0102c6b7a596859166b69b84828302c8e9ac90edfd02d9cbf9a084990410d005b720000602c201070010d6cfc30101d4ba13bf0305008920c8e9bcaf01a9ffddcba30249da0bbd0303008902c1f0fcc905e89de0f5020483fb1eb0340006500162f19e9f449bddf3021c9be250b10e000801aa010b8bbdf917f7e0a50201cefe13b4030400890ad3fc81e92bae96bdd50247e70bb70303008903f199c69f63b8a7d30203f6d71e9f3400062201040329dca89f9d31bca5fc8720e29fbdd9259abbf1e5041bbee2508403031e000a01a701040307000ef69ccf03c3c2bd0babe08313a1f1e70401bfdf13801a00055c01a99795f50187e8a2b10203d1d41dce030300893ec0cfb36db0d9970219bbcf4eab030400892500065d0102b802960400060c01040302a0028f00820403070014f393811992d7830ec2aabd1ba1f8990401a3b212a90303008901c49bfbbb0194efb5df02038ce91cc603030089040328f3fa99f90115d9df4bc6030500894b0006090104030703002a0101000100
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block123 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨53,1,false⟩],159,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block122 (.nil))
      17 562 0x4fb8bc98b06e3a893b105929380cf05f6e5ff830401828617801a00061501698dc18902abe1c5b50203b99323ed0f000659016bd0e4a3012ed08e5eee03050c000801880106a7c79ceb910682e7bbe8f305c0d4d9febd05bbe1c4c2b90426f407a01d000801e50103cdbcede5018ff794ff01ede1a2c103eb949ccd040191b516aa1a000629010194d2a3a1c13cf5dae3cd0242f40d93030300897fcfa48701c3beb99b0203d4b222e6230008630173e087d15fe7d28d022eebf85c8a030410000801ff01059babc2bb0588d29cc10381c4c1bf049881a0f3040199ee15fa1a000629013f86f3ba9f0cce978bd30245dc0cf703030089039899a3d903a5c8d1c50203e88a229b23000872014aaabcc3012da2fa5ac203050c0006600103edd99bebd901c6a1eec5cb02c2d18ac1850388ccec86d1041e8006d8030300890403070009b2b3970101a3e615a00305008900001786e3a39304ce93edb70248b60cc2030300890681d29c8502c3f29e810203fafa218f580008400174f4cccb937ebea6f7c901b486e585f72481ade7cb04608c0c84030300891fc8b2eaaf0b95afe5fd2dfcd286c31dd0d6a2e70427e59a57d138000a7c011380b1e90102a2bc15920305008963b19c8bed36d3ccf3890247d50cba0303008905df9fd6fb06baf3f2ff0203f5d920f9310008410153a4e38dad01a8d1c8eed7018adcf6e1e91bdfb1ad95045d950bfc0303008930fcd5ddf10caffce3e330d6a0afbd09de86bcd90426ca8a5796030300893d001d0101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block124 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨11,2,false⟩,⟨13,4,true⟩,⟨17,1,true⟩,⟨53,1,true⟩],411,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      46 350 0x303030339970b870082030339fd0ad20082030303030b97a080bab50892aecc96b10255e7112600050196010d848aa188c702cdceed81db025397119d0303008909988f8ebdbf0e83919bf8b3025182118a2600076c01eb82e0f9d903eda59ea8c5024ef810fc100006550104e3b6bce6e90ddd9094a69502499510d7030300890ff7f4c381b10cf6c699aefd0247b010c62600052901a481d1b7a503f6f78eed810245d410bd0303008902a3c5fa8ccd3aa7cbcfa902448010ac240008019501078daebf97df0fa7e1cacdd3023ed10fff1100057c01c18edaa2e559e9abd3e1023ca90ffb0303008904b581a9be93088c80e4a0970239d60fd9030300890eeb9fd5a7bd0aa1898ff9990238820fce0303008901baf2b2c09325b0bda6b70236b60fbc030300890bd189a3ddcd0dcac2aae6890235a30fb10303008907d6c0d49fef098f9887a4830234c40fa703030089030303037f00590101000100
      (by decide) ⟨205, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block125 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨53,1,false⟩],265,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block124 (.nil))
      47 118 0x814010a0601067201061001061601209a14d00400060a0127d1148800820600050101032ccc119b0500061a012e8b10ab008203032fd70fc80082030331b60ed7140006120133ac0dca00820303349f0da200820303030335f80ca71600050801880c880082030337c80bd000820d005b0101000100
      (by decide) ⟨132, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block126 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨11,1,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨53,1,false⟩],115,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block123 (.cons fangNineOnceNoAnchor1component_139Block125 (.nil)))
      19 464 0x73e01823986d983c56798b9cdc10201cfa028cf1100062201040308b9efaecf12e792a4dd06e581faa30bc9d6c2e70427b5c96bbc1c000c01d0010ad6f2cab902e3de809b01a8c3b7850d82cb94a1044fed099f19000502dd010307000403408313cd00822dfba9e301b98dbfa70202b0bc278d1a0006390154dfa6f1012ad3f767bc030500890e000701f6010304030700039fb7d5dd07a2d5d3a705c6eaddb9078b80cda50465fa18881e00077801bb80aacf3f8088c3020381bb25c00e00063e013e9a82afd92e82befedb49d3daa0850180a1bb9381046ace0dd0030300891b8bd3efed14ea94ea9709c7bcf9c92ae497f4f5042c92c6639b38000c780101ac8fe8e701a8c3fd8501a288a1bb06a7b9b7bf046b8b17f3190006160102ada8ecfd01fe82f59902038bcd25a01000063d0179e8bdf2db0ba3a2eca12ab286d29f428086b9d3046f970d1800056d010bc0f4aa9718a39d84f506b1c0feeb01a3c099af042e84e762c703031c000a6101049fab8ad505c6fa9ecf06aba1b0f107c7f0e9fd0477eb17b81900062a013a89bcc7d10bced8f4dd023bd50de70303008904b3ef85dab770e381928b0203a1d924c40303260006120169c9b89d012ca3cd60d4030500890e001f0101000100
      (by decide) ⟨57, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block127 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨11,1,false⟩,⟨13,4,true⟩,⟨17,1,false⟩],55,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block119 (.cons fangNineOnceNoAnchor1component_139Block111 (.cons fangNineOnceNoAnchor1component_139Block96 (.cons fangNineOnceNoAnchor1component_139Block89 (.cons fangNineOnceNoAnchor1component_139Block83 (.cons fangNineOnceNoAnchor1component_139Block103 (.nil)))))))
      29 426 0x40302000703c1010903b3013c9c06fd00823adedf95fb04bfe39e812b8cdeb6bf23ef818cf30423e6897abc20001202f10127d199e325eadde30dd8c3a10bf287a17e8fb3eb22cbf1e301c2caffb101abc388ef7de1a7eb0901a7a80ba1030300890af4cff36cfaa9c101a9c483cd3de8eec901c29a81ad78eaa5bf01bb82eef16abc80c701acd4c9f9090193b80ae40303008957f29dd302e3f8d90186a5fbdd3197d6e31fd7d9910e97dbbf6ca893ff01a7b8d19b37e89b8909018aec0ac8018e00053301a68bd89901acc3ab910195d5baf5019c8d8ded0180fa918165e79495589dd5df14ae9dd106e4df9b090183880abb03030089018ec9d7c76cb1cff101e381dd01adabe8d959c2caa905d9abf901a9c5cbb301a5dfae8d7beadef5097bec0aa20303008911a1ade701bdbababf7cb8a8d55af0c6db309ea0ed05cbfaff57939fb153b5f88701a4fd9cb90975a20a960303008921dfaacdd1059b8cc5f70ef7eabe8133edafc9bd0464d309ff03030089030303b98dfa9d03e6cf8cef0393f6efc101f5b288b50456e909b604b90303008901d0001b01010504010403060300180101000100
      (by decide) ⟨27, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangNineOnceNoAnchor1component_139Block128 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨11,1,false⟩,⟨13,4,true⟩,⟨17,1,false⟩],53,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block127 (.cons fangNineOnceNoAnchor1component_139Block126 (.nil)))
      19 120 0x50302cef362aa0082040313ad0cbd0082110006400119a80ba50400050e01052c011bcd09f3008204030709000b55016dd1bc9b011bbcb2758a03050c000a3c0104030403070004030709000a2b018204030ef6ad94c12393ade7f31ed889d4cd1ac9ae98e90420d99571f7030300892100230101000100
      (by decide) ⟨26, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block129 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨47,1,false⟩],151,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      19 255 0x2e1a2dd8701b9bcdc9b021eb2068d0f000b3801c501ae008225feb5f730b1e3cb020484d3199613000638010701ba01d582dfd5449a9391021c9305fe0d00083701040301b401ab00821a92aaa512e9d9a10203dece18d8030400891a000601a90101b2cc89eb0493a188af021abb05f00f0008380101060081000002b199aa8acb01e2cf99a48f021bf606921700061901070001d1d089aec502e59690f0c10217a205da13000a330108e0e9e90a9ff7d50201f4ce12cc0e000a3b01058af085eb9f03de84b8c8d30213c505b60304008904030000000002dcbccb14d6e18112eeb8cf24e8dd850401d0b911f40304008900000403073a00220101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block130 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨47,1,false⟩],111,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block129 (.nil))
      17 394 0x1aca8e8b122bbaebd022ae50787030400891200062f0114d6b3d7d88f0491a3f7f883021294049f0304008933aecac140d4d28d0206d5bc1d8c23000a01900105029201a2018e00825f9ccba701c0fcddfb0201819f0ba91400062801088cab990ad7c7850202e5ab120d00057e015decbaaea912e2beefd5022fbadd4dd1030400891400090292019a84dbdf7fbfdf93022ba706d40d000866010af0d4f4ace10c959d9eafad020fd40480030400890cc1c3cf1dd995c30205e0991bb923000c66010ee1d0a3f31185fca2991cbbd899d71ee08497fd0439a707ea19000616010700658df4d902ccfaa6c50225ea06b41000084b0105eceea0a6a706c788edd7fb020dd703ed0304008929efa7e93ee1cb95020583971ab62300065501040302000651010403070049d397dd01808583f902208206920304008904030000040301d301b000822bf8e3aca708e4faa2bb0231be07d203040089029de5f2d7ad048bdaf6cb890204a0b119ab0304008900000000040351000801010c10010105008104000b0101000100
      (by decide) ⟨55, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block131 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨47,1,false⟩],91,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block130 (.nil))
      12 334 0x3194de8904e0a5d8f5020c97c3238a0f000c26010188a688d10eedd8c88307e88ed3bd02cdafc6bf040b82c121d81a00082301061f010656016ecd9eefab168fb9afef0276d809fa0304008913000c02870146dc92e0b92de0daa4a5020a99c821840304008914000a01e7010393c29aa3039784b287022af107a0030400891300062f010fc1ac9d889d0fdfb5c799b90216ac04ae030400893d9deed33584eef702089a961df3230007650103010006470101e60193008208b9d6e501e9ccade102019f840bd1150006280120d8f7db21ddecdf0203b7d813ac0304008939baafc38b4cdbc0d8cf023ab2e44fe4030400892600064c0105c69abfb50ccac3eff102158fd22ffd1000062e0104d288e2f104e0a7d6fd0209a3ca1fe60304008901cbb5a4b4bb04cfaef68abf0207e0dfaa02c8f9030400892c000811010403040307000403070900100101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block132 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨47,1,false⟩,⟨79,1,false⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 260 0x10dd040005080110dc04020400057301800100066b01090001ad01950b123702aa01f112141047020c13000501010e01e201028d02010005000704010800040317b8068100820a00062d010b86aebc9eb1029aefd8ecbd0213880589110005490196deb30107809822e603050b00084f01000002000647010dd601c3008201bbc9f19925c1fd850201e8bb0dc515000628011daeefa72188d1bb020582da16c2030400890ec2f7f4974490b5c8eb0255adfd5cec2200084601040302e48a98a90986fe91d5021eeff937eb1200062c0105e5faf6c904fdf1daf50212af942b890304008938b1e187870ba3c6ce9b020bab8dd802feea030400892a000d0101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block133 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨47,1,false⟩],81,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block131 (.nil))
      17 344 0x9f4b7bb8109b985ee9307908deded06d4dca0ff0412f19828ff1a0006018201070004030700060006130100000497020500050197019604020300054a01800403090028019c03b52a6801fd27010811001102990101c302010005000504010403080001cf94de958901ccbef6b3b50220a007f9030400891900083d010dc7a5c8cef710e19cdfdacb02158804e40304008904030ab0029700820af7dbfe9915a7b6b6850207de8920e50304008931000808010601a401040304bb01ab008220fae8cf01eebfe4c30201ceac0ce1170006280108e09fb1268199bd0204babe159b030400894098b485c10ceba4818d024be2ab57bd2200085b01089ba3c3d89704fbdffbdaeb0227b505c90304008907c7a3fbff06a5a9e6b3021bb3f434ce2500062e0103afdff6b9039cd791a5020ebcbf269d0304008902bfa996fdd1048ae298b2dd020a8887eb02e8d7030400892c00150101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block134 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨47,1,false⟩,⟨73,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      22 301 0x4030ddb01d900820292bcbdff029ee6c2b30201edbb0e8b1800082a0125fec4c12bedd48d0205aa8317b6030400895798f4ccd152d4e88ddd025acab560cb22000a02960103f3d5d39ef763f7c3eccb023aca06e60304008902f70208100c0f1901f8240c185977082448180b0101120502f52e0008240102dd020402c01801e53017242401d8240b19240d11040102120502db02030000200007140105310102ad02000a43010403090001080081000002870c00053901ea332901854a0101dd672435070d0c0f000a4e01d10100060e0100800200050c01bb0201000004030403080001a9020100000107008101a7020119002001010631010191b6c4d901c0a08ac50215c1c42ece0304008959a7f786e102aced8ea1ad020ca2b090038ea0030400892b00050101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block135 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨47,1,false⟩,⟨73,1,false⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block134 (.nil))
      14 197 0x1401940108a30200060801a20402030009019c010d6b0105fa01d301bc01e82d62360604010a0f000b3a0105b3020005080105b204020400063c0101080081000004cb0800060d01ca0402000004b7020800051401b604020300080101080c0104910401000006000759018004030080050008530102f3026a02d71a02877b461603080502ef0203001400070401080004030fb208e2008204030c00061e010fcb03c600822fec84a924e1d5d502069b97249a030400890000000004031e00150101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangNineOnceNoAnchor1component_139Block136 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨47,1,false⟩],75,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block133 (.cons fangNineOnceNoAnchor1component_139Block132 (.nil)))
      18 125 0x6100100800403000d6d0103fb0401000500050401040308030007250104030080000000000395027302351b6a02f901851008010a05039102031d000a3401010700810400093e01eb023701df12760c2f0191171901a8301701010e0502e7020319000a0d0104030903000901010e120102d7020104000d0101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block137 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨47,1,false⟩,⟨71,1,false⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 233 0x4000804010403008004000801e60103af0201000500070401080004030bf208f2008204030c00061e010ecf03f200822fa3b4c7329fc9db0205f7fa24db030400891800060801064a01040308a301e3008241e881d10d94e6dd0201e7980ea41600082a011af781af0eb9d8a30205a38217e00304008967b78cc79f14d7e8f4d30259d3af61f822000a580107e1f7d708ad80ab023df706fe0d000529019fad89a1538981ed0222ad9e3af30e00062e0101e4fed0f905babae9e50216deec2ff60304008903cab9a0b38f01b7bc94d783020cceceaa0393e9030400892c000d0101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block138 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨47,1,false⟩,⟨71,1,false⟩],73,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block137 (.nil))
      18 135 0x50101135b014a8904010005000d26010c3d010deb040100050005040104030200064601060401008004034002b502960601881f3d4031100a12000d010106300107a9040100000403008002832602a10d025c4d03e80816000a2101f90100062101f8040200000500051701d1040103000c170105970200000403059604020b000d0101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block139 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨47,1,false⟩],63,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block138 (.cons fangNineOnceNoAnchor1component_139Block136 (.cons fangNineOnceNoAnchor1component_139Block135 (.nil))))
      20 96 0x403696000820403040307000403070f0009530101b68d04010000040304030b0008400119fb04010000643010010f02a0536e3f2024021a010e160007230108130117eb020000040317ea04020b000e14010403108904010600110101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block140 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨47,1,false⟩],55,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block139 (.nil))
      13 393 0x70180018220d8ea831491b2e70202d2d428a20f001201fa01038a028400822197ecb511fbf6f10201c0ef0fd614000840012d88af81249ac4cd0201a5ed0dfe0e00051401eecbdc8b03e2f5c5cf0204bfce1a870304008912cdc095bdbb2cbe98f6bfbf024cb9b76bb825000c5d0106e3c1bf0893dbf30254d4080c0005019b0104ece99985049489fd81022782ef40cf10000967019bbf879103b29dae9d0220f7ab39d60f000501da018be5c5f4eb029b81a4d7af020f9780fd03baff13000e01da0108330101a1e50401000600050401040308030005180126a7c98530ba81810203b3c627cd03040089120006080106440104032ecf8c8315848fe70201cc890fb41000082a0117f08c912984af9d02019d9e0dc3030400890c8b88d48d06e7b6e0e9024af7d16921000b59010185acaf0780f1a30253f30891030400890194c3ebb301f0bb86d70227fe8c3fc62100062e010185f8fea10484a4c2ed021ee7ba37e40304008902a5a4b7d5dd0189d8abfdf9020ed7a6db03b3d5030400892c00130101000100
      (by decide) ⟨27, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block141 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨13,4,true⟩,⟨17,1,true⟩,⟨47,1,false⟩],347,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      45 355 0x3e3af90fb60d69cff0201f9e01a8c0f00076701b9f3a399259787850201eed519ef0303008902d2a8d69f01dcd0e4d30201e5c819d30303008903abb4c29701f1ecd4eb0201dcf919af3600062a01029d9386db02fbfb86df0201d0ae18fc1000053d019480a58702c0e2849b0201cb8118eb0f000701be01c4c6b09d27a7d6b90201bdfe18b20e00053c0185e8ffe902abfd95b50201b8b518a3030300890681c6f6a106d2e1d7ed0201b0be1884230006280117edfbc504e2e5c10201a6d717d80303008905ccc8efd7018fa896ab0201a28817b52200064201040341d295b7db019acfe5f4df02019887178c0303008901c3aac4c0b92788c0f3a5020193b316f8030300896dd4e0e9b115f7acfbbd02018fc816de3c000617014996f6a7b701ecb895db8b02018bf016cb03030089040301a684a3a2a70286d49de0bb020181d4169a030300892d0055010100678b9299010dd4a0458503050089000000001300
      (by decide) ⟨173, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block142 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨13,4,true⟩,⟨17,2,false⟩,⟨47,1,false⟩],295,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      46 552 0x40304030cc9fef3159fd4d91db8a5a723c4e1fb047dc211d01900051d0181e6a4b705bca296f50c93cda6cb0dd8b5968f0476d811c20303008908b095d4f104dd8bfa830ceda5aabd02c987bbd9046fd3119235000639011af4aa9fc2e90deff6d9ea95020ed806aa04e20303008923bf8bf0c10498c0869ef301d193f3d9cd01d9b6b5cca90466eb10df330006630103b79cf5cffb04c697d4cb817d839690bf1980d19cf30462a310cd1b00054201f9fe80a2ad06d0f293c8f706e8b6d6d1c90499e4a499f5045ec310bb1c000501a701ae94a9909502fdecb2d1af01cdbabacd9101e2e3baac9d045afd10a41c000643010699a7b3b7e106b0df90ecd303dbb985e3ed5f8bb4adc90455e610820303008903c791a382e501b5fdb8a79f06d4edb4cfa102ecaa9d8fed0453cb0ff83d0006640101b0829094c705f7e2cccda50394e1fcba9b50f9ffa59f044e9d0fd31c00054201b8a1bce1eb03d3f0a6e4d105b4ef98c8ef05eb8cc4c3e3044bf70fc90303008905a7f4d1a1d307aaeefacf8907df9dc7deb704e480a5a28b0448d60fb63d0006420102cafdf7c7bf63e59fb58d05eca7c494b302eacc90efd70444d10f990303008902f6d4fdf2d571d5abb0ef07b7dfa7cdd10398a9f9d2dd0442dd0f833c0005250103040302d093d6caa105bd8f8ae89305adf9eca8ad06a9a5abe489043ece0ee80303008904cdcb9ca89b05fd87f790e104e8999afedf03b186d1f893043cd80edc0990030300894700590101000100
      (by decide) ⟨147, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block143 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨47,1,false⟩],259,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block141 (.cons fangNineOnceNoAnchor1component_139Block142 (.nil)))
      26 420 0x40304030700198699e713e9fab510e6f8cb16bdd5df0401aaeb13820303008901daaeaa9d02918febf902039ef21dd1030300894ca0d7cf0116d8a34eb5030500894200075a01d602fa0300065a011481d5d70101a08012de0305008903ebb9fd9502cec59891020384c91d9a1e000601bd0105d80395008205b0e284df0fe88afced2bd69bc4d308de85c0f70415a0834da32000062f01065501049302f104000659010c9adc868105d8cff3b30bc7ebf18d07abc8b1e9045fba12c5190006018e0103ce8edfbb01d58cbcff0202ece11cf203030089789bd7fd48bde9b90213f9a94cb903042400076601030000040303b202e70900090c018f02dd0300060c010403038602db00820403070002a0c995e102c4c7b2ed0202b0ea1bbc03030089040303c802f6008226b686dca316b4b4bcf902d5cddac709cef081db0410d5e748d8030300890000000004b0dc8fed058cd0c8c90202a0a01ba60303008951dd8cab719ce5af020fe1e3489e030400890000059ebdfe8b05bab0a5cf02028f921adb030300894ab4cf89010eea8346d8030500890000040307019900320101000100
      (by decide) ⟨129, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangNineOnceNoAnchor1component_139Block144 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨47,1,false⟩],195,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block143 (.nil))
      22 527 0x18fee5a5fe833c9bb8f8aa994b87ccbad9a77090aefc9fbb041bb506c31d000a03b6012bbe168d00824eb3d2e2bf0fd790c6f30201dbfa22ba160008520148a504b800820784a8a3dd1681b98b870cd288d3b926edea82a50420abdf5b9520000c52010f82e1810101f6fb15bc0a00057b018c9988c3018fdc95e70201f8b721bb0f0006280104035196048d00820fd693faa903e0ef85ab09c7819b951489dae4d10420e6ad58c4030324000663010501f001bdbedcdafe8b0285eebec0d7b1018fb2fcb0e08f01d79ddba5b2830412e005e220000801ef0115d5c9b10101efca14da03050089028afb98b303b8f4c3d7020291cc20a11e000641013af1e791011fe8ec55ae0a00080284010da3a58f11f9e49d1aaf89831afeefa70401e9b414ce0303008903cfbe8ae55cd99be1020293dd208f2900064c014288e4c355efe4d7021efffc54fe0e00084c0104030403070003c8ed950a80d0af1ba0cd9105b9dc9d0401d89c14960303008902e1c1a59703decee5eb0202a0a21fb803030089000041aaafc13dc0e1ad021cdbde53980304460006730101b2d2ecade2ab01b7d8b4dfee91789595f191af01a99ee0a8b4a3040ec205ab03030089040307000403079003910082040307000cc6e6ab0dba8fc10f89d9cf0f9989e30401b8a013ba030300897ffbf7f902e2bcd5c50203bfbd1ea90303008934fac4b30118bcad509c030500896f00290101000100
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block145 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨47,1,false⟩],153,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block144 (.nil))
      19 389 0x801c00104033e9e0795008223e8b2cf8709fbd5d8e51b81ebaadb29dde493df041bc0fb66d222000638010a02c401418a26880082040341fa06bc00820798ecfdb903dfe9fedb0fdb8bf9e503929bfee1041cdfc964de28000c019e0102e0bdb2f2fb0187ff90cd8101f38785bbbf02a8fdb3fef3042bf007d91d0008019d0100003492ef8bfd0ab6fccf99027aee24fa11000634015eba9eab73e2cfaf021ec5f761e3030410000d01ec01826e9c86fda332dcead187020197a224aa110008700148c305a300821cafa29d8921cda5bdcb06d98fecf501abb6afb1041e8cdd609020000c70010695b3819de340ca95a1b908c4efe3d0870ae987c2d79b0421ea078d030300890403070004031fcd16c700822796a5bac726b6ea8bdb0201c3de23963c0006280104034ce904dc008225a4d085f50cbcb1c6cf0491afdff125948bb7fd042098dd5d87030324000a3401040322d616b8008213f5dcc6b97fd0fef1a50201cbe422fe0303008900004983ccb30120cb885cc9030500892c00210101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block146 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨11,1,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨47,1,false⟩],53,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block145 (.nil))
      19 196 0x50302abf661bc008203030b00082e01188e10d100821796f3d3b52bb6fdf98f22bbfaf5b106f2b297bd040ed7ba728f20000e3e01108509e7008206000a380129a00cb9008224de89b7b311dc86a2a90adebbcb9714a88087eb0414ae876df00303008924000a3c01040307030007320137a208bf008225b7c3a3df04b3f6a9ed23e3e3ddd3109ec19bf70419a4df69ae2000103201040339a1088d008203c78cdded1df4c5c7b72982c3c789089a8dc1b50419b59468d4030300892600230101000100
      (by decide) ⟨26, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block147 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨43,2,true⟩],97,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      40 468 0x6fc1b98f51f194e3021e85a1378a0e00057f01a3a1b32b9fbec7021ca5a135fd030400897edacea972dbb7a5021ada9935ba030400892db3f7cd44d4ee8902199e8534b90304008970f39feb34afbe9f0217f2c433fb0304008953edf0ef2ec881d30214c1853384030400890eff90d35cafc4c70201cdec0ec10304008971bae6ff018dedc0f30201bee90ea5030400894396abb52b9cf3e10201b3eb0dfc0304008967dbbae76e8ee6cb0201a5ad0def030400896fd1b699a95c939499950201989b0db301b200051501aa8ee2e0eb2282fa93af020190ba0da71000060193019be0f3e1018dc885bf8d020185e90d86030400897bb7f9d4bf6583b4a7f3027de70ce7230007540196d19fe4b11e909ffabd026ecb0cb70f00052901abaaa0f0ef7686e3dce30269da0c9c0f00062a017cdee9aea318f9aed687025cf30bea0f00052b01bf91b6b2bd0180c3fad399025a890be303040089040301d2bdf385fb2a8cb0cdff0251c80bcc26000515019cffa69bcf01e4e1e09bc30248e40ba103040089010400811800180101205c01078dd9ac810ccbf3cfcd0211d8ac30910304008907b692be9509eec09b910210b3882fb30304008905e2f5ddc709c4a0ee9b020fbaa12eac030400893c001f0101000100
      (by decide) ⟨48, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block148 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨43,2,true⟩],155,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      46 412 0x6060100000000040006120116ed0fca008204031c8f0fa800820403040323e60c940082040325900bd500820403138eefddeb4fadd7a9913092cbeeef0195a388a4e3040180950ec40303008902eb80cfb5df0281a3a29ced018cfcdef1f302c49efe9e970472b00e8e5e00074301b8b8d1b28f02fdc3898cdd01bbbdbece830294a4fcb2c70467c30dce1c0005018d018db2a496f92c8e9fee8b02dee3e2f1e50196b9e8e3d10464ee0dc61b0006220102a3b4a8eae302bbc8c1aab90293a1dd8a873786dfb59b045db70da103030089200006020104034a959a9cf101dff5c4c7f301d2d8c9cbcd03a396fed7e90449e90cc003030089040301f38eca85b9038695b5b6bb03cce0f4a0c5029ea1808ea10445920ca84100052001af91b0b4a503d689f5ebdf72f6c096d103a0e4a9849d0443d60c9d0303008901fef4b387f703e6bdc6b59501d1a390abab29edb6bbef0440f30c98030300896c8af89990d562bbc88ff8df51938b9980f1019fb4e1c8ede50403c202f302d70303008919da8ff2b917ff8bab95023bea0bfd06f3030400897800590101000100
      (by decide) ⟨77, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block149 : (⟨[⟨3,1,true⟩,⟨7,1,false⟩,⟨11,1,false⟩,⟨13,4,true⟩,⟨17,1,false⟩],45,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block128 (.cons fangNineOnceNoAnchor1component_139Block57 (.cons fangNineOnceNoAnchor1component_139Block42 (.cons fangNineOnceNoAnchor1component_139Block41 (.cons fangNineOnceNoAnchor1component_139Block40 (.cons fangNineOnceNoAnchor1component_139Block146 (.cons fangNineOnceNoAnchor1component_139Block140 (.nil))))))))
      22 229 0x608010801ac011dd6a8bb2edcfabf020192b710c40e00082a01118fcea115c6f2ed02018b960fc9030400891288bffbd503cebfff910239d08f71ae22000a5a0105acda9f0ed5afd30251f809ae0304008906aab389eb0780a9c0af0221f6de44962100082f0140ba9ab103f6b1c8bd0220baab40990304008902c69ffd86a5028fe0e5e1a1020db8949a03d3b2030400892b00120101081d010a190114950200050801149404020400071401800100061201040313a104010000040304030c0006110110bd020005170110bc02000e17010bd502000004030bd404020b00170101000100
      (by decide) ⟨22, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block150 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨41,2,true⟩],127,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      38 450 0x2bb93f28b1d8c8ff101e1dcdcaf02dab2e8850401e2b60f9c1900051e01ea8fc0f701e682d0d501d1c29fab01cdb5af890401d1f20efe19000502fd01b3aaeded6598d0c7759babf927898ed30401c5e80ed41600053101eefa85ef019baad0cd02bdb78ff369e7dad10401b5f10ec60304008946dfd9b9f10e9391f1fd0201a7b60e862c000521018c8087d6a301a7ef87b1c9019699c0b7873288c092ad04019ef20dfa1c000501a401b2debbfce903d2d581fb9b02869684d2d503a68ccad187040193990dd81d00062c010403018fd9a595d941cce1e5a50279d20d850304008968ef8f9d8701adbfe9869b0274a20ce926000633013494e9d59b0184b9f68c9f0266980cb403040089368ffbb8e52ef49e97cf0ae9cbf1e103cdeed0cb0463890cac2d0006440103c4fbde9eb30289bbe388f904d781a2cbd7039bc1a7b69d0459db0c940304008902a6b897d5a703b2e98aafd503cf8a8df5fb04dbbb80d0a90450870be73e0006350164ce9cd897148fd2c4eb0248bb0bb10304008905d0faff87e158f09fefa304c6d9e5898d05a9bbd9a7ef0446cc0bab0304008904034ea3a1c5ab01db82e485ef0241b30b8c03040089010400814d00490101000100
      (by decide) ⟨63, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block151 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨41,2,true⟩],53,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block150 (.nil))
      36 567 0x6e6dada9b0bc3d88b9f021a9bbe4e931200061a01051801cb8ae29505b3b1f6d10221d4dc4a890f00096a01e5e1ec9301e29fa9a901d0d2db9701cd9098ad044f9adc48ec190005029101ac9fe29d01cdfdf9d7018db2dce92f90f4a3044486de45c11800054d01e7a1b5ebb301fb86d7c8d70250a214ad100006160104aea7acb103b58693fd0228ace243c3100008360101938fd6cd02a299c3e701c08f8a8902cf98f7a30403e2a2148a1a000502e801bbcecadf06fd8ca5930229b8f942cb0f000802e8010288f886d902ed98b2fb34feb4c501999ee0e70431afc040811900051e01ade1dbcd02b9a4f2e701c5b98b8902d0fca2a3042be9b83eb91900057101f8f0cd9f02c4949bfd02a5e8b7e302f18c86c10425bfea3ca7030400894a97d9bed0871ec98db8e3cb022bcd05ee2e000501920103070001bb8bf9bb02a9dcebe125b5cbbf019486bde5041f8f9638ce1c00055301ed8def810199ddf8c302bd87f1dd69d7fb9f041dafe838870304008901e7cecfff54dea4e102abb3aaeb031be0ed37800305008901b8c79993028cb4ccd90298f9e0c702ece7948d041aa49a36bf0304008902c1fffa8701c5dc8fc50385e4d6db0289c0ec990416c7b235c30304008904ebc9e5e903c1a6d2d50213bad332be0304008907b4b392dd0bd39cfcf9021284ed31db0304008905f0bdeedf03dbf187d30210fffb3001a7000528010cbc8bada50584cdade1020fd0dc30a103040089099f9e9efb09bce7a7bf020eb1dc2ece030400892800450101000100
      (by decide) ⟨26, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangNineOnceNoAnchor1component_139Block152 : (⟨[⟨3,1,true⟩,⟨7,1,false⟩,⟨11,1,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨41,2,false⟩],43,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block151 (.nil))
      43 334 0x1ad81b2a1f904ffcbe58bd502add7c0da9964c7eaf3b3040c99028e01920304008922000a26010cc4f8e59907cbe1c485020dd8e152ff030412000a0295010606010808010501ff0182040311aa0ee5070006120118c90ea10082040319c20e990c00060a011cf30dab008204030403040321aa0ad60082040301b8bbf494b9028fdab8bdcb02d6f8b3d7b5039be2bcd2b10451990d8e0303008904033993c3dbb102e3c0d5b1c361c0b9e9ed02f4ecea9c89044c860cf50303008902dbfd8eaeed1da89fcfb702dfe78992e9019ffc8beb85044ab80cea030300890188ffdca2cf01a6eefdd89d01dcd0ed85c301e0cecfaee70447b10ce4030300891580dfbcfb8d01acc7cac3b2ff0af8ccf9a2c901affa89c9f3950403ef038602e20303008903cf9089d5148997c6ff158bbed8c1049bf2f88d0441e70cc8078f0303008901db0051010100040306000500
      (by decide) ⟨21, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block153 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨37,1,false⟩],131,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 405 0x795c1e1e34dfce5cb870206a0de1d0f00052c01080183010dd79db736edf38b02019d950d8803040089178eacc312fce5a70202d68913a30304008931cd99bef34ee2a4aa97022db7a24fbb030400893800063d0108f8dceba710b9acbdbb0214eff035ee1000065a0120a0cacb0187cfe88f0205d1cd1bff0f00062f0104030800040308070009029e01040304030700040307006f91b2f30187c4d697020185830cc30304008904031c8fc0e2af05cff3ada30202a1c312bd2f000616013de3f28d9f0cadca82d30226ba804c9910000a3d0167c9afe94e8ffb95027e9f0cb80304008923bbb7dd1ccfc8f9020292e312ad0304008942d4d49ead0daac486890224bf994bd833000b3f0180fbbefb019192ceff0274fa0c9a030400891ced8fd71ba6a7ab0201fec612800304008940d4ddd9c72fadc8e0db0221e7a74a9d34000b3e018193cdc538e6d1c1026df90bfd030400890ce994e9188bf5950201efa711d503040089288dda80f92ab8fb9be5021fe49848ed0304008937000612010105008104030700020400810c00190101000100
      (by decide) ⟨65, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block154 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨37,1,false⟩],229,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      28 225 0x3699a7ad20bf8ca720c7a8c90aed8dc30401bcd612c40304008971b080d701da918ceb0202a3cb17840304008904032f00082c011197b08f079baa830201aee412920304008954f6cadd54fca2f902028e8f16c62000061e01051c0105180104aaa5e104f6c98d020194f811bf0e000a18010eeeb6850fdc91e102018a8c118c0e00084e01070018d9869d1183c9d72ca89ad924d2de93040181ab10ec18000613010cdeb68906fe9295027ecc10dd0d00061b012dfef4d327edfed90999b0f70388bafd0479b410d5030400890000040304030403010500812500350101000100
      (by decide) ⟨114, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block155 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨37,1,false⟩],175,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block154 (.nil))
      18 322 0x2e5bb47bf0201fc9a14fb0b0008160126f5d7e112c696ed0203e09b1a870e000c500102b3ddb0a9f902f1af8ef2a5021bac06b111000801860108cefaeff89d0aaa92f0beb902188a068f11000c01db010daf83ed0db886890203a688199d0e000c360117a1c2a11aa28cc329a4ffed2ca5ca8f040288e41497160006310119e3cbd31ad7ccf70203999a198c030410000a56010fafbdd2a7b969caf992cca502169405ef1100062501070014ed8bd6dcc518e5e6deacef0af2b4a4c4c10eeb8fac94eb0415e505ff1f00084901040315c6db910102f2c418db03050089000012000633011f8aa0db28a482f1249f8d9f2db8efb50401d5fa13a703040089429dca810185ada9cd0202cad4188029000a2b01040307000ae5cacf0101c1d512ce0305008901d0fed7d16ab197dd0202aba617910304008904032700210101000100
      (by decide) ⟨87, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block156 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨37,1,false⟩],139,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block155 (.nil))
      16 310 0x40304030700059df0d90101f0b916fc10000802be012ab9eeaab52eaadfbff1023a9e08ce0304008903b79c9dfdc704c4a8a5a2db020580ce1cc725001052010fd594a71792c6d518d4dbbb20928de90401f0d816150009680105ecf1cd8f0df9fbb5830239bb08c60304008936a284d4a503f7a9b9e7a10204f8901caf2400062601000002000838011ea68fd521dbedff0dc2b8f110f8979b0401f9c016b0160008160129d0dbaf138bcae30204dffc1be90e000c38011a95b68b0ef7e0c1249a99cf18fcc4850401f68815fb16000816011fc1d6911188c9dd0204bbc81ba7030410000a4b010cebc1c7c4c102f7dae49fe30eedda94f78d04f9f3b1d2af0423bc06f603040089040307000403148e048d00822d0006180104032c8aa3f30103f6b61ac0030500890000040314001b0101000100
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block157 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨37,1,false⟩],115,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block153 (.cons fangNineOnceNoAnchor1component_139Block156 (.nil)))
      13 257 0x8d4eaff17cfdcdd07e3a5b316de97910401bd9818f11600085401089eb3ad1796c8890204c4cd1ef7030410000e500153b4c38902d8b7e6ab0cf1c896d50ef6cbb9f70448e508e9030400890403070005c5ee9909e5f5850201da8617fa2e00063d0104030bd4efbf0104f3b71de403050e000853010c0101064101559e8bd101858083dd0201b3f30dc80f0006280115e9bea504aed9a1020387c514820304008908e4c295f524979086b1023480a052c42200084701040305ab9bb6a104bbe08aed0217f2a337f91200062d010291fef3bb01b7fca3bf0206faff1e990304008901e7be80d7c52ea68091c10206f484ae02d4a7030400892b000d0101000100
      (by decide) ⟨57, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block158 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨37,1,false⟩],105,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block157 (.nil))
      12 353 0x40358d610c70082040312eab5b92487cde50203f0a221da18001201cd0101b993b58d028cf7f3e90201d5c30ee41000082a010eeb94d11fd689dd0203dfaf15e703040089559cfcdde144d790afad023fd59f59f5030400892600084a013bf38fdd0bc8bbfff902228ac83cf90f00062d0101a190ee93209cfcb7020be4c623eb0f000501d201bfc4ce8df101c6bfc8bdfd0209ed86f702f2df130008390107018601030700040307005ef5ca9112fdf59d027f8b1ab0140006160104031da1d08330f4bee70204a4c620e610000a21010000020006190164f6c19f01fc8bdcd30201d0c70eb10f000a300119edddb38b11fa90fccf0203c5f5159c10000616013acede9bbb0bdcc685bf023ca4c557c01000084801040304cbaf85cf0a8083bdc3021bd9b83ba71200062e0102be88cc9b02c1fadb9f020988f221f80304008903baa19ae3eb01cbbfc2e6af020880eda202e8e2030400892c00110101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block159 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨37,1,false⟩],81,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block158 (.nil))
      14 332 0x3696b2d3019cd891c9059da0ec970683e2cb8d0417febe2e9a19000e02c90111c1ffcb69bdd18f02029fff24fa0e0006200104030200064601040301809293c701c7c7b99b0201c2b1109a1200082a0108c8add31eb5c1f70203e4db17f40304008922e3aed0834be6dbe0e70240b09a62cc22000a5e0101e99aa483cf0781d0c9f9c3023af7078a0304008903eee9aef707f8e2cacb0228fcf042ea2500082f0103a9aa94eb5588b7af0212b1952b8b0304008902da98f9aab302d5db99cfd7020ce497e50396c1030400892b000a018c01029cecee8b01cecafadf020fbd8227c410000c260105bb80a2b303bbd4b2a90cbf8acea70abfdede9d040dffde25fc1a00082501063d0138e51ae000820fe595cddae118a382c2f2ed023dab0b9c030400891b0008200119e0e1bfeb24e1d0b7af020cfab6259d03040089040307000403071b00140101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangNineOnceNoAnchor1component_139Block160 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨37,1,false⟩],63,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block159 (.nil))
      15 337 0x601b401040302000a01c501368ba9990ae8d585027fad12920d000628011ffb96cd238cbda90202dced1ae20e0005019601e78fce9d34ccaddfb9022eaabf6eb10f000b01db01ffd7c9f28f0497a5bbf5830240a408f003040089089fbce4a903c7ebf5d50223d4c14ae924000901c7018c9ac8ab029eb1c0ef0213cab336810f000501c701db86f3d7ed01bd90d1f1c9020aeea2d503c79113001301c7018268d1acab029481f19f0222f7e434c403040089040307000403071b0005100130ad279b00820403080008450101addbeca15cdc96ad0201a9f2119a0f00082a010ac7b4b509a4ebf10203ab9e19b0030400894b90a1cc8531b9bcde810238df8968d322000a4b01040302c7a0cbf141b9dbfd0226b4bc46f7110008300101d5f8c79b04afbda69f0212c79630c50304008901898ba2b7d501bcf189cb91020bb9f78403afbd030400892c00170101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block161 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨11,1,true⟩,⟨13,4,true⟩,⟨17,1,true⟩,⟨37,1,false⟩],789,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      46 526 0x40302c9e3969ed90490cbddcbbb05dd9985a0e504deb88babc1040399f432fb2000060189010598f5b6efbd03f1b9fee702f1b39bced9049cbeebaee504038e8332cb1d00054401a69dcffee705b0a7f2ac8505b4c892e3bb04dea192babf04038b9132c31d000501f601c1eaf3fed303ddb3f8ff8905f5b7b599b7068a96beb38b040388a332b31d000502b901aba3c6e1f50394daa0c1af02e1dcb8e39105baf9a0a19d040382d532ac1d000a690130e5aa80b332d0c186a9049e8f8bf2d705f7aac8bbab0402eae431ba0303008903eba5e995ff02f3ceb7c8cd019c97c4d6f305ad96968e970402e3ab31ab0303008961bef7d38501b9fb99f9df05a5bcfcd8c103d3e1bdf7cd0402dc8a30f95f0006018b01040304030582d8a3cfc301af8c9083d902eca48bf5e705f88c9793fb0402c5be3090030300893d9e90e7cf01eabed097bd04a2aca8d4830299eafdf2e70402c19e30830303008902f6d5bead872afffaf1e503eabda4c2db04ecab8c84df0402bb812fe86400056601fabcbb998101bd8daaf8b30384ecd3a3ed4de2c3edc90402b4fa2fc71c000667014f90d0ac850286df98e2df039f80d98aa102859fa0d6cd0402ade62fa00303008901c0f3c2899b04edd69cf5a105a3f9aeaddf02bac8dacbd30402a9ff2f8d0303008905a4c58fdc8906fedab6ffcb04b5acfbb0f503da8cc09df10402a3ea2efa0303008904036700590101000100
      (by decide) ⟨394, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block162 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨11,1,true⟩,⟨13,4,true⟩,⟨17,1,true⟩,⟨37,1,false⟩],619,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block161 (.nil))
      48 653 0x2f9d9f1eae301d2ebebdfb91be7d6acc77af0a0b79b0405b0c63aa1030300894be9d4caa7049cd9e7f3c503a4e5d0b8fb02c3aa9ed2ff040598f539da3d0005018a01f89cc3b8e102b9e4d387f302cfb7c4c18d438b8dd9e904058cc139a01c0006460104c5dc9ef89701e399f4819504b9fcd9d9ab03e1eae1ecef0404fcc738fe1e00052201d0fdabbea501cdb1fbbdbf02f5fc8689c104b9e4e4c48d0404f0fb38dc1d000601a8014ced90eefd02c5b2f89d87028fddcab09903ae90fce6a50404dcc738b01d00052101d5bb9ec5c175e2acf89302f9b9a5bfed04c9cfb6a2c90404cea237ef1c000501f101eba5ecef8d08c8fb8e9702a6a2ccde8902bbb7bb89f50404c5d037da0303008901aab69fc5a304f59cc6bcb91fb1cde487038ac6d8c3db0404b9ec37bb3d00054601e1b6fdc89b03e4b3d3dae101c4b3bc8bdf04b384bed9930404ab9b37921d000645010594b2bbd6ad03f295d1d2f703daed94bf8903f280c6d1d504048fc936b81e0005018a019c9fdff98f2b81d2a5fd0199dea2ebc303b7bac980a7040482c136871c0006240103e4aff892b501dbd5ccf0af019fedc5b99102b5df89d3dd0403f0be351d000701870101c0cee28ab702f4eecbb5f504acc4a4f5cb05a2b5cb858f0403e1fd35961e00054201eca1e1b6ef05be85f6839d53ceb6a4a302ada795b0870403d98834f20303008902a28f93c99d058bced3dba702aaa8ddf8993bd4f998850403d2ec34d7030300890386dbafb5e905c0c3938fcb04a4bbb9f6f56dd8d8b1b10403cbc834c50303008904035efa94b38d05d195debb9702ffe7ffd7e901df9be3c5f50403ba8a3491030300890583e68989fb02bdf289b0c101b2c985faff02cdf5f682b30403ace233d50303008901a7005d0101000100
      (by decide) ⟨309, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block163 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨11,1,true⟩,⟨13,4,true⟩,⟨17,1,true⟩,⟨37,1,false⟩],459,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block162 (.nil))
      47 548 0x403038ba488898f02818dee99fd6098dbd5c3139ec5c4a70409dbe943ae1e0007039601a38c9fa4ff01e9e5c999cd02b8a69e89f302cef7bac997040980f3429d1d0005400193b5d897b702efbdb391f5759c9acecb73e491cb8f0408e4dc41d7030300896094a6ffe301ccfac4c1f901d6cdb396872af5f0d19b0408c9d641b53b00054601b6e2e8a6db1ee7a0cce103a3c3fe9adf02918feee7930408afbe40f11c000801e90103c088e7e1b92faaabc5bb02b9dc80eee50284a4df9ea10407daff3fc00303008901aa86baf1835ab9bf959902d7e299aca744e0b8a2bb0407b6c13fb10303008914fb8784b501eeccb6edaf01dc8f83acf102dfd8c1ba9d04078ce73ea8030300894ae7c692eb02fed683d101b8e4fae3af018cd38a9ae30406f2d93dfd0303008936b6b6faa506b5f7cdff03bff7a3b58159cb878acd0406d9ce3db50303008902ff86f1b6db018083f192e102b5a6c1f49f02fe828fb5930406c7c33d8b01bf0005018d01abd5d2fd8902a7d0c8d08b02fdc2ccb3d503fbdc9c8c910406bbe23ce203030089210006020104034489c6d4c739f199c9a502fc9190c19b0492938e8c9f0405eb873b9c03030089040302d783ecc3ff02e4d59496cd02fd9adbc4f301bfa4cfe0970405d2e33aea030300897ca6bfd3ed38a5ce96b7038ecce7f6894fdc94e4b50405c7883ac503030089038ecfc19df901c6c7d3cddb03a790f3edc501c9c887d2e10405c0963aad030300890187005b0101000100
      (by decide) ⟨229, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block164 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨13,4,true⟩,⟨17,1,true⟩,⟨37,1,false⟩],331,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block163 (.nil))
      42 399 0x2ec5e0f9c3719a9483d917e593d5e701aca3d881fb040293924fd61b000b02f50182040307001397fbfdab01cdd5dc95ef021bb40ff80da417000801880102f19f20d40082040302fc951fc90e0005090190e31dd00082040303aea51b99008230edbdf7010facd04bd50305008971b3dbf9478fb785020eeeb64b860304008972978be69301f1a7ec928926ddbff8f701dfba93998b0403fb9c4aba4b0006220102c788b5f5df02b2cfddcfed7cc0eaabd361c7e5ebf7040483f84a881c00063a0106480142f2b2a15684f49d020d99ad48df0304008902d1a88ac3f101c5fcb5c7c3179cce94dd50daf4b1990404c0d648b12e000601910132d2ffb1010ca1ac47d603050c00063a01070043fc98f96ebccea5020bca9546d20304008903969cf889af0296bdbfc4dd02a5e1ecf4e30381dca6e2c7040ba18b45e90303008904030403040302fae0a3818101d4e89aceb301a9c8f4e2ed7787f696e9040a9ed544b4030300890386829483f966e0c3fe9b01c0a88da58526bb9ca1810409fcc643e7030300897d00510101000100
      (by decide) ⟨165, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block165 : (⟨[⟨3,1,true⟩,⟨7,1,false⟩,⟨11,1,false⟩,⟨13,4,true⟩,⟨17,1,false⟩,⟨37,1,false⟩],53,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block160 (.cons fangNineOnceNoAnchor1component_139Block164 (.nil)))
      13 298 0x63c015b9052dc008204037e8052970c000509018ec251f60082050301aec34bd500820f000e01010e4f01039fa8f1c304f9dfd2a7020cadc856cd10000901e001f6a9e6d331a1faf7020c92fd48ae030400897f9ccff6af19b8f6b1a3020583edfc048ee4240014740116ad0fe000820dfdf4d0f110a0a4acfd020eb1fa791500056e01095001818b9ead02b2c9c2890217e7a5528a0f00082e0103bae186f358c6ce970211d6ea41800f00056e01cc8ade978128e8c684cd020893838103f3a412000a2401081e0104030a94d39be705c187b5fb0215dc8e778b12000a4b01040371b6e9cb03bc99918f0219fb9150dc110008300101d69fb4a302ad98f0870212dde53eef0304008901acdf86d8d7029ce982fbab0208f6d9b703eb83030400892c00130101000100
      (by decide) ⟨26, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block166 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨13,6,true⟩,⟨17,1,false⟩],75,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      17 329 0x1bb789eb0fe5d1b125b3b3ef19e1fbb50405c2a31694030400890ccabba91dc2e1cb22b7a4950bbd8c870404dcab15b303040089040307001299988d1ab4ae871bc9ddb923e4f3b30403f5c1144d0005029c014385d581af012b8405090007500121cab8e30595b6b916d6a4a72293e0ad0403bfaa13c2030400891cc9b28510e4b8bf25d0d5c119ebdbfb0403a7ca13ab0304008912de968105ccd7e313da9dad06c8df8f0402ebc512ff4a0010018c0116018001070016f0908b1195a3b11cc1c29f16e6d5c50403bd9512f6030400891de59f8109ee9bc31df2c59d09fbc1df0403a49912de03040089178aea8523fbb98f14c9c7e121ba96eb04038d8912b10304008924c8edb30ab5a3f9279dae970d89e4dd0402f7fe129c66001332010504010403060013c7cfeb1bcbc4e11becceff23f0c3f50402d78c118b030400891e00190101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block167 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨13,6,true⟩,⟨17,1,false⟩,⟨71,1,false⟩],75,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      17 282 0x4030000000500053501051a01008002001501010504010403090300093e0165020100000403080013cf98c51180aeef03f69ec101a7b4eb044292079c1e000501a501888291977af9ccab0205d7c617fa0304008912001001c60121aaa6e30aa2b7d90ed2c7b71fbd96dd040691ed17b0030400891ffdb8a106b8988326a7f0ad0ce2d08f0405a0b716c903040089238cedb926b38dbb0effef9512a68f970404d0c515cf030400890cb0dc8512dadc9f0aba9ef110e49f8b0404ae8215980304008915869dcf0cf691ad0c9892b30488869104048edd14fd0304008901f3b69eecc130d7d2fc8d022d9f069a0304008900000403070026a181db18968ec515adc4a7030394c11484030500890104008101b6001f0101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangNineOnceNoAnchor1component_139Block168 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨13,6,true⟩,⟨17,1,false⟩,⟨71,1,false⟩],73,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block167 (.nil))
      15 137 0x50601062e010c140107008100000403090800050101072901850100064001071401080100053501000005c7040008120104030200070a01b102010300060a010108008104000a42017102010000040300800403080021a0c4930a99fbe90ed0cda71fbcc3ad0447c907c1030400892ed1fad1299f979d020693ac18f6030400893800150101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block169 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨13,6,true⟩,⟨17,1,false⟩,⟨61,1,false⟩],75,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      19 328 0x1950201040006380130b3020104000c0f010801010717010900010500810600063e01018302010400053401040308000d8395cf0ba4f0cd02cdb7c36f92c1044cfd07e50304008967b0afb50194ab9df10206cee819ec2b001401f40126e5d9991ca6decb0fdeb7f5059fbda7040792d7199c0304008904f0b9b910bc91c712e4effd03068ed518ad030500891d8ac79b119cf5c125ddd9df19f088850405b1d617a94600054a01c5cc8d108bf3c31ffafae1030589c016ee03050089269df0cd06c584e707d2e3a90fecb5f30404e58a16d1030400890e87e0e1248fd7931adfebfd08f5a3ff0404c3aa169b0304008910ddc2d71194b5b513a6f38b13dde5e90404a4c91680030400890280a8aaabc104fedad8c58d022ae606c2740006210110ba8dbff10ab2ccedd312dffe88fd0cd8bdb6df0424f5069203ac030400891f00230101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block170 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨13,6,true⟩,⟨17,1,false⟩,⟨61,1,false⟩],67,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block169 (.nil))
      18 178 0x9adbdb91adcebfb21e4d7e50ba1c7f7040b8cb11c88030400890a869bd72180f1b925cccfb3030a97d21ba2030500893000050901800100076b010e0101114201bf0201000001af02010900053f0105390104030200060a0102a502000626010b140108008100000107008109000a43010197020104000535010403080005acfbd907a688fb1183cba512fcd8c70453a7088d0304008962e18f830193b4fde7020794b51af20304008930001b0101000100
      (by decide) ⟨33, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block171 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨13,6,true⟩,⟨17,1,false⟩,⟨59,1,false⟩,⟨61,1,false⟩],69,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      18 131 0x181e010bdb0200111e018001000a1c0107bb0200061c010a37010a380103e302010400093801000023f3027c01c82c01ad0186397701bd2c050a05020000040300800403040309210013420104030800128eeea30ab0e8a90bcd88f703ef82fd04678a09820304008977bec0a157dda3ed0208edf01df4030400892f00190101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block172 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨13,6,true⟩,⟨17,1,false⟩,⟨59,1,false⟩],61,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block171 (.nil))
      25 298 0x6fbefaf08d9b1bd11acfc83138abe91040bbcc41cc50304008911e8898b22878bb123bd9a8f0be9de85040ac3ea1bdc03040089109dd9c510dd8dbf139a91a113d9c59b0409bbab1bab030400892196f4830fbabed906d1b0e71ce7b9ed0408a9b21aa4030400892dacd3d8f3cc9512cfb5c8e294d1020bb202e87d00081e011aa88be521b8df8f1d99c1b124aa94db0406a99918e116000570010307000403070010c586db16a889e10ba4dacf1187ddd50404f9ee1782030400891e8bb6f727b088d50682a4cb0fa6f6a90404d6fc16ca0304008906bda78108a394f311a0baad1386a89f0404b79516b00304008923f3f5fd1cbad9c71f8f89e917d5edb30403e6e415fd0304008904a2c7ddb705ebcfdf8b02269606a003b1030400890184002f0101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block173 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨13,6,true⟩,⟨17,1,false⟩,⟨53,1,false⟩,⟨71,1,false⟩],73,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 125 0xd1e018001000a1c0105b902010000000008000a2a010a2b01039702010000020700092e0100000cf104000622010403008004030907000d480102830201000001d7020100000403080007b4fdcf1188978d19b5d8932388f1d10462cb08e80304008979b9a4957884d0910208bcba1da0030400893b00150101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block174 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨13,6,true⟩,⟨17,1,false⟩,⟨53,1,false⟩],55,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block173 (.nil))
      27 340 0x9c7e7a910a1f78b09f287c510cc97a70410f0e4208b03040089118c9eaf1ee388cd13b09f83218789a1040eeee31fc7030400890403040307000cccda9118b1e7cf22dcf6e5030ac4bc1cec0305008924f7d88d12db95b707b1c4e91d87c0c30409a2811bdd030400891eaccdf10d80bfe30688f5fd1ccfa69f04089cdf1b870304008924e8efeb259dadc127a3e1ef27d89fc5040784e71a90030400890cb2d7d31087fef922b2c3b72687eadd040699e3198301b400051a01ae88a70ca28be524cb99fb19bf9db90405ebc518c30304008917d794c52792849f24d3b6810c9be7ab0405c1cf18a40304008905d2c4a917c19ccb2185d9950b81f38704059ae317ea0304008927ca97ff07daafbd07f59eb30ff7f4a10404f7b017cd0304008902949dead0a901b7949ef5950231a106fe780006170105868991f901819bb6e5022abf06cc03c0030400891500330101000100
      (by decide) ⟨27, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block175 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨11,1,false⟩,⟨13,6,true⟩,⟨17,1,false⟩],75,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      24 358 0x189dbad04d1aafb02ddf98b01a7a0f303d799d70188ead502a0e787039aad9b04b2a9cd0964f208b00303008901e4eba301d89fff03cecfdb03c284b742bec502c1a0b903c0d1b303bf9eaf04becfa90956aa088b550008019d0106ed9e830143d007c2030300893bb0afb301cd9bd58901a789e4c902b8f58a9f02b6c3fb9b02b492ec976bbdece502acffbf8b64aabfd9093ff307b003c83e001601d30115e4beabd9dde50bb189eaa4a8df2f8cdbfae0c6e109b5df98c6c1ad047e6e672000062101060029bffed5018aba87970185b8fde974b9e5c10443c307a603b71b00065b0104030303040303004a8aed9332dcb4af022cd606a3039c0304008904035cf0d9d52ab4b88b6794cf893ac48b89041fa805d4039503030089030301a7cec6c301a8beebd90da68289e712ceffe1fb0419ea05a1038603030089040312edd1c3a511e8bfdfff07abe1c0c105e2bfb6bd0414e004f502fc030300897a002d0101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangNineOnceNoAnchor1component_139Block176 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨11,1,false⟩,⟨13,6,true⟩,⟨17,1,false⟩],63,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block175 (.nil))
      24 458 0x4030403060015a7cdaa8b8371eacc96c99917bffe90aaa733b3e3c694bb041b8e0922000702ae0102bfd1bf0483d5df01abf1f5037ebc09870305008960cbb5028be5d102ae84bd0370a108ea030500890392b3c30387a6e302cfe78302c4daa304608708c403044000077501820403070004030d9fa6cb014b9f07f70303008901988a92a966eadbc3019de7f38501af97aae104478d07e42c000601e2012980c6afcb53bcca8fd10ad7fd93af2ce393d8e30439e407c9190006028a010adbf4a79b01e7daf7e101be849d9f04e4bea1d30431ec079203d91b002a028a0103a1f2eb02bfcfe703d2c8b902f0a5b5047b8108f70304008902b1bcaf03b2fad503bc8aad04bdc8d3046d9808db0304008942fb8591e50ea1eb95e71799a8d9c104d1eec58d042fb908b54b000601950104def4b5019091f746b19301f5f6bb03e0d7ab4d90b501c2c0ed018f8b9f0284bbd70952aa088727000628011ef5a29501499707e9030300894f86f1c730afd1f540faa2eb0cfeedaf04459407d603030089040357c586af9d2efa82dddf3dc5a4b5a9229c84c59d04389a07bb03030089030303a483dde5018196eaaf0692c2eac103c4c2fcbd0430bd078503d50303008966002d0101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block177 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨11,1,false⟩,⟨13,6,true⟩,⟨17,1,false⟩],55,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block176 (.nil))
      22 369 0x901ac01ee09d70082040316eb07d300820d00090a0109018c01070003e4e7e104ceb1ab03dff9b704c9c381045ac608d9030400894cc1d19532dcb4af04a69a916e859d0455c808c42f000601ea013bb1cac73ac48b895ef294870184d6dc970445c508a716000501eb01fefcbb5bfeaf9f023bfe07ea03f70304100029028e018204030ea909e10082040314d408df008204d1f8a1599abf76e4ed01fcaef1046fe7099a030400890391f4ff0392daaf02affcfd02b0e2ad03a2a3fd0493e5cd04ccc6b501ea82d702a2e3bf0962c308e80303008901c2dead01d3a9e102a6a2e502b6ee99045ce408d203040089128489910157ca08c703030089128b89fb289db5d173ff89975f818bdb0452e108b20303008904030df9b8c94ba0a1c70193d9b08901b591dd850443a10895030300893c9cb69901ffa7afd301d7b2e3ab65a6b9b10189ba898501adcdd8d901bfd7c0c3029a88c7d502ac92afbf093a8207da03f20303008901e700290101000100
      (by decide) ⟨27, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block178 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨13,6,true⟩,⟨17,1,false⟩,⟨47,1,false⟩],53,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      28 408 0x536018233868ddd2a9081b9020a96eb23fa0304008913000621011f9a06df00824699b8f32dfaa3d7020bbfd02289030400891800093801080020f6d8ff179befbd0ec89ea304edb4e1040181b20a8d030400897aeadcd578a88ed1020b8fb021c1030400892e000802ab010403040307001887c1e724e7c0f514e2bfdb21c2bee9040d9bfa1f88030400891ceed4e91eaaf3fb25d88fd52794aee7040bf0cf1ed1360005680190a6ef18bfc3cd24abd3a326daf081040ab9b51db9030400890decf9ab0ed4feb112dd97cf13c59cd50409a3921cdd03040089108787a92398c19b0b98a7c51ea9e1b70407f7e61bdf030400891981d69125d1b0b314faf6fd21cad19f0406ff8e1ac90304008916a9828720e2c9990af698b30306cafc1a850305008927b7ecb71cedf7e50feeeefb05a4faa904069bd919e5030400891e90f7d30fbcf99915fdfdd707a9ff9d0405eff319a6030400890403070022f1c8a113ccb6c316f7dacd07d2c8ef0404e38818cf01cb00051501adb5ffa302a2818f87022ff5078003d303040089010500811800350101000100
      (by decide) ⟨26, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block179 : (⟨[⟨3,1,true⟩,⟨7,1,false⟩,⟨11,1,false⟩,⟨13,6,true⟩,⟨17,1,false⟩],49,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block174 (.cons fangNineOnceNoAnchor1component_139Block172 (.cons fangNineOnceNoAnchor1component_139Block168 (.cons fangNineOnceNoAnchor1component_139Block166 (.cons fangNineOnceNoAnchor1component_139Block170 (.cons fangNineOnceNoAnchor1component_139Block177 (.nil)))))))
      28 385 0x50182018204030c9c09b900820403109f09a10082040311f909950082040314e707da0082040305a9fcb501afffce9342a6fbed3394c79d044db408e103030089030310caeb899708a782879501b0d1c0ab08a0cffcef0442e308a20303008904030290f6a899069e95e8ab03c384aa8502b1d1bfd1043aab07fa0489030300897d002602970104030403060020e9f3b90cbf86eb1ec0a2f50a95b6a70406dd8917d00304008906ddd6fd0de88b8709a9d18910b485930405fca91786030400891496a0af1c8fd7ad1bfcabf323f5e2f104058e8116a1030400892291e1d705d39e9516e4c68b2298c0f90404c0a715a90304008915aabdfb1d9093911c99fecf23ffd3e504049ede14f20304008925faf0a110f8b7a31fc3d5bd0ac19cbf040480a614d8019e00054b01b1b6b8a0cf0495d5acc7c3022c81068f0304008900001da492a309b5e5e91de5c2d709f7969d0403cab2148e030400891aeada970ccf81e515a9c4cb078dec99040389b613e003040089010400814e00350101000100
      (by decide) ⟨24, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block180 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨13,6,true⟩,⟨17,1,false⟩,⟨37,1,false⟩],69,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      35 567 0x1ba9e3a51fd4d9ff0db8ed9111e3e3eb0410e59f238103040089359ec0bdd30ad2f3a5f7021aba0428000974010bf7cbfd1cfaf8c722a6dad90bb7c8f3040da2f02198160005250189c2fe95a8eb049a81e285c6e104ecbbd5b6dcaf04fcfab9a6faa504129503c62000083101098fc1a111b9badf138ed385030a8aac1fa20305008910d4f4d2c8e2c303aacac3dbada7020bdc038529000601c301070025e38f972687a6c527bc9bab27e0b2d90408aee61dad0304008907cbeeff03f5ed8d19baa28315e4a091045bf108e1030400892bd086c528d280810207f2e01d8843000627010999d5debb01ebc4acbf0256ea080e000579011cc99dc925d0d1b50207bb8f1cc20e00060188011698c6af1b9b8ddd0cb5b49311b7fbc1040788b31ca00304008906ca81d315d4abb911a2ffd720ada9bd0406889c1be00304008911e9b2e8d724dcd5ebe50bc5c9ebab1eb8eceeb9043cef07f24d000614013affdfe108d8f1b38d02359607cc0304008904030596aeed890a81c1c1db0ac1a1e4b503c0b5f6e7042d8107a403fa0304008933000c01a50129d4fbfd0187ffad9902059dc81a960f000549018dbfe1c11ca6ad8d0204ecd819e3030400890ad5b7ab2286a3af0204c8fb199a0304008930b38ea929cc9b95020499ed1982030400893d9bd1b72c94a8cb0203ef8e189544000525018ff2a3b51ce3d3f10203d5f118800304008962e0b79f53cabbd30203b3a517c52000051401889ea2a1019af4b4ed0203999c178d03040089010500811700430101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block181 : (⟨[⟨3,1,true⟩,⟨7,1,false⟩,⟨11,1,false⟩,⟨13,6,true⟩,⟨17,1,false⟩],33,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block179 (.cons fangNineOnceNoAnchor1component_139Block178 (.cons fangNineOnceNoAnchor1component_139Block180 (.nil))))
      20 238 0x11edb3b3bfd904f3c8b0ee9b0a88f89783a515808dd4b4e10410d506ae04cc1f000801e10178f4e2975881ddeb0203e7d428c20e000a180161e6869913c7ce85020695fd26b4030410000801b30170f3cabf76a9f1b30206e1bc25e20304100006019b01040304030705001301920134bfb3ffc93fb2e0dbf332e39ecfc33dd6cbabed0479a906d602bb1b000c1d0113a3ade1e70dd89283bf0259be068b02b103040089040306000403061c00063c0182030304030af008e20082040304030fb508b8008204030387e69dd306a8b29a890399a6c2b70291ad9f8b0437d7088d049f030300893600250101000100
      (by decide) ⟨16, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block182 : (⟨[⟨3,1,true⟩,⟨7,1,false⟩,⟨11,1,false⟩,⟨13,4,true⟩,⟨17,1,false⟩],33,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block149 (.cons fangNineOnceNoAnchor1component_139Block147 (.cons fangNineOnceNoAnchor1component_139Block148 (.cons fangNineOnceNoAnchor1component_139Block152 (.cons fangNineOnceNoAnchor1component_139Block165 (.nil))))))
      31 317 0x506018201000a02e40103f2fdfbde8b37f3b2dae7028596c3a19104f0fecee5b704089601eb01891e000614016ddae0a133dde4dd0213e0bf4f900304008912000b01d30188d1add3398f8de7025e8faa4ac20e000501d301f5e0cd018992f2e90251e3ad46d0030400896888a7bb018bfd80ff024881c245ba030400892195d7c76080ecab027699088c03040089040307003e919be948818ef50238e4b040b10304008942c6eeb766d7bddb023384ab3fbf030400895e000610010403008004000c019a01119b04010000069702090005018d01960402000004030800188d97c37bfdfde70203ad9b12b30304008907f1f3f7d10794fba1dd0224f1b23d842b001233010187da93e556dcc0c10227ebe23bc60304008959de92b74dc3d9eb02228bdc39c003040089250027010105040104030603000a0101000100
      (by decide) ⟨16, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_139Block183 : (⟨[⟨3,1,true⟩,⟨7,1,false⟩,⟨11,1,false⟩,⟨13,4,false⟩,⟨17,1,false⟩],33,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_139Block182 (.cons fangNineOnceNoAnchor1component_139Block181 (.nil)))
      13 155 0x1b790e4ed0285aeda810225b103c501cb0304008907d69bff39dc8aa1021db703a401c40304008921b9bdcd01e7b6ebe10216e2038901c10304008941e6b893d94caf8a89a50210cc02e201bb030400894eac9895d0d501c9afac89dedf558690bfdff101b9f2a380d2bd0401e9775e510303008902bacefbd707c1f0b08b020ce402bb01b4018403040089018c00110101090401040304000400
      (by decide) ⟨16, rfl⟩ (by decide +kernel)
end

theorem fangNineOnceNoAnchor1component_139_closed : (⟨[⟨3,1,true⟩,⟨7,1,false⟩,⟨11,1,false⟩,⟨13,4,false⟩,⟨17,1,false⟩],33,4⟩ : Box).ClosedBelow (10 ^ 21) :=
  fangNineOnceNoAnchor1component_139Block183

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
  change rawFangClosedBelow [(3, 1, true), (7, 1, false), (11, 1, false), (13, 4, false), (17, 1, false)] 33 4 (10 ^ 21)
  exact box_closedBelow_iff_raw.mp fangNineOnceNoAnchor1component_139_closed
