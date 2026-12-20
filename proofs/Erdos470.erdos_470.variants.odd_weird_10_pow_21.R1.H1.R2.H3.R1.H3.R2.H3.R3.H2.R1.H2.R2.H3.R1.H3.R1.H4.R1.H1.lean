import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1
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
  private theorem fangEightIntervalAt1429component_01Block0 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1429,1,false⟩],1561,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      13 354 0xa14010b1501bd020100000cb5020109000c01ce01a32cd1098602939aa3fd95019093eea38b41c39aed8527a8a9db830d8db8c9810acbe786b709d4b3df9d03c3f7d7bd039c919fdf028f94ce8b01b0d0c4bb5ab1c4d9298af0d718d3aa810cf4e59f07bf939903c2e1b70196a0bd018982df6edfe924f5a324e99f1693950a88db06dbd103adc901eab97ae73daf21bf1e0ca30c9f0b950983038101e701a5694d372321150f0b07050301130cbb010100000cb3020f04020210011018040201010d030d02030102040202020218050caf020301bf00080101091e010d04261110080b02040501013607040403011205021500076601b1021d0414040317010b0d0e01020202020124051f01140502190006430101030101010500061d01130515020d075f1203030103011917011302041e00000017000501010118160226020102010202171403010d02020305011a1600090d010caf02010400110101000100
      (by decide) ⟨780, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1429component_01Block1 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1429,1,true⟩,⟨1553,1,false⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      16 934 0xcd902030006028e010101000503b1010100000cc30204010101300c1b020e0005270115120204100602030116050200000cbf02050113000704c901150317011731340d02020101011825060203011c050216000d01010b04b201972cb7098607e0b7a1d4b703c38dbdec99028ed4f1f48f018de3a9b0d140b8e4a1df26d5a2c7b90cf1e0ed930ab5b6e89509cafaf1a903bcbcf8870398fea5e3028ad7e1d101afa3ebcf58f2cb9b28b48af5189fa0930cd9c1cd07b7e9b503bba9950193e3870187fce36df3c524d19724bf9115fdc109feef06dbd103aaa57f000501a9013cf321bf200c9707001a01a901d7010100000ccf02000c9f2cbf098603c5b5e4a191029086d5e0d7018ec0b98e8940e38ea9a726eed5b2b10cfa9cbbbb0abca2d3ad09d1a0e5a103bee0f18f039b8af78b028c86f78901b096fc9759acfd8328ced08d18af96bb0ce1eda507bcdacd03bdccad0194c48f0188d68b6ebbdd24e99f24bf91168bf90a85b706dbd103acbd0183000601a9019b21bf1f0c9f06001a01a901ce010200000ccb02000ca32cc3098603c6c9f7bbcd0290dfc7d6fb018eef80fce540f8a3ad8b26fbaee7ed0cfebaa2cf0abfd8c8f909d4b3df9d03bff2edd3039c919fdf028cdec1e501b0d0c4bb59ca95f728dbf2d918b791cf0ce6839107bf939903beddf90194f4d3018982df6edfe924f5a324bf911693950a88db06dbd103adc90183000601d401af21bf1f0ca306001a01d401ca01020000023f0c110201010c0b040f040201010e0b16000501e8010a020200060101012e6e20020218160f070203140d000b01d001ab2ccb0986029291abc3c3018fcc90da9d41a2cdb4d32794e1d2e50d86f5f0f70ac6c4b49109dad9d39503c296e6db039e9df187028e8dd79d01b1c3d5835a84c7df28f6b7f118c787f70ceeaee907c484b103c181910195d5db0189dc876fa881258dab24bf9116a1cd0a8fa306dbd103afe173000601ca01d721bf1e0cab06001a01ca01c101010000151a0115032006010401010311012b0c100000000302010a0c30020e02030401241903030501122c000a01a1010caf2ccf0986018ffad8c8f941b7e2b8b727a1bb88a10d8b93d88b0ac9faa9dd09ddeccd9103c3a8e39f039fa499db028ee5a1f901b1fd9da75aa1e0d32983dabd18cf838b0cf2c4d507c6bcfd03c292dd0196869f018a88db6fcc8d2599af24bf9116a8e90a92c706dbd103b0ed01eab97ae73deb21bf1d0caf0c910b950983038101e701a5694d372321150f0b07050301130cbd0101019700170101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1429component_01Block2 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1429,1,true⟩,⟨1549,1,false⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      15 1047 0xce30200052001dd02150602070c0c13052f0118180e010205010212050200000cd31b00050601cf0100050601c7020103000507b0010101001001010b01ea01e302000c912cad098607da88b882ed03c09b8dea83028cf6d58cb5018ceef5dbeb4083efd8a526b5c381e30ce796aba10aacf0829709c69ebaaf03b9d080dd0397b4e8e50288fce6eb01aecdbf9958a9ccf92892f4b7188baca10ccf8aff07b494c303b8bd970192e9dd0187b9e56dbdb324bf9124b38d15f2d709f9f906dbd103a8d30183000601e601d521bf200c9106001a01e601e2010200000f0403010f060418180905010101020101010101460101011800000003030101151b130510010201022e020e050302031436000a06d3010c972cb3098607ddf089b69b03c1f8e1aff5028dfbd48393018db4cabecd40a3c4e2a326c8c2ee950cedc0fa870ab1ff9a8109cafaf1a903bbaab3ab0398fea5e30289ffebcd01afa3ebcf58d5a3ef28a6e1e11897a1870cd5a9d907b7e9b503ba97810193b2ab0187fce36df3c524d19724b38d15fdc109feef06dbd103aaa50180000501ad013cf321bf200c9707001a01ad01db010103000702d601d302000c9f2cbb098603c4a0a68d8d028facfda1bb018e91bbc2a540cde0efcb26e1eda9ad0cf5f9e38f0ab8e8e4b909d1a0e5a103bdcdcc93039b8af78b028baec7a501b096fc97598fc2b728c19e9918a7928f0cddd2d107bcdacd03bcb9b9019493930188d68b6ebbdd24e99f24b38d168bf90a85b706dbd103acbd7d000601a9019b21bf1f0c9f06001a01a901d201000502d001cf02000ca32cbf098603c5b488bbd9029085d1f0cf018ebff4849140e2eef69f26eec2c6f90cfa9697d30abc9dc9d509d4b3df9d03bedf98c7039c919fdf028c85f59101b0d0c4bb59acd1db28cebcb518af8ad30ce1e78d07bf939903bdcad50194c3c7018982df6edfe924f5a324b38d1693950a88db06dbd103adc97d000601a701af21bf1f0ca306001a01a701ce01020000010700810cc702000cab2cc709860291b6fb8ef7018f9ce587e9418d8b83c72787ed82910d82cf80db0ac387948d09dad9d39503c182b1af039e9df187028db4d0e901b1c3d58359e6f0a328e8f8ed18befbdb0cea908507c484b103bfed8d0195a4af0189dc876fa881258dab24b38d16a1cd0a8fa306dbd103afe10181000601a301d721bf1e0cab06001a01a301c6010200000cc302000caf2ccb098602928fcfde8b018fcb9dc9d541a2998a9b2794c29fdd0d86ebb59f0ac6bbf9a909ddeccd9103c293fde3039fa499db028e8bfed501b1fd9da75a83ffc728f6978918c6f49f0ceea4c107c6bcfd03c0fea90195d4e3018a88db6fcc8d2599af24b38d16a8e90a92c706dbd103b0ed01eab97ae73deb21bf1e0caf0c8d0b950983038101e701a5694d372321150f0b07050301130cc2010201a6001b0101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1429component_01Block3 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1429,1,false⟩],1551,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1429component_01Block0 (.cons fangEightIntervalAt1429component_01Block1 (.nil)))
      15 551 0xcd90200050601cf0100050601cb0100054e01c30201042c0b29061918090404040101010110050200000cbf020203011c140403110401771b11060a0807011205022f000a01012c1e010cc90200050601c5020100000cbd0208000f03f301010700810cc902000c9f2cc5098603c79681bf9702918d9abfc1018f86f5bfdf418392bff12781f1bff70d80d0bffd0ac1b9b9db09d1a0e5a103c0bde8c9039b8af78b028d8bbedf01b096fc9759d994f528e2dafb18bb9cfd0ce895a307bcdacd03bfa8db01958dc90188d68b6ebbdd24e99f24d197168bf90a85b706dbd103acbd0182000601a0019b21bf1f0c9f06001a01a001c801020000000ca32cc909860291e6b8b0bd018fb5d4b1e34198b1ffad278ed1999b0d84f0b3890ac4f187ef09d4b3df9d03c1d0ada5039c919fdf028de3b4e301b0d0c4bb59f6bca128f0848f18c39c890cecad9707bf939903c0baef0195bea5018982df6edfe924f5a324d1971693950a88db06dbd103adc97a0006019a01af21bf1e0ca306001a019a01c3010005019a010cab2cd109860190939295eb41c2f0fea527a890cbe30d8db099a10acbe0a49709dad9d39503c3f5b6dd039e9df187028f93a0eb01b1c3d5835ab18af9298ad6b718d39aa10cf4dcff07c484b103c2df9701969fdd0189dc876fa881258dab24d19716a1cd0a8fa306dbd103afe101eab97ae73dd721bf1d0cab0c970b950983038101e701a5694d372321150f0b07050301130cbb0101019700190101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1429component_01Block4 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1429,1,true⟩,⟨1543,1,false⟩],1545,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      17 1205 0xcef02030005028201050601e30100050601db0100052201d702290302011603180c0c0f020711071107060f030114050200000ccd020100000cc9020125001501010b05e8018d2ca3098607d3dbdb82cb03bda9d7f5c5028b9981c6c3018bfae8b79d3fcf8cc7d32695edf7e50cdccfa7f70aa4ac859109c38bc0b303b6e481db0396aec0910287a2b49d01ae93f6f557e0e6df27f1e8f117f7bef70cc4d7e907b1dbf703b5d2910191f0db01878d916d99a724b38d24a18715ebbb09f6d506dbd103a7c77f000601af01c121bf200c8d06001a01af01ed010100000ce902000c912ca7098607d69fc5b8a703bebcf182a9028bf1aa9aff018ca989f5e13fe49092cf26a2bcf1c90ce0e9d0c30aa7df91e509c69ebaaf03b7f585f70397b4e8e50287f9b6e101aecdbf9957fde7cb27ff80c517ffb3c30cc8ea9d07b494c303b6e2e50192a0f70187b9e56dbdb324bf9124a18715f2d709f9f906dbd103a8d30189000601af01d521bf200c9106001a01af01e8010200000ce302000c972cad098607da85a588f103c099d6d5bf028cf5e799d9018ceebc93c74083d5c38926b5b3a89f0ce7918db50aacebe4e309cafaf1a903b9cecca10398fea5e30288fbfac701afa3ebcf58a9a8ed2892e483188ba2b50ccf85eb07b7e9b503b8bbe30192e9a10187fce36df3c524d19724a18715fdc109feef06dbd103aaa50189000501ac013cf321bf200c9707001a01ac01e201000505d8010c9f2cb5098607df8cf9f4a903c2c088ef87028ea6b8c2d1018dcaff90cf40addcd98126ced19be70cefc5decd0ab3d1fe8b09d1a0e5a103bbf0d4d9039b8af78b028aa9ffcf01b096fc9758e3aac528ad93ab189b8bcd0cd7aad35b000501d801badd8b0193c9d90188d68b6ebbdd24e99f24a187168bf90a85b706dbd103acbd20000601d8019b21bf200c9f06001a01d801d9010100001404160317010c0c13050b081818050110000000160a020101172c05140201012c020e0901010101142e000a0481010ca32cb9098603c3d3a1fbeb028efee1978d018df9a0cf9340c2e0a3fd26dba095cb0cf3e087990ab7858adf09d4b3df9d03bd81d8f5039c919fdf028b81829301b0d0c4bb5980abb128baaaff18a380990cdbbd8707ae878503bbeddf0193f9f5018982df6edfe924f5a324a1871693950a88db06dbd103adc901eab97ae73daf21bf1f0ca30186001a01ad01d5010103000701ad01cd02000cab2cc1098603c5f9d495b30290afb2c085018ed5e3cc9b40ece7b9f526f4be89930cfc94d8b10abdeba48709dad9d39503bfa3e1ad039e9df187028caf879b01b1c3d58359baad8928d4daa718b2e9b10ce3e1ef07c484b103be8f870194daad0189dc876fa881258dab24a18716a1cd74000701a701afe102000601a701d721bf1f0cab06001a01a701cc01020000010700810cc902000caf2cc50986029187db94c1018f84858adf4181eb84f127818d82f70d80af80fd0ac19eb0db09ddeccd9103c0b4e5c9039fa499db028d8689df01b1fd9da759d7adf528e1f1fb18baddfd0ce7f4a307c6bcfd03bf9fdb01958ac9018a88db6fcc8d2599af24a18716a8e90eb28907a09b03b0ed01fd937ae73deb21bf1e0caf0c870b950983038101e701a5694d372321150f0b07050301130cc8010201aa001f0101000100
      (by decide) ⟨772, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1429component_01Block5 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1429,1,true⟩,⟨1531,1,true⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      23 1476 0x10700810d8302000c872c9109860aa8b9f4f48907c8aabc90ed03b893a6fc8302888bcacab5018aaad1ddeb3ef0bcb6a525dd8ad3e30cc9d8f1a10a95868c9709beaf89b903b1d7aedd0394e5839302849ae8eb01adbdcabf56dea2f927b6beb717d3f2a10cb284ff07ae878503b0c797019097dd0186ca936ce39524a18723fcfb15e0d10185000701ac01a5f502000601ac01a321bf210c8706001901ac010d8202000602db018d2c97098607cc8cb89bef03b9eeb0e9e102898f83d987018aefbef1d93f8fe2b3d725efee9f810ccffa8aab0a9a8dd5bd09c38bc0b303b3af9cbf0396aec09102859caad901ae93f6f55789b8f327ca8e9d17dfd5ab0cb89ab507b1dbf703b29ebd0190dfbf01878d916d99a724b38d23fcfb15ebbb76000701af01a7c702000601af01c121bf200c8d06001a01af01fb01000502db01f702000c912c9b098607cecde0a39b03bb80b7b2f50289e6d4b893018b9db2a9cd3fa4d187a325fcb0d1950cd4909b870a9dbdb18109c69ebaaf03b4bf90ab0397b4e8e50285f2d6cd01aecdbf9957a69cef27d798e117e7c2870cbca8d907b494c303b3ae8101918fab0187b9e56dbdb324bf9123fcfb15f2d77a000701ac01a8d302000601ac01d521bf200c9106001a01ac01f601020000000c972ca1098607d2afdcae9d03bcdbc1a0d3028aea8dc6e5018be29fbdbb3fc3f784d5268f949cb30cdab1b4910aa2c4faa709cafaf1a903b696fe8d0398fea5e30286f498bb01afa3ebcf57d1b2e927eae8c717f3a5910cc2be8f07b7e9b503b585a70191d78d0187fce36df3c524d19723fcfb15fdc17d000701af01aaa502000501af013cf321bf200c9707001a01af01ef010100000ce702000c9f2ca9098607d7b2acbcf503beffceb2fb028c99af84fd018cbe86ada33fedd4abed26a89980db0ce2ddd5c90aa9a4b1af09d1a0e5a103b8b6e5e5039b8af78b0288a0f0a301b096fc97588afae12884fdcf1882fec90ccadad764000501af01b7a4af0192b6e50188d68b6ebbdd24e99f23fcfb168bf917000701af01acbd02000601af019b21bf200c9f06001a01af01e6010200000ce302000ca32cad098607d9f3d4c4a103c091d4fc8f028cf0ffe489018cebf9e5974082c2ffb926b4dbb2ef0ce6f3e6a50aacd48cf309d4b3df9d03b9c6d9d1039c919fdf0288f79c9701b0d0c4bb58a7dedd28928893188aeba50ccee8fb64000501ad01b8b3f30192e6d1018982df6edfe924f5a323fcfb16939517000701ad01adc902000601ad01af21bf200ca306001a01ad01e201020000010700810cdb02000cab2cb5098603c2b5e28eb7028ea0a1a2a1018dc7e0d4ff40aca0a6d126cde097970cefa087dd0ab3b3c3fb09dad9d39503bbe6c1a9039e9df187028aa3f3ff01b1c3d58358e1a6d528ac9d9b189ac4dd0cd785c362000501d201bad2fb0193c6a90189dc876fa881258dab23fcfb16a1cd17000701d201afe102000601d201d721bf1f0cab06001a01d201da0102000013191503135f1c0119170e0701040e0000001007020315171517051817010d0a01011028000b01da01af2cb9098603c3c7e8d7cb028ef7f281ad018df5d48cf340c18efa9d26daa2c9ab0cf3b698b90ab6e39fbf09ddeccd9103bcf6b595039fa499db028afa9ff301b1fd9da758fe8ad128b9a7df18a2b1b90cdb93e754000501c801bbe2bf0193f695018a88db6fcc8d2599af23fcfb16a8e917000701c801b0ed02000501c8013deb21bf1f0caf07001a01c801d501010000110405130f0d010526030118190c0c01100000001301020102301a1301021802130401060802030301021630000a019b010cbd2cc70986418a929ee727868af8f10d8283d2fb0ac2ca9fed09e8eef88303c0ee8acf03a2faa881028da8b9c901b3c6daa559e2e8c328e78ccd18bdedfb0ce9c5e507a6dda103bfd8ed01959dcf018ba58170cab725c3bd23fcfb16c28b0eb2890798ff03b4d701fb977ae73eb121bf1c0cbd0bfb0b950983038101e701a5694d372321150f0b07050301130cc70101019100250101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1429component_01Block6 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1429,1,true⟩,⟨1531,1,false⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1429component_01Block5 (.nil))
      21 100 0xd830200050601fd0100050601f70100050601f10100050601e90100050601e30100050601db020100000cd7020811020115031719140201012705110c10050200000cc90205010203020101151b09085b1b021f18150101021405023700270101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1429component_01Block7 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1429,1,false⟩],1533,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1429component_01Block3 (.cons fangEightIntervalAt1429component_01Block2 (.cons fangEightIntervalAt1429component_01Block4 (.nil))))
      19 159 0xcef0200050601eb02010300096501db0100055f01d70204061801180425040101190d0201012010050215000578011c01010118011818060d020229081102020412050ccd1600055b01c901002267010ce30200053701dd027203331e11011503180503090402010110050200000cd50212071718010b020405011f1210090e050cd3020300000ccf3200050601c7020100000cc302010900230101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1429component_01Block8 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1429,1,true⟩,⟨1523,1,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      24 1796 0xbfb2bfd09860a97ab92aadd07bbe3f3ec9103b2b9868e9f0284d5b6eef90188c590c6a73e889394a9259ebed8ff0cb4ea9dd50a8497c2c309b4f69bc503ac87ebc10391d289970280eb8da701ac90f1d355ceaf8d26f589e317acd2d50c9dbdcb05c7cac503aaf9c3018ea8c10185c4976bf6f123fcfb23e4f315cafd09e7f307949703a2d10187000501b2013be721bf210bfb07001a01b2019901000608fe01872c8909860aa1c6dea7b107c3a2e7a5b503b5ecf4e2bb0286daf9a1bd0189ce8ee0e33ec6b5a0ad25c3ece09b0cc1a4a0890a8e9ff2ef09beaf89b903afb5a6a50394e583930282ece3e301adbdcabf56a4a1a1279c8f8f17c489890ca9e09760000501b901aea5ef018fb7a50186ca936ce39524a18723e4f315e0d109f1df07949703a5f520000601b901a321bf210c8706001a01b9018b01010300060bbf010d8502000c8d2c8f09860aa6d4c4a5db07c782a1828703b7c6ec8cc90287dddabadf018a92cdee813ee5c6a6af25d6c3e3e90cc7c1a1a30a93a48b8509c38bc0b303b18c83d70396aec0910283edcf8101ae93f6f556cf9aab27afd1e517cfe4a30caff1bd65000501de01affc85018ffed701878d916d99a724b38d23e4f315ebbb09f6d507949703a7c720000601de01c121bf210c8d06001901de010d840102000018070218031817010f04051329010404030112000000210201210a05220602010202011726080202122f000b01da01912c93098607c9c1f2959303b8d890fdfd0288b4f0cbcb018ac0a2cc953efaa6ffdb25e2fde69d0ccbd4ccdf0a96d1c5e909c69ebaaf03b29b97a30397b4e8e50284c3c19501aecdbf9956ebeb8727bcd3c917d7cbdf0cb3fd815a000501da01b18ae90190aea30187b9e56dbdb324bf9123e4f315f2d717000701da01a8d302000601da01d521bf200c9106001a01da01ff0101000002020202011716036c1f0301011302020129040414000000172f011310040203032820030c2a000a09a3010c972c99098607cda1abf1e503bab288a88b0289b7d1e4ed018b84e1d9b33f99b885dd25f5d4e9eb0cd1f1cdf90a9bd5ddff09cafaf1a903b3f1f4d50398fea5e30285c4acb301afa3ebcf5796e49127d0969f17e3a6f90cba8ea75b000501af01b2e0ff0190f5d50187fce36df3c524d19723e4f315fdc117000701af01aaa502000501af013cf321bf200c9707001a01af01f9010005048101f102000c9f2ca1098607d2a0ce97fd03bcd4d28af3028ae5fe86c5018be08b95db3fc2f9b8b5268ec8eed30cda98a4f10aa2b0d3c709d1a0e5a103b6909bed039b8af78b0286f090db01b096fc9757d085c927ea99e717f2f5f10cc2a5af5e000501ac01b4fec70191d4ed0188d68b6ebbdd24e99f23e4f3168bf917000701ac01acbd02000601ac019b21bf200c9f06001a01ac01f001000506c1010ca32ca5098607d4e09fab8903bde5f6fca7028bbd9497b1018c8ddff3ef3fd7da91e1269b82f1870cdeabd0ad0aa5de8eab09d4b3df9d03b79fafb9039c919fdf0287c682ef01b0d0c4bb57ecd6a527f79bcb17faddad0cc6b0f35b000501a601b68dab019284b9018982df6edfe924f5a323e4f316939517000701a601adc902000601a601af21bf200ca306001a01a601eb01010000000cab2cad098603c088c0df8f028cebc0b989018ce989b09740819bc4b926b3f6f5ef0ce6d2a7a50aacb983f309dad9d39503b9bdd6d1039e9df1870288f1e79701b1c3d58358a5f7dd28919f93188aaca50ccec7fb5b000501a901b8aaf30192e3d10189dc876fa881258dab23e4f316a1cd17000701a901afe102000601a901d721bf1f0cab06001a01a901e3010100000cdf02000caf2cb1098603c199e5d0c3028dc2d6c9f5018d96de8eab4095fc9de526c0b0f8a30ceae5d2e10aafe6bed709ddeccd9103baccea9d039fa499db0289c7d9ab01b1fd9da758c2c8b9289ea0f7189293e10cd2d3bf5e000501a301b9b9d70193939d018a88db6fcc8d2599af23e4f316a8e917000702c501b0ed01f9ef7ae73deb21bf1f0caf0e001a01a401de010200000cd102000cbd2cbf0986028ff3e484ef018eb6c6d7f140deced6bf26ebfc80d90cf9a9aaf30abbc5ccb509e8eef88303bec1eee703a2faa881028bf4a8f101b3c6daa559a6e2fb28cbe79518adbdf30ce0fbed58000501a201bdadb50194b9e7018ba58170cab725c3bd23e4f316c28b0eb28907c0d903b4d70286810182f13eb121bf1e0cbd2d001a01a201d001020000010700810ccd02000cc12cc30986018ee49bb68540f3afafeb26f8b6838d0cfdbcd6af0abef3879909ec81f1ff03bfd182b303a480d0d5028cca9b8501b480a2c959c3b3d728d8e8f918b5a5af0ce587b107a1ec8903bebc990194e9b3018bd1d570eec325cfc123e4f316c9a70eb28907949703b5e301f9ef0182f13ec521bf1d0cc10bf30b950983038101e701a5694d372321150f0b07050301130ccc010201a5002d0101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1429component_01Block9 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1429,1,true⟩,⟨1523,1,false⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1429component_01Block8 (.nil))
      25 111 0xd9b02000506018d010005060185020100000d810211050101170118170a0602070f1a041008041a00061a01fb02150d221f01090602010102032e010113050112050200000cf11b00050601ed0100050601e50100050601e10100050601d1020100000ccd020109002f0101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1429component_01Block10 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1429,1,false⟩,⟨1523,1,false⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1429component_01Block9 (.nil))
      25 108 0xd9b02000506018d010005060185020100000d81020402010304172d661701012b0e0404081800061901fb020200050301010102090822018c340e0a0110050200000cf11300050601ed0100050601e50100050601e10100050601d1020100000ccd020109002f0101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1429component_01Block11 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1429,1,true⟩,⟨1511,1,true⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      31 2103 0xbf32be909860a86a7e985d107afa5de8cd503ace2cdd79b0281a1c89add0186e0e8efc33da0afd5cd24e09cccfb0ca089c4a909f3b49ccf09aed0a7cd03a6bc89c5038fc5b7ef01fdbdd2c301a9f1889f54bf9bc126b480ef1785cda90c8983f705bea4d903a5afcf018cbac50184eaef6baed923e4f323c0e715bcc509e1ab07949703a0b901f9ef7ae73bbf21bf210bf30193001a01b501b3010005049c01a902000bfb2bf109860a8d88d798a907b49ffbd68d03af82f2b2e30282cec4d1d50187bbb69ecb3dc9c799c524f8f7c2c30ca8a7ebc109fa88aff709b4f69bc503a8d88ffd0391d2899701fee889cb01ac90f1d354f8839926cdea9717958cc10c9192df64000501b501a7caf7018d98fd0185c4976bf6f123fcfb23c0e715cafd09e7f3078cfb03a2d120000501b5013be721bf210bfb07001a01b501a8010200000d9b02000c872bfd09860a9799fcb4ad07bbd7a884a103b2b3a9bc8f0284d1ffa4890188c3aaa5973e87aabfb9259dfff2ef0cb4d5a6a50a8486ccf309beaf89b903ac8299d10394e583930280e7dc9701adbdcabf55cd9edd26f4c89317acaba50c9da8fb6a000501b201aaf3f3018ea6d10186ca936ce39524a18723c0e715e0d109f1df078cfb03a5f520000601b201a321bf210c8706001a01b2019a01000602e7018d2c8309860a9ca2cf82af07bfb2fe9bab03b48bc580e50285d3dccda3018987a4a8bd3ea69c92b325b0c48b850cbaec83d70a8985dbb109c38bc0b303add79ebb0396aec0910281e7c5bd01ae93f6f555f7ecbf2787f79117b7fad70ca3b48960000501b501acc8b1018eedbb01878d916d99a724b38d23c0e715ebbb09f6d5078cfb03a7c720000601b501c121bf210c8d06001a01b50193010100000d8f02000c912c8709860a9fd3868bdb07c1f08d808703b59bd7aec90286aa9ae8df0189b4cb80813ebae7f4af25bcf1c5e90cbefb97a30a8cafe58509c69ebaaf03aee5a1d70397b4e8e50282bce18101aecdbf995694a0ab2794ebe517bfdaa30ca7bbbd6a000501ac01add685018f9cd70187b9e56dbdb324bf9123c0e715f2d709f9f9078cfb03a8d320000601ac01d521bf210c9106001a01ac018e010006048f01972c8d098607c5cbe3979103b6f3f2f39f0287abf891f90189f8c583a73ed9d9c7a925cfb5ddff0cc591f4d50a91aef3c309cafaf1a903b0baa6c10398fea5e30283bccaa701afa3ebcf56beee8d27a89ae317cba9d50cadc6cb5a000501b301afaac3018fe3c10187fce36df3c524d19723c0e715fdc109feef078cfb03aaa520000501b3013cf321bf200c9707001901b3010d8701010000010700810cff02000c9f2c95098607cac680e0c903b99497cee70288d8f4c8f1018ad392b2af3f82f18ba125e890d3c70ccdb09bed0a988386eb09d1a0e5a103b2d6acf9039b8af78b0284e781af01b096fc9756f7d5e527c2848b17dae8ed0cb5d5b369000501af01b1c5eb0190c1f90188d68b6ebbdd24e99f23c0e7168bf90a85b7078cfb03acbd01f7f37ae73d9b21bf200c9f2c001a01b001fe010005048d01fb02000ca32c99098607cd838fc5a503baa4a9fccb0289afb2e4ad018b80b989f33f97bced9d25f4be8eab0cd1bfafb90a9bad90bf09d4b3df9d03b3e4b095039c919fdf0285bc9cf301b0d0c4bb579489d127cef8df17e2c8b90cb9dce75e000501ad01b2d3bf0190f195018982df6edfe924f5a323c0e71693950eb28907b18703adc90281df0181ed3daf21bf200ca32d001a01ad01fa010006048101ab2ca1098607d1fdad8edd03bcc4ced893028adcaf9ba5018bdb86b8fb3fc0d4b195268d9983f30cd9ddd6d10aa281a3e709dad9d39503b680b6cd039e9df1870286e6d3fb01b1c3d58357ccf1a927e8e28717f287d10cc1ebcf5a000501b001b4eee70191cfcd0189dc876fa881258dab23c0e716a1cd0eb28907b5ef03afe10283870181ed3dd721bf200cab2d001a01b001f101000505be01ed02000caf2ca5098607d4babbf3b903bdd4e185f7028bb2edb6e1018c88ad90bf3fd5a093912699c6bed70cddecea9d0aa5abadbb09ddeccd9103b78eb9e9039fa499db0287bbefbf01b1fd9da757e9a59527f5d6db17f9e79d0cc5f3835e000501a401b5fcbb0191fee9018a88db6fcc8d2599af23c0e716a8e90eb28907b8a303b0ed0283db0181ed3deb21bf200caf2d001a01a401ec010200000cdf02000cbd2cb30986028de1c796f3018da6f4c2ed409da9aa8326c4e5ccb50ceca1eee70ab0fecfa109e8eef88303baffc58b03a2faa8810289e68fed01b3c6daa558ccdacf28a2ef811894f5e70cd48cf958000501a101b9eca10193a48b018ba58170cab725c3bd23c0e716c28b17000701a101b4d702000701a101b121bf1e0cbd06001a01a101de01020000000cc12cb70986028eb885b2af018dd49b9ab140b1f58bff26d19387990cf0b182b30ab4a8d8f509ec81f1ff03bc8dc8a703a480d0d5028abbabb101b480a2c958e98ebb28afe3d5189cd5b30cd894ad55000501c901baf9f50193d3a7018bd1d570eec325cfc123c0e716c9a717000701c901b5e302000701c901c521bf1e0cc106001a01c901d901010000030101011812061404015a1e3d08031400051401782b100d4502010705040201020201011011000a01bb010cc72cbd0986018e98959dd740d0e6def926e3d79faf0cf6c7dfe50ab9a7e7b309f0dea8f903bde2cd9103a5ca8dd3028bbb94d701b4d6ceff5993dc9d28c392d318a8a4e50cde9fbb079ac2a503bcceb301949a91018c94d371a4d525e1c723c0e716d4910eb289078cfb03b7b501f7f30181ed3ee323b51d0cc70be70b950983038101e701a5694d372321150f0b07050301130cd3010100000cd10213010d0310050b0e01010f1e02020e050ccd020301b100370101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1429component_01Block12 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1429,1,true⟩,⟨1511,1,false⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1429component_01Block11 (.nil))
      30 112 0xdb50200050601ab01000506019b01000506019501000506018f020100000d890700050601ff0100050601fb0100050601f30100050601ef0100050601df0100050601db020100000cd502050201010101120304130511671302330c01040814050200000cd302012500390101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1429component_01Block13 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1429,1,false⟩,⟨1511,1,false⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1429component_01Block12 (.nil))
      30 112 0xdb50200050601ab01000506019b01000506019501000506018f020100000d890700050601ff0100050601fb0100050601f30100050601ef0100050601df0100050601db020100000cd5020615190318110501190d0407040504040303010114050200000cd302012500390101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1429component_01Block14 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1429,1,true⟩,⟨1499,1,true⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      27 1879 0x4318171e11040509060301040c000000110302010101230d180a06030101010101180a09041702011829000b05f401912bfb09860a959dd99dbf07ba9ea7eafb03b1df9ddf9502849fc585f30188a8f3b3ed3dfba8e9832596e5a5b50cb2a1e1e70a828e84a109c69ebaaf03abafac8b0397b4e8e50280b680ed4b000601b601bcd5cf26ed848117a7e8e70c9af9f90f000501b601aaa1a1018e8b8b0187b9e56dbdb324bf91239cdb15f2d70eb28907a69d03a8d301fee50180e93cd521bf210c912d001a01b6019d01000502e3019702000c972c8109860a9aa198bb9907bdf69abcbd03b3b5ddbeb30285a09ebf850188eca8ad9b3e99fb88f525a996d2930cb8b29bb10a8788898709cafaf1a903ad82d8ad0398fea5e30281b4e89b4f000501ad0155e6f88927809fa717b3acb10ca0feef10000501ad01abf487018ed1ad0187fce36df3c524d197239cdb15fdc10eb28907a9eb03aaa501ffe30180e93cf321bf210c972d001a01ad019601000608b9019f2c89098607c2ebb3a99503b5d3dd92db0286cbeb8b9d0189c699cf833ec2e8de8d25c1d8b8bb0cc0c892e90a8dd5ba8f09d1a0e5a103af9cbe85039b8af78b0282ddf28345000601b0019fa6812799eeaf17c2dbe90ca985b70f000501b001ae8d8f018faf850188d68b6ebbdd24e99f239cdb168bf90eb28907aed303acbd02818b0180e93d9b21bf200c9f2d001a01b0018d010100000d8902000ca32c8d098607c5a5ffdfc103b6e2dcfcef0287a1d1b1a90189f3929ff73ed79fc8d925cdf9abcf0cc4d38ec50a90fc92d309d4b3df9d03b0a9b0f1039c919fdf0283b2b6f74f000601db01bbbcfd27a6d5f317cab3c50cad88db0f000501db01af99d3018fddf1018982df6edfe924f5a3239cdb1693950eb28907b18703adc90281df0180e93daf21bf200ca32d001901db010d88010200000801300314180103270404010c010b15000509f5011e13051e2702012f03010904030202021011000b08ac01ab2c95098607ca9b98cc9903b980dcd1970288cd9dfdc1018acd83c1df3f808d9df125e6bb91f70ccce985fd0a97c9c3db09dad9d39503b2c396c9039e9df1870284dbc0df45000501ad0156f3eaf527c0a4fb17d9e2fd0cb58fa310000501ad01b1b2db0190bbc90189dc876fa881258dab239cdb16a1cd0eb28907b5ef03afe10283870180e93dd721bf200cab2d001a01ad01ff01000605a201af2c99098607ccd5e582c503ba8fdcbbab0289a384a3cd018af9fc92d33f94c488bd25f2dc858b0cd0f481d90a9af09c9f09ddeccd9103b3d089b5039fa499db0285b085d345000601aa019081f127cd8cbf17e1bad90cb992c70f000501aa01b2bf9f0190eab5018a88db6fcc8d2599af239cdb16a8e90eb28907b8a303b0ed0283db0180e93deb2391200caf2d001a01aa01fb010100000ced02000cbd2ca7098603be849beef1028bcfaaa8f7018c97a2ade93fdc83fdc7269dcf98910cdf9ab2db0aa6b7d28d09e8eef88303b7bd9baf03a2faa8810287d7f6e949000501aa0157f2d2a327f9f6ed17fcaddb0cc79e8510000501aa01b6ab8d01928eaf018ba58170cab725c3bd239cdb16c28b17000701aa01b4d702000701aa01b123911f0cbd06001a01aa01ec010200000ce902000cc12cab098603bf939bd985028ca590cf83018cc49afedd3ff0bae89326a9f08ba50ce3a5aeb70aa9deaad109ec81f1ff03b8ca8e9b03a480d0d50288acbbdd49000601a1018ee99f2886deb1188485b70ccba1a90f000501a101b7b7d10192bd9b018bd1d570eec325cfc1239cdb16c9a717000701a101b5e302000701a101c523911f0cc106001a01a101e801020000000cc72cb10986028da5ea8895018d87cff88b408f8d888526bca1b8830ce9b5e8810aaed8afb709f0dea8f903ba9dbabd03a5ca8dd30289aba38b40000601a101b98bd92899f9d7188fc9810cd1a69f0f000601a1018ab7019383bd018c94d371a4d525e1c7239cdb16d49116000801a101b501000701a101e323911e0cc706001a01a101e101010000000cc92cb30986028dd0dd9b9b018d9e8ca0c54099a8bdab26c2b1f1cd0cebbba5ef0ab0abdbd909f2a7e5f703bae3f3f303a68da1fd0289d5c5c540000601d701c7979728a0adb91893b4ef0cd3a7f10f000501d701b9d0d901939af3018caafd71b6db25e7c9239cdb16d7df17000701d701b7fb02000601d7013eed23911e0cc907001a01d701df010100000105010403011930600f0202040f210d08010301140000001a020305181719060b26000501d0011913050c0205000501c301020302000b01d3010ccd2cb70986018dcb84f1b940addfa7f726ced2e4e10cefc6a1cb0ab3d2b49d09f5badff303bbf0e6df03a793cad1028aaa8ab901a8c4afb358e3ae9328ad94fd189b8ccb0cd7ab95079398c103badd9d0193c9df018cd7d171dae725f3cd239cdb16defb0eb2890785df03b98701f5f70180e93f8123911d0ccd0bdb0b950983038101e701a5694d372321150f0b07050301130cdb0101000015060301023003183c07040f01040501100000000201030101010201010101141d13055f16010119160e080201021a01c900360101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1429component_01Block15 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1429,1,true⟩,⟨1499,2,false⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 190 0xdd30200050601c50100050601b90100050601ab0100050601a30100051e019f022d09122301070101010116031805110310050200000d9719000506018f010005060189020100000d81027701181701090f0906020301010101180b0105070d0c161f00053401fd0100050601ed0100050601e90100050601e30100050601e1020100000cdd021f0201013001200d240813010b010e050200000cd702130202011503150317720301020118041403090902021605023700430101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1429component_01Block16 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1429,2,false⟩,⟨1499,1,false⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 188 0xdd30200050601c50100050601b90100050601ab0100050601a301000522019f022f12010618180d04030201012e0101060304040814050200000d971d000506018f01000506018b020100000d81020507250b182f01170109030401040301101900053801fd0100050601ed0100050601e90100050601e30100050601e1020100000cdd0218200f190b020406011712100206050101011a00051a010cd7023207111514040101011815010101040508081205021800430101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1429component_01Block17 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1429,1,true⟩,⟨1493,2,false⟩],1495,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      37 114 0xded0200050601dd0100050601cd0100050601c10100050601b30100050601ab0100050601a701000506019f010005060197010005060191010005060189020100000d830700050601f50100050601f10100050601eb0100050601e90100050601e3020100000cdd02010900470101000100
      (by decide) ⟨747, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1429component_01Block18 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1429,1,true⟩,⟨1493,1,true⟩],1495,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      37 2764 0xbdb2bbf098615c08e88b3b509e2fae0f4bb0795afadbbe703a0fea0a6e901fa98c6cabf018386e1f6a13bc8f2aa8f23def7e6890bf4fda28309d0c9d4a5099bdecbe5039aedf1b703899fc3f701f6c1f7a17086d98f5295fd8b25acf38516b4c5830bdec8dd05aafe930399e5a50188ccb70182def769d691239cdb238ad515919d09cdd30785df0399f101f5f77ae73ac721bf220bdb0198001a01ba01eb01000505dd01db02000be72bcb098615d6928dcbe909ecfccbffc7079cdbaf99a303a4a9c3ffed01fc98f5ccdb01848d86df853c85f7b6eb2483c7d48d0c8197f1af09dab8d49909a597b9d9039e92f1b3038cb2bdf301f8bec48570f9c1eb52ea96d725d395f916cbc0af0beaccb105b0b9ff039d89990189d8b30183e4f36ac2b523c0e7238ad515a6f109d7bf078cfb039d9501f7f37ae73b8321bf220be7019a001a01bb01da01000501bb01cb02000bf32bd7098615ec9692e49d09f6feb78ad307a487b0f6df03a7d4e7d8f101fe99a4cef7018593abc7e93cc2fcc3c724a897c2910c8db2c0db09e4a7d48d09aed0a7cd03a1b7f1af038fc5b7ef01fabb90e955000601b501beb0a325f9b8ed16e2bbdb0bf6d0850f000501b501a0ad8d018ae4af0184eaef6baed923e4f3238ad515bcc509e1ab07949703a0b901f9ef7ae73bbf21bf220bf32c001a01b501ca010005078701c102000bfb2bdf098609fdd4febcdb07a8fa87b58703a9f1d4e9c901ffc499a5df0185eceee3813cebd5a1af24c0cce0e90c95c4a0a309eaf1d48509b4f69bc503a3d0c6d70391d2899701fbe3c4814f000501b20153f6c1ab2692fae516f1e3a30bfed2bd10000501b201a2c585018bc1d70185c4976bf6f123fcfb238ad515cafd09e7f307829103a2d101f4f97ae73be721bf210bfb2c001a01b301c001000602e901872beb09860a87d6e9c7e707b0a68992c303ad9cf8c2cd0281c4c8a7fb0186f393cbe53da8daae8b24e59cceed0ca1deefcf09f4e0d3f909beaf89b903a6f5c6d30394e5839301fde090e54b000601b601cadaf726b99dd91788decf0c8ad6910f000501b601a5e8f9018ccdd30186ca936ce39524a187238ad515e0d10eb28907a09b03a5f501fd930180a73ca321bf210c872d001a01b601b101000502e901ab02000c8d2bf109860a8cd7df8dad07b3fc8a81a103aef2caaf8f0282c4dfe9890187b6a680973dc79cf4b924f7c4c5ef0ca7ec97a509f9d893f309c38bc0b303a8c886d10396aec09101fedeb7974f000501b30154f4e7dd26ccaf9317949ca50c90d7fb10000501b301a7baf3018d93d101878d916d99a724b38d238ad515ebbb0eb28907a3e903a7c701fe910180a73cc121bf210c8d2d001a01b301aa01000605cf01912bf509860a908382e6b107b6b5b5a0b503b08180f7bb02839a9a94bd0187e387cde33ddbc9a3ad2583df959b0cabf5878909fcfd93ef09c69ebaaf03a9d4b1a50397b4e8e501ffb2d0e34b000601b60190f0a126d9908f179bf0890c94d9970f000501b601a8c6ef018dc2a50187b9e56dbdb324bf91238ad515f2d70eb28907a69d03a8d301fee50180a73cd521bf210c912d001a01b601a5010100000d9f02000c972bfb09860a9583f8abf707ba8bb68f9303b1d6d2e3fd02849ab1d5cb0188a69a82953dfa8be9db2596878c9d0cb282aedf0a81f4d3e909cafaf1a903aba6f1a30398fea5e30280b0f79555000601b601bafd8726eca1c917a7addf0c9adb810f000501b601aa98e9018e88a30187fce36df3c524d197238ad515fdc10eb28907a9eb03aaa501ffe30180a73cf321bf210c972d001a01b6019e01000501b6019502000c9f2c8309860a9bdabfddff07befe8ccdbb03b3f3bff4d50285c5a6acb30188ffdd9dad3ea2e4c7c325aebcaaf50cba948ea70a88bed3e109d1a0e5a103adbfc6cb039b8af78b0281d9aaad4f000501b00155f38e8f2785e3c117b6d5a70ca2ddb910000501b001acb0e1018ee5cb0188d68b6ebbdd24e99f238ad5168bf90eb28907aed303acbd02818b0180a73d9b21bf210c9f2d001a01b00194010200000d9102000ca32c87098607c1b7b7eccf03b581f6bd8102869ae0d7e70189acbeeaf93eb790f6b725bad6faa10cbe9cfe8b0a8be3d3dd09d4b3df9d03aecbf19f039c919fdf0282adc3f94f000601ad018f96d32792c4bd17bea98b0ca6ded50f000501ad01adbcdd018f949f018982df6edfe924f5a3238ad51693950eb28907b18703adc90281df0180a73daf22ff200ca32d001a01ad019001000602e101ab2c8f098607c6aa8eaaf703b79ee3cdd90287c5d5aecf018a868286913edfe9d49f25d38c98f90cc6aeddd30a92add3d509dad9d39503b0e4c6c7039e9df1870283d5f79145000601b401c7a7db27ac86b517cdd0d30caee18d0f000501b401afd4d5018ff1c70189dc876fa881258dab238ad516a1cd0eb28907b5ef03afe10283870180a73dd722ff200cab2d001a01b40187010103000608a3010d8302000caf2c93098607c8e3b9ca8b03b8ad9a968502889b8fda83018ab2e3d3dd3ef496839325dfa6e8a50ccab7cdb70a95d2d3d109ddeccd9103b1f0f19b039fa499db0284aa90dd4a000501a70156e3b09f27b8e7b117d5a4b70cb2e2a910000501a701b0e0d10190a09b018a88db6fcc8d2599af238ad516a8e90eb28907b8a303b0ed0283db0180a73deb22ff200caf2d001901a7010d8201020000000cbd2ca1098603bc9fd9939f028ac69bf1f9018bcfb9a3a73fbbb1a7a9268a83fdff0cd8d6d4d50aa19493c309e8eef88303b5dc86c103a2faa8810286d0eaa747000601a701c5ce8d27e5bae317f089d50cc0e6cb0f000501a701b4cac30191c3c1018ba58170cab725c3bd238ad516c28b0a9e8507829103b4d720000701a701b122ff1f0cbd06001a01a701f301010000000cc12ca5098603bdae8fdbcb028b9bd69dad018bfc9af0f33fcfddd69d26969ecdab0cdcdfc4b90aa4b993bf09ec81f1ff03b6e8b19503a480d0d50287a583f346000501aa0157e1d6d127f29bdf17f7ddb90cc4e7e710000501aa01b5d6bf0191f295018bd1d570eec325cfc1238ad516c9a70aa1a907829103b5e320000701aa01c522ff1f0cc106001a01aa01ef010100000ce902000cc72cab098603bf83e1c88d028c9beddebb018cbfada5a53feea09ccb26a8c6c4ad0ce2ecec8f0aa9b0d3b909f0dea8f903b8baf19303a5ca8dd30288a3aaa549000601a4018be3b72885ad9918839b8f0ccae9d10f000601a401a8b90192b893018c94d371a4d525e1c7238ad516d49116000801a401b501000701a401e322ff1f0cc706001a01a401e801000501a401e702000cc92cad0986028cc6caf495018cd5de8c8b3ff8b6b48526aed3ec830ce4f1a4810aab8393b709f2a7e5f703b98186bd03a68da1fd0288cdb78b3d000601a40199e7d9288bddd7188785810cccea9f0f000501a401b7eeb70192cfbd018caafd71b6db25e7c9238ad516d7df17000701a401b7fb02000601a4013eed22ff1e0cc907001a01a401e601000501a401e302000ccd2cb10986028d9c859fc9018d82bfd9d7408ce2e2f926baeebbaf0ce8fa93e50aaea893b309f5badff303ba8db19103a793cad10289a1d0d701a7ee82fd58b5f09d2898bed3188ed8e50cd0ebbb078fc3cf03b8fab30192fe91018cd7d171dae725f3cd238ad516defb0eb28907829103b98701f4f90180a73f8122ff1e0ccd0bd50b950983038101e701a5694d372321150f0b07050301130ce2010200000cdd020a010202010d200b04010101011f0108080112050cdb0202030f050c302f01090710080104020210050400000107008101d600450101000100
      (by decide) ⟨747, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1429component_01Block19 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1429,2,false⟩,⟨1493,1,false⟩],1495,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      37 135 0xded0200050601dd0100050601cd0100050601c10100050601b30100050601ab0100050601a701000506019f010005060197010005060191010005060189020100000d850217010701181825041c0724050101010110050d83020300000cf52200050601f10100050601eb0100050601e90100050601e5020100000cdd02010900470101000100
      (by decide) ⟨747, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1429component_01Block20 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1429,1,true⟩,⟨1489,1,true⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 2351 0xdb702000c872be709860a849d9ea1bb07ade29edce703ac89dfb5e90280ec9fd3bf0186c4f28da13d93d6e38f24d8cdd5890c9dc4c78309f1adc7a509beaf89b903a5e4c2b70394e5839301fd898ea150000601b201adda8b26ac86851780ea830c86c3dd0f000501b201a4d8a5018c9db70186ca936ce39524a18722fed115e0d10eb28907a09b03a5f501fd937ffb3ca321bf210c872c001a01b201b601000608da018d2bed09860a899cb881c907b1b6feb4ad03addee880c30281ec8b99f5018787edbeab3db28eede524eaefa8a30ca3cfe2e109f6a3aed709c38bc0b303a7b6ba9d0396aec09101fe8789ab4b000601b501d7d8b926bf90f7178ca3e10c8cc3bf0f000501b501a6a9d7018ce39d01878d916d99a724b38d22fed115ebbb0eb28907a3e903a7c701fe917ffb3cc121bf210c8d2c001a01b501af01000505f901ab02000c912bf109860a8cc6c996fd07b3efbe99b103aeeceddcff0282c1a89e990187b4bfdf873dc6b49fc924f785dfdf0ca7d79ff509f9c79ea309c69ebaaf03a8c2b4e10397b4e8e501fedb86874f000501e60154f3d7ad26cbedc31793f4f50c90c3ab10000501e601a7b5a3018d91e10187b9e56dbdb324bf9122fed115f2d70eb28907a69d03a8d301fee57ffb3cd521bf210c912c001a01e601aa0102000003041a03130529020101031524030304020201011400000004020102010119131d54120d040d041f17031230000a0fe8010c972bf709860a91c5e2f78b07b7c49df0f703b0c1f6a7d90283c193e4cf0187f7bb90913de4ecaa9f2589a7b2f90cade2bbd309febd85d509cafaf1a903aa94acc70398fea5e301ffd981914c000601b2019dd5db26def8b5179faed30c96c38d0f000501b201a986d5018dd7c70187fce36df3c524d19722fed115fdc10eb28907a9eb03aaa501ffe37ffb3cf321bf210c972c001a01b201a301000601b2019f2bff09860a989a85a1f307bcb59dbaff03b2de81e0d10284ebcded970188d0dfd1c93e8db78de725a1d4a1f10cb5f1b5fb0a8584e4ed09d1a0e5a103acaca1cf039b8af78b028180fac94b000601ac01d5d3c326f8b1cd17aed0fb0c9ec2e50f000501ac01ab9ded018eb4cf0188d68b6ebbdd24e99f22fed1168bf90eb28907aed303acbd02818b7ffb3d9b22f3210c9f2c001a01ac0199010006088901a32c83098607beeddda08303b3ec87bd8d0285c0eaf1bb0188fdb1f2a53ea1dcbfcb25adead9ad0cb9f8f38f0a88a8d4b909d4b3df9d03adb89c93039c919fdf0281d4f7a545000501af0155f1d2b727858e9917b6a28f0ca2c2d110000501af01aca9b9018ee393018982df6edfe924f5a322fed11693950eb28907b18703adc90281df7ffb3daf22f3200ca32c001a01af0195010100000d8d02000cab2c8b098607c3dedcea8b03b68892f6850286eba4fa830189d6d6b3dd3ecaa7a39325c697c8a50cc287edb70a8ef0b3d109dad9d39503afd0919b039e9df1870282fcf0dd4f000601ac01a9d09f279ec7b117c5c4b70caac2a90f000501ac01aec0d1018fc09b0189dc876fa881258dab22fed116a1cd0eb28907b5ef03afe10283877ffb3dd722f3200cab2c001a01ac018c010006048801af2c8f098607c6979ccf8f03b79698d2c10287c0c1fea7018a83a8d4b93edeccd4f725d2adffe10cc68faacb0a9294a39d09ddeccd9103b0dc8bdf039fa499db0283d0edb945000501b30156c5cf9327aba3fd17cd95cb0caec29510000501b301afcc9d018feedf018a88db6fcc8d2599af22fed116a8e90eb28907b8a303b0ed0283db7ffb3deb22f3200caf2c001901b3010d8701010000010700810cf902000cbd2c9d098607cedcfbf0dd03bb87acd6930289eae7cda5018b9fc8c6fb3fa5cfc39525fcfcc1f30cd4a9c0d10a9dd1e9e709e8eef88303b4c5f8cd03a2faa8810285f6e1fb54000601a901a7cba927d7e88717e7f1d10cbcc1cf0f000501a901b3b4e7019191cd018ba58170cab725c3bd22fed116c28b0a9e8506ffdd03b4d720000601a901b122f3200cbd06001a01a901f8010200000cf502000cc12ca1098603bc95b2b2cf028ac084d1c9018bcc9ae7d73fb9f4f4f9268992f9af0cd8b0fde50aa0f5d9b309ec81f1ff03b5d1f39103a480d0d50286caded749000601a601c3ca9d27e4c4d317efc2e50cc0c1bb0f000501a601b4c0b30191c091018bd1d570eec325cfc122fed116c9a70aa1a906ffdd03b5e320000601a601c522f31f0cc106001a01a601f401020000000cc72ca7098603bdeabafda9028bbff097ff018c8f9698e13fd8acffcf269bb4ccc90cdebc99c30aa5ebc0e509f0dea8f903b7a3eaf703a5ca8dd30287c8d9e146000601a601edc8cb27f7cfc517fafcc30cc6c19d0f000601a60191e5019285f7018c94d371a4d525e1c722fed116d4910aa69f19000501a601b501000601a601e322f31f0cc706001a01a601ed01000601a601c92ca9098603beb1bdebc7028beabeda91018ca5bfa98f3fe2bfd8c126a1bfe8a70ce0bff88d0aa7bdb8cb09f2a7e5f703b7e9e89903a68da1fd0287f2d88f3f000501a00157fbc88527fdfdeb17fee58d0cc8c19310000501a001b6d7cb01929d99018caafd71b6db25e7c922fed116d7df0aa7f106ffdd03b7fb20000501a0013eed22f31f0cc907001a01a001eb01000601a001cd2cad0986028cbfdbdeb5018cd291c9eb3ff6e58aa526add69fe30ce4c7b5a10aaae1a89709f5badff303b8f5e2dd03a793cad10288c6d4eb390006019a0197c6f9288adab71886b6a10cccc0ff0f0005019a01b7e3970192cbdd018cd7d171dae725f3cd22fed116defb170007019a01b987020006019a018122f31e0ccd06001a019a01e7010006019a01d32cb30986018d958cfaf540959d94fb26bff7f2fd0cead2d0ff0aafd78fc909fa9796ed03bac7dac303a8dd87cf0289c4cff5330006019401c1c5a7289de5a91891efff0cd2c0e10f0006019401b4c9019391c3018d9acf7290f92685d322fed116e9e5160007019401bad90200060194019f22f31d0cd306001a019401e10100050194010cd52cb50986409fafeded26c6838edb0cecd6afc90ab1a987af09fbe0d3eb03bb8dd7e503a9a09bf90289eecea301a7b4bad958cfc4e128a493cf1895d8c90cd4c0d7078d8b8303b9faaf0193a8e5018db0f972a2ff268bd522fed116edb30eb28906ffdd03bb9f01f4a57ffb3fa922f31c0cd50bd10b950983038101e701a5694d372321150f0b07050301130cdf0101019100390101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1429component_01Block21 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1429,1,true⟩,⟨1489,2,true⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 153 0xde10200050601d10100052401c702020402050006010101150347720601302502020701160e00052801b90100050601b10100050601ab0100051c01a50203081e161b18082f0206020502010e050200000d9b17000506019701000506018d020100000d890700050601f90100050601f50100050601ef0100050601ed0100050601e90100050601e3020100000ce102010900450101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1429component_01Block22 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1429,2,true⟩,⟨1489,1,true⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 154 0xde10200050601d10100052201c70201020218030a260b020407150318090704020102141700052a01b90100050601b10100050601ab0100051e01a50202020107112d0373021b1502030e050410050200000d9b19000506019701000506018d020100000d890700050601f90100050601f50100050601ef0100050601ed0100050601e90100050601e3020100000ce102010900450101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1429component_01Block23 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1429,1,false⟩],1491,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1429component_01Block13 (.cons fangEightIntervalAt1429component_01Block10 (.cons fangEightIntervalAt1429component_01Block7 (.cons fangEightIntervalAt1429component_01Block6 (.cons fangEightIntervalAt1429component_01Block16 (.cons fangEightIntervalAt1429component_01Block15 (.cons fangEightIntervalAt1429component_01Block14 (.cons fangEightIntervalAt1429component_01Block19 (.cons fangEightIntervalAt1429component_01Block17 (.cons fangEightIntervalAt1429component_01Block18 (.nil)))))))))))
      31 958 0x2000702f901d302000be72bd1098615e1a590918709f2859ecdc907a0b785b0ad03a681dfc4c301fd9ad2f5f50184d180e2ab3ca4e989e524968beca30c87aecee109dfb7e2d709a597b9d9039fe7f69d038cb2bdf301f9beadab71b3cee55394e4b925e6c4f716d78fe10bf0d7bf05b39c91039eddd7018a9f9d0183e4f36ac2b523c0e7239cdb15a6f109d7bf078cfb039d9501f7f37ae73b8321bf220be7019a001a01bb01d2010200000dc302000bf32bdd098615f7b4bffa9309fc8c9d88fd07a7e6ead3b103a9aedf82ff01ff9c85e8990185d7ead5873ce28dc9c924baeec5df0c93cfc1f509e9abeca309aed0a7cd03a38ecee1038fc5b7ef01fbbbfc875b000501b90153e9a9ad268cfbc316ee96f50bfce1ab05b8dae503a283a3018babe10184eaef6baed923e4f3239cdb15bcc509e1ab07949703a0b901f9ef7ae73bbf21bf220bf341001a01b901c2010203000702eb01b902000bfb2be509860a82e69c85f507acdc83c08903abccded7a70280c7d2b4b10186b1dbf6ef3d8afb9ee124d3b0ac870c9be5b9ad09eff99dab09b4f69bc503a5a8b4b90391d2899701fce585ef4f000601b201a1d7a526a6cacb16fdc6ad0c84e7f30f000501b201a49cab018c89b90185c4976bf6f123fcfb239cdb15cafd09e7f30785df03a2d120000501b2013be721bf210bfb07001a01b201b801000502ec010c872bf109860a8ced9ac1a907b48be8e38d03aef9de95e30282c985a6d50187b8c5e9cb3dc89fdec524f89385c30ca886acc109f9eda6f709beaf89b903a8cf8cfd0394e5839301fee2d4cb4c000501b90154f69c9926cd81971794cdc10c90f1df10000501b901a7c1f7018d95fd0186ca936ce39524a187239cdb15e0d109f1df0785df03a5f501f5f77ae73ca321bf210c872c001a01ba01a901010000010700810da302000c8d2bf709860a91f0d9df8307b7e3dbb4cf03b0d09df5810283c9dedfe70187fbfae2f93de6f1feb7258ac4b2a10cae96e68b09fee7abdd09c38bc0b303aaa2b99f0396aec09101ffe1bbf901a8c4afb355a0bed326e09cbd17a0918b0c96f6d5079398c103a994dd018ddc9f01878d916d99a724b38d239cdb15ebbb0eb28907a3e903a7c701fe910180e93cc121bf210c8d0bdb0b950983038101e701a5694d372321150f0b07050301130da20101bc001b76010d830200050601fd0100050601f70100050601f10100050601e90100050601e30100050601db020100000cd70202010101010202082915700404032d02010907030202010118050200000cc9020a0b020219471819020f07010c050237003b0101000100
      (by decide) ⟨745, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1429component_01Block24 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1429,1,true⟩,⟨1487,1,true⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 2419 0x3040202020315020118182d02011e1101110005039301040c04112418430b0b0302030c0d000b039701872be509860a82c0b8cea507acc0a9c1f903abc092efb70280c08ba9a10186ade1adff3d8994fdd124d2a698970c9bb7b2dd09efd480fb09beaf89b903a59c80a90394e5839301fcddccff4b000601b5019f99d526a5ba9b16fcefdd0c84bac30f000501b501a48ffb018c85a90186ca936ce39524a18722f8cf15e0d10eb28907a09b03a5f501fd937fe53ca321bf210c872c001a01b501b901000507b401b302000c8d2beb09860a87bee4bbd707b094b8cdf303ad94f6e99d0281bfe0f2ab0186f0d19db53da7c7eabb24e4c4d9bd0ca1c1c8bf09f4c8fc8909c38bc0b303a6edd4830396aec09101fddbb2b54f000601e201c990e726b8c1e91788a7bf0c8ab9a10f000501e201a5e189018ccb8301878d916d99a724b38d22f8cf15ebbb0eb28907a3e903a7c701fe917fe53cc121bf210c8d2c001a01e201b201020000160102020318132c04040129010f06040501120000000e0b5406020105131801040f03030202102c000a11b5010c912bef09860a8ae8acafa307b2ccc2d5ef03aea2e48fe1028294efa38701879d9be7d93dbbe9ddd724f0d985810ca5c8acab09f7eca3bd09c69ebaaf03a7f9b6bf0397b4e8e501feafa0d94c000501b20154e58af326c59c9d178ff7ab0c8eb8b510000501b201a6ecbd018cf9bf0187b9e56dbdb324bf9122f8cf15f2d70eb28907a69d03a8d301fee57fe53cd521bf210c912c001a01b201ad0100060ee201972bf509860a8fe6d89cd507b6a0d1e1e903aff7c889c7028394c4ec910187e08bd78f3dda9ccac12582f7c6a70cabd2c28d09fce19ecb09cafaf1a903a9cb8a990398fea5e301ffad868f4b000601b9018f828526d8a3eb179baf8d0c94b7930f000501b901a8bdcb018dbf990187fce36df3c524d19722f8cf15fdc10eb28907a9eb03aaa501ffe37fe53cf322ed210c972c001a01b901a501010000010700810d9d02000c9f2bfd09860a96b9e883ed07bb90e5f1e103b293a2d6cf0284bee1cdc90188b9a0ebd73e82e0b0f9259ba09daf0cb3e089e50a83a7edb309d1a0e5a103abe2cf91039b8af78b0280d4e2d759000601b201c6f69d26f1d8d317aacee50c9cb5bb0f000501b201aad4b3018e9c910188d68b6ebbdd24e99f22f8cf168bf90eb28907aed303acbd02818b7fe53d9b22ed210c9f2c001a01b2019c0100060add01a32c8109860a99e3aff7b907bdc8eff9dd03b3a18ffd93028593effea50188e5ebb5fb3e9782a49525a7b4c8f30cb7e6edd10a86cb94e709d4b3df9d03aceeb1cd039c919fdf0281a8d0fb4b000501af0155e2f0a926feb38717b29ed10ca0b4cf10000501af01abdfe7018ecacd018982df6edfe924f5a322f8cf1693950eb28907b18703adc90281df7fe53daf22ed210ca32c001a01af0197010100000d8f02000cab2c89098607c2b98489d503b5bceaca9b0286be8cdfdd0189bf80cac33ebfc68acd25bfdd9ffb0cbff4b5a90a8d91e3cf09dad9d39503af85f6c5039e9df1870282d0adc34f000601af019ae4c12797e7ef17c1bea90ca8b2f70f000501af01adf6cf018fa7c50189dc876fa881258dab22f8cf16a1cd0eb28907b5ef03afe10283877fe53dd722ed200cab2c001a01af018e010200000d8b02000caf2c8d098607c4f18e91d103b6cad7f0df0287939b90b90189ebcb94e73ed3e7fde925cbf1cbbf0cc3fb99950a90b58b8309ddeccd9103b091d981039fa499db0283a49be74f000501af0156b6decd27a4c2a317c98e950cacb28b10000501af01af8283018fd681018a88db6fcc8d2599af22f8cf16a8e90a92c706fec303b0ed20000501af013deb22ed200caf07001901af010d8a02000501af01fb02000cbd2c9b098607cdb5b1adc303babb96b7cd0289bd8dbafb018b87d098e53f9aded18b25f6b8e3ed0cd292f6cf0a9bf0d4f909e8eef88303b3faf1d303a2faa8810285c9dde549000601a90198c9f727d0fed917e3e5cf0cbaaf910f000501a901b2e9f90190f8d3018ba58170cab725c3bd22f8cf16c28b0a9e8506fec303b4d720000601a901b122ed200cbd06001a01a901fa01000501a901f702000cc12c9f098603bbc983de91028a929bebd7018bb49ae3893faf80c4a72682cd8fb10cd699dabb0a9f93fcad09ec81f1ff03b586d48f03a480d0d502869dcc8943000601a901b4c48327ddd98d17ebb5bb0cbeaea50f000501a901b3f5ad0191a78f018bd1d570eec325cfc122f8cf16c9a70aa1a906fec303b5e320000601a901c522ed1f0cc106001a01a901f601000501a901f102000cc72ca5098603bd9de7d7f7028b91f1b4e1018bf78ad2bf3fcdb3b1912694ebd0d70cdca3f09d0aa488f7bb09f0dea8f903b6d8a7e903a5ca8dd302879bb1bf43000601a901debb9527f0e0db17f6ed9d0cc4ad830f000501a901b5c6bb0191ece9018c94d371a4d525e1c722f8cf16d4910aa69f1a000501a901b501000601a901e322ed1f0cc706001a01a901f001000501a901ef02000cc92ca7098603bde4deab99028bbcb8cd8f018c8daff7d13fd7c4aadf269af5e6b90cdea7a2930aa5dacb9509f2a7e5f703b79e998703a68da1fd0287c5a8d143000501a30157ecb89b27f78df517fad5930cc6accd10000501a301b68c9501928487018caafd71b6db25e7c922f8cf16d7df0aa7f106fec303b7fb20000501a3013eed22ed1f0cc907001a01a301ee010200000ceb02000ccd2cab0986028c91c6fdeb018cb9fac1f53febe69dfb26a78a91fd0ce2ae85ff0aa8fdf2c909f5badff303b8a9fbc303a793cad102889996f5430006019a0188b2a72883e8a91882a4ff0ccaabe10f0005019a01b797c90192b2c3018cd7d171dae725f3cd22f8cf16defb0aab9506fec303b987200006019a018122ed1e0ccd06001a019a01ea01020000000cd32cb10986018cfceab1ab408a998ae526b9a8d3a30ce8b89be10aadf2edd709fa9796ed03b9fbcf9d03a8dd87cf028996fcab3a0006019a01b2a9b92896eff7188ddce10cd0aabf0f0005019a01b8e8d70192f89d018d9acf7290f92685d322f8cf16e9e5170007019a01bad9020006019a019f22ed1d0cd306001a019a01e3010005019a010cd52cb30986018d938fd6bd4094aa84b326bfb2e9850ceabbcdd70aafc4c1b109fbe0d3eb03bac1c0bb03a9a09bf90289c0f3bd01a797d6c758c0a6bf289d9d911891c4d70cd2aa89078beedd03b9aeb101938fbb018db0f972a2ff268bd522f8cf16edb30eb28906fec303bb9f01f3fb7fe53fa922ed1d0cd50bcf0b950983038101e701a5694d372321150f0b07050301130ce10101019700390101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1429component_01Block25 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1429,1,true⟩,⟨1487,2,true⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 177 0xde50200052101d5021204010116014102040315120207170210050dd3020300000dc91c00052001bb02060202010201010e080230111c1b0c050602121500052201b30100052201af02690804030c0c0a0e18160101180908100804030114050200000da71d000506019d010005060199010005060191020100000d8b0700050601fd0100050601f70100050601f10100050601ef0100050601eb0100050601e5020100000ce302010900450101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1429component_01Block26 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1429,2,true⟩,⟨1487,1,true⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 171 0xde50200052301d502020404020d0c10010777160318110710080112050dd3020300000dcb1e00051c01bb021d14041a010a25010808081803160e1100051e01b30100051e01af020103020418180716015920120629070110050200000da719000506019d010005060199010005060191020100000d8b0700050601fd0100050601f70100050601f10100050601ef0100050601eb0100050601e5020100000ce302010900450101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1429component_01Block27 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1429,1,false⟩,⟨1487,1,false⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1429component_01Block24 (.cons fangEightIntervalAt1429component_01Block25 (.cons fangEightIntervalAt1429component_01Block26 (.nil))))
      15 1076 0x1c1c010e830200050601fd020100000df5020109000d08fd010bd12baf098615a2e1e5838d09d5cfadf5e3078bcba1d6af039cc58fa7a101f7c38997c70181d3f2c3993af7cbaa9723ae93ccc10be4dbeeeb09c3b7acfd0993ef9aef0396bd8eff0386cfdea501f3f1bc996eede19751a5e9b324f9f5dd1695f9eb0bcec5f505a3d9fb0395b5fd018791ff0181efa568fbf322fed122f8cf14ff9709c5b906ffdd03979301f4a57ae73a9521bf220bd10197001901be010e8101010000010700810dfd02000bd52bb3098615aa8a839b8109d8f8f5e9af078e83abdeab039dd2fccde501f89897c8a3018280bd8dbd3b8bed9db323baa7f8850be8e2d2d709c6dad4b109978294eb0397c8f1bb0387d686f901f4c5aabd6f93f0b351c1e3bf2586d091169dc9d70bd2c58905a5c2a70396c1b10187c0bb01829bf9699fff238ad522f8cf1586b309c8dd07829103989f01f4f97ae73aa921bf220bd501a5001a01b701fc01000505fe010bdb2bb9098615b586b0beef09ddf7a1d6e10791d7baeaa5039fa7e0c7cb01f997ed91ad0182c3acfcf33baaa08a9d23ccc6b9ab0beeece8b909cbcfcfbf099bdecbe503999ac59503899fc3f701f5c38ff36fcd879d51ebdad12599d7df16a981b90bd8c3e705a89ee9039892bf018886950182def769d691239cdb22f8cf15919d09cdd30785df0399f101f5f77ae73ac721bf220bdb0197001a01b701f301010000000be72bc5098615caff8b86cb09e7f3f9b1c50798ffd9829903a2d1a8bb9701fb9798a3c10183c98cdbdf3be785e3f123f183bbf70bfb8193fd09d5b9c5db09a597b9d9039cbdecc9038cb2bdf301f7bedadf70bfb4f152bfc8f525bfe6fb16bff0fd0be4c1a305add7ed039bb4db018991c90183e4f36ac2b523c0e722f8cf15a6f109d7bf078cfb039d9501f7f37ae73b8321bf220be7019d001a01d501e3010100004305182808050c04010101160211040318011218000702fb010dd302000bf32bd1098615e0f7e5cea709f1f0d18ca907a0a7f79a8d03a5faf0aee301fd96c3b5d50184ceecbacb3ca3ebbdc52495c0bec30c8795bfc109dfa3bbf709aed0a7cd039fe193fd038fc5b7ef01f9baa5cb56000601bb0193b79925e5f69716d6e0c10bf0bedf0f000501bb019ed6f7018a9cfd0184eaef6baed923e4f322f8cf15bcc509e1ab07949703a0b901f9ef7ae73bbf21bf220bf32c001a01bb01d2010200000dc902000bfb2bd9098615efc8a1fe8f09f8c3e0f3c107a5988baa8503a896cafbeb01fec0e0978d0185a881cf933cccafa3fd24ade995cb0c8fa3879909e5ea8adf09b4f69bc503a1f8d8f50391d2899701fae2829301a797d6c753cbabb125ffaaff16e680990bf8bd87078beedd03a0eddf018af9f50185c4976bf6f123fcfb22f8cf15cafd0eb2890798ff03a2d101fb977fe53be721bf220bfb0bcf0b950983038101e701a5694d372321150f0b07050301130dc8010201be001b0101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1429component_01Block28 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1429,1,true⟩,⟨1483,1,true⟩],1549,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      27 2307 0xc8d2be709860a8483bdaff307adcfad80ff03ac8194bad10280e78ca3970186c298dbc93d92b9e3e724d7efbbf10c9da593fb09f19496ed09c38bc0b303a5dc87cf0396aec09101fd8484c94d000601b501ac81c326aba3cd1780aefb0c86a4e50f000501b501a4cfed018c9acf01878d916d99a724b38d22eccb15ebbb0eb28907a3e903a7c701fe917fb93cc122e1210c8d2c001a01b501b7010100000db302000c912beb09860a87abf2dfef07b086cbceeb03ad8ed0f5a50281bbfdace30186eed3f8fd3da6d4d9f324e3ffcfc50ca1aac59709f4b6adf109c69ebaaf03a6e7b9fb0397b4e8e501fdd7d5fd55000601b201c7f1ff26b7f9d11787fc970c8aa2c90f000501b201a5daf1018cc8fb0187b9e56dbdb324bf9122eccb15f2d70eb28907a69d03a8d301fee57fb93cd522e1210c912c001a01b201b20100051191010c972bf109860a8ca8c2e7e907b3d9b9c3cd03aee2ebcda30282bba6fb950187b1ace58b3dc4fd8b8524f697ed830ca7b2cf8109f9a9d0b709cafaf1a903a8b8c5bd0398fea5e301fed5908b4c000501f00154f1dad926cafad71793b0810c909f9f10000501f001a7abb7018d8ebd0187fce36df3c524d19722eccb15fdc10eb28907a9eb03aaa501ffe37fb93cf322e1210c972c001a01f001ab01010000041a05110318120401310d020202010101031200000002030202022000050d0114040158073a01040202010202011304012d31031e15000b01e4019f2bf909860a92f9adc7e107b8c7f6dfa503b0fde4c2cb0283e5898ead01888aa39ff33dedb2f79d258eb894ab0cafbdb1b909ffedfebf09d1a0e5a103aacfaa95039b8af78b01fffcb2f34b000601e401a9bbd126e4a6df17a2cab90c989ae70f000501e401a9c1bf018deb950188d68b6ebbdd24e99f22eccb168bf90eb28907aed303acbd02818b7fb93d9b22e1210c9f2c001a01e401a10101000027091818290102010313051302090606040101011400000002190f08021205740201011916021603102e000b04bc01a32bfd09860a96a1e2f7dd07baff95ad9103b28ba0fd9f0284b9fa97f90188b6debda73e81cdeda9259ac8a7ff0cb3c2e2d50a839095c309d4b3df9d03abdadcc1039c919fdf0280d084a74b000601ac01c5ac8d26f0fce317aa97d50c9c98cb0f000501ac01aaccc3018e99c1018982df6edfe924f5a322eccb1693950eb28907b18703adc90281df7fb93daf22e1210ca32c001a01ac019d01000601ac01ab2c85098607bfedd2c8e903b4a699f2c70285e3dcab9101898fd4f88f3eaa83d9c125b2e8cfa70cbbcdc58d0a89d4c3cb09dad9d39503adf1c199039e9df1870281f7a78f45000501ac0155fd8d85278aa8eb17b9b28d0ca4949310000501ac01ace2cb018ef6990189dc876fa881258dab22eccb16a1cd0a8fa306fc8f03afe120000601ac01d722e1200cab06001a01ac0193010006038a01af2c89098607c2a4f196d503b5b3d6ad9b0286b8cdb4dd0189bc9095c33ebe9ecfcd25bef8e2fb0cbfd2f6a90a8cf6dacf09ddeccd9103aefcf3c5039fa499db0282caf8c345000601de0198fdc12796feef17c0ffa90ca891f70f000501de01adedcf018fa4c5018a88db6fcc8d2599af22eccb16a8e90a92c706fc8f03b0ed20000501de013deb22e1200caf07001901de010d8f010100000301231018090303040201012e1006030201120000001106011305120613170102020129070c010c122f000a0988010cbd2c97098607cae69ca78f03b9a2e9fac10288e1d996a7018ad7dfbcb93f84fcecf725e9b1a7e10ccde5e2cb0a98aeab9d09e8eef88303b2e4e3df03a2faa8810284efd5b946000501a60156fac79327c3abfd17dbcdcb0cb68a9510000501a601b1d49d0190c6df018ba58170cab725c3bd22eccb16c28b0a9e8506fc8f03b4d720000601a601b122e1200cbd06001a01a601ff01000601a601c12c9b098603bab0a6b5950289b6ca9ff3018b849ad9ed3f9997e38325f5c1bbb50cd1eb93e70a9bd0c2a109ec81f1ff03b3f0968b03a480d0d50285c3a6ed3f000601a60196b7cf27d0828117e39ae70cba87f90f000501a601b2dfa10190f58b018bd1d570eec325cfc122eccb16c9a70aa1a906fc8f03b5e320000601a601c522e11f0cc106001a01a601fb01000601a601c72ca1098603bc84c18d93028ab5f3eea5018bc6f3c5fb3fb7c094952687d9d8f30cd7f39dd10aa0c3e4e709f0dea8f903b5c1a1cd03a5ca8dd30286c0e0fb3f000601a601c0a0a927e3838717eeced10cc084cf0f000601a601afe70191bacd018c94d371a4d525e1c722eccb16d4910aa69f19000501a601b501000601a601e322e11f0cc706001a01a601f501010000000cc92ca3098603bccb9faabd028ae0acb38b018bdd9194d53fc1cdcf9b268de1e2dd0cd9f5f69f0aa294f0a909f2a7e5f703b686fae303a68da1fd0286eac9d546000601a301ce98c727e9ae8917f2b59f0cc283c10f000501a301b4f5a90191d1e3018caafd71b6db25e7c922eccb16d7df0aa7f106fc8f03b7fb20000501a3013eed22e11f0cc907001a01a301f3010100000cef02000ccd2ca70986028bb59dbcd7018c89ccb2893fd5e8c5a72699f1f6b10cddfba7bb0aa5b787ad09f5badff303b792ad8f03a793cad10287be9b8943000501a30157ea898327f6848d17fa82bb0cc681a510000501a301b680ad0192808f018cd7d171dae725f3cd22eccb16defb0aab9506fc8f03b98720000601a3018122e11e0ccd06001a01a301ee01000501a301e902000cd32cad0986028cb4c78b89018ccca59e973ff490f6b926ac8a93ef0ce483b1a50aaaaaa9f309fa9796ed03b8e3b8d103a8dd87cf0288bbd5973d0006019d0193f1dd288985931885b6a50ccbfdfb0f0005019d01b7d0f30192c5d1018d9acf7290f92685d322eccb16e9e50ab08b06fc8f03bad9200006019d019f22e11e0cd306001a019d01e8010200000ce702000cd52caf0986018ce2c2ecf13ffe9eb1bf26b2929dd90ce68689f30aabfbb5b509fbe0d3eb03b9a991e703a9a09bf90288e5bdf101a6de8ea358a1e9fb288fb09518899cf30ccdfced0789b69103b896b50192dce7018db0f972a2ff268bd522eccb16edb30ab1dd06fc8f03bb9f01f3a77fb93fa922e11d0cd50bcb0b950983038101e701a5694d372321150f0b07050301130ce6010201a000330101000100
      (by decide) ⟨774, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1429component_01Block29 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1429,1,true⟩,⟨1483,2,true⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 176 0xdeb0200050601d90100050601cf0100050601c10100050601b90100050601b30100050601ad0100053c01a302170b010117010930060207150201250404020101141700051a019f021c1902150c06020302012a0707020602050314000526010d95020005060191020100000d81020414062e0309080201010101310c0104060212050200000cfd2100050601f70100050601f50100050601f10100050601e9020100000ce702010900450101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1429component_01Block30 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1429,2,true⟩,⟨1483,1,true⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 195 0xdeb0200052501db0204020113100c01195e120301010101151c11040414050dd9020300000dcf2000050601c10100050601b90100050601b30100050601ad0100053401a30271290e18140301131a030901060106021013000516019f0215040614051719160101170c1d090e050200000d95170005060191020100000d81020c0707301816010117011302010108020a02030114050200000cfd2300050601f70100050601f50100050601f10100050601eb020100000ce702010900450101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1429component_01Block31 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1429,1,false⟩,⟨1483,1,false⟩],1485,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1429component_01Block28 (.cons fangEightIntervalAt1429component_01Block29 (.cons fangEightIntervalAt1429component_01Block30 (.nil))))
      19 1390 0x2726018d010005060189020100000e83020100000dfb02010f00100bda010e8b02000bcf2ba909861597e5b7df9f09d0d18288b10787f792cab5039af0abadbb01f6c3b3cebd01819182d3e33ad998bdad239bf58b9b0bded1d98909bec2b1ef0992a5ddf10394ebbba503868cc9fb01f2f3d6e36eb4caad50fbf2a124e6ee8f168ac2890bc8c79705a0fdb90393e4ef0186cca50181d8fb68e9ed22f8cf22eccb14fbc909c3e706fec30396cd01f3fb7ae73a8b21bf220bcf019b001a01bb018a01000805e301000bd12bab0986159bb8a5d48109d2a59ce0af078992e1f1ab039bb789cae501f6edec93a30181a7a0a2bd3ae3a5f8b323a1fd95850be0d4b1d709c093bdb10993ef9aef0395b194bb0386cfdea501f39dbfbd6ec7cbb35189eabf24ed9991168ea8d70bcac68905a1f1a70394aab10186e3bb0181efa568fbf322fed122eccb14ff9709c5b906ffdd03979301f4a57ae73a9521bf220bd10198001a01b7018701000601b701d52baf098615a2de81bdc509d5cdd290ab078bca80bf97039cc4c685b901f7c2dd9cef0181d3dbbff13af7c0eebf23ae8da8d90be4d9e2f309c3b5d4b509978294eb0396bcc6e70387d686f901f3f190f16eedcdbf51a5dafb24f9ef951695f5f30bcec3ed05a3d9830395b5b5018791e701829bf9699fff238ad522eccb1586b309c8dd07829103989f01f4f97ae73aa921bf220bd50196001901b7010e8101010000000bdb2bb5098615add6cb9beb09dacaa298a5078f9ceeb3f9039e98e0ddb701f8c286eba1018296b4abff3b95e99fd123c0a5c6970beae1ecdd09c8a8f6fb099bdecbe503988dd2a903899fc3f701f4eecaff6fa6d0d151cfc3d5258cf09b16a1a9dd0bd4c0c305a6b4cd039785fb0187d7a90182def769d691239cdb22eccb15919d09cdd30785df0399f101f5f77ae73ac721bf220bdb019e001a01ba01f9010100000de902000be72bc1098615c3c7ded8b709e4c3c2a8990796c2ca9dbd03a1c1968db301fac0da888501839be6849b3bd2ba81f523e4d681930bf6f280b109d28fbc8709a597b9d9039bafe9ad038cb2bdf301f6e9bf9b7098d6f552a3958925b2f2a716b891b10be0b9ef05abebe1039aa7870188e2ad0183e4f36ac2b523c0e722eccb15a6f109d7bf078cfb039d9501f7f37ae73b8321bf220be701a0001a01bf01e801020000010700810dd902000bf32bcd098615d9b8f2958309eebce2b88d079de8a6878103a4e9cbbdaf01fcbfada4e90184a197dcb73c8f8ae499248986bc8f0c8382948509dbf6819309aed0a7cd039ed280b1038fc5b7ef01f8e4b3b75f000501bb0152f6e6bd25d8f4b316cef9850becb39b10000501bb019dc8930189edb10184eaef6baed923e4f322eccb15bcc509e1ab07949703a0b901f9ef7fb93bbf21bf220bf32c001a01bb01d801000501bb01cf02000bfb2bd5098615e884a9e88b09f58dcd988507a2d6e3a2d903a784c4b2d701fde98fb8810184fa8e979f3cb7c0d0b124a1a6e3b70c8b8cf6bd09e2baaf9b09b4f69bc503a0e8e5890391d2899701fa8bd69f55000501b50153aec7b525f2a0bb16de93bd0bf4aee310000501b5019fde9b018aca890185c4976bf6f123fcfb22eccb15cafd0eb2890798ff03a2d101fb977fb93be721bf220bfb2c001a01b501ce010200000dbf02000c872be1098609ff86eda7f907a9fcbf8c9d03aaacf9e2d301ffe7e2d4e50185ffbfefbb3cf491b2d524c5d79eb30c979d8a9109eca0f4a709beaf89b903a48afc8d0394e5839301fc86cabb01a6de8ea3548298e92698a2c716f4fb910c80a88f0789b69103a2ffa7018bd58d0186ca936ce39524a18722eccb15e0d10eb28907a09b03a5f501fd937fb93ca321bf210c870bcb0b950983038101e701a5694d372321150f0b07050301130dbe010201b800250101000100
      (by decide) ⟨742, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1429component_01Block32 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1429,1,true⟩,⟨1481,1,true⟩],1523,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 2728 0xbf32bcb098615d5d9b8b8b109ece2eb8dff079cc8bdbdbb03a4a0f984d501fc93e29cb301848aadadad3c84dab7c32482e9baf50c80f8bea709da9fa3e109aed0a7cd039e8ab6cb038fc5b7ef01f8b9baad53000501bb0152e8be8f25d2b3c116cb85a70beaadb910000501bb019d80e10189d5cb0184eaef6baed923e4f322e6c915bcc509e1ab07949703a0b901f9ef7fa33bbf21bf220bf32c001a01bb01db01000507ba01d102000bfb2bd3098615e4a2addd8909f3b2c3aaa707a1b68f9f8303a6bbc18e8d01fdbda788bb0184e394bba53cad89a6cb249b85caad0c8981ee8f09e0e2c1b909b4f69bc503a0a0eb930391d2899701f9e0c0a555000601b201a095b725ebdb9916da9d8f0bf2a7d10f000501b2019f96b9018ab2930185c4976bf6f123fcfb22e6c915cafd0eb2890798ff03a2d101fb977fa33be721bf220bfb2c001a01b201d001000602eb01872bdf098609fdaa87d4e307a8dac9f1af03a9e3ad9ca101ffbbceaac70185e8af90993ce9cfcd9724bfafe1c10c958ff5eb09eac7adfd09beaf89b903a3c2b9ff0394e5839301fbdb89994b000501b90153f3d8b32691d6dd16f180eb0bfe9ef510000501b901a2b6fd018bbcff0186ca936ce39524a18722e6c915e0d10eb28907a09b03a5f501fd937fa33ca321bf210c872c001a01b901c10100090a8f01bb02000c8d2be509860a82a5e9ea8107acace79ac503abb7a3a3ab0280bae1fbcd0186aafcbad33d87f2e0bd24d1c4ed8b0c9b96f9d909efb9e49f09c38bc0b303a593a1b50396aec09101fcd8add34f000601b2019db9f126a4d4bf16fcb2d90c849ac70f000501b201a4879f018c82b501878d916d99a724b38d22e6c915ebbb0eb28907a3e903a7c701fe917fa33cc122db210c8d2c001a01b201ba01000604c901912be909860a85cdd5f89507aee3d08ba903acc4c7a88702818fc4b1d10186d7b081cf3d9c8a988124ddd2f4e70c9f9bd1cd09f2dbb38b09c69ebaaf03a69ebbd90397b4e8e501fdabf0cf4b000601e201b9a5c526b1a8ab1783fecd0c8897d30f000501e201a5928b018cb0d90187b9e56dbdb324bf9122e6c915f2d70eb28907a69d03a8d301fee57fa33cd522db210c912c001a01e201b50101000024151b0617040604021b0f090c01090101011200000017190117015d19022b0c050403010203102c000a1093010c972bef09860a8ac9b88db307b2b5edb4bf03ae98bdaf9102828ed882d7018799fdac893dbaadaba724efe880b10ca5a2d5bb09f7cde9ad09cafaf1a903a7efa38f0398fea5e301fea995894c000501b50154e3878326c4a68d178fb0bb0c8e93a510000501b501a6e2ad018cf68f0187fce36df3c524d19722e6c915fdc10eb28907a9eb03aaa501ffe37fa33cf322db210c972c001a01b501ad01000502e701a502000c9f2bf709860a919990a9db07b7a3bf968703b0b385b8c90283b89ceedf0187f2e4ba813de2dc9aaf2588848fe90cadac85a309fe91878509d1a0e5a103aa85d7d7039b8af78b01ffd09b814f000601b2019adeab26ddcde5179ec8a30c968dbd0f000501b201a8f885018dd2d70188d68b6ebbdd24e99f22e6c9168bf90eb28907aed303acbd02818b7fa33d9b22db210c9f2c001a01b201a401000602e101a32bfb09860a94c0fcb7ef07b9daa886eb03b1c0a9bda502848cffa4e301889f9880fd3df6f3d1f325949297c50cb1b0dd970a81b2d5f109d4b3df9d03ab90f1fb039c919fdf0280a3ddfd4b000601af01b6c9ff26eaa1d117a694970c9a8ac90f000501af01aa82f1018e80fb018982df6edfe924f5a322e6c91693950eb28907b18703adc90281df7fa33daf22db210ca32c001a01af019f010100000d9702000cab2c83098607bec7f9e8b303b3daf1c6dd0285b6c490eb0188f7ff8ef53e9fa2c0fb25acaea6fd0cb9ba8cff0a87f5f3c909dad9d39503ada7a6c3039e9df1870281cae3f54f000501ac0155eea1a72783c9a917b5abff0ca284e110000501ac01ac98c9018eddc30189dc876fa881258dab22e6c916a1cd0a8fa306faf503afe120000601ac01d722db200cab06001a01ac0196010006049201af2c87098607c0fee2d99703b4e895cbb902868ba6c6ef0189a4b2d5f13eb3b9f8bf25b8bcaed90cbdbee4f30a8b97c2b509ddeccd9103aeb2c0e7039fa499db02829ea6f145000601b3018a8cfb27909d9517bcf7f30ca681ed0f000501b301ada3b5018f8be7018a88db6fcc8d2599af22e6c916a8e90a92c706faf503b0ed20000501b3013deb22db200caf07001a01b30191010103000601b3010d8302000cbd2c95098607c9bed1e3f503b8d6d3dbfb0288b3ff83fd018abfe78ea33efa8bfaed25e2edc9db0ccbcf98c90a96cd96af09e8eef88303b299dce503a2faa8810284c2d1a34a000501b30156ebc5e127bcc2cf17d7c1c90cb3f7d710000501b301b189af0190ade5018ba58170cab725c3bd22e6c916c28b0a9e8506faf503b4d720000601b301b122db200cbd06001901b3010d8201020000010700810cff02000cc12c99098607cbf5bad4d903b9e3f7e0d7028988e1ba81018aec9ad59f3f8ea3b2b125eefbd1b70ccfd3f0bd0a99eee59b09ec81f1ff03b3a4f78903a480d0d5028596949f54000601a60187b1b527c996bb17df8dbd0cb7f4e30f000501a601b2949b0190dc89018bd1d570eec325cfc122e6c916c9a70aa1a906faf503b5e320000601a601c522db200cc106001a01a601fe01020000000cc72c9f098603bbb7ede7e1028a87f58b87018baee7ffd93facc6c5d7268190dd810cd5daf4ab0a9ee19bbd09f0dea8f903b4f5debf03a5ca8dd3028693b8d946000601a601b192f327dc949d17eabfab0cbdf0b50f000501a601b3e4bd0191a1bf018c94d371a4d525e1c722e6c916d4910aa69f1a000501a601b501000601a601e322db1f0cc706001a01a601f701000601a601c92ca1098603bbfebfea8f028ab2a6a689018bc581e3973fb6d2a1b9268797e0ef0cd7dda0a50aa0b282f309f2a7e5f703b5bbabd103a68da1fd0286bd9a973f000601a601bf88dd27e2be9317eea5a50cbfeefb0f000501a601b4a9f30191b8d1018caafd71b6db25e7c922e6c916d7df0aa7f106faf503b7fb20000501a6013eed22db1f0cc907001a01a601f501000601a601cd2ca5098603bd8be3eeeb028b8788dc8d018bf1b5aa933fcae9d8fd2693a5e8cb0cdbe1f8990aa3d3d1df09f5badff303b6c6c5f503a793cad1028790dd933f000501a00157daf4b127ef91ff17f5f1990cc3ec8710000501a001b5b4df0191e6f5018cd7d171dae725f3cd22e6c916defb0aab9506faf503b98720000601a0018122db1f0ccd06001a01a001f101000601a001d32cab0986028c869cad93018cb482d4cd3fe98ceca326a5baf4950ce1e8fc870aa8c6888109fa9796ed03b897adab03a8dd87cf02888e81cd39000601a00184d5ef28828fe11881a3870cc9e7d90f000601a00185810192acab018d9acf7290f92685d322e6c916e9e50ab08b06faf503bad91f000601a0019f22db1e0cd306001a01a001eb01000501a0010cd52cad0986028cb0cdc895018cca9cb88b3ff398c88526abc1f8830ce3eba8810aaa96efb709fbe0d3eb03b8dcfabd03a9a09bf90288b7e38b01a6c1aa915892cbd92888b9d7188589810ccbe69f078899eb03b7cab70192c3bd018db0f972a2ff268bd522e6c916edb30ab1dd06faf503bb9f01f2fd7fa33fa922db1e0cd50bc90b950983038101e701a5694d372321150f0b07050301130ce90101019d003f0101000100
      (by decide) ⟨761, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1429component_01Block33 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1429,1,true⟩,⟨1481,2,true⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 134 0xded0200050601dd0100050601d30100050601c30100050601bb0100050601b70100052001af020a090401010118092711050117270602030112050200000da51b00050601a1010005060197010005060193020100000d830700050601ff0100050601f90100050601f70100050601f30100050601ed020100000ceb02010900450101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1429component_01Block34 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1429,2,true⟩,⟨1481,1,true⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 138 0xded0200050601dd0100050601d30100050601c30100050601bb0100050601b70100052401af021305211113050b02040202031701130203090805010216050200000da51f00050601a1010005060197010005060193020100000d830700050601ff0100050601f90100050601f70100050601f30100050601ed020100000ceb02010900450101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1429component_01Block35 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1429,1,false⟩,⟨1481,1,false⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1429component_01Block32 (.cons fangEightIntervalAt1429component_01Block33 (.cons fangEightIntervalAt1429component_01Block34 (.nil))))
      14 1157 0xe95021a0119181211020201010d0005430119060b040c07070101180a002c42010e9502782a0618110201010101011613070d01070412050200000e8f1c000506018d020100000e87020100000dfd020e001309990114321a13050e0a1401030c0107030101100000001c02010202163003080c0201012c0202100302041429000a08de010bcb2ba30986158cecee80f909cbd4b280b70784a4a4d5d303999c90d5bd01f5c48a808b0180cea9e7d53abaf08c9b2389dceddd0bd8c9cf9f09b9cf8fa9098f92e3f503939aafe3038586a1a701f1f69cd56dfbc79b50d289c724d3ed8915ff8e9f0bc2cac1059ea1ef039294a9018686e30181aca768c5e122eccb22e6c914f4ad09c0c306fc8f0395c101f3a77ae739f721bf220bcb0197001a01b7019301000507a0010bcf2ba70986159491a8d3a509cefc9e8ecb0786db8dc6b7039aa9b4da9901f698ecb68f0180faddaed13acf87c3df2395eaf5b90bdccea79309bcf0de950992a5ddf10394a5ca8703868cc9fb01f2c9dfd16ea1c2df50edf59b24e0c0f51686da930bc6c7cd05a089a303939f950186b5870181d8fb68e9ed22f8cf22e6c914fbc909c3e706fec30396cd01f3fb7ae73a8b21bf220bcf0197001a01ba018d010100000e8b02000bd12ba909861597e3c5fcbb09d0d09495d50787f6c1fee9039af086dcc701f6c39dd191018190f7928f3ad9939fc1239bf1f9a70bded0d38d09bec1c5cb0993ef9aef0394eb97990386cfdea501f2f3c18f6eb4c0c150fbeb8524e6eaeb168ac08d0bc8c69305a0fcfd0393e4cb0186cc990181efa568fbf322fed122e6c914ff9709c5b906ffdd03979301f4a57ae73a9521bf220bd101a0001a01ba018a010200000e8502000bd52bad0986159f8880cee709d3f880a3e9078aadaaefcd039bfdaae1a301f7988087950181bdaad98b3aedaad78523a88081830be2d5ab8109c1e394b709978294eb0395f6b1bd0387d686f901f3c7848b6edabc855197d6d924f3bed716928c810bccc39f05a2e4b10394efb70186fabd01829bf9699fff238ad522e6c91586b309c8dd07829103989f01f4f97ae73aa921bf220bd501a0001901be010e8401020000010700810dfd02000bdb2bb3098615a9fed8caa909d8f3e2b987078dffc898e3039dd1a0e8ad01f89793d89b0181fff883c53b8bcdeaab23ba958ccd0be8dcaeef09c6d5cad9099bdecbe50397c798f303899fc3f701f4c4a8c56f93b5ab51c1b8972586bcb9169dbdef0bd2bef105a5bfbf0396bfd90187bff30182def769d691239cdb22e6c915919d09cdd30785df0399f101f5f77ae73ac721bf220bdb01a5001a01b701fc01020000000be72bbf098615bfec88c1ad09e2eba6e3c30795a482eb8f03a0f98cf6c101fa95bafaa701838592d8b93bc89490f723debfa3e10bf4eab6cb09d0bab79d09a597b9d9039ae8e7df038cb2bdf301f6bef1b97085a7f75294fb9325acb7fd16b4a1cb0bdeb69505aaf5db0399e09d0188cadf0183e4f36ac2b523c0e722e6c915a6f109d7bf078cfb039d9501f7f37ae73b8321bf220be70bc90b950983038101e701a5694d372321150f0b07050301130deb010101ba001b0101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1429component_01Block36 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1429,1,true⟩,⟨1471,1,true⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      28 2314 0xdc302000c912bdf098609fcf6c5f1d307a8b4e6b9df03a9d297a5f101ffb1a7c9f70185e2fcace93ce795cec724bdf3af910c94d18fdb09ea94cd8d09c69ebaaf03a3b1c4af0397b4e8e501fbd0f5e950000501e20153f0a7a3269091ed16f08adb0bfde18510000501e201a2a68d018bb7af0187b9e56dbdb324bf9122c8bf15f2d70eb28907a69d03a8d301fee57eb53cd522bd210c912c001a01e201c201020000040602020203170a0c03150102541f023e0e120000001604011e0f2506030202191810060201102c000b04ef01972be509860a81ee82c9a507ac83f0e8f903aba4d698b70280afcda8a10186a5908eff3d859eccd124cff8e1970c9ad2f5dd09ef82e5fb09cafaf1a903a580f7a90398fea5e301fccdadff4b000601b20199e4d526a2ff9b16fbb2dd0c83d7c30f000501b201a3f4fb018bfca90187fce36df3c524d19722c8bf15fdc10eb28907a9eb03aaa501ffe37eb53cf322bd210c972c001a01b201bb0100060d83019f2bed09860a88b7fe93bd07b0eda9a7f103adbdaa86bf0281d7ffd0d90186fdaabcc73dadaaca8924e7fff99f0ca2d5a8b509f5c0b1e309d1a0e5a103a795bba1039b8af78b01fdf3a3c74b000601d301d18bed26bc9183178abdb50c8bcaeb0f000501d301a688e3018cd8a10188d68b6ebbdd24e99f22c8bf168bf90a85b706f4f303acbd20000601d3019b22bd210c9f06001a01d301b101010000180101170b0e091803030301020101012b110a010101161c000701eb010dad02000ca32bf109860a8bdcfbf8c907b3a285c7ad03aec9d3fdc30282ac98e4f50187a9b7d3ab3dc1b0c8e524f483c5a30ca6d6c1e109f8df97d709d4b3df9d03a89fdd9d039c919fdf01fec69eab50000501ea0154ecdfb926c8d9f7179282e10c8fc4bf10000501ea01a792d7018d869d018982df6edfe924f5a322c8bf1693950a88db06f4f303adc920000601ea01af22bd210ca306001a01ea01ac0102000023140511072904030e2001030a0504010102120000001303030217010604260a06010201023206060701010101021834000a0db3010cab2bf909860a92a6f7c2e107b88bbe86a503b0e2a7ebcb0283d4cb8dad018881d280f33de9bcc69d258c8addab0caed8f4b909ff9ce3bf09dad9d39503aab4a195039e9df18701ffec93f34c000601af01a486d126e1ebdf17a18db90c97b7e70f000501af01a9a6bf018de2950189dc876fa881258dab22c8bf16a1cd0a8fa306f4f303afe120000601af01d722bd210cab06001a01af01a301000502db019f02000caf2bfd098607bac09aa5e103b1eed1e2cf0284a8e4a1c90188addf97d73dfdc2c4f925988ea9af0cb2da8de50a82bbc9b309ddeccd9103abbec391039fa499db0280bf8ed749000501ac0155bfda9d26eeb4d317a8d2e50c9bb1bb10000501ac01aab0b3018e9091018a88db6fcc8d2599af22c8bf16a8e90a92c706f4f303b0ed20000501ac013deb22bd200caf07001a01ac019e01020000000cbd2c8b098607c2f8dd93f303b5d9e4c39d0286cfbca8ab0189c88da7b53ec3d7c0bb25c29af3bd0cc0dea6bf0a8de7ae8909e8eef88303afa2ba8303a2faa8810282e1bcb54c000601af01a0bee7279ab3e917c385bf0ca99ba10f000501af01ae9389018fb183018ba58170cab725c3bd22c8bf16c28b0a9e8506f4f303b4d720000601af01b122bd200cbd06001a01af018f010100000d8b02000cc12c8f098607c5adb9b3af03b6e68ebaa10287a3d5bcc70189f49abe993ed7ddbf9725ce9ebfc10cc4dfbfeb0a918693fd09ec81f1ff03b0acdbff03a480d0d50283b4b7994f000601b301bc92b327a6fcdd17cacaeb0cad94f50f000501b301af9cfd018fdeff018bd1d570eec325cfc122c8bf16c9a70aa1a906f4f303b5e320000601b301c522bd200cc106001a01b3018a01000901b3018502000cc72c95098607c8fcc3e2c903b8b8cdace70288a1fb9af1018ab6aea0af3ef5e6bda125e0a3f1c70ccae1a5ed0a95f4aceb09f0dea8f903b1fc8ef903a5ca8dd30284b0efaf49000601ad01e5cfe527b9ea8b17d5f2ed0cb38bb30f000501ad01b0ebeb0190a3f9018c94d371a4d525e1c722c8bf16d4910aa69f1a000501ad01b501000601ad01e322bd200cc706001a01ad018401000801ad010d8302000cc92c97098603b8fee2a8a90288cc87e4ff018accb4ebe13effe9bccf25e6a5d7c90ccce1f2c30a97c3dfe509f2a7e5f703b2c19ff703a68da1fd0284daace144000501aa0156f3b9cb27c08ec517d9d5c30cb5889d10000501aa01b1b0e50190baf7018caafd71b6db25e7c922c8bf16d7df0aa7f106f4f303b7fb20000501aa013eed22bd1f0cc907001901aa010d820102000001070081000ccd2c9b098603ba8b8c9fad0289a0a0f99b018af8c282c53f93efbbab25f2a9a3cd0cd0e38bef0a9ae2c5d909f5badff303b3cbc1f303a793cad10285ada7c54b000601a6018f8d9727ccd7b917e19aef0cb981f10f000501a601b2bad90190e8f3018cd7d171dae725f3cd22c8bf16defb0aab9506f4f303b98720000601a6018122bd1f0ccd06001a01a601fd01000601a601d32ca1098603bbddcb91f3028a9ec6d7c5018bbad5e4db3fb1f8b9b52684aed5d30cd6e4f1f10a9fd0dec709fa9796ed03b59af4ed03a8dd87cf0286a9dfdb3f000601a001b8cac927dfc4e717ecc2f10cbef8af0f000601a00189c70191aded018d9acf7290f92685d322c8bf16e9e50ab08b06f4f303bad91f000601a0019f22bd1f0cd306001a01a001f701000601a001d52ca30986028ac8d3a1d3018bd0dcb08d3fbbfbb8e3268ab0bbd50cd8e5bec70aa1a091c109fbe0d3eb03b5e085eb03a9a09bf90286d39d8d39000601a001c6b4af27e5e9a117f0a5c70cc0f5990f000501a001b4cec10191c4eb018db0f972a2ff268bd522c8bf16edb30ab1dd06f4f303bb9f20000601a001a922bd1e0cd506001a01a001f501000501a0010cdb2ca90986028bc6f8fffd018c92f092a33fda84b6ed269cb5eddb0cdee7a4c90aa68eaaaf0a80bd8ae503b7afb8e503aae9d8f70287cfd5a301a5b1b5b757eff1e127f8d6cf17fbcdc90cc6ebd707828cad03b69daf019289e5018df3f772d991269ddb22c8bf16f89d0ab6d306f4f303bcf101f1ab7eb53fc722bd1e0cdb0bbf0b950983038101e701a5694d372321150f0b07050301130cef0101019d00350101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1429component_01Block37 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1429,1,true⟩,⟨1471,2,true⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 196 0xdeb0200052101e10212070f06330c050302011306180c0c0110050ddf1600054f01d10100050601c90100050601c50100052201bd021506026006011712020202070302040202020103141700053901b30100053901af020101020227091614061816031105020110050dad020300000da50248092004010208190804030c0109010210050200000da134000506019101000506018d010005060185020100000d830700050601ff0100050601f90100050601f7020100000cf102010900450101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1429component_01Block38 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1429,1,true⟩,⟨1471,1,true⟩],1473,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1429component_01Block36 (.nil))
      22 1926 0x1070081000bc92b97098614f6ffbe89f509c1dcedd5fb06fcffea83a70395f4a4c7a901f3c5e2ddff7fc98f92e139fea9e5cf22e5b2d6c90bccbbc7c309afeaa2e5098dc9a6f7038ff8e0f70384c38cfd01effbd3e16d89d4cf4ffec6cb24adf1c515e8aac30bb6d39d0598ebd3038ef3e50184fbf7018195fd68b3db22e6c922c8bf14f0df09bef106faf50394fb01f2fd7ae739ed21bf220bc9019b001a01b901a5010100000ea302000bcb2b99098614facec8b98f09c3afacc8c106fe9a9893850396bab9c2eb01f3efefa88d7fdf95de933a88ace4fd22ebb4bccb0bcebc949909b1b9d5df098f92e3f50390bdf1f5038586a1a701f0a591936d9cc1fd508cb0b124b495ff15ec8d990bb8d0870599dec9038fb8df018592f50181aca768c5e122eccb22c8bf14f4ad09c0c306fc8f0395c101f3a77ae739f721bf220bcb019f001a01ba01a2010200000e9d02000bcf2b9d09861581ecdd97c309c6d4aaadcd0780cef4b2c10397c6e3b9ef01f4c488bca901808ba2f4f73a9cb2e3d922f7b888cf0bd2bdadc509b4d8bbd30992a5ddf10391c893f103868cc9fb01f0f88bf76dc29cd950a883fd24c0def315f3d2c50bbcc9db059bc4b50390c2d30185c0f10181d8fb68e9ed22f8cf22c8bf14fbc909c3e706fec30396cd01f3fb7ae73a8b21bf220bcf01a0001a01b7019c010006069b01d12b9f09861585bbe7c6dd09c8a6e9a0930781e9a2c29f03988cf8b5b101f4ee9586b70180a1a9c0a93aa6b5e38722fdb9eed10bd4bdfa9b09b6a7eecd0993ef9aef03928da4ef0386cfdea501f1a1c9a96dd58a8750b5ede324c783ad15f7b59b0bbec6c5059cb7ab039187cd0185d7ef0181efa568fbf322fed122c8bf14ff9709c5b906ffdd03979301f4a57ae73a9521bf220bd10196001a01ef0199010100001404012f011701100701180f040e04010104050114000000150101010315182d02011816040a052c0005010101021603000a0aa8010bd52ba30986158cd9fca59109cbcbe7859f07849dfee1db039999a2acb501f5c2ae9ad30180cdb6d78d3ababbe1e32389bdbad50bd8bf93c709b9c6d4c109978294eb039397c6eb0387d686f901f1f4c48d6dfae4e350d1c1af24d3cca115fefac70bc2c099059e9d97039291c1018685eb01829bf9699fff238ad522c8bf1586b309c8dd07829103989f01f4f97ae73aa921bf220bd50197001a01b7019301000507b8010bdb2ba909861597c79bb2df09d0c3a3dcf10787ed8990f5039aebe19efb01f6c0d3f8fd01818fcab9a33ad8c4dfed239bc2ecdb0bdec0f9c909beb4edaf099bdecbe50394e6f9e503899fc3f701f2f0fca36eb3aced50fafee124e6b9cf168aa2c90bc8b6d705a0f5f90393e0af0186cae50182def769d691239cdb22c8bf15919d09cdd30785df0399f101f5f77ae73ac721bf220bdb0197001901be010e8b01010000010700810dfb02000be72bb5098615ada1d9cdfb09dab29d8c95078f8b9defa9039e90df848701f8bd9fb5d1018293f1fdcf3b94d6dc8123bfcdd0e70beac4c5cd09c8919f8b09a597b9d9039885dfd9038cb2bdf301f4e9eccf6fa4bd8151cdf9c5258c94ab16a0f2cd0bd4a3d305a6a7bd0396fe8b0187d4d90183e4f36ac2b523c0e722c8bf15a6f109d7bf078cfb039d9501f7f37eb53b8321bf220be701a5001a01b801fa010005038b010bf32bc1098615c2fc97e99709e4a196bbb90796a9b2cddd03a1b5dce99301fab9eaf2a501839899c1fb3bd0e8d89523e3d8b4f30bf6c891d109d1edd0e709aed0a7cd039ba4c5cd038fc5b7ef01f6e2dcfb52000601d301a0f4a925b1ef8716b7c2d10be090cf0f000501d3019a9be70188decd0184eaef6baed923e4f322c8bf15bcc509e1ab07949703a0b901f9ef7eb53bbf21bf220bf32c001a01d301e9010100001a07180f0c180b0604330b06020101041016000704aa010ddf02000bfb2bc9098615d1b8c1a5ff09eaeb9285d1079b92eb8cd503a3ceb0d79b01fbe29d9add0183f0b3efc33bf8f4d5cd23fbdfccfb0bfecac4a909d8ab9ccf09b4f69bc5039db989c50391d2899701f888d2c356000501b80152d89bc125cb80ef16c6cda90be883f710000501b8019cafcf0189bac50185c4976bf6f123fcfb22c8bf15cafd0eb2890798ff03a2d101fb977eb53be722bd220bfb2c001a01b801de01020000000c872bd5098615e792ffc19b09f4da8bb4f507a2b0ffeb8903a6f3aebca701fddee8d7b10184f4dbb3ef3cb586d1e1249feab1870c8ace90ad09e287ceab09beaf89b903a0d7efb90394e5839301fa81c2ef58000601b201ab96a525f0dbcb16dd9dad0bf3f0f30f000501b2019fcdab018ac4b90186ca936ce39524a18722c8bf15e0d10eb28907a09b03a5f501fd937eb53ca322bd220c872c001a01b201cf01000501b2010c8d2bdb098609f9d1c88cc707a6808a9aa303a8c5edaeed01fedd8eb5db0185b6ef96853cd38fcfeb24b1efe38d0c90cff6af09e6f5e79909c38bc0b303a2a7a2b30396aec09101fafdfb8501a5b1b5b753d4d3d72683c8f916e8c5af0bf9e7b107828cad03a19c99018b89b301878d916d99a724b38d22c8bf15ebbb0eb28907a3e903a7c701fe917eb53cc122bd210c8d0bbf0b950983038101e701a5694d372321150f0b07050301130dc7010101af00290101000100
      (by decide) ⟨736, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1429component_01Block39 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1429,2,true⟩,⟨1471,1,true⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 200 0xdeb0200052101e1021501010215410204072f0e020202020410050ddf1600055301d10100050601c90100050601c50100052001bd020e072525011001030201250a0101020f071300074101b30100054101af0241071503180f140900050101020118040d050101180116050dad020300000da5020230230204040318060906020a070601010112050200000da12e000506019101000506018d010005060185020100000d830700050601ff0100050601f90100050601f7020100000cf102010900450101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1429component_01Block40 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1429,1,false⟩],1473,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1429component_01Block35 (.cons fangEightIntervalAt1429component_01Block31 (.cons fangEightIntervalAt1429component_01Block27 (.cons fangEightIntervalAt1429component_01Block23 (.cons fangEightIntervalAt1429component_01Block20 (.cons fangEightIntervalAt1429component_01Block21 (.cons fangEightIntervalAt1429component_01Block22 (.nil))))))))
      23 987 0x92501070404035f085801150328390c0d00082f0108028001fb020100000df3021701010112061105022106020403182308020101010116050df102030025000b06aa01d52bb5098615ade08489df09dacec7d5f1078fa081adf5039e9a97f1fb01f8c2f4ddfd018296edf4a33b9683b4ed23c0b59fdb0beae78ac909c8ad94af09978294eb03988f86e50387d686f901f4efb7a36fa781ed51cfe7e1258d80cf16a1b3c90bd4c5d705a6b6f9039787af0187d7e501829bf9699fff238ad522fed11586b309c8dd07829103989f01f4f97ae73aa921bf220bd50196001a01d401f9010100001303010101182613060405240304051104041218000704d7010df102000bdb2bbb098615b8dea390b109dfcde1b5ff0792f4e185bb039fefa0bcd501f9c2e0a4b30182d9e9a5ad3bb4bbbfc323d2d6f2f50bf0f2a6a709cda2fbe1099bdecbe50399e0fecb03899fc3f701f5edb2ad6fe0a2c351f9e68f25a08bc116aceda70bdac5b905a993f70398d8e101889dcb0182def769d691239cdb22fed115919d09cdd30785df0399f101f5f77ae73ac721bf220bdb019b001a01ba01f001000501ba01e102000be72bc7098615cedae19dd509e9cc94f69b079a9ea0b4c703a399b1d28901fbc2b7b19f0183dfe087c13bf1abd4ef23f79a99a90bfd88dde309d78ecac509a597b9d9039d84ee97038cb2bdf301f7e9a8c170d2e3ef52cde2eb25c6a1a516c3e0e30be6c4fd05aecdf3039bfbc50189a9970183e4f36ac2b523c0e722fed115a6f109d7bf078cfb039d9501f7f37ae73b8321bf220be7019a001a01bb01e0010200000dd102000bf32bd3098615e4d79faaf909f3cac8b6b707a1c7dfe3d303a6c3c2e7bd01fdc28ebe8b0184e5d6e9d53cae9bea9b249bddbfdd0c899f959f09e0fa99a909aed0a7cd03a0a8dde3038fc5b7ef01f9e59ed55b000601e201a1dfc725ecb78916dad49f0bf2c4c10f000501e2019f9ea9018ab4e30184eaef6baed923e4f322fed115bcc509e1ab07949703a0b901f9ef7ae73bbf21bf220bf32c001a01e201d0010200000a0f15450618060d050d060401010e0000002232210b02240b020508030602020e26000a01bf010bfb2bdb098615f3aa9e899109fa9eeae19f07a6b8dfaddb03a8dfcea0b501feecc8c6d30185befbab8d3cd6e6cde324b48aaed50c91ae8fc709e7c1f8c109b4f69bc503a2c0d2eb0391d2899701fb8d988d01a7b4bad953d9ddaf2685f0a116e9f6c70bfac499078d8b8303a1b5c1018b91eb0185c4976bf6f123fcfb22fed115cafd0eb2890798ff03a2d101fb977ffb3be721bf220bfb0bd10b950983038101e701a5694d372321150f0b07050301130dc5010101b500250101000100
      (by decide) ⟨736, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1429component_01Block41 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1429,1,true⟩,⟨1459,1,true⟩],1549,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 2474 0x20117012d031104020112010511020203191213000812b901d902000c8d2bcf098615db92b69ad509ef9fd2e99b079eb0e7b3c703a58ac6a38901fcd390c89f0184abc5d0c13c93e5bbef248bf08aa90c83fad8e309dcd7b7c509c38bc0b3039ef2bd970396aec09101f8f7f1c155000501da0152fda5eb25dbeea516d0dbe30beda9fd10000501da019de8c50189f89701878d916d99a724b38d22a4b315ebbb0eb28907a3e903a7c701fe917db13cc12299220c8d2c001a01da01d80102000002160329071d2a0810020a0000000d0302022f01012a02010101140203311024000a13b3010c912bd3098609f2c19983b707a0e381a4d303a695ddd6bd01fda6d1e78b0184d7a4e0d53ca7d6c39b2497e78edd0c87f7da9f09dff2eca909c69ebaaf039ffbcee30397b4e8e501f9ca95d54c000601b90198dcc725e8aa8916d8999f0bf19fc10f000501b9019ef1a9018aa5e30187b9e56dbdb324bf9122a4b315f2d70eb28907a69d03a8d301fee57db13cd52299210c912c001a01b901d3010103000610cd010dcd02000c972bd9098609f7b3c2aae107a4aea88ea503a7e6c0e3cb01fea3f3d5ad018598f3b8f33cc5c08e9d24a9d9d5ab0c8df39cb909e4dbfbbf09cafaf1a903a1c9a9950398fea5e301fac5cbf350000601b501c1eed125fb83df16e3b5b90bf78fe70f000501b501a0bebf018aea950187fce36df3c524d19722a4b315fdc109feef06edd703aaa520000501b5013cf32299210c9707001a01b501cc01000508a601c302000c9f2be1098609fdf6cedf9907a992dbf0bd03a9fcefcab301ffcaf693850185f0b1d99b3ceda29cf524c1c7de930c95ed9fb109eb92e58709d1a0e5a103a3dbccad039b8af78b01fbea949b4f000501b20153f8dc892693fba716f2b0b10bfefaef10000501b201a2d087018bc5ad0188d68b6ebbdd24e99f22a4b3168bf90a85b706edd703acbd20000601b2019b2299210c9f06001a01b201c201000608a001a32be509860a819894f9b507abc4f5e1c903ab8886fde702809eb7b1f101869c90e9af3d8193a4a124cdbee2c70c99eaa0ed09eeae99eb09d4b3df9d03a4e4ddf9039c919fdf01fcbcb8af4b000601b2019492e526a0b78b16f9eded0c82f0b30f000501b201a3d8eb018bf2f9018982df6edfe924f5a322a4b31693950a88db06edd703adc920000601b201af2299210ca306001a01b201bd01000601b201ab2bed09860a87dba1aded07b0a9a9c3e103ad9eb5e4cf0281c5b9efc90186f3cf89d73da8f5b2f924e5acebaf0ca1e4a3e509f4e583b309dad9d39503a6f78191039e9df18701fde180d74b000601b201cb809d26b9aed31788e8e50c8adbbb0f000501b201a5eab3018cce910189dc876fa881258dab22a4b316a1cd0a8fa306edd703afe120000601b201d72299210cab06001a01b201b301000601b201af2bf109860a8afce7c88907b2dbc3b4ed03aea9cd9883028298fb8eb501879fae99eb3dbce6baa524f1a3efe30ca5e1a5a109f880b89709ddeccd9103a88092dd039fa499db01feb3a4eb4b000501ac0154e6b6f926c5eab71790a6a10c8ed0ff10000501ac01a6f397018cfbdd018a88db6fcc8d2599af22a4b316a8e90a92c706edd703b0ed20000501ac013deb2299210caf07001a01ac01af01000605b601bd2bff098607bb8b9e80d703b290df8bf90284bd9fbaaf0188b8bb92b13e82b293ff259b84bf990cb3d6eab30a83a0b0f509e8eef88303abe090a703a2faa8810280d3a3b145000601af01c6b6bb26f1bbd517aabdb30c9cacad0f000501af01aad1f5018e9ba7018ba58170cab725c3bd22a4b316c28b0a9e8506edd703b4d720000601af01b12299200cbd06001a01af019f010100000d9b02000cc12c83098607bdbdb7f1e303b39bf6bfad028590e0d99b0188e49aa2c53e96a39bab25a6fbc3cd0cb7d3ebef0a86bbe5d909ec81f1ff03ace9a1f303a480d0d50281a5c7c54f000501af0155e1ed9726fdf7b917b1faef0ca0a1f110000501af01abdad9018ec8f3018bd1d570eec325cfc122a4b316c9a70aa1a906edd703b5e320000601af01c52299200cc106001a01af019a010200000d9502000cc72c89098607c188dedbb503b4ecd9ccbb02868e82c7bd0189a5e8fae33eb48ce6ad25b8ee8a9b0cbdcfae890a8ba4f4ef09f0dea8f903aeb6fca503a5ca8dd30282a0fde34f000601ac018affa12790d18f17bd97890ca692970f000601ac01a7ef018f8da5018c94d371a4d525e1c722a4b316d4910aa69f19000501ac01b501000601ac01e32299200cc706001a01ac019401000506ec010cc92c8b098607c2a1ebd3fb03b5b2a5a6950286b7e396f30189bbd8c2ed3ebe85aa8325bee9ccb50cbfcdeee70a8cf2cfa109f2a7e5f703aefbc58b03a68da1fd0282ca8fed46000601ac0198dacf2796ef8117c0f5e70ca88cf90f000501ac01adeca1018fa48b018caafd71b6db25e7c922a4b316d7df0aa7f106edd703b7fb20000501ac013eed2299200cc907001a01ac019101000601ac01cd2c8f098607c4d485c58703b6bdbcd9c902878ba4b5df0189e7b7d3813ed1f6b1af25cae0d0e90cc3caf0a30a908e848509f5badff303b084d6d703a793cad102839cb48145000601a601b491ab27a3aae517c8b3a30cac82bd0f000501a601aef585018fd1d7018cd7d171dae725f3cd22a4b316defb0aab9506edd703b98720000601a601812299200ccd06001a01a6018d01010000000cd32c95098603b88e9fe6d7028888c6a481018aa986ab9f3eefdffcb125dcd397b70cc9c6b2bd0a94f7939b09fa9796ed03b1d2b18903a8dd87cf028497ea9f46000601c101dda3b527b684bb17d3cfbd0cb1f2e30f000501c101b0c29b01909689018d9acf7290f92685d322a4b316e9e50ab08b06edd703bad920000601c1019f22991f0cd306001a01c10187010100000b0a020118182e01190f04050c0304061016000702db010d8502000cd52c97098603b8d3ebc0b10288b2a6f3b7018abef5f3a93ef9d8c08725e2ced9d10ccbc4f39b0a96c4edcd09fbe0d3eb03b296f9ef03a9a09bf90284c0fca944000501ad0156eafee327bca2ad17d7ae9b0cb3edc510000501ad01b186cd0190acef018db0f972a2ff268bd522a4b316edb30ab1dd06edd703bb9f20000601ad01a922991f0cd506001901ad010d8401020000010700810cff02000cdb2c9d098603baa4cecdbf0289afc8e1d9018b80c4cbc73f97c28b8925f4c1a09f0cd1c0b5b50a9badfce30a80bd8ae503b3e4d4a103aae9d8f70285bcb2c701a484dccb579490ed27cefc8317e2cab50cb9ddeb06fae2c903b2d3e30190f1a1018df3f772d991269ddb22a4b316f89d0ab6d306edd703bcf101efaf7db13fc722991f0cdb0bb30b950983038101e701a5694d372321150f0b07050301130cfe010201b100370101000100
      (by decide) ⟨774, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1429component_01Block42 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1429,1,true⟩,⟨1459,2,true⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 204 0xdfd02030203030700054a01170213050e063447011831140c00054701f10100050601e10100054101db021f02010c1c0a180902040202021b170a03050501010116050dd9020300000dd502011701390602030101010f0702121408020212050200000dcd3c00050601c30100050601bf0100050601b50100050601b10100050601a101000506019d01000506019501000506019301000506018f010005060189020100000d87021f1502190e05020201161a0b0701020410050d85020300000cff02012400450101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1429component_01Block43 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1429,1,true⟩,⟨1459,1,true⟩],1461,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1429component_01Block41 (.nil))
      22 1912 0xec902000bbf2b81098614cf99cc82d709afd1b9e9f906efddeed69d038ff0bdf8d301eff6d8aee57dd6c6d5bb399088ecd522a39ef4b30bb6b4fc91099e80f2a70985d9f681038a80a68d0381f3a7ab01ecb3b0bb6bbaa1d54ee6bae923e8e0c715beed910ba0f68f058efbc10388fda70182ff8d0180a6ab67d9bd22c8bf22a4b314ded909b6d706f4f303929d01f1ab7ae739bb21bf220bbf019a001a01b901c8010200000eb902000bc92b8b098614e1928e92f109b7e5a9abbf06f5dbafb0fb0392ccb8b99501f1c7bbbbf37ec3f4bded39c1e3bf8322c188bfb50bc0adbfe709a685b6a1098dc9a6f7038cd7928b0384c38cfd01ee818aed6c97e2834fab83cf2487f68115d1c6e70baadbf90593b5b7038bd3a10183f18b018195fd68b3db22e6c922a4b314f0df09bef106faf50394fb01f2fd7db139ed21bf220bc9019f001a01ba01b801000804a901000bcb2b8d098614e4ddb4fcc309b9b68cb8cd06f6f4bca9c10393928492ef01f1f19c8ba97ed9e485f739cbdc82d922c78481cf0bc2ac80c509a7d390d3098f92e3f5038d9bdaf1038586a1a701eeaa9cf76caabbd94fb8defd248e93f315d5a5c50bacd6db0594a7b5038c97d3018487f10181aca768c5e122eccb22a4b314f4ad09c0c306fc8f0395c101f3a77db139f721bf220bcb0197001a01b601b501010000000bcf2b91098614ebf482cfe709bcd7d2d2e906f9a6d69acd03949d9bc6a301f2c4ddaa957f85c3968b39dfcd8a8522d2fb86830bc6a9828109aaeec5b70992a5ddf1038ea4ecbd03868cc9fb01eefcc18b6ccfef854fd495d9249acfd715dce3810bb0cc9f05968bb1038da0b70184b5bd0181d8fb68e9ed22f8cf22a4b314fbc909c3e706fec30396cd01f3fb7db13a8b21bf220bcf019c001a01b901af01000504ad01ad02000bd12b93098614efbfa9b9b909bea8b5dff706fabfe393930394e2e79ffd01f2eebdf9cb7f9bb2de9539e9c5cddb22d8f6c89d0bc8a7c2df09acbc9fe90993ef9aef038ee9b5a30386cfdea501efa5d3956ce2c8db4fe1f18724a0edc915e0c1df0bb2c7810596fdaf038de4e90184cca30181efa568fbf322fed122a4b314ff9709c5b906ffdd03979301f4a57db13a9521bf220bd10199001a01bd01ac0102030006069b010ea702000bd52b97098614f6d5f78cdd09c1c9fbfa9306fcf1fd849f0395edfed3b101f3c1ff98b77fc791eea939fdb6d58722e4edccd10bcca4c49b09afd7d4cd09978294eb038ff2c6ef0387d686f901eff7f7a96d87fc874ffda7e324ada9ad15e7ff9b0bb6bcc50598e1ab038eedcd0184f9ef01829bf9699fff238ad522a4b31586b309c8dd07829103989f01f4f97db13aa921bf220bd5019a001a01b701a601000507d8010bdb2b9d09861581b7ebc9d309c6bca5a1bd0780bda3edf10397bee1e0bf01f4bfa186d9018088e0c6c73a9ba0a08922f6e0939f0bd2a086b509b4c0e3e3099bdecbe50391c0a1a103899fc3f701f0f3adc76dc0898950a6b9ed24c0838315f39bb50bbcaceb059bb7a50390bae30185bea10182def769d691239cdb22a4b315919d09cdd30785df0399f101f5f77db13ac721bf220bdb0197001a01bb019d010100000e8d02000be72ba909861596fbd4c3bf09d0a0f7f0910787d3f1c195039ae0a7fadb01f6b9e4e39d01818bfdf7833ad6f3b68d239ac5a0bb0bde978ae909be93828f09a597b9d90394dbd685038cb2bdf301f2ea9a835b000501ec0150f8de8124e5b6af1689d3e90bc88db710000501ec0193d58f0186c7850183e4f36ac2b523c0e722a4b315a6f109d7bf078cfb039d9501f7f37db13b832299220be72c001901ec010e8c010200001b041d12010523050101010201010118180906020202010101011a000000035b0603021104011b1701010c31000a04b9010bf32bb5098615acbfbdbdab09da85cabee5078eeabf94b9039e81ee94f701f8b4a8bfe101828f9ba7bf3b92c6cc9123beaaadd70bea8e8f9d09c7e5a0bb09aed0a7cd0397f78ae9038fc5b7ef01f4e186bf52000501bf0151cb8295258ae9db16a08c9d0bd3ee8310000501bf0196efbb0187cfe90184eaef6baed923e4f322a4b315bcc509e1ab07949703a0b901f9ef7db13bbf2299220bf32c001a01bf01fb01010000010700810df102000bfb2bbd098615baecd8e3f309e0c8d6f39d0793cef2f6d103a0989cfbdf01f9dbaafdb90182e6d9c7e73bbaa8dae923d698b6bf0bf288929509ce9c8a8309b4f69bc5039a89ae810391d2899701f685cee75f000601bb0181efcd25a3e1a316af87950bdbd98b0f000501bb019981830188ab810185c4976bf6f123fcfb22a4b315cafd0eb2890798ff03a2d101fb977db13be72299220bfb2c001a01bb01f0010200000de102000c872bc9098615d0b0c1dddf09eaada9c1f1079ae5c0c9f503a3b9e395fb01fbd5eed9fd0183e9f6f8a33bf5fbf0ed23f9fdc3db0bfdff96c909d7eea8af09beaf89b9039da4e2e50394e5839301f7fcbba301a484dccb52d493e125c994cf16c5bfc90be7b9d706fae2c9039c9baf0189b3e50186ca936ce39524a18722a4b315e0d10eb28907a09b03a5f501fd937db13ca32299220c870bb30b950983038101e701a5694d372321150f0b07050301130de0010201be002b0101000100
      (by decide) ⟨730, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1429component_01Block44 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1429,2,true⟩,⟨1459,1,true⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 210 0xdfd0219171f12140101011516060213041100063b01f10100050601e10100053501db020d0d18161a13050b2515010101010e050dd91400057301d5020a26170c150d01012a07090c03010e050200000dcd1700050601c30100050601bf0100050601b50100050601b10100050601a101000506019d01000506019501000506019301000506018f010005060189020100000d870213061819180b0103020202030c05053310050d85020300000d810275032010270402010101170117010b020405010214050cff02033d00450101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1429component_01Block45 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1429,1,false⟩,⟨1459,1,false⟩],1461,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1429component_01Block43 (.cons fangEightIntervalAt1429component_01Block42 (.cons fangEightIntervalAt1429component_01Block44 (.nil))))
      18 63 0x194c01af0100324c010ecb0200050601bb0100050601b70100050601b10100050601ad0100050601a701000506019f020100000e8d02010900210101000100
      (by decide) ⟨730, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1429component_01Block46 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1429,1,true⟩,⟨1453,1,true⟩],1543,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 2746 0xc872bc3098615c4ffa2ec8109e596f8c8af0796ffe0f9ab03a1dcfdc2e501fad1b1dba30183a4c4dabd3bd6b6c0b323e7878d850bf7d7d9d709d2e1d5b109beaf89b9039bcb9cbb0394e5839301f6f9f7bd53000601b801a8d2bf25b5b19116b9d0d70be19e890f000501b8019ac2b10188ebbb0186ca936ce39524a1872292ad15e0d10eb28907a09b03a5f501fd937cef3ca32287220c872c001a01b801e90100060aa2018d2bc9098615cfdbc280cb09ea86d897c5079ac996809903a3acf2dd9701fbce91d1c10183e5f0eddf3bf490b1f123f8f09df70bfdd089fd09d7c89fdb09c38bc0b3039d988ac90396aec09101f7f4ecdf51000601bb01d1cef525c880fb16c4e6fd0be78ba30f000501bb019c8edb0189afc901878d916d99a724b38d2292ad15ebbb09f6d506ea8903a7c720000601bb01c12287220c8d06001a01bb01e1010005068301dd02000c912bcd098615d6eeac8ea709eda6c2cca9079cfa8eda8d03a4b7c0eee301fca1a6f5d5018491b8facb3c87f6fdc52484e0fec30c81caffc109dae1fbf709c69ebaaf039ea0d3fd0397b4e8e501f8c6e5cb55000501b50152ecf79925d4b69716cca0c10beafedf10000501b5019d96f70189dcfd0187b9e56dbdb324bf912292ad15f2d709f9f906ea8903a8d320000601b501d52287220c9106001a01b501dc01000501b501d502000c972bd3098609f296a29bbf07a0c3c3e0fb03a687b6899501fd9e86ebf30184d2e58ded3ca5d0ef832496ca8fb50c87c3afe709dfc8c6a109cafaf1a9039fedc28b0398fea5e301f9c1daed4f000601b50195f3cf25e7868116d7b6e70bf0ebf90f000501b5019ee3a1018aa18b0187fce36df3c524d1972292ad15fdc109feef06ea8903aaa520000501b5013cf32287210c9707001a01b501d40100050fb301cb02000c9f2bdb098609f8d5f7858707a5a5b594e303a89cd2acad01fec4b1b49b0185a9f5a7c53ccd9e86ab24aeabd0cd0c8fb99aef09e5fbfed909d1a0e5a103a1fed4f3039b8af78b01fae5ccc54f000601de01ccc49725fff0b916e6a9ef0bf8d2f10f000501de01a0f3d9018afbf30188d68b6ebbdd24e99f2292ad168bf90a85b706ea8903acbd20000601de019b2287210c9f06001a01de01ca0102000008040830300513180d0803010c00000016290f230201021d120201040806030201011228000a10a0010ca32bdf098609fbf5e1b9eb07a7d6adeed703a9a7a0bdf901ff97c6d8af0185d5bdb4b13ce184d1ff24ba9cb1990c93b490b309e995daf509d4b3df9d03a3879ea7039c919fdf01fbb7c5b14c000501b50153e7ecbb268ca5d516ede3b30bfcc6ad10000501b501a1fbf5018ba9a7018982df6edfe924f5a32292ad1693950a88db06ea8903adc920000601b501af2287210ca306001a01b501c50100050af701bd02000cab2be709860a82b5b6a3b307acb89fa2bf03abbcbce1910280bdf1a0d70186accdce893d88d1e9a724d1fdf2b10c9ba9fbbb09efc993ad09dad9d39503a598b18f039e9df18701fcdbb7894f000601b2019ebd8326a5908d16fcd6bb0c84ada50f000501b201a48cad018c848f0189dc876fa881258dab2292ad16a1cd0a8fa306ea8903afe120000601b201d72287210cab06001a01b201bc01000605c401af2beb09860a85d5a0d89707aee997fcb303acc78af2dd02819186c4eb0186d895daf53d9cb8b4fb24ddeed2fd0c9fa4f0ff09f2e2efc909ddeccd9103a6a0fac3039fa499db01fdadaff54b000501ac0154b9e5a726b1c5a917848fff0c88a0e110000501ac01a594c9018cb1c3018a88db6fcc8d2599af2292ad16a8e90a92c706ea8903b0ed20000501ac013deb2287210caf07001a01ac01b701000605be01bd2bf9098607b794beb78903b0ac9cb0a70283b49183b10187f0d287ef3de1dfbde12587b9a5870cad938cad09fdfcf2ab09e8eef88303a9fefbb903a2faa88101ffcc96ef45000601b30199b2a526dcffcb179e99ad0c95f4f30f000501b301a8f1ab018dd0b9018ba58170cab725c3bd2292ad16c28b0a9e8506ea8903b4d720000601b301b12287200cbd06001a01b301a7010103000701b301a302000cc12bfd098607b9c5b790fd03b1b6eac1f3028487a6a7c501889c9a94db3df5c689b52593aa85d30cb18e81f10a8196cec709ec81f1ff03ab87c4ed03a480d0d502809e8fdb49000601b301b4dac926e9b4e717a5d2f10c99e8af0f000501b301a9f9c7018dfded018bd1d570eec325cfc12292ad16c9a70aa1a906ea8903b5e320000601b301c52287200cc106001a01b301a201020000010700810d9d02000cc72c83098607bd8eec97eb03b386dfdca5028584869de30188ddc6a7fd3e939ffaf325a59396c50cb786b2970a85fd98f109f0dea8f903acd4b2fb03a5ca8dd302819984fd53000601ac01ddd6ff26fc84d117b0e9970c9fd5c90f000501ac01abc5f1018ec1fb018c94d371a4d525e1c72292ad16d4910aa69f1a000501ac01b501000601ac01e32287200cc706001a01ac019c01000507ee010cc92c85098607bea7a8c4e503b3cc86e58b0285add0efed0188f3aaaeb33e9d93a0dd25ab8bc6eb0cb983ecf90a87ca86ff09f2a7e5f703ad98d7d503a68da1fd0281c281b346000501ac0155ebab9127829f9f17b4c5f90ca1cfa710000501ac01ac89ff018ed8d5018caafd71b6db25e7c92292ad16d7df0aa7f106ea8903b7fb20000501ac013eed2287200cc907001a01ac019901000601ac01cd2c89098607c0d8a19ed903b4d6d4f6d7028680e6948101899ef2bb9f3eb0f9ecb125b6fca7b70cbcfee2bd0a8ae3e39b09f5badff303aea1a18903a793cad1028293fa9f45000601a60186d3b5278ed4bb17bbffbd0ca5c2e30f000501a601ad929b018f8689018cd7d171dae725f3cd2292ad16defb0aab9506ea8903b98720000601a601812287200ccd06001a01a6019501010000000cd32c8f098603b6a6ca91890286fdc68a9f0189e09ecec13eced3ddef25c8e5b8a90cc2f792e30a8fcaadc509fa9796ed03afee8f9703a8dd87cf02838eefc146000601a901afcfeb27a1a4a517c795e30cabaffd0f000501a901aedec5018fca97018d9acf7290f92685d32292ad16e9e50ab08b06ea8903bad920000601a9019f22871f0cd306001a01a9018f010100000d8d02000cd52c91098603b6ebf199ef0287a790dca90189f682d4f73ed8c783d925cedde8cf0cc4f4cdc50a91979bd309fbe0d3eb03b0b2b3f103a9a09bf90283b7ebf749000601a901bda3fd27a7bef317caf2c50cada9db0f000501a901afa2d3018fe0f1018db0f972a2ff268bd52292ad16edb30ab1dd06ea8903bb9f20000601a901a922871f0cd506001a01a9018c010200000d8702000cdb2c97098603b8bbe6b4a10288a3f0d2c7018ab7aee8993ef6a0f59725e0c6f9c10ccaecfdeb0a95fde5fd0a80bd8ae503b1ffa1ff03aae9d8f70284b2e19901a3aeb09556e6a0b327ba8edd17d688eb0cb396f506f78dd703b0eefd0190a4ff018df3f772d991269ddb2292ad16f89d0ab6d306ea8903bcf101830006019e01c722871f0cdb060019019e010d86010200000cfd02000ce52ca109860289f3e5ecf9018ba4a388a73fa7e1b2a925fea0eaff0cd4e0a3d50a9dfe8cc30a88acbbdb03b4d4d9c103adb9bec90285ffcfa7778bbba94c9e96bd27d993e314e5a9850af2839b05d5f0c502fc9893019196c173b3af26bbe52292ad178aa30abeed06ea8903bfcf01eeb17cef3ff922871d0ce50bad0b950983038101e701a5694d372321150f0b07050301130cfc010201a2003f0101000100
      (by decide) ⟨771, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1429component_01Block47 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1429,1,true⟩,⟨1453,2,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 167 0xdfb0200050601eb0100050601e30100050601dd0100050601d70100050601cd0100052401c702030503020101041301181701303908050101300d020a16050200000dbd1f00050601b90100050601a90100052901a5022b020419180906020401010134050303020214000501010118050da3020300000d9d0b000506019b01000506019701000506019101000506018f020100000d87020100000cfd02010f00450101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1429component_01Block48 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1429,1,true⟩,⟨1453,1,true⟩],1455,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1429component_01Block46 (.nil))
      22 1882 0xee702000bb32aef098621f8ebe2fec314aef3eecbf509a0fabdf3fb06e4fbfa99a7038afe94d1a901ecfef2e3ff7c91dacce138b6cc8bcf21edc7a0c90ba4c2b5c3098fc5c4e508fca1888d03859796f702fee0adaf01e9c18de16a91facf4deb84cb23b0d3c5159d98c30b8fa59d0586f9d3038495e50181b1f77fa0af66ed9922a4b32292ad14c98509aceb06edd7038ef901efaf7ae738ff21bf230bb3019f001a01bf01e601000501bf01d302000bbf2afb0986229cc9f5c38f14c4acacf58909aad9fd92a706ec8ee4a783038e9dff868d01eef8b2d0bb7d94b2f3a538f1ffeecb229199c2ad0bb0b3968f099992d9b90985d9f6810388b0f3930381f3a7ab01ebb6f8a56b81d9cb4ebcfdb723d5f39915b3c58f0b9affd1058ca2df0387aeb90182ba930180a6ab67d9bd22c8bf2292ad14ded909b6d706f4f303929d01f1ab7cef39bb21bf230bbf019f001a01b901d2010200000ec302000bc92b85098614d69bb697af09b2e9c796a106f2899287e50390f8c2b28b01f0c8a7eaed7e81a793b339a3c0abdd22aef3b3eb0bbaa6bbf909a192ffff098dc9a6f7038b86aad50384c38cfd01ed83e6b36bdee8dd4f81a29123f4f89f15c694f90ba4e0a70590daa9038a82ff0183abd5018195fd68b3db22e6c92292ad14f0df09bef106faf50394fb01f2fd7cef39ed21bf220bc9019f001a01b601c201000607ad01cb2b87098614d9e4eb9e9d09b4b9bcb0d306f3a1ceb4df0391bde9baf101f0f1f2bcf77e978b99e939adb3d1c722b4ebe4910bbca3f6db09a2dfee8d098f92e3f5038bcacfaf038586a1a701edace2e96bf1b8c74f8ef6a323fb92ed15c9f1db0ba6da850591cbeb038ac78d0183c2af0181aca768c5e122eccb2292ad14f4ad09c0c306fc8f0395c101f3a77cef39f721bf220bcb0195001a01b601bf01000602f001cf2b8b098614e0f7d5abf909b7d9a6e5b706f5d2c78ed30392c8b7ccbd01f1c587e18b7ec2d3a6d539c19a9d9b22c0dcc4dd0bc09eec9f09a5f9caa90992a5ddf1038cd398e303868cc9fb01edfedbd56c96d89b4faa9ec72487c88915d1ab9f0baacdc10593aeef038bcfa90183efe30181d8fb68e9ed22f8cf2292ad14fbc909c3e706fec30396cd01f3fb7cef3a8b21bf220bcf0195001a01ba01b90101000001070081000bd12b8d098614e4c18ab2e709b9a99bffe906f6eb83bbcd03938dded5a301f1eed2b3957ed8b7ad8b39cb8dc38522c6d4f5830bc29ca78109a7c6b8b70993ef9aef038d97bdbd0386cfdea501eea7d88b6ca9a8854fb7f2d9248de2d715d588810bacc79f0594a0b1038c93b7018486bd0181efa568fbf322fed12292ad14ff9709c5b906ffdd03979301f4a57cef3a952287220bd101a0001a01b601b501000507b2010bd52b91098614ebd3f4c0c309bcc986b4cd06f99bfc95c1039498ace6ef01f2c1e7d7a97f83ffb9f739def48ed922d2c5d5cf0bc6979cc509aae094d309978294eb038ea086f10387d686f901eef9d0f76ccec7d94fd39afd249a97f315dcc1c50bb0badb059683b5038d9bd30184b3f101829bf9699fff238ad52292ad1586b309c8dd07829103989f01f4f97cef3aa92287220bd50196001a01d101af010100001f0301011816021c070a01012f0218011016000705e9010ea702000bdb2b97098614f6b093d58d09c1b8e683e306fce5b19caf0395e8a281a101f3bec7cdc77fc5abcd9939fcce809722e4aee6c10bcc8fcceb09afc6defd099bdecbe5038fecf4ff03899fc3f701eff4c6996d86b7974ffc97b324ace7dd15e7d7eb0bb6a7f50598d7fb038ee7fd0184f7ff0182def769d691239cdb2292ad15919d09cdd30785df0399f101f5f77cef3ac72287220bdb019a001a01b801a601000602f301e72ba30986158be8d1fea109cb98a5a28f0783f89baa8b0399888cb68501f5b887ba830180c883f3dd3ab881e39323888188a50bd880adb709b993f3d109a597b9d9039386d19b038cb2bdf301f1eab0dd51000501bb0150ce909f24d287b115fe84b70bc282a910000501bb019280d10186809b0183e4f36ac2b523c0e72292ad15a6f109d7bf078cfb039d9501f7f37cef3b832287220be72c001a01bb0195010100000e8502000bf32baf098615a1a190a7b509d4f7e4c0bb078b8b85b7e7039ca7f6eae901f7b1c7a6bf0181cadc9aa13af3b5c68f23abd3aa890be3f18e8309c2e188a509aed0a7cd0396a0adb7038fc5b7ef01f3e09ba15b000601b801a0898b24f7a7851694b1830bcddcdd0f000501b8019599a5018788b70184eaef6baed923e4f32292ad15bcc509e1ab07949703a0b901f9ef7cef3bbf2287220bf32c001901b8010e8401020000000bfb2bb7098615afc6e4c2ed09dbb7b9aa83078fecf6ebcf039ebd938e8101f8d7f1eee70182a1ecb3f93b9b82ddb723c3b4eba10bebe6f98b09c994c0dd09b4f69bc50398b1c09f0391d2899701f5848cf901a3aeb09551d6d9d3259091bd16a3a48b0bd5c3d506f78dd70397a9dd0187e39f0185c4976bf6f123fcfb2292ad15cafd0eb2890798ff03a2d101fb977cef3be72287220bfb0bad0b950983038101e701a5694d372321150f0b07050301130df9010101bc002b0101000100
      (by decide) ⟨727, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1429component_01Block49 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1429,2,true⟩,⟨1453,1,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 153 0xdfb0200050601eb0100050601e30100050601dd0100050601d70100050601cd0100051c01c702060d065e1803040d0401010a0f010e050200000dbd1700050601b90100050601a90100052301a5020a090201013001181202020101160204141912050da3020300000d9d1e000506019b01000506019701000506019101000506018f020100000d87020100000cfd02010f00450101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1429component_01Block50 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1429,1,true⟩,⟨1453,1,false⟩],1455,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1429component_01Block48 (.cons fangEightIntervalAt1429component_01Block47 (.nil)))
      21 95 0xee70200050601d50100050601c50100050601c10100050601bb0100050601b70100050601b10100052901a90213061801041421020602020101191203030c05040101010118050ea7020300000e97020100000e8502012c00270101000100
      (by decide) ⟨727, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1429component_01Block51 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1429,1,false⟩],1455,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1429component_01Block45 (.cons fangEightIntervalAt1429component_01Block40 (.cons fangEightIntervalAt1429component_01Block38 (.cons fangEightIntervalAt1429component_01Block37 (.cons fangEightIntervalAt1429component_01Block39 (.nil))))))
      20 93 0x1b56011502020329011d0e0202020203151b09030d1213002854010ea70200050601a501000506019f01000506019b020100000e95020203011842050118120709040202070110050200000e8d020100000dfb02012700250101000100
      (by decide) ⟨727, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1429component_01Block52 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1429,1,true⟩,⟨1451,1,true⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 2460 0x1b041d18111a030119170d0a01020e0000001c050204150f06180317440302010e21000b039c01912bcb098615d385b9c3e109ebc8a5e4cf079bd79396cb03a3edb7a1c501fbf4edfac30183fa95839d3bfdacbbd323feb4a3e50bffbc8bf709d987819109c69ebaaf039dd7d5db0397b4e8e501f89b809d51000501b20152deaadf25cde4f116c8a2f70be8f3e910000501b2019cce910189c4db0187b9e56dbdb324bf91228cab15f2d709f9f906e8ef03a8d320000601b201d52281220c9106001a01b201df0100060fce01972bd1098609f0b797c189079f9ff7d1ed03a5bd87eb8301fcf1b7f3b50184bbb5d4eb3c9b818fa524909aa2e30c85b3b6a109ddecdf9709cafaf1a9039fa49fdd0398fea5e301f995dfeb4b000601e401879ff925e0b1b716d3b7a10beedfff0f000501e4019e9a97018a88dd0187fce36df3c524d197228cab15fdc109feef06e8ef03aaa520000501e4013cf32281210c9707001a01e401d7010100000401012a05146914181803100202010110000000060d0301020119171911030201011601111f0101142e000a11df010c9f2bd9098609f6f5d9e78107a480fdcbc503a7d1f3a2ab01fe97c594cd018592b6c1d33cc2c7a9bd24a7f7cc8b0c8da7eed909e49f879f09d1a0e5a103a1b582b5039b8af78b01fab9b4d34c000601b501bde6f125f997bf16e2a7d90bf6c5c70f000501b501a0aa9f018ae3b50188d68b6ebbdd24e99f228cab168bf90a85b706e8ef03acbd20000601b5019b2281210c9f06001a01b501cd01000506fb01c902000ca32bdd098609fa94faf9fd07a6b1c0c8b103a8dca8fdff01feeacbe5990185bdf6f8873cd6aab6c924b3e6a0df0c91a28af509e7b89ba309d4b3df9d03a2bdb3e1039c919fdf01fb8b9f874f000501b20153d98aad2685cac316e9dff50bfab8ab10000501b201a1b2a3018b90e1018982df6edfe924f5a3228cab1693950a88db06e8ef03adc920000601b201af2281210ca306001a01b201c8010006049a01ab2be509860a80d3bd9ff507ab92c6c28903aaf194b5a7028090d986b1018694f7e4ef3cfdf0d0e124cbc3ca870c9996c3ad09edeac3ab09dad9d39503a4ce96b9039e9df18701fcaef3ef4b000601b9018fd1a5269eb0cb16f8d0ad0c829df30f000501b901a3c2ab018bebb90189dc876fa881258dab228cab16a1cd0a8fa306e8ef03afe120000601b901d72281210cab06001a01b901bf010103000705c301bb02000caf2be909860a83f2deb2f107adc389bef503abfbca90fb0280e3dfd6fd0186c0b89ba33d91d3dded24d7b29edb0c9d90dfc909f183d7af09ddeccd9103a5d6c7e5039fa499db01fd80dea34f000501af0154aaf4e126aae3cf178088c90c8690d710000501af01a4caaf018c98e5018a88db6fcc8d2599af228cab16a8e90a92c706e8ef03b0ed20000501af013deb2281210caf07001a01af01ba01000505bd01ab02000cbd2bf7098607b5ecf3f3ef03afe08691e1028386b6f1870187d8d9d9d93dd6eecbd72580f5c7810caafcc2ab09fc9bddbd09e8eef88303a9b3f4bf03a2faa88101ff9f92d949000601ac018ab0f326d6969d179a8dab0c93e2b50f000501ac01a8a6bd018db7bf018ba58170cab725c3bd228cab16c28b0a9e8506e8ef03b4d720000601ac01b12281200cbd06001a01ac01aa01000605bd01c12bfb098607b89db6f0db03b0eabbedb50283d9bdc1d30188849a908d3dead1d8e3258ce49bd50caef6dec709ffb4f1c109ec81f1ff03aabca5eb03a480d0d501fff0fd8d45000601af01a5d4af26e2c9a117a1c5c70c97d5990f000501af01a9aec1018de4eb018bd1d570eec325cfc1228cab16c9a70aa1a906e8ef03b5e320000601af01c52281200cc106001a01af01a5010100000d9f02000cc72c81098607bbe69babfd03b2ba8cb6f30284d687bac50188c5bae1db3e88a6acb5259eca9ad30cb4ee88f10a849acfc709f0dea8f903ac88efed03a5ca8dd30280ebdcdb4f000601b301cec9c926f595e717acd9f10c9dc1af0f000501b301aafac7018ea8ed018c94d371a4d525e1c7228cab16d4910aa69f1a000501b301b501000601b301e32281200cc706001a01b3019e010203000606da010d9d02000cc92c83098607bcfebceab303b2ffa7a4dd0284ffcae2eb0188db9afcf53e9297f2fb25a4c1c4fd0cb6eb96ff0a85e799c909f2a7e5f703accd88c303a68da1fd028194d1f54a000601af01dc9ba726fbafa917b0b5ff0c9fbae10f000501af01abbec9018ebfc3018caafd71b6db25e7c9228cab16d7df0aa7f106e8ef03b7fb20000501af013eed2281200cc907001a01af019c010200000d9902000ccd2c87098607bfaeffe79f03b489dd80b10285d2d1b3b7018986dbb3a93ea5fb808725b0b099d10cbae5b39b0a8980adcd09f5badff303add5b9ef03a793cad10281e6bca94f000501ac0155f7bee32787e2ad17b7ee9b0ca3adc510000501ac01acc6cd018eecef018cd7d171dae725f3cd228cab16defb0aab9506e8ef03b98720000601ac01812281200ccd06001a01ac0198010005059a010cd32c8d098607c2f7e4a2c103b5d9adc9ef0286cf9baca90189c7fc84f73ec3cfd3d925c29698cf0cc0dcddc50a8de68bd309fa9796ed03afa283f103a8dd87cf0282e19bf746000601a601a0b3fd279aaef317c382c50ca999db0f000601a60192d3018fb0f1018d9acf7290f92685d3228cab16e9e50ab08b06e8ef03bad91f000601a6019f2281200cd306001a01a6019101000601a601d52c8f098603b69ec8b7d90286f8ded4cf0189dddca0913ecdc19a9f25c88dc2f90cc2d9ebd30a8fb2d5d509fbe0d3eb03afe69cc703a9a09bf902838a91913f000601a601ae85db27a0c8b517c6ded30cab938d0f000501a601aed6d5018fc7c7018db0f972a2ff268bd5228cab16edb30ab1dd06e8ef03bb9f20000601a601a922811f0cd506001a01a6018f01010000000cdb2c95098603b7ee9981970287f5a8cdc1018a9efcf1df3eeb95edf125d9f3c1f70cc8d195fd0a9498b3db0a80bd8ae503b1b2e6c903aae9d8f7028484f0df01a391cc8356d6faf527b394fb17d1f2fd0cb0ffa306f5f1b103b0a2db01908bc9018df3f772d991269ddb228cab16f89d0ab6d306e8ef03bcf10180000601a201c722811f0cdb06001901a2010d8901010000010700810cff02000ce52c9f09860289c4f996ff018b8bddf9e13f9ccdcecf25f7c895c90cd2c2dcc30a9c97a5e50a88acbbdb03b487e1f703adb9bec90285d1bae176f6bdcf4c90df9b27d294c514e1d4930af08dcd05d4f0d302fbd5950190fcf773b3af26bbe5228cab178aa30abeed06e8ef03bfcf01ee877cd93ff922811d0ce50bab0b950983038101e701a5694d372321150f0b07050301130cfe010201a600390101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1429component_01Block53 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1429,1,true⟩,⟨1451,2,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 171 0xdfd0200050601ed0100050601e50100051a01e102050304091214171d440201020c0f00052201d90100052201cf02230a272102040202020317011302020e0801010214050200000dcb1d00050601c10100050601bb0100050601ab0100050601a70100050601a101000506019d01000506019901000506019301000506019101000506018b020100000d81020201191107110303603111020401071210050cff02031e00450101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1429component_01Block54 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1429,1,true⟩,⟨1451,1,true⟩],1453,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1429component_01Block52 (.nil))
      27 2535 0x17020233230402020201010117010f04110106010401160000000e02031d0005039a010101180f0912020101010118180c060302021a13000b05a701ad2ae7098621e182abfbbb14a0ce9ab0bd099abae98ab306e09a88e5bf0388e8f8ae9101ebd8c89bd77bbacab389388efef4a721d5e5dfb10b9ccccabb0989928cad08f7c4d193038386848f02fd96f0b101e89d9c8969c7bba74db4b4832397e98d158ea5bb0b87bea50583b3cb038285ad0180d78f7eddb166b7872292ad228cab14be9b09a7f506ea89038da701eeb17ae738e121bf230bad019a001a01bb01f301000609ca01b32aed098621f2eea2a3e514aba8c7e2a3099fa9dae6ed06e3e2eda0e1038ab8c8f7cf01ecd59294c97bfbeb84d738acd3c7f921e7cbdeaf0ba2c3f4e5098df7eab308fca1888d0384d2ce9102fee0adaf01e997fbd769ffa0f94ddda99d23aab5d31599b9e50b8daabb058687d50383d1b301819b917fa0af66ed9922a4b3228cab14c98509aceb06edd7038ef901efaf7ae738ff21bf230bb3019a001a01fa01e9010100000501010201010116021502160273010301011813020f010605011a000000130303181703172a000501d5010119090f180106000601f701060db8010000000bbf2af909862296c68ef4b914c0dda2c5ef09a987be9fe106eaf4b697a5038dd7ea8acb01eecea686ad7cfeaca7f338e7fcef9d228b97dcab0baeb2c9b90997c3a6bf0985d9f6810387ebe2950381f3a7ab01eb8dbaf36aeeec9d4eaf93d123cfcedf15afe2b90b9982e7058bafe90386e9bf0182a3950180a6ab67d9bd22c8bf228cab14ded909b6d706f4f303929d01f1ab7cd939bb21bf230bbf019f001a01ed01d501010000110301010119061221060301030101170f05050d0a02160000000103020102010201010f081404010f018004461233000a0ffb010bc92b83098614d2c998ee9909b195d18f9706f0edddcfb30390b1f0afdd01f09df6cfeb7deb8daff53999b4cffb22a8ecaffd0bb8a48fff099fc298c9098dc9a6f7038ac0ddc30384c38cfd01ecda84f56bcbeafb4ef3aca723eecea915c2aeff0ba2e1e1058fe6cf0389bdc9018394c3018195fd68b3db22e6c9228cab14f0df09bef106faf50394fb01f2fd7cd939ed21bf220bc90196001a01b901c501000505de01c302000bcb2b85098614d691fda9bb09b2e5a1d8d506f285ff8de90390f78b9dc701f0c7b9f8917e80edcb8f39a3a696c122aee3daa70bbaa19e8d09a18ee2cb098f92e3f5038b84f699038586a1a701ed82fa8f6bdeb7c14f80fe8523f4e7eb15c68b8d0ba4db930590d7fd038a81cb0183ab990181aca768c5e122eccb228cab14f4ad09c0c306fc8f0395c101f3a77cd939f721bf220bcb0199001a01b901c201000505dd01bd02000bcf2b89098614dda3c69fff09b684c2ebd106f4b6c28ad5039281c0f99b01f19ac0c8dd7eacae81c339b789a3cd22bad2aefb0bbe9bbaa909a4a7f6cf0992a5ddf1038c8da7c503868cc9fb01edd4e4c36c83d0cd4f9ca1c124819aef15cdc3a90ba8cdf70592bad9038b89cf0183d8c50181d8fb68e9ed22f8cf228cab14fbc909c3e706fec30396cd01f3fb7cd93a8b2281220bcf0199001a01b601bc01000605df01d12b8b098614e0ecaadba109b7d493b58f06f5cee3c98b0392c6dbe78501f1c483f1837ec28e9cdd39c0faea9322c0c9d9a50bc098c8b709a5f4c0d10993ef9aef038cd1c09b0386cfdea501edfdd9dd6c969d934fa9f39f2487b4b115d19fb70baac7a90593ac87038bcdd10183ef9b0181efa568fbf322fed1228cab14ff9709c5b906ffdd03979301f4a57cd93a952281220bd10195001a01b601b901010000000bd52b8f098614e7fdf3d1e509baf3b4c88b06f7ffa6c5f70393d191c2d901f2978ac1cf7eedced39139d4ddf79f22ccb8adf90bc492e4d309a98dd4d509978294eb038dd9f1c70387d686f901eecfc4916cbbb69f4fc596db2493e7b515d8d7d30baeba8d05958ee3038cd5d501849cc701829bf9699fff238ad5228cab1586b309c8dd07829103989f01f4f97cd93aa92281220bd5019c001a01b801b3010100000eab02000b2b95098614f2d8a183cb09bfe2a6a4c506fbc88b81990395a0e28c9701f393d4bac17faeefa4df39f2b2caf122de9eacf70bca8a8efd09adf3b2db099bdecbe5038fa6bbc903899fc3f701efcaa3df6cf39bf14fee8bf524a6b3fb15e3ebfd0bb4a6a30597e2ed038ea1db0184e0c90182def769d691239cdb228cab15919d09cdd30785df0399f101f5f77cd93ac72281220bdb019e001a01bb01aa010200000e9902000be72ba1098615888cfbe79709c9c089ddb90782d9d3f7dd0398c0839f9301f58ce8aca50180b1b0c7fb3aaddbf2952381eaaaf30bd5f8e3d109b7beeee709a597b9d90392bfcfcd038cb2bdf301f1bfe2fb5b000501b80150bff6a924cbcd8715fa94d10bbffecf10000501b80191b9e70185e8cd0183e4f36ac2b523c0e7228cab15a6f109d7bf078cfb039d9501f7f37cd93b832281220be72c001a01b8019801000505ed010bf32bad0986159dc1d6cae309d39ded96ad0789eb9ceea1039bdfa4b28f01f785fc9e890181b3f1eb973ae98599b923a5b6a8ef0be1e7b8a509c18aaaf309aed0a7cd0395d8e3d1038fc5b7ef01f3b5a29752000601bf0191e0dd24f0e6931690bda50bcbd6fb0f000501bf0194d1f30186f0d10184eaef6baed923e4f3228cab15bcc509e1ab07949703a0b901f9ef7cd93bbf2281220bf32c001901bf010e8701010000010700810dfd02000bfb2bb5098615abe4e8b7eb09d9dcafbca5078ecca2e7f9039df48fe9b701f8ac89bfa101828af2d7ff3b90cbb3d123bd93d2970be9dbf0dd09c7bcd2fb09b4f69bc50397e9c6a90391d2899701f4d8f6ff60000501bb0151c8a7d52589cc9b169faddd0bd3bcc310000501bb0196e1fb0187cba90185c4976bf6f123fcfb228cab15cafd0eb2890798ff03a2d101fb977cd93be72281220bfb2c001a01bb01fc01000501bb01ed02000c872bc1098615c199c39bb709e3ba92f5990795ddebdebd03a193b0fcb301faa59db18501838db3fb9b3bcbf4daf523e0dfd0930bf5cac5b109d1888f8709beaf89b9039b82daad0394e5839301f6ceb69b55000601bb019a928925aee5a716b5d6b10bdf94ef0f000501bb0199fa870188d3ad0186ca936ce39524a187228cab15e0d10eb28907a09b03a5f501fd937cd93ca32281220c872c001a01bb01ec010200000de502000c8d2bc7098615cbf3f0cd9d09e8a984d1d30799a6d099df03a2e381c5f101fba1e7a9f70183ced4cce93be9c9aec723f2c5cf910bfbc1efdb09d5eded8d09c38bc0b3039ccfa4af0396aec09101f7c995e901a391cc8352c387a325c1b1ed16c0eadb0be5818506f5f1b1039bc68d018997af01878d916d99a724b38d228cab15ebbb09f6d506e8ef03a7c701ee877cd93cc12281220c8d0bab0b950983038101e701a5694d372321150f0b07050301130de4010201be00330101000100
      (by decide) ⟨726, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1429component_01Block55 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1429,2,true⟩,⟨1451,1,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 169 0xdfd0200050601ed0100050601e50100052001e1021c1404300f0402010101180c0903020b0408121500051801d90100051801cf023c161704011c1d0a02040a050200000dcb1300050601c10100050601bb0100050601ab0100050601a70100050601a101000506019d01000506019901000506019301000506019101000506018b020100000d81020f1a07180b0d11072c03010e01010302030112050cff02032000450101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1429component_01Block56 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1429,1,true⟩,⟨1451,1,false⟩],1453,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1429component_01Block54 (.cons fangEightIntervalAt1429component_01Block53 (.nil)))
      22 136 0xef502710402010e2002180f020102020101151b09040202060101181c00051e01eb0100053801d7021e01022a11080203300d010301040201101300051a01c7020e080112371518010216010109030102020812050200000ec51b00050601bd0100050601bb0100050601b50100050601ab010005060199020100000e8902010900290101000100
      (by decide) ⟨726, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1429component_01Block57 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1429,1,false⟩,⟨1451,1,false⟩],1453,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1429component_01Block56 (.cons fangEightIntervalAt1429component_01Block55 (.nil)))
      22 127 0xef50207020201010201022a061206581d320a0d031500063601eb0100053601d70211061916180c3b030603080403010e1100051a01c7021505011819200b020101010a0a151008070112050200000ec51b00050601bd0100050601bb0100050601b50100050601ab010005060199020100000e8902010900290101000100
      (by decide) ⟨726, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1429component_01Block58 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1429,1,true⟩,⟨1447,1,true⟩],1559,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 2365 0xc972bcd098609ecf9828c9d079cd8dfb3d103a4a8abaedf01fc989a82b901848cd6e2e73c85e1cfe92483bac9bf0c8193c39509dab5918309cafaf1a9039e91db810398fea5e301f8bde9e74d000501e20152e9f8cd25d388a316cbb8950beac88b10000501e2019d88830189d8810187fce36df3c524d1972280a715fdc109feef06e6bb03aaa520000501e2013cf321f5210c9707001a01e201dd0101000008070404193a0206040118180a060404010112000000110e023311011c1a150201030d030501102c000b0bc2019f2bd5098609f3b59faaf507a1b88eb98903a6bcb58ea701fdbdecd5b10184e3b8f5ef3cad99efe1249b8fc3870c898596ad09e0e598ab09d1a0e5a103a0a1ddb9039b8af78b01f9e184ef4b000601b501a0aca525ebe5cb16daa3ad0bf2aaf30f000501b5019f97ab018ab2b90188d68b6ebbdd24e99f2280a7168bf90a85b706e6bb03acbd20000601b5019b21f5210c9f06001a01b501d301000506f801cf02000ca32bd9098609f6d3adfaa107a3e7e5fbe503a7c6b9fe8b01fe90d5feed01858ee9ffb33cc0f5ffdd24a6f9ffeb0c8cfdfff909e3fd9bff09d4b3df9d03a1a9ded5039c919fdf01fab2d2b34f000601b901bbc69125f8949f16e1d8f90bf69ca70f000501b901a09eff018adfd5018982df6edfe924f5a32280a71693950a88db06e6bb03adc920000601b901af21f5210ca306001a01b901ce01000906f201c502000cab2be1098609fd8fcb98f907a8c795819d03a9dac3ddd301ffb6a8d1e50185e5cc92bb3ce8ae9fd524becef9b30c94efd39109eaada3a709dad9d39503a3b9e18d039e9df18701fbd5edbb4f000501b20153f1f9e92690f1c716f0c4910bfdff8f10000501b201a2aea7018bba8d0189dc876fa881258dab2280a716a1cd0a8fa306e6bb03afe120000601b201d721f5210cab06001a01b201c401020000000caf2be509860a80add9e8a507aaf6ecc3f903aae4c8cdb702808991fba1018690fd9bff3cfc8aafd124cab9b6970c98e8bcdd09edc5a6fb09ddeccd9103a4c1e2a9039fa499db01fca7baff52000601ac018d93d5269da09b16f7f9dd0c81f0c30f000501ac01a3b5fb018be7a9018a88db6fcc8d2599af2280a716a8e90a92c706e6bb03b0ed20000501ac013deb21f5210caf07001a01ac01bf01000601ac01bd2bf3098607b39ddeedbb03aec7d9d4d50282ab82ccb30187a8e8fdad3dc18ce7c324f3ee8af50ca6cfaea709f8d9b3e109e8eef88303a89de6cb03a2faa88101fec58aad45000501ac0154ecae8f26c8c3c11791f5a70c8fbdb910000501ac01a790e1018d85cb018ba58170cab725c3bd2280a716c28b0a9e8506e6bb03b4d720000601ac01b121f5200cbd06001a01ac01af01000605f001c12bf7098607b5cdb6b09703afd1dec4b90282fdebf5ef0187d49a86f13dd4e8f7bf24ffd8c7d90caac897f309fbf1b7b509ec81f1ff03a9a5e7e703a480d0d501ff96d7f145000601af0187c7fb26d4f2951799aaf30c93aeed0f000501af01a898b5018db2e7018bd1d570eec325cfc12280a716c9a70aa1a906e6bb03b5e320000601af01c521f5200cc106001a01af01ab01000505f001a502000cc72bfd098607b994f9d4a103b1a0e5ec8f0283fa89f489018895a3d5973df2b38fb92591b8a2ef0cb0bdb6a50a80d5bcf309f0dea8f903aaf1e9d103a5ca8dd30280918c9749000601b301b0aedd26e7b89317a4bba50c9998fb0f000501b301a9e3f3018df6d1018c94d371a4d525e1c72280a716d4910aa69f1a000501b301b501000601b301e321f5200cc706001a01b301a4010203000607d3010da302000cc92bff098607baace5b5cf03b1e5e8a4810284a3bec8e70188aafc99f93dfca197b72597adc1a10cb2b9eb8b0a82a1bedd09f2a7e5f703abb5ea9f03a68da1fd0280b9f2f94a000601e201bdfbd326edcfbd17a8968b0c9b91d50f000501e201aaa7dd018e8d9f018caafd71b6db25e7c92280a716d7df0aa7f106e6bb03b7fb20000501e2013eed21f5200cc907001a01e201a20102000002013018120201010128060101030f0301020101140000000f02030401302a020101011914040a06030202021432000a0792010ccd2c83098607bcdcbcf8ab03b2efed93e50284f6a7f2a30188d6ada3bd3e8ffda7b325a397fe850cb6b2d4d70a85b9c2b109f5badff303acbdebbb03a793cad102818bc0bd46000501ac0155d995bf26f9fe9117afcbd70c9f838910000501ac01abafb1018ebabb018cd7d171dae725f3cd2280a716defb0aab9506e6bb03b98720000601ac018121f5200ccd06001a01ac019d01000505df010cd32c89098607c0a4809cb503b4bef4bbbb0285f2c5f0bd018997b6f1e33eadc7bfad25b4f7d99b0cbca7f3890a8a9dc7ef09fa9796ed03ae89eda503a8dd87cf028285f4e346000601af0181fca1278cc48f17badc890ca4ed970f000501af01acfaef018efea5018d9acf7290f92685d32280a716e9e50ab08b06e6bb03bad920000601af019f21f5200cd306001a01af0197010100000d9502000cd52c8b098607c1bbebfde303b583f6f3ad02869bfac59b0189ad8fb6c53eb7b5c7ab25baecf7cd0cbea4a7ef0a8be9c9d909fbe0d3eb03aecdedf303a9a09bf90282aedbc54f000601a9018fc9972792dbb917beb6ef0ca6e5f10f000501a901adbed9018f94f3018db0f972a2ff268bd52280a716edb30ab1dd06e6bb03bb9f20000601a901a921f5200cd506001a01a90194010200000d8f02000cdb2c91098603b6d2fe9b8302879898c3b50189ee9984eb3ed4ffdfa525ccccd2e30cc499c6a10a90cdcf970a80bd8ae503b099efdd03aae9d8f70283a98feb01a2d883df56b8aff927a5a1b717c9c7a10caccfff06f3b8e503af8a97018fd8dd018df3f772d991269ddb2280a716f89d0ab6d306e6bb03bcf10183000601db01c721f51f0cdb06001a01db018e010200001d2b182306010201010101180f040302090402040101030118000000170101011e0f03190a0603041912060a0303030203011638000701a601010700810000000ce52c9b09860288e79feb8b018adad3dcd53f86a6879b25ea96eadd0cce87ce9f0a98c9d8a90a88acbbdb03b2edf2e303adb9bec90284f591d576ccc29b4bf5f0d727c4968914daaaaf0aeca2b105d2f0ef02facf990190c9e373b3af26bbe52280a7178aa30abeed06e6bb03bfcf01edb37cad3ff921f51d0ce50ba70b950983038101e701a5694d372321150f0b07050301130d830101019f00330101000100
      (by decide) ⟨779, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1429component_01Block59 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1429,1,true⟩,⟨1447,2,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 195 0xe830200050601f30100050601eb0100050601e70100050601df0100051e01d502211b18270301020119011b0606010108101300055b01cf0100052301c7020a0d0203151b10041702010101181701180112050dc5020300000dc11e00050601b10100050601ad0100050601a50100050601a301000520019f020307010101010110081503146415320e04081400052c010d9902000506019701000506018f020100000d850208020301281a060114020101101f010c010c1205021d00450101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1429component_01Block60 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1429,1,true⟩,⟨1447,1,true⟩],1449,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1429component_01Block58 (.nil))
      31 2738 0xeff02000bab2ae1098621cf96b5d3911495f3ecfed70995cbf7adf906dcd1a4aa9d038799a7e4d301eadbfea2e57af9a9e1bb37f1aaa0d521c3ffe0b30b96d5a0910984acaea708f5fb94950381b9ba8d02fcd3dc8701e7a2bcbb698fd5d54d8bbee923859cc7158391910b81d28f0580dfc10380b9a70180938d7ec78766a581228cab2280a714bacd09a6a306e8ef038ce101ee877ae738d721bf230bab019f001a01be01fe01000501be01fb02000bad2ae3098621d58dd0b9f71499bbb0a2e109979afed5cf06dde9908bcb0387deaa9cc501eb85b2f7c37b8f82a69d37fb98a8d321c9f4fee50b98d1d4f70985f8b09108f7c4d1930381fdbadb02fd96f0b101e7cba39d69a29bd34d998bdf238bb3f11586ebf70b83cae90581d0c70380fd910180a9db7eddb166b7872292ad2280a714be9b09a7f506ea89038da701eeb17ae738e121bf230bad019e001a01be01fa01000501be01f102000bb32ae9098621e6f3a0eea914a491fa8eff099c8894ccd106e1b0d3afd50389adb1c49b01ec81d0f5dd7bd08bf4c33898e2c0cd21dbd4d9fb0b9ec6f3a9098adcb5cf08fca1888d0383c9bcc502fee0adaf01e8c5d7c369d9edcd4dc1f2c1239df9ef1591fca90b89b4f70584a3d90382c8cf0180edc57fa0af66ed9922a4b32280a714c98509aceb06edd7038ef901efaf7ae738ff21bf230bb3019e001a01bf01f001000501bf01dd02000bbf2af50986228abec1d78d14b9bf8de7bb09a5e2c0bad506e8bfd9f7e9038ccbc093c701edfa8cf2917cd29f918f38d3f6f0c121ff9490a70baab1b08d0994a4c0cb0985d9f6810386e1c0990381f3a7ab01eabac08f6ac991c14e93c08523c385eb15a89d8d0b9589930589c9fd0385dfcb0181f5990180a6ab67d9bd22c8bf2280a714ded909b6d706f4f303929d01f1ab7cad39bb21bf230bbf019f001a01b901dc010200000ecd02000bc92aff098614cba4de9bed09adede5818306eeb6f4decf038fa4ccab8101efc99499e77dbed9e8f939859d98b7229cdea8a10bb49fb88b099ca0c9dd098dc9a6f70389b5c39f0384c38cfd01ec86c1f96ba5efb74ed7c0d323e1fabd15bae38b0b9ee4d5058dff9b0388b2dd0182e69f018195fd68b3db22e6c92280a714f0df09bef106faf50394fb01f2fd7cad39ed21f5220bc9019f001a01b601cc01000602ef01cb2b81098614ceeca1bff709afbceca8d906efcee0bffd038fe9cee2f301eff2c8eec57dd4b2addb398f8ba0b522a2d3c6d30bb69becf1099deccbc7098f92e3f50389f9c3ed038586a1a701ecafa8db6bb8b5b54ee58dc923e891e715bebdf10ba0ddaf058ef0a10388f6c70182fced0181aca768c5e122eccb2280a714f4ad09c0c306fc8f0395c101f3a77cad39f721f5220bcb0195001a01b901c901000504a501c302000bcf2b85098614d5fba8888b09b2dafaf88506f1feb882d90390f3d3d2d701f0c5b298817dffe3b79f39a2e7b0b122aebe83b70bba94d6bd09a184cf9b0992a5ddf1038b81c58903868cc9fb01ed80f69f6bddc1b14f80a7b523f4c0bb15c5f3bd0ba4cee30590d2ad0389fe9b0183aa890181d8fb68e9ed22f8cf2280a714fbc909c3e706fec30396cd01f3fb7cad3a8b21f5220bcf0199001a01b601c201000605fc01d12b87098614d9c2ebac9509b4aa829fdb06f396a3e4870391b8d68ac901f0eee6ecdf7e95bbfc8139acd5b8af22b4b3a1e90bbc918ba309a2d0d1850993ef9aef038bc5c5d70386cfdea501eda9dd816bf087af4f8df4ab23fad7e515c9cea30ba6c7bd0591c3b3038ac2850183c0d70181efa568fbf322fed12280a714ff9709c5b906ffdd03979301f4a57cad3a9521f5220bd10195001a01b601bf0100050be7010bd52b8b098614e0d1f1f4a909b7c890ef8706f5c5fba6e30392c2dafaad01f1c1d0969b7ec0ed85c539c0b1c8ab22c09ddecd0bc089f4ef09a5e8d4d909978294eb038ccdc6f30387d686f901edfbaac56c9593ab4fa98e97248786b915d183ef0baab8f10593a5bf038bc9d90183edf301829bf9699fff238ad52280a71586b309c8dd07829103989f01f4f97cad3aa921f5220bd50196001a01b901b901000504c801b102000bdb2b91098614eba8bbe0c709bcb5a6e68906f98dbecaed039491e2a28301f2bdee94b57f81f6d3eb39ddfbe0a522d1fdb9e30bc5ff93a109aaccda97099bdecbe5038e99c8dd03899fc3f701eef5deeb6ccce5a54fd1f4f92499ccb715dc94a10bb0a2ff0595f8d1038d95970184b1dd0182def769d691239cdb2280a715919d09cdd30785df0399f101f5f77cad3ac721f5220bdb0199001a01d701b00102000021110a300b040202020101012806010109060406141a000708e1010e9f02000be72b9d09861580d5cfb98309c68fd2d48d07809cc593810397aff0f1af01f4b6aa90e901808489f0b73a9990909922f5bcf08f0bd1e9d08509b494e59309a597b9d90391b1ccb1038cb2bdf301f0eac7b756000601b801a3c2bd24bed8b315f2b5850bbbf79b0f000501b80190ac930185b9b10183e4f36ac2b523c0e72280a715a6f109d7bf078cfb039d9501f7f37cad3b8321f5220be72c001a01b8019e01000505e9010bf32ba90986159682e391bf09cfe9fec2910787abcbdb95039acdffc0db01f6aee68d9d0181869d8d833ad4a4c08d2398fca6bb0bddd48ce909bddcf08f09aed0a7cd0394c9d085038fc5b7ef01f2dfb08352000501bb0150f5908124e3e4af1688d5e90bc7cbb710000501bb0193c38f0186c1850184eaef6baed923e4f32280a715bcc509e1ab07949703a0b901f9ef7cad3bbf21f5220bf32c001a01bb018d010100000e8302000bfb2bb1098615a4a0f0a1e709d6a69be0e9078c8afae0cd039ce289a0a301f7d4b8e0950181dcffa08b3afbdce08523b0d1a0830be5c5e08109c48cf7b709b4f69bc50396d9d2bd0391d2899701f482cb8b5b000601bb01abc3d924fcc1d71697c1810bcfae9f0f000501bb0195d2b701879bbd0185c4976bf6f123fcfb2280a715cafd0eb2890798ff03a2d101fb977cad3be721f5220bfb2c001901bb010e8202000501bb01f302000c872bbd098615b9ce83faa309e080c7ceed07939a81a8e103a08097efcf01f9ccf4dcc90182df92bcd73bb6f18ff923d490d6af0bf1b09ce509cdd582b309beaf89b90399f1d6910394e5839301f5f7b3d755000501bb0151fd919d25a1cdd316ade1e50bdb82bb10000501bb0198e9b30188a3910186ca936ce39524a1872280a715e0d109f1df06e6bb03a5f520000601bb01a321f5220c8706001a01bb01f2010200000deb02000c8d2bc3098615c4a4cde6c109e4edddc5ef0796e1c4cceb03a1cf9f97a501fac992dae30183a09c8afd3bd4bba7f323e5f0b1c50bf7a5bb9709d2b987f109c38bc0b3039bbdd7fb0396aec09101f6f1e7fd5b000601b801a5f7ff25b493d116b8f2970be0ecc90f000501b8019ab4f10188e6fb01878d916d99a724b38d2280a715ebbb09f6d506e6bb03a7c720000601b801c121f5220c8d06001a01b801ea01020000000c912bc7098615cbb3d4aed509e88bec959b0799919c8fc703a2d9a4878901fb9bfc849f0183cbcd94c13be897b7ef23f1daeea90bfb9ea4e309d5d18bc509c69ebaaf039cc5d9970397b4e8e501f7c3b5c101a2d883df52c191eb25c0c2a516c0a7e30be4ddfd06f3b8e5039bbcc5018994970187b9e56dbdb324bf912280a715f2d709f9f906e6bb03a8d301edb37cad3cd521f5220c910ba70b950983038101e701a5694d372321150f0b07050301130de5010101bb003d0101000100
      (by decide) ⟨724, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1429component_01Block61 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1429,2,true⟩,⟨1447,1,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 187 0xe850200050601f30100050601eb0100050601e70100050601df0100051c01d5020119230c011201023c06040203010e1100055301cf0100051b01c702136b01161004070b0c020a050dc5020300000dc11600050601b10100050601ad0100050601a50100050601a301000520019f021703140413100d040702020202023c07070212050200000d991b000506019701000506018f020100000d850204030418181811072504060109010703020101011405021f00450101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1429component_01Block62 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1429,1,true⟩,⟨1447,1,false⟩],1449,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1429component_01Block60 (.cons fangEightIntervalAt1429component_01Block59 (.nil)))
      24 101 0xeff0200050601fd0100050601f30100050601df0100050601cd0100050601cb0100050601c50100050601c10100050601bb0100050601b3020100000ea1021b091817181401010101160315030908040412050e9f020300000e8f020126002d0101000100
      (by decide) ⟨724, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1429component_01Block63 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1429,1,false⟩,⟨1447,1,false⟩],1449,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1429component_01Block62 (.cons fangEightIntervalAt1429component_01Block61 (.nil)))
      24 101 0xf810200050601fd0100050601f30100050601df0100050601cd0100050601cb0100050601c50100050601c10100050601bb0100050601b3020100000ea10211040102110717012010300b02040302010212050e9f020300000e8f020126002d0101000100
      (by decide) ⟨724, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1429component_01Block64 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1429,1,true⟩,⟨1439,1,true⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      28 2328 0xc972bc5098615c6df8ce5cb09e5fcd7a2c50797caaef79903a1fef2b69701fae5dea0c10183af98fedf3bdba2d0f123e9fb96f70bf8d3dcfd09d3c5f4db09cafaf1a9039becd1c90398fea5e301f78dfddf53000601da01afa9f525b8b5fb16bbb9fd0be298a30f000501da019ae3db0188f6c90187fce36df3c524d19721e89f15fdc109feef06e1d303aaa520000501da013cf321dd220c9707001a01da01e901010000090202021b30160101101b020f071300060ab3010d0a0430060f180244060a0b000b0aa5019f2bcd098609ecb4aab2dd079ca6b0949103a491b8e69f01fc8abbd6f9018485bddea73c82befca92481bfb0ff0c80bfe5d509d9f1bac309d1a0e5a1039dfb93c1039b8af78b01f8b0a5a74b000501b50152e5b78d25d181e316ca9ad50be9f5cb10000501b5019cf1c30189d0c10188d68b6ebbdd24e99f21e89f168bf90a85b706e1d303acbd20000601b5019b21dd210c9f06001a01b501df0100050a9f01db02000ca32bd1098609efd093fae9079ed4b0e2cd03a59adbfea301fcdceab2950184b0d08e8b3c968d9285248da1be830c84b5ea8109dd879db709d4b3df9d039f82b4bd039c919fdf01f981b98b4f000601b50180bdd925dda7d716d1cb810bede49f0f000501b5019df8b70189fdbd018982df6edfe924f5a321e89f1693950a88db06e1d303adc920000601b501af21dd210ca306001a01b501da01000504b001d102000cab2bd9098609f687e78b8107a3b0b1ffc503a7ada2aeab01fe81c7e8cd018586f4edd33cbda9bdbd24a4e5d88b0c8ca1f2d909e3b2e39f09dad9d39503a190f6b5039e9df18701faa3e0d34f000601b201b6caf125f5f3bf16e0abd90bf5c1c70f000501b201a0869f018ad7b50189dc876fa881258dab21e89f16a1cd0a8fa306e1d303afe120000601b201d721dd210cab06001a01b201d001000604aa01af2bdd098609f9a3d0d38d07a5deb2ce8103a8b6c5c6af01fed3f6c3e90185b2879db73cd0f7d39924b0c7e58f0c9097f78509e6c8c69309ddeccd9103a29897b1039fa499db01faf4f4b74b000501c90153d1d1bd268299b316e7dc850bf9b09b10000501c901a18d93018b84b1018a88db6fcc8d2599af21e89f16a8e90a92c706e1d303b0ed20000501c9013deb21dd210caf07001a01c901cb0101000007191c230403011602141c020c12000704c1010dbb02000cbd2beb09860a84c5828fb707adffb4e0d303ac9780dabd0280f49a838b0186c987c4d53d95c99f9b24d9df92dd0c9df5869f09f1d4e0a909e8eef88303a5f1cae303a2faa88101fd90f9d550000601af01b0a8c726ad9e891781c59f0c86f3c10f000501af01a4e5a9018ca1e3018ba58170cab725c3bd21e89f16c28b0a9e8506e1d303b4d720000601af01b121dd210cbd06001a01af01ba010200000db702000cc12bef098607b0adb5af8f03ada0a3f2c10281c6c8dea70186f499f4b93da997b4f724e5c19fe10ca1eb8acb09f4eac39d09ec81f1ff03a6f8ebdf03a480d0d501fde28db94f000601ac01cbaf9326b9c3fd1788f5cb0c8ae2950f000501ac01a5ec9d018ccedf018bd1d570eec325cfc121e89f16c9a70aa1a906e1d303b5e320000601ac01c521dd200cc106001a01ac01b601000605ed01c72bf5098607b3f2b6a4e903aeee98d6c70282c28ee7910187b4f5bc8f3dc6ccd5c124f794b3a70ca7dc918d09f9cb97cb09f0dea8f903a8c3dd9903a5ca8dd301fedbeb8f45000501df0154f3f98526cbfceb1793fe8d0c90c89310000601df01b6cb018d9299018c94d371a4d525e1c721e89f16d4910aa69f19000501df01b501000601df01e321dd200cc706001a01df01af01010000431d180f090f0403010117160201110301010102140000000302010101100701a60216272202130501102f000a088c010cc92bf7098607b589b6cc8703afb2eaa2c90282eba694df0187cabed4813dd0b3e0af24fd85b9e90ca9d793a309fb96898509f2a7e5f703a987add703a68da1fd01ff84b58146000601af0181bcab26d28fe51797d6a30c92bfbd0f000501af01a7fa85018da8d7018caafd71b6db25e7c921e89f16d7df0aa7f106e1d303b7fb20000501af013eed21dd200cc907001a01af01ad01000505b501a902000ccd2bfb098607b7b7b79ac303b0bc8dbacd0283bdd4effb0187f5d183e53de481f68b2588e7c6ed0cadcd97cf09feabebf909f5badff303aa8eced303a793cad101ffd5c8e549000601b3019cc2f726deb5d9179f86cf0c96ae910f000501b301a980f9018dd5d3018cd7d171dae725f3cd21e89f16defb0aab9506e1d303b98720000601b3018121dd200ccd06001a01b301a801020000010700810da302000cd32c81098607bafcb8909d03b28a829ed30284b99af8e50188b6accbbb3e81b796d5259abadab30cb3be9e910a838cc0a709fa9796ed03abd9c08d03a8dd87cf0280cfa6bb53000601ac01c58ce926f0eec717aa8f910c9c948f0f000501ac01aacba7018e998d018d9acf7290f92685d321e89f16e9e50ab08b06e1d303bad920000601ac019f21dd200cd306001a01ac01a201000503f7010cd52c83098607bc93b8b7bb03b2ced3ead50284e2b2a6b30188cbf5e3ad3e8b9ea1c325a0abe0f50cb5b9a0a70a84d7b1e109fbe0d3eb03ac9d90cb03a9a09bf90280f7f0ad01a1e4f39755d2d08f26f781c117ade7a70c9e8bb906eec7cd03ab8ee1018eafcb018db0f972a2ff268bd521e89f16edb30ab1dd06e1d303bb9f0180000601a701a921dd200cd506001a01a7019f01010000000cdb2c89098607bfd8b9ad9503b49cc8cedb0285ddf8af9d01898cd1ab833ea8d3c28d25b1fef4bb0cbbaaa6e90a89b8868f0a80bd8ae503ade8828503aae9d8f70281f1ce83759caf8d50000501a40189baaf03000901a401cabf9903000501a4018ef38572d991269ddb21e89f16f89d0ab6d306e1d303bcf118000601a401c721dd1f0cdb06001a01a40199010100000d8f02000ce52c93098603b6f3e0cae50287abed93a30189f8bfa2bd3ed9d6f8b325cfb495850cc591b1d70a91aebdb10a88acbbdb03b0ba94bb03adb9bec90283bcbfbd75f8cbb34bc093cf27a8999114cbd6e70ae4cbf905cef1a702f8c3a1018fe3bb73b3af26bbe521e89f178aa30abeed06e1d303bfcf01ec8b7bd53ff921dd1e0ce50b9f0b950983038101e701a5694d372321150f0b07050301130d8e010201a700350101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1429component_01Block65 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1429,1,true⟩,⟨1439,1,true⟩],1453,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1429component_01Block64 (.nil))
      32 2610 0xf8902000bad2adb098621bda499b6ef148b95dc87a90990dba9ec8706d9879ed7e30385c98df9ad01e9df88af9b7ab7f28cc537d3cb91ab21b293bdcd0b90dbe9ef08ffc4f7d908f7c4d19302ffeca7f302fd96f0b101e6a7b1c568d7dcab4ce2bb9722f2c9b914f7f8ef0afbe3f104fe8abf02feecd97fcef37eddb166b7872292ad21e89f14be9b09a7f506ea89038da701eeb17bd538e121bf230bad019e001901be010f8802000501be01ff02000bb32ae1098621cefd9e83b11495e4dee8b70995c588989906dccc9fcdbd03879782ddb301eadaceb8857af8cdd49b37f180b1f521c3e6d1930b96ccf0b10984a5cc8708fca1888d0381b799ad02fee0adaf01e7a18f9b698f86f54d8b8589238582a7158381b10b81c9ef0580dbe10380b787018092ad7fa0af66ed9922a4b321e89f14c98509aceb06edd7038ef901efaf7bd538ff21bf230bb3019e001a01bf01fe0100050d9c01eb02000bbf2aed098621f2afa79cb514ab82e4aad3099f98c4f0bd06e3d6a1b8f1038ab2eca5bf01ecd1dac9d97bfa84e3c738abeaf38921e78cf89f0ba2aefdb5098de6f4e30985d9f6810384ccfca10381f3a7ab01e994cac769fddc894ddc98ed23a9f483159992b50b8d95eb0585fea50383cbe3018199a10180a6ab67d9bd22c8bf21e89f14ded909b6d706f4f303929d01f1ab7bd539bb21dd230bbf019f001a01b601ea01000604c601c92af7098614bcdbe8f79509a79e8ce4db06e9c9a2fd87038d8a84a1c901ee9fcfaddf7ce5f2db8138dceea9af2284c298e90bac9688a30995ddac85098dc9a6f703879f8ed70384c38cfd01eadfbc816ad9f8af4e9fe9ab23c8d2e515abcba30b96eabd058ab0b303869d85018289d7018195fd68b3db22e6c921e89f14f0df09bef106faf50394fb01f2fd7bd539ed21dd220bc90195001a01d301d90101000019020e180610030201010201010129040319121800070eee010ed702000bcb2af9098614c0a0e9ecef09a8ec81c8e106eae0a3a4a5038dced5edcb01eec8e6dbad7cfbbbf2f338e6d5b49d228ab39fab0bae918ab90997a89dbf098f92e3f50387e2df95038586a1a701eb8885f36aecb19d4eadacd123cee5df15afa3b90b98e1e7058ba0e90386e0bf0182a0950181aca768c5e122eccb21e89f14f4ad09c0c306fc8f0395c101f3a77bd539f721dd220bcb019a001a01bd01d60100080bca010ed102000bcf2afd098614c7aaebd8a309ac87eb90ed06ed8ea3f2e1038ed7f985cf01ef9b95b6c97da6cea2d738faa3c9f9229695acaf0bb2878ee5099abe80b30992a5ddf10388ea809103868cc9fb01ebd999d76b91a2f94ec8b39d23db8bd315b6d3e50b9cd0bb058d81d50387e7b30182cd910181d8fb68e9ed22f8cf21e89f14fbc909c3e706fec30396cd01f3fb7bd53a8b21dd220bcf019a001a01b601d001000602ef01d12aff098614caefeccdfd09add5dff4f306eea5a499ff038f9ccad1d101efc4ace4977dbc97bac939848ad4e7229c86b2f10bb48290fb099c88f1ed0993ef9aef0389add0cf0386cfdea501ec81e3c96ba3dbe74ed5f6c323e19ecd15baabfb0b9ec7e5058df28b0388aaed0182e3cf0181efa568fbf322fed121e89f14ff9709c5b906ffdd03979301f4a57bd53a9521dd220bd10195001a01b901cd01000504a601c702000bd52b83098614d1f9eeb9b109b0f1c9bcff06f0d3a4e8bb0390a5ede9d501f096dbbfb37de7a9eaad3997d8eac322a7e8bff50bb7f895a7099f9ed4e109978294eb038ab4f1cb0387d686f901ecd2f7ad6bc8cdc34ef0fd8f23edc4c115c1dca70ba2b6b9058fd2f70389b1e1018390cb01829bf9699fff238ad521e89f1586b309c8dd07829103989f01f4f97bd53aa921dd220bd50199001a01b601c601020000000bdb2b89098614dcc8f19abf09b5dba7e99106f498a5de950391f3e2cddb01f192a1c89d7ea885b28339b58e8b8d22b9bbd3bb0bbde99be909a3ffa98f099bdecbe5038bffe38503899fc3f701edccd5836bfff88d4f99c78123fffdaf15cce4e90ba89cb70592a499038afc8f0183d4850182def769d691239cdb21e89f15919d09cdd30785df0399f101f5f77bd53ac721dd220bdb019c001a01b701bd010005098d010be72b95098614f1e6f6dcdb09bfaee4c1b506fba2a7c9c903958fcc95e701f389add9f17fa9bcc1af39eff8cca122dce1fac70bc9cba8ed09adc0d1eb09a597b9d9038f95c5f9038cb2bdf301efc090af51000501bb014feadae524a4ef8b15e2f5ed0bb3e8b310000501bb018e90eb0184daf90183e4f36ac2b523c0e721e89f15a6f109d7bf078cfb039d9501f7f37bd53b8321dd220be72c001a01bb01ab010100000e9b02000bf32ba10986158784fc9ef709c982a199d90782aca9b4fd0398abb5ddf301f580b9ebc50180aaf3d0db3aaae38db5238088a1d30bd5adb5f109b781fac709aed0a7cd0392aba8ed038fc5b7ef01f1b3cbdb5b000601bb01bbeec924c9e0e715f986f10bbfb4af0f000501bb0191a5c70185e1ed0184eaef6baed923e4f321e89f15bcc509e1ab07949703a0b901f9ef7bd53bbf21dd220bf32c001a01bb019a010200000e8f02000bfb2ba90986159598fff5df09cfb9f4a9f1078788aad1f5039abdfc8dfb01f6a597a1fd01818198b0a33ad1ffb8ed2397ccbbdb0bdd99bec909bdadc0af09b4f69bc50394b9eae50391d2899701f2d5f3a35b000501bb0150f1fbe124e2accf1687e7c90bc791d710000501bb0193b3af0186bbe50185c4976bf6f123fcfb21e89f15cafd0eb2890798ff03a2d101fb977bd53be721dd220bfb2c001901bb010e8e010200000dff02000c872bb5098615aab785b7fb09d98db18295078e92acbda9039dd9e5d68701f89ca3b3d1018282cfbfcf3b8ce9fa8123baf2e2e70be8fbcbcd09c6eee98b09beaf89b90397cfcdd90394e5839301f4c9aecf5c000601bf01c38fc525879eab169df8cd0bd2ddd30f000501bf0196c88b0187c2d90186ca936ce39524a18721e89f15e0d109f1df06e1d303a5f520000601bf01a321dd220c8706001a01bf01fe01000501bf010700810df702000c8d2bbb098615b58688998909ddf78faea70791d7adb383039fa7daba8d01f997e9bcbb0182c3ab87a53baa9f9acb23ccc5f6ad0beeecd28f09cbcfbdb909c38bc0b303999abf930396aec09101f5c38ca559000501e60151ebd9b72599d79916a9818f0bd8c3d110000501e6019892b90188869301878d916d99a724b38d21e89f15ebbb09f6d506e1d303a7c720000601e601c121dd220c8d06001a01e601f6010200000103030119170f20010d120d0203181400051401121817020f06031203010101051330011011000a01bf010c912bbf098615bc908a84bd09e192f8f6b3079485ae81bf03a0b0fdd29101f9ea9897d70182eebdb7893bbdedb0a723d8a883b10bf2e2d6bb09cee5a0ad09c69ebaaf039aa1e08f0397b4e8e501f694a08901a1e4f3975286e08325a5fd8d16b0b1bb0bdcb2a506eec7cd039999ad0188b38f0187b9e56dbdb324bf9121e89f15f2d709f9f906e1d303a8d301ec8b7bd53cd521dd220c910b9f0b950983038101e701a5694d372321150f0b07050301130df1010101b500370101000100
      (by decide) ⟨726, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1429component_01Block66 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1429,1,true⟩,⟨1439,2,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 200 0xe01000501bb010e810200050601f70100051c01f30205030303011818302b05090807010e1100052001eb0100052001e1020a05030501010414301601131d0805050701121500055b01db0100050601d10100050601cd0100052701bd02030503020112071106011761110205130517010c030a16050dbb020300000db72200050601b10100052201af020d08050119180e090a020402020202012d03180114050200000dab1d00050601a30100050601a101000506019b020100000d9102010900450101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1429component_01Block67 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1429,2,true⟩,⟨1439,1,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 216 0xe01000501cc010e810200053701f90201030102072c17781918100305010e050df71400056701f3020c0201040402010a0d013044130402041200061e01eb0100051e01e10202040601171405111a02010119110719101300055901db0100050601d10100050601cd0100052501bd021906011818230203010302011404120d0a01070114050dbb020300000db72000050601b10100052201af0204020202010a0b0317240204020201011504300114050200000dab1d00050601a30100050601a101000506019b020100000d9102010900450101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1429component_01Block68 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1429,1,true⟩,⟨1439,1,false⟩],1441,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1429component_01Block65 (.cons fangEightIntervalAt1429component_01Block66 (.nil)))
      26 522 0xf9502000525018f020202011a0e0901185e130202030e09011212060714050f8d020300000f8b020100000f812600050601eb0100050601db0100052301d902060201120601300b0802031503150c08070112050ed7020300000ed11e00050601cf0100050601c90100050601bf0100050601ad020100000e9b020109002501010c039c010ba72ad5098621abcb94eaad1480c6d9a69b098bf1cbbff506d5c29de2890383fb9995a701e8e3c2a6b179f796c4ef37b695f0e121a0c0aa870b8aeae3ad08fae4a3ab08f2e89a9902fea1b6b902fbcdb3b301e5add3ef68a0b1e14cb9f1a522e090cb14ecf0ad0af5fdf304fbb99d02fda2ab7f8bb97e9ab36680f52280a721e89f14b3b109a2ff06e6bb038bd501edb37ae738c321bf230ba7019a001a01d901930101000004040101301811040102151602030e0104030102141a000701c2010f8d02000bab2ad9098621b7b197f2d91487d0db91cf098f8db5888106d7f09eb0c5038584bcadab01e9b5f181cd7aa2a8f4d337c9e486bd21aca2b78b0b8ee0e7d908fdfa869f08f5fb949502ffa8d7b502fcd3dc8701e5fee7d368c5a3bd4cd4f7f122ecb6bf14f4a0d90af9ecc704fd9a8902fea99f7fb8b57ec78766a581228cab21e89f14bacd09a6a306e8ef038ce101ee877bd538d721bf230bab0b9f0b950983038101e701a5694d372321150f0b07050301130f8c010201bb000b0101000100
      (by decide) ⟨720, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1429component_01Block69 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1429,1,false⟩,⟨1439,1,false⟩],1441,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1429component_01Block68 (.cons fangEightIntervalAt1429component_01Block67 (.nil)))
      26 132 0xf9502000525018f0202010102011802150d0d5912070403151b12050214050f8d020300000f8b020100000f812600050601eb0100050601db0100052301d9020c1e021e220504020213060a0e0a0701060112050ed7020300000ed11e00050601cf0100050601c90100050601bf0100050601ad020100000e9b02010900310101000100
      (by decide) ⟨720, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1429component_01Block70 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1429,1,true⟩,⟨1433,1,true⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 2340 0xdf302000c972bbf098615bb9edfddcd09e0dfb793a30793dfcac9ef03a09fe7dbe101f9dff1b7870182e98ad3d93bbbb3b1d723d6ebd1810bf2a3f0ab09ceb2bfbd09cafaf1a9039a90eabf0398fea5e301f68a8cd956000601b50183aef325a4b89d16afbbab0bdbf4b50f000501b5019988bd0188adbf0187fce36df3c524d19721d69915fdc109feef06de8503aaa520000501b5013cf321cb220c9707001a01b501f20100050e9d01e902000c9f2bc7098609e793d2d8cb0798b989b8b703a2b19bc89901fb83f6f88f0183bf81acd13be2bae5df23eea3a3b90bfa8be19309d4dad49509d1a0e5a1039c9e9c87039b8af78b01f7abddd14f000601b201b99f9b25bcf6f516be94930be3cdcd0f000501b2019b9595018987870188d68b6ebbdd24e99f21d699168bf90a85b706de8503acbd20000601b2019b21cb210c9f06001a01b201e801000604c701a32bcb098609eaade0bb9f079ae5e8efdb03a3b9f5beb501fbd5f9d8d30183e9fcd98d3bf5febfe323f9ff8cd50bfdffd9c709d7eedec109d4b3df9d039da4f4eb039c919fdf01f7fcc68d4b000501e00152d497af25c996a116c5c0c70be7ba9910000501e0019c9bc10189b3eb018982df6edfe924f5a321d6991693950a88db06de8503adc920000601e001af21cb210ca306001a01e001e301010000040419062a17190f07010d03020401010101120000001f1d30161a1701050703010303030e2a000b0ce201ab2bd3098609f0e1fc80c7079fbfa7dea303a5cba9aaed01fcf9ff99db0184bff3b2853c9d85f3eb2491b6df8d0c85e7caaf09de96f39909dad9d395039fb2a6b3039e9df18701f99e97854b000601b5018a87d725e1d4f916d499af0bef93b10f000501b5019ea899018a8db30189dc876fa881258dab21d69916a1cd0a8fa306de8503afe120000601b501d721cb210cab06001a01b501d901000502e701d502000caf2bd7098609f3fc89e39b07a1ec8795c703a6d483a18901fdcc81fa9f0184eaeedec13cb0c9cdef249d92c8a90c89dbc2e309e1aafdc509ddeccd9103a0b8ff97039fa499db01f9eeffc14f000501b20153a4ffeb25edf4a516dbc5e30bf2fffd10000501b2019faec5018aba97018a88db6fcc8d2599af21d69916a8e90a92c706de8503b0ed20000501b2013deb21cb210caf07001a01b201d4010006049a01bd2be5098609ff97b9fcc107aa88d5978503aab2bdfeeb01ffeb8bcc8d0186819eba933cf4f6c8fd24c693f8cb0c97b1a89909ecb1a1df09e8eef88303a490b5f503a2faa88101fc89ed934b000601b50183a4b12698e1ff16f5a1990c80bc870f000501b501a384df018bd6f5018ba58170cab725c3bd21d69916c28b0a9e8506de8503b4d720000601b501b121cb210cbd06001a01b501c301000505c001bf02000cc12be909860a82b1c7df9507acb5b4cea903abbb97f5870280bd8eacd10186ac99e6cf3d88baa38124d1efe1e70c9ba5a0cd09efc5ac8b09ec81f1ff03a5978ed903a480d0d501fcdad5cf4f000601b3019e9cc526a581ab16fccdcd0c84a8d30f000501b301a48b8b018c83d9018bd1d570eec325cfc121d69916c9a70aa1a906de8503b5e320000601b301c521cb210cc106001a01b301be01000909df01b902000cc72bef098607aff8c3e19f03ad889ee6b10281b892bdb70186ecd2e9a93da5dfea8724e3b9bfd10ca193959b09f4a3bbcd09f0dea8f903a6e193ef03a5ca8dd301fdd3f2a949000601ac01c6d0e326b7b0ad1787d09b0c8a8bc50f000501ac01a5d4cd018cc6ef018c94d371a4d525e1c721d69916d4910aa69f1a000501ac01b501000601ac01e321cb200cc706001a01ac01b801020000000cc92bf1098607b18ef3bcf103adcccbe1bf0281e193edd901878290bfc73dafc1d78924e9a7b49f0ca38d91b509f5edc0e309f2a7e5f703a7a4c0a103a68da1fd01fdfca6c74c000601ac01d48ced26bdc083178ba6b50c8c81eb0f000501ac01a697e3018cdda1018caafd71b6db25e7c921d69916d7df0aa7f106de8503b7fb20000501ac013eed21cb200cc907001a01ac01b501010000000ccd2bf5098607b3bbd2f49503aed5a5d7db0282b396ce9d0187ad8bec833dc385b18d24f5839dbb0ca78189e909f981cb8f09f5badff303a8ab998503a793cad101fecd8f834c000501af0154ef858126c9dfaf1792d2e90c8feeb710000501af01a79e8f018d8a85018cd7d171dae725f3cd21d69916defb0aab9506de8503b98720000601af018121cb200ccd06001a01af01b101000504b001ab02000cd32bfb098607b6fee2878b03b0a2acc9850283ae9adf830187edc4eedd3de0aaf8932586ccfba50caceefeb709fddfdad109fa9796ed03a9f59e9b03a8dd87cf01ffc6abdd01a18ec6e15597b99f26dc8eb1179dd5b70c95d1a906eaf2db03a8e7d1018dcd9b018d9acf7290f92685d321d69916e9e50ab08b06de8503bad90183000601aa019f21cb200cd306001a01aa01aa010200000da902000cd52bfd098607b89591e2dd03b0e6d9c4930283d79c8fa501888382c4fb3dea8ce595258cbaeff30caee8fad109ffa9dfe709fbe0d3eb03aab8cacd03a9a09bf901ffeedffb74a6da9553000501d701e29e8703000901d701c4f28103000501d7018de3cd72a2ff268bd521d69916edb30ab1dd06de8503bb9f18000601d701a921cb1f0cd506001a01d701a8010200001818050c4f160104030902020101020210000000040603030118430102021905070701021803122c000a02ef010cdb2c83098607bbd8a0f5d303b2b3e0b5bd0284d2a0a08b0188c3bbc7d53e87b2ac9b259e84cddd0cb4d6ef9f0a8487efa90a80bd8ae503ac82cfe303aae9d8f70280e7fcd574dde79b4b97ede926f4cd8952000901a401c7c1ef03000501a4018ea6e372d991269ddb21d69916f89d0ab6d306de8503bcf118000601a401c721cb1f0cdb06001a01a401a1010100000d9702000ce52c8d098603b589c19d8302869fa791b50189aeeff6eb3eb89bcda525bbaa94e30cbeb8dca10a8bfa89970a88acbbdb03aed3addd03adb9bec90282b281eb75b9d2a54b97ede927939bb714c0d8910adeeb8f05cbf1d102f6faa7018f96dd73b3af26bbe521d699178aa30abeed06de8503bfcf01eb8d7b933ff921cb1e0ce50b990b950983038101e701a5694d372321150f0b07050301130d9601020000010700810d83020702010101300e012006030107010e050cff020301c400390101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1429component_01Block71 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1429,1,true⟩,⟨1433,1,true⟩],1453,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1429component_01Block70 (.nil))
      29 2646 0xbad2ad5098621abb59094c91480b9bcf2df098bebca9cf106d5bde9d0f50383f998defb01e8e2a8b8fd79f6c5f9a337b5f19fed21a0aaacdb0b8ae3b9c908fadeadaf08f7c4d19302fe9fb9e502fd96f0b101e5acbca3689feced4cb9bee122dff9cf14ece2c90af5f6d704fbb5f902fda0af7f8ae57eddb166b7872292ad21d69914be9b09a7f506ea89038da701eeb17b9338e121cb230bad019b001a01ba01930100060cc101b32adb098621bd84dbf397148b82eaabc10990d2def0ef06d980f8e3eb0385c69fd0a501e9ddacc9e37ab6fefbfd37d396e6f321b1f48ac50b90d1ae9708ffbcbcf108fca1888d02ffe9befb02fee0adaf01e6a5d8fd68d6f9f34ce1f2ff22f2a8d114f7e5970afbd9c904fe85e702fee9f17fcdfb7fa0af66ed9922a4b321d69914c98509aceb06edd7038ef901efaf7b9338ff21cb230bb30199001901bf010f890200050df501f502000bbf2ae7098621e0a3f3b0b314a095c59d85099aa18898eb06e0879789d70388e0adb2f901ebd3b4ebaf7bb7f181b1388de1f4ff21d587c6990b9cad97b30988f8dbf50985d9f6810382fdc9a70381f3a7ab01e89892b169c593ff4db2dbbb239786d5158deab30b879fad0583a5c30381fcf50180d4a70180a6ab67d9bd22c8bf21d69914ded909b6d706f4f303929d01f1ab7b9339bb21cb230bbf019f001a01bf01f401000503a001e502000bc92af1098621fdd39ca3b514b1e590fbd309a2a2aacfbd06e5f785d3f1038bb68e9abf01eda0bbdcd97ca3a5b0c738becb968921f2ad8d9f0ba68f84b50990eaf5e3098dc9a6f70385cea7a10384c38cfd01e9e297c76aa0ff894df687ed23b5d58315a099b50b90eeeb0587d5a50384cce30181c4a1018195fd68b3db22e6c921d69914f0df09bef106faf50394fb01f2fd7b9339ed21cb230bc9019f001a01e101e40102000013010101010118182106030103010116020e05020201130202021a20000804f801e102000bcb2af309862283c38aedcf14b5a8a08ec909a3efb1c0e706e78db5afc3038bfabb95cd01edc9bd8cfb7cb8e386e538c8ad838b21f89b81ed0ba88980cf0992b4faf9098f92e3f5038691d3d3038586a1a701ea8acbe56ab3ae8b4e83c3f723bbe4d915a3efcf0b92e5910588c59f03858ff90181dad30181aca768c5e122eccb21d69914f4ad09c0c306fc8f0395c101f3a77b9339f721cb230bcb019f001a01b901e0010200000edb02000bcf2af7098614bcaebeb4b509a789bfa3bb06e9ba94e6e7038d83958be901ee9bbfedbf7ce3deb3a138dbf0dd8f2283f6eb890babfcf9830995c985a50992a5ddf1038798acb703868cc9fb01eadbb4a16ad88c8f4e9ebc8b23c8848515ab9c830b96d1dd058aa593038696a5018287b70181d8fb68e9ed22f8cf21d69914fbc909c3e706fec30396cd01f3fb7b933a8b21cb220bcf019f001a01e001da010200000f010202051804142e0216171a020e00000011040302191506141502022e1a010e26000a0da8010bd12af9098614bff1cdc7ab09a8d6c694e506ead0c4c2b9038dc7c286f701eec4c19de17cf99c89bf38e5d2ca912289e4dfd70badf6f59d0997938abb0993ef9aef0387dbd8e90386cfdea501eb83e8bf6aeabb914eabf89523ce93db15aef29d0b98c883058b958d0386d9bb01829de90181efa568fbf322fed121d69914ff9709c5b906ffdd03979301f4a57b933a9521cb220bd10196001a01d901d70101000002020101161b18090204020202012904040c010502020301181e00070bd0010ed102000bd52afd098614c6f7ebed9709abf0d3f7b906ecfda3f9dd038ed09bfd9301ef96c3fea57da497b5fb38f996a4952295c0c8f30bb1eaedd1099aa794e709978294eb0388e2b1cd0387d686f901ebd4d0fb6b8f99954ec6f0a923dab38715b69ed10b9cb4cf058cf5810387dfe70182cacd01829bf9699fff238ad521d6991586b309c8dd07829103989f01f4f97b933aa921cb220bd5019a001a01b601d00100050a92010bdb2b83098614d1c199a5f909b0d7e8cbb706f0c0b38cd303909da2eebd01f091c88f8b7de4d0b8d53996bbeb9b22a78aa6dd0bb7d8e29f099f85a4a9099bdecbe5038aacb6e303899fc3f701eccdedd56bc6a69b4eefa4c723ece28915c1a19f0ba297c1058fc4ef0389a9a901838de30182def769d691239cdb21d69915919d09cdd30785df0399f101f5f77b933ac721cb220bdb0196001a01b701c701000601b701e72b8f098614e6d3f497bd09baa691f3b306f7c6d1b2bf0393b7b0d19101f287d0b0d77ee5c2be8939d186f9a722ca9de2b10bc3b4cbbb09a8c1c3ad09a597b9d9038dc0c18f038cb2bdf301eec0a78950000501b7014fc08d832491c08d15d7a6bb0baddda510000501b7018cbcad0184948f0183e4f36ac2b523c0e721d69915a6f109d7bf078cfb039d9501f7f37b933b8321cb220be72c001a01b701b501000504ae010bf32b9b098614fbe6cf898109c3f4bb9baf06feccefd8ab0396d1beb3e501f3fdd8d2a37fe6b4c3bd3a8bd287b322edb19e850bcf90b4d709b1fde2b109aed0a7cd0390d4cbbb038fc5b7ef01f0b2e0bd51000601bb0190f5bf24b69e9115edabd70bb9a3890f000501bb018fcfb101859abb0184eaef6baed923e4f321d69915bcc509e1ab07949703a0b901f9ef7b933bbf21cb220bf32c001a01bb01a3010100000e9902000bfb2ba309861589f38bd4d909caa8d6e0d70783a6aec6f30398e2f2a09d01f5a1de93ab0180bcab9cb53ab2d9bbbb2384e8f0bd0bd6f8a5bf09b8a5f78909b4f69bc50392e1fd830391d2899701f1d4b1b55b000501bc0150c6e5e724cedce915fc84bf0bc0fca110000501bc0191dc890185f4830185c4976bf6f123fcfb21d69915cafd09e7f306de8503a2d120000501bc013be721cb220bfb07001a01bc0198010203000602f401000c872baf0986159f85e6c69d09d3f78088d3078aacccecdf039bfd8082f101f797e6b4f70181bd9da1e93aeda4c9c723a7fcac910be2d48edb09c1e2968d09beaf89b90395f687af0394e5839301f3c6eae953000601b80197cea324f3baed169289db0bccc2850f000501b80194ef8d0186faaf0186ca936ce39524a18721d69915e0d109f1df06de8503a5f520000601b801a321cb220c8706001901b8010e8701010000000c8d2bb5098615a9cf93feff09d8de94dcd1078defdbffd5039dca86f49b01f892eac5dd0181fdd6a4c33b8aca90cd23b9c689fb0be8c283a909c6c0a5cf09c38bc0b30397c08cc50396aec09101f4c087c359000601bf01c082c12585e9ef169d8ca90bd2a4f70f000501bf0196b8cf0187bdc501878d916d99a724b38d21d69915ebbb09f6d506de8503a7c720000601bf01c121cb220c8d06001a01bf01ff01010000010700810dfb02000c912bb9098615b0d5b2a4eb09dbf8a2bfa507909cbbb6f9039ed2e0eab701f8e4eda6a10182a8d1d0ff3b9e8dead123c5a1f3970becb5fbdd09c9d4affb09c69ebaaf0398c6e5a90397b4e8e501f590efff01a18ec6e151dafad52592899b16a4b8dd0bd691c306eaf2db0397befb0187eaa90187b9e56dbdb324bf9121d69915f2d709f9f906de8503a8d301eb8d7b933cd521cb220c910b990b950983038101e701a5694d372321150f0b07050301130dfa010201c200370101000100
      (by decide) ⟨726, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1429component_01Block72 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1429,1,true⟩,⟨1433,2,true⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 159 0xe89020100000e810800050601fb0100050601f50100050601e90100050601e50100052001db02150602164c02010119130201010111040202121500055001d50100050601c50100050601c10100050601b90100050601b70100050601b30100050601ab0100050601a90100052601a30206011817190b080900060c01180c01040205000501010118050200000d99020100000d8302011000450101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1429component_01Block73 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1429,1,true⟩,⟨1433,2,false⟩],1435,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1429component_01Block72 (.nil))
      29 185 0xfaf0200052101a1020502181227080202021812010613020410050f9f020300000f991c0005060195020100000f8b0700050601f70100050601e50100052101e30208010401011701261c0629040f09030110050ee11600054101dd0100054101d90201051305013018184601010e064c020c040712050200000ed3021508061314080218130201010118210303020501010116050ed1020300000ec93c00050601b70100050601a5020100000e9b02010900370101000100
      (by decide) ⟨717, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1429component_01Block74 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1429,2,true⟩,⟨1433,1,true⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 159 0xe89020100000e810800050601fb0100050601f50100050601e90100050601e50100052401db020b02041b08080c181402010118180b02020202020103161900054b01d50100050601c50100050601c10100050601b90100050601b70100050601b30100050601ab0100050601a90100052101a30202110c019d040501011415060a04040202030112050200000d99020100000d8302012400450101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1429component_01Block75 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1429,2,false⟩,⟨1433,1,false⟩],1435,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1429component_01Block74 (.nil))
      29 181 0xfaf0200052301a102190103011a12041a0d041b040d040415060112050f9f020300000f991e0005060195020100000f8b0700050601f70100050601e50100051f01e3026d04010a14183017010e0a1701010e050ee11400053d01dd0100053d01d9021b010101010b0b2d040f04020202191601030f0814050200000ed3021504060112172f0402010112051d0c0910050ed1020300000ec93800050601b70100050601a5020100000e9b02010900370101000100
      (by decide) ⟨717, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1429component_01Block76 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1429,1,false⟩],1431,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1429component_01Block69 (.cons fangEightIntervalAt1429component_01Block63 (.cons fangEightIntervalAt1429component_01Block57 (.cons fangEightIntervalAt1429component_01Block51 (.cons fangEightIntervalAt1429component_01Block50 (.cons fangEightIntervalAt1429component_01Block49 (.cons fangEightIntervalAt1429component_01Block75 (.cons fangEightIntervalAt1429component_01Block73 (.cons fangEightIntervalAt1429component_01Block71 (.nil))))))))))
      30 2146 0xfad02000503d8010b05010f017009070e09000509a5010f9f021601011a1d0409000507d2010f01090c04000508c3010f9d0204020101130608020850030101011d1410050f8d0216010308041c06080421000505af0110030204070114050f8b021109070d02013f0b041b07080101060110050ef9020103010202031711053d1301100d0b01060212050ef3021f100109071007043f0005048a010b020302050106000509a50118050eed02150101012012090203120b0b0502010110050ee1021511121002080302010208050a100105010112050ed7022e02101009023700050a9f010c03030904030112050ed50201231704010110010a05090104040e050ed1021f000506a60113020e023911040201021d0108010814050ecf02010a26490202151b0005019e0103010e050e05000509a601102905020f01200907090403300a0712050ec50204020d03021750170e0b010501010e050eb702010101110208040210090403100a040703010402010116050ea7020d040202250202021001041707010e050e9f020202200a074002070103020905120164000509ab010e9302101010020502010102130902030203020406010114050e8902030f10014504050101120e050401030410050dfd021504040310090405040101013d000601fa010dfb0203000603f601030f01200d030f280309000603eb01310a0303011a050df70201030201512d010239050b080c050df10212060911060a0605030125000502b401070e010108080116050ddf0208051b060904034e01100a0708090e050dd91e000605aa01020b13020b024f01110f01100112050dd30210010d020109170504031c0005058c012006040101010216050dcd02050301020112090402010e321d03100d030d1e0005019001c502171011030d030209000507a8010e10011310050dbb08000501db0105069c0102010a06202e0101021d010f0216050db911000502bb010e250e09300202030d1b17010d02010114050dad1400055c01050b02090104034e01320e050da3020b02050e0d0201020e0302040402010a04120a04020116050da1022a000705bb0109060109073f1001250404030114050d9d0212000567010d020e0101390a0b022e0410050d850202020210021f01430b01010120050401060112050d8302100f010d031201022f000501cc0109061305010302030116050cff0204020201100f130102040110050a07030204060214050cf9022700075f0104030d02010f01490403020e0f0e0416050ce50214000504a7011a064d0d010401010901060f1212050cdb020b02010f0119050c050b060917010e050cd502060b03100d120c2c000501be01070906010803020414050cd3020d000503af010201090601090202020a073f0a05010120080918050ccd170008049e011207070e3a110202131b020b000501cf01c902120c0c0610100b0203090705040302010105040814050cc7020a08020101010a171c03012504080e050cc1020a04031b050f0f1219080a050cbd020a0202021e030a04020c0201010910060109070114050caf0207020202171b010d0211050406010504070112050cab021904030907101774000903ca01060b02010101080701011a050ca3020f020202020a061a070d010110180402010312050c9f02010610022d10110702010102320005028301050c9702050f0309090b020b000501840103100f010805030114050c91020907191e040203100209020209021b000601df0114050c8d02040102080005029d010631092c04460a0810050c87020412010d030f010904020110090403051d000501010216050bfb021102020307191007020202030f06040501060301060216050bf3020401010a17100903020101020e0f01070301020414050be702020410072d100231390702020506010110050bdb02040302011105040403020d014d020e031d0412050bd50201016800064e011f020d3b0a090213101112050bd10203010101090503201700055f01200b02030112050bcf020401012109070503010301010101100d010101071e0007018301021c050bcb0206000825011d030d3b110202020109070f0603010818050bc90211030101010e1216021e00074d010e02050404020105040202041c050bbf0202120006370109160e080405000550011202020904020101011a050bb30209020509150b0c030103020101190709070112050bad020101022800050101010a0f0104020c023b1105011119070118050bab02040601090709071049020201010a0402010f01080104030118050ba702018b0000041d131903015f120402191302030e0503031249000702fc010f9f02000ba72acf09862199e5c4b5fb13f5f08fb9fd098784b5c8f306d1fadabdff0382ac91edd101e7e7a4a89779b68cf6c93798cbd8e7218ee0cef10b84f5c4fb08f6809ded08f2e89a9902fcd5b4cf02fbcdb3b301e4b39fc967e8dfe74c918ac322cdcacd14e1dffb0af093e504f8e68b02fbd6ed7ec7cf7e9ab36680f52280a721d69914b3b109a2ff06e6bb038bd501edb37b9338c321bf230ba7019e001a01ba019e01020000000bab2ad3098621a5c5a1caaf13fcf6addfe9098a9ec3abc706d4a7b9f5a30383b4ebe3ed01e8b9a788db79e188a38537ac8fb2eb219abcb88d0b88e9bdaf08f994a89908f5fb949502fddc8db302fcd3dc8701e5848885688dbdeb4cac82d722d9e9f914e98caf0af480b104fac5ff02fcdd997ef4b37ec78766a581228cab21d69914bacd09a6a306e8ef038ce101ee877b9338d721cb230bab0b990b950983038101e701a5694d372321150f0b07050301130f970101bc001363010ee70200050601d50100050601c50100050601c10100050601bb0100050601b70100050601b10100052301a9021204141f230204020203100813020f07020412050ea7020300000e97020100000e8502012600390101000100
      (by decide) ⟨715, rfl⟩ (by decide +kernel)
end

theorem fangEightIntervalAt1429component_01_closed : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1429,1,false⟩],1431,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  fangEightIntervalAt1429component_01Block76

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1.H1 := by
  change rawFangClosedBelow [(3, 1, true), (5, 1, true), (7, 1, true), (11, 1, true), (1429, 1, false)] 1431 3 (10 ^ 21)
  exact box_closedBelow_iff_raw.mp fangEightIntervalAt1429component_01_closed
