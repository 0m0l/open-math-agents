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
  private theorem fangEightIntervalAt1439component_01Block0 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1439,1,false⟩,⟨1559,1,false⟩],1561,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      13 449 0xf36010b02040202031818170809020102021915031102020416050219000f3301bd0100050601b9020100000cb1020218060c0d290402010f0917010c080201021205021d000601010a0380019f2ccf0986029381eae1a30190878794bd41bdb1e6b327a4ead7850d8ca3c7d70ac1b9b9db09d9f1bac303c0bde8c9039dfb93c1028d8bbedf01b1b4e3e559d994f528e2dafb18bb9cfd0ce895a307c3b3c703bfa8db01958dc90189d0c16ebbdd24e99f24d197168bf90a85b706e1d303acbd73000601a0019b21dd1e0c9f06001a01a001bb01010000000ca32cd309860293dbd8c9970190b68ff5c941d2e4a9e727b1d5e5f10d90c7a1fb0ac4f187ef09dd879db703c1d0ada5039f82b4bd028de3b4e301b1eedfd159f6bca128f0848f18c39c890cecad9707c5eeab03c0baef0195bea50189fdbd6edfe924f5a324d1971693950a88db06e1d303adc901ec8b7bd53daf21dd1e0ca30c970b9f0983038101e701a5694d372321150f0b07050301130cb7010100000201030101a900052901010f040501840601020101010c24130203011a000000701700050c01011910081602120201010101182a03020101181300090d010caf02010400110101000100
      (by decide) ⟨780, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1439component_01Block1 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1439,1,false⟩,⟨1553,1,false⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      13 837 0xa5c01030101010400050c01220502071772020108000504b9010a0d0101011c0600075a010501011f01102807000504840118170101090d0600205a010100000cc3020207000503db010201110711040101740201010129070d040202041a1500051c01bf020b080203112a1c02030201121c020d010405010214050200000cb7021e00090683010b01dc01cb02000c972cc1098603c6a1c6d9ab0290c7aab5cd018ee2a8c0d340f2c0fabd26f7f3e38b0cfda6cbd90ab5b6e89509d3c5f4db03bcbcf887039becd1c9028ad7e1d101b0c0ec8d58f2cb9b28b48af5189fa0930cd9c1cd58000501d801bba9950193e3870188f6c96df3c524d19724bf9115fdc109feef06e1d303aaa520000501d8013cf321dd1f0c9707001a01d801ca010200000c070202491302150105110402010d0605011200000003030217470217013e081a24220b03010903122e000b01e4019f2cc9098603c8cbf6c2930291faadc1a5018fc08bd2fb419d90f7952791bdadf30d85e9e4d10abca2d3ad09d9f1bac303bee0f18f039dfb93c1028c86f78901b1b4e3e559acfd8328ced08d18af96bb0ce1eda554000501de01bdccad0194c48f0189d0c16ebbdd24e99f24bf91168bf90a85b706e1d303acbd20000601de019b21dd1f0c9f06001a01de01c101010000110103010101301809080202010116180101010d090101011800000002010101012f0117010b0602010201013d01020102010203183a000a02bb010ca32ccd09860292d3ef8791018feefd9c8f41b2b8f5c1279ea293a70d8a8bb18d0abfd8c8f909dd879db703bff2edd3039f82b4bd028cdec1e501b1eedfd159ca95f728dbf2d918b791cf0ce683914f0005019401beddf90194f4d30189fdbd6edfe924f5a324bf911693950a88db06e1d303adc9200006019401af21dd1e0ca306001a019401bd0100050194010cab2cd5098641dd88f29927b7ebde8f0d92ceca850ac6c4b49109e3b2e39f03c296e6db03a190f6b5028e8dd79d01b2e2d7a95a84c7df28f6b7f118c787f70ceeaee907bae5e903c181910195d5db018ad7b56fa881258dab24bf9116a1cd0a8fa306e1d303afe101ec8b7bd53dd721dd1c0cab0c910b9f0983038101e701a5694d372321150f0b07050301130cb50101019100150101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1439component_01Block2 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1439,1,false⟩,⟨1549,1,false⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      14 904 0xcd702020401010203170f030601110601303d0407300e03050102181c00264a010b018101d7021d05010106052517010b0006410101012f01010c0d16050200000ccf0e00050601c7020103000504d8010100000cbb020600170789011d2d030c030202010102011316020212030103010101160000001a09191610091601010118090a0202010c0d122d000a06c6010c912cb7098607e0fbd884a703c3accaf6a9028ee7c6c6ff018ded8cc9e140bd9cfecf26d7f7e5c90cf2d2ccc30aacf0829709cee5a0ad03b9d080dd039aa1e08f0288fce6eb01afe9f2ab58a9ccf92892f4b7188baca10ccf8aff05de90d103b8bd970192e9dd0188b38f6dbdb324bf9124b38d15f2d709f9f906e1d303a8d30180000601a901d521dd200c9106001a01a901d5010100000ccf02000c972cbd098603c58be581bf028fedbccdd9018eb39fdfc740dd8eb78926eb88d49f0cf982f1b50ab1ff9a8109d3c5f4db03bbaab3ab039becd1c90289ffebcd01b0c0ec8d58d5a3ef28a6e1e11897a1870cd5a9d95e000501ad01ba97810193b2ab0188f6c96df3c524d19724b38d15fdc109feef06e1d303aaa520000501ad013cf321dd1f0c9707001a01ad01ce01020000010700810cc702000c9f2cc5098603c7b5b2bb870291a084d6d1018f90e3fccf4187d0ad812784c9e7e70d81c3a2cd0ab8e8e4b909d9f1bac303bdcdcc93039dfb93c1028baec7a501b1b4e3e5598fc2b728c19e9918a7928f0cddd2d107b8ab8503bcb9b9019493930189d0c16ebbdd24e99f24b38d168bf90a85b706e1d303acbd01ec8b7bd53d9b21dd1f0c9f0193001a01a301c6010200000cc302000ca32cc909860291f9a8db8d018fbfc68b93419cf1a7fd2791aab1cb0d85e3bb990abc9dc9d509dd879db703bedf98c7039f82b4bd028c85f59101b1eedfd159acd1db28cebcb518af8ad30ce1e78d07c5eeab03bdcad50194c3c70189fdbd6edfe924f5a324b38d169395740007019a01adc9020006019a01af21dd1e0ca306001a019a01c201020000000cab2cd1098601909d8aa89b41c7b39df527aaebc5930d8ea3ecb10ac387948d09e3b2e39f03c182b1af03a190f6b5028db4d0e901b2e2d7a959e6f0a328e8f8ed18befbdb0cea908507cae3f303bfed8d0195a4af018ad7b56fa881258dab24b38d16a1cd0ebefb07a3e903afe101fe917bd53dd721dd1d0cab0c8d0b9f0983038101e701a5694d372321150f0b07050301130cb90101019d00190101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1439component_01Block3 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1439,1,true⟩,⟨1543,1,false⟩],1545,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      15 1129 0xce10200054201dd021701183e010208000703f10117070b0103020d010a0101180c00051c01d7020908072d0311070c060b000603ce01181602180114050200000ccd0c00050601c9020100000cc1020109001001010b01e801e102000c8d2cad098607dac9a3868103c0b8ca8eaf028d88acbbe9018cf897a5b740888acb9926b886ad8f0ce8828f850aa4ac859109cbcfbdb903b6e481db03999abf930287a2b49d01afaff6bf57e0e6df27f1e8f117f7bef70cc4d7e95e000501e401b5d2910191f0db018886936d99a724b38d24a18715ebbb17000701e401a7c702000601e401c121dd200c8d06001a01e401e0010200001b0201181302180f030301030101170113040e0a01011600000005430c05010201010101090e0114010101010d0c1434000b01e201912cb1098607dd8fafc49503c1cce787db028de1a49e9d018da6e29c83409da1818d26c4e0cdbb0ceca099e90aa7df91e509cee5a0ad03b7f585f7039aa1e08f0287f9b6e101afe9f2ab57fde7cb27ff80c517ffb3c30cc8ea9d5a000501e201b6e2e50192a0f70188b38f6dbdb324bf9124a18715f2d717000701e201a8d302000601e201d521dd200c9106001a01e201db010100001d0600060101012d0318090501040218030f0404180101180000001f1d180c1c03181a0201050a040302011026000a05ba010c972cb7098607e0f8c2a1b303c3ab92bddd028ee6d7f1eb018decd2cdf540bd82d1fb26d7e7fdfd0cf2cda9ff0aacebe4e309d3c5f4db03b9cecca1039becd1c90288fbfac701b0c0ec8d58a9a8ed2892e483188ba2b50ccf85eb5b000501ad01b8bbe30192e9a10188f6c96df3c524d19724a18715fdc117000701ad01aaa502000501ad013cf321dd200c9707001a01ad01d5010103000701ad01cd02000c9f2cbf098603c5d3ccb0b5029098c7b6d3018ec9e8bb8d40e7afbde326f19cbed50cfb89bfc70ab3d1fe8b09d9f1bac303bbf0d4d9039dfb93c1028aa9ffcf01b1b4e3e558e3aac528ad93ab189b8bcd0cd7aad358000501ad01badd8b0193c9d90189d0c16ebbdd24e99f24a187168bf917000701ad01acbd02000601ad019b21dd1f0c9f06001a01ad01cc01000901ad01c902000ca32cc3098603c6e7e9a9e10290f1bf9987018ef8b3b1d940fcc5f3d726fdf6df810cffa7caab0ab7858adf09dd879db703bd81d8f5039f82b4bd028b81829301b1eedfd15980abb128baaaff18a380990cdbbd8758000501a701bbeddf0193f9f50189fdbd6edfe924f5a324a18716939517000701a701adc902000601a701af21dd1f0ca306001a01a701c801000801a7010cc102000cab2ccb09860292a3aeddef018fd5c99ef141a6f2dfbf2797ab9fd90d87e3dff30abdeba48709e3b2e39f03bfa3e1ad03a190f6b5028caf879b01b2e2d7a959baad8928d4daa718b2e9b10ce3e1ef07b4d2ef03be8f870194daad018ad7b56fa881258dab24a18716a1cd0ebefb07a09b03afe101fd937bd53dd721dd1e0cab0c870b9f0983038101e701a5694d372321150f0b07050301130cc0010200000107008101a700190101000100
      (by decide) ⟨772, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1439component_01Block4 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1439,1,true⟩,⟨1531,1,true⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      21 1392 0xcf502000c872c9b098607cf8deaeea703bb9dc7eca90289f891c0ff018ba6c68fe13fa8e5d8cf25fef09bc90cd4fadec30a95868c9709c6eee98b03b1d7aedd0397cfcdd902849ae8eb01aed8fcdd56dea2f927b6beb717d3f2a10cb284ff05d0f6d103b0c797019097dd0187c2d96ce39524a18723fcfb15e0d109f1df0798ff03a5f50184000601ac01a321dd200c8706001a01ac01f401020000000c8d2ca1098607d2f396d4ed03bcfa95f883028afcc0aeb5018bebf0f9eb3fc8a7daa52691e4cfe30cdba1c5a10a9a8dd5bd09cbcfbdb903b3af9cbf03999abf9302859caad901afaff6bf5789b8f327ca8e9d17dfd5ab0cb89ab561000501ac01b29ebd0190dfbf018886936d99a724b38d23fcfb15ebbb09f6d50798ff03a7c720000601ac01c121dd200c8d06001a01ac01ed01000509a2010c912ca5098607d5b6dec3f103be8d9faabf028bd4dfccd9018c9a8dc0c73fdda98689269eb29d9f0cdfbbb4b50a9dbdb18109cee5a0ad03b4bf90ab039aa1e08f0285f2d6cd01afe9f2ab57a69cef27d798e117e7c2870cbca8d95b000501af01b3ae8101918fab0188b38f6dbdb324bf9123fcfb15f2d709f9f90798ff03a8d320000601af01d521dd200c9106001a01af01e9010100000ce302000c972cab098607d99c8aaab703bfe9edb699028cd98eba8f018cdfb8aad13ffceb87df26b1a6d1b90ce5e29b930aa2c4faa709d3c5f4db03b696fe8d039becd1c90286f498bb01b0c0ec8d57d1b2e927eae8c717f3a5910cc2be8f64000501b301b585a70191d78d0188f6c96df3c524d19723fcfb15fdc109feef0798ff03aaa520000501b3013cf321dd200c9707001a01b301e201020000010700810cdb02000c9f2cb3098607dea39a88bf03c290809b91028e89ccf6d7018dbbf1b88940a6eddfa726cac1ecb10cee95f9bb0aa9a4b1af09d9f1bac303b8b6e5e5039dfb93c10288a0f0a301b1b4e3e5588afae12884fdcf1882fec90ccadad768000501de01b7a4af0192b6e50189d0c16ebbdd24e99f23fcfb168bf90a85b70798ff03acbd20000601de019b21dd200c9f06001a01de01da0102000024260a2a04011602011104010106070108020101140000001703010101164503021418010202070a0201020101011634000b01e001a32cb7098603c3a389cdcd028ee1ec94fb018dea8dfee540bbef8b8b26d78fb9ed0cf2afe8cf0aacd48cf309dd879db703b9c6d9d1039f82b4bd0288f79c9701b1eedfd158a7dedd28928893188aeba50ccee8fb54000501e001b8b3f30192e6d10189fdbd6edfe924f5a323fcfb16939517000701e001adc902000601e001af21dd1f0ca306001a01e001d501010000040f020f212c03013003090302010404010112000000111c00050b01182c040d0202020101010101191003051402010214000c01dc01ab2cbf098603c5c99cb2c5029092aad1c3018ec6c78c9d40e5f1e2d326f0aad4e50cfae3c6f70ab3b3c3fb09e3b2e39f03bbe6c1a903a190f6b5028aa3f3ff01b2e2d7a958e1a6d528ac9d9b189ac4dd0cd785c354000501d601bad2fb0193c6a9018ad7b56fa881258dab23fcfb16a1cd17000701d601afe102000601d601d721dd1f0cab06001a01d601cd01010000010101011e7f1b041c16030c09040e000000090a0301010130180f0203020101171502020c040102010202011a32000a01a7010caf2cc309860290eac9efe7018ef4e3d2f940faf38eb726fcf8a2a10cfefdb68b0ab6e39fbf09e6c8c69303bcf6b59503a29897b1028afa9ff301b39cd39558fe8ad128b9a7df18a2b1b90cdb93e707ada2c303bbe2bf0193f695018b84b16fcc8d2599af23fcfb16a8e90ebefb0798ff03b0ed01fb977bd53deb21dd1e0caf0bfb0b9f0983038101e701a5694d372321150f0b07050301130cc90101019d00210101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1439component_01Block5 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1439,1,false⟩,⟨1531,1,false⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1439component_01Block4 (.nil))
      20 194 0x13018c01e501000d018c01180106120730080a0102033907010701101100070187010e070404010111480402011913020315010312130007018b010d040501121c1b1e12160101100d00066a0102140200240187010cf50200050601ef0100050601eb0100050601e30100050601db020100000cd702066209019c100c0d0407010a1400051e01cf021b02010102181b111305020101010101181101120c0116050200000ccb021d1f18060a17020302011911060118011005023300250101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1439component_01Block6 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1439,1,true⟩,⟨1523,2,false⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      22 66 0xd8d0200050601ff0100050601f90100050601f30100050601ed0100050601e50100050601df0100050601d70100050601d3020100000cc502010900290101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1439component_01Block7 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1439,1,true⟩,⟨1523,1,false⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1439component_01Block6 (.nil))
      23 1462 0xd8d02000bfb2c8709860aa0bacacff707c2bc83c39303b5be98effd0286bef5a9cb0189bfb7ae953ebfdefddb25bfec989d0cbff9b2df0a8497c2c309bdadc0af03ac87ebc10394b9eae50280eb8da750000501b90155ceaf8d26f589e317acd2d50c9dbdcb05c7cac503aaf9c3018ea8c10186bbe56bf6f123fcfb23e4f315cafd09e7f30798ff03a2d101fb977bd53be721dd210bfb41001901b9010d8c02000909c401ff02000c872c9309860aaadfa9ecf307ca81d1f1ff03b8f58df9d10288c6a1fc97018ac9b0a2c93efeb8ece725e5bbdaf10cccbec8fb0a8e9ff2ef09c6eee98b03afb5a6a50397cfcdd90282ece3e301acb791c156a4a1a1279c8f8f17c489890ca9e09705cd94b903aea5ef018fb7a50187c2d96ce39524a18723e4f315e0d109f1df07949703a5f50189000601ac01a321dd210c8706001a01ac01fe01000602db018d2c99098607cde4b989b503bad0c8bebb0289c9f8a5bd018b8eacdce33f9de5e4ad25f8a3bc9b0cd2e194890a93a48b8509cbcfbdb903b18c83d703999abf930283edcf8101afaff6bf56cf9aab27afd1e517cfe4a30caff1bd5a000501af01affc85018ffed7018886936d99a724b38d23e4f315ebbb09f6d507949703a7c720000601af01c121dd200c8d06001a01af01f7010005048701f302000c912c9d098607d0a6a8c3d903bbe2efc1d7028aa1dcc181018bbcaaae9f3fb2d989b12684e8d2b70cd6f89bbd0a96d1c5e909cee5a0ad03b29b97a3039aa1e08f0284c3c19501afe9f2ab56ebeb8727bcd3c917d7cbdf0cb3fd815e000501ac01b18ae90190aea30188b38f6dbdb324bf9123e4f315f2d709f9f907949703a8d320000601ac01d521dd200c9106001a01ac01f201020000000c972ca3098607d4898fdb8f03bdbeaa86c1028ba5b2eaa7018c81a6e8b93fd28680f72697d0b3e10cdd9ae6cb0a9bd5ddff09d3c5f4db03b3f1f4d5039becd1c90285c4acb301b0c0ec8d5796e49127d0969f17e3a6f90cba8ea761000501ac01b2e0ff0190f5d50188f6c96df3c524d19723e4f315fdc109feef07949703aaa520000501ac013cf321dd200c9707001a01ac01eb01010000000c9f2cab098607d98ceecfd703bfe2f88cf9028cd4fba1af018cdda28bb13ffbeccaff26b0dae0990ce5c8f5b30aa2b0d3c709d9f1bac303b6909bed039dfb93c10286f090db01b1b4e3e557d085c927ea99e717f2f5f10cc2a5af61000501af01b4fec70191d4ed0189d0c16ebbdd24e99f23e4f3168bf90a85b707949703acbd20000601af019b21dd200c9f06001a01af01e3010100000cdf02000ca32caf098607dbcede89fb03c0f59f9095028dacdfbcf3018d8b9fdced4090dff08326bd9ff6b50ce9dffce70aa5de8eab09dd879db703b79fafb9039f82b4bd0287c682ef01b1eedfd157ecd6a527f79bcb17faddad0cc6b0f364000501a901b68dab019284b90189fdbd6edfe924f5a323e4f31693950a88db07949703adc920000601a901af21dd200ca306001a01a901de01000502d701d702000cab2cb7098603c399ed96cd028edca7f3fb018de79affe540bac6ba8b26d6aaa2ed0cf28e8bcf0aacb983f309e3b2e39f03b9bdd6d103a190f6b50288f1e79701b2e2d7a958a5f7dd28919f93188aaca50ccec7fb58000501ad01b8aaf30192e3d1018ad7b56fa881258dab23e4f316a1cd0a8fa307949703afe101f9ef7bd53dd721dd1f0cab2c001a01ae01d601020000010700810cd302000caf2cbb098603c4ac9499e9028fb48c8fbf018e9598d1a140cfb9df8f26e2efb9890cf6a593830aafe6bed709e6c8c69303baccea9d03a29897b10289c7d9ab01b39cd39558c2c8b9289ea0f7189293e10cd2d3bf07a8acfb03b9b9d70193939d018b84b16fcc8d2599af23e4f316a8e90ebefb07b8a303b0ed0283db0182f13deb21dd1f0caf0bf30b9f0983038101e701a5694d372321150f0b07050301130cd2010200000cc30211031010100c01030d030d03050202030201010114050cc1020301d0002b0101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1439component_01Block8 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1439,1,false⟩],1525,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1439component_01Block5 (.cons fangEightIntervalAt1439component_01Block2 (.cons fangEightIntervalAt1439component_01Block1 (.cons fangEightIntervalAt1439component_01Block0 (.cons fangEightIntervalAt1439component_01Block3 (.nil))))))
      21 370 0xce10200054001dd023f02060118300a0601030201011502011701090805010101181b00051a01d7023d04041436010b02040b0005018f013001100904000546010ccd0200050601c9020100000cc10208001702b601091e0115040202104802020101020201151b1107011205021500076501b102030101011603111f0c0302020202011811070e01020403011805021d00063d0102020101180113052702020201010118260102010102010101011a0000001902020117010b0d0a0e100102010201012803050c0b01011837000a01a1010ca32cdb0986019194fe97c141fdf3c4ef27cbc5a9a90d99978de30acbe786b709dd879db703c3f7d7bd039f82b4bd028f94ce8b01b1eedfd15ab1c4d9298af0d718d3aa810cf4e59f07c5eeab03c2e1b70196a0bd0189fdbd6edfe924f5a324e99f1693950a88db06e1d303adc901ec8b7bd53daf21dd1d0ca30c9f0b9f0983038101e701a5694d372321150f0b07050301130caf0101019700210101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1439component_01Block9 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1439,1,true⟩,⟨1511,1,true⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 1972 0xda502000bf32bf309860a8fa8819fd307b5f2d69fdf03afe2d5dff1028388809ff70187d9c396e93dd79ec4c7258192a9910cab868ddb09f3b49ccf09b781fac703a6bc89c50392aba8ed01fdbdd2c3739c82cd54bf9bc126b480ef1785cda90c8983f705bea4d903a5afcf018cbac50185e1ed6baed923e4f323c0e715bcc509e1ab07949703a0b901f9ef7bd53bbf21dd210bf30195001a01b501a401000501b5019b02000bfb2bfb09860a968ef689db07baf1abf68703b284fcd8c90284b697cedf0188b4e1da813e80dafaaf259a83afe90cb3abe5a309fa88aff709bdadc0af03a8d88ffd0394b9eae501fee889cb4f000501b50154f8839926cdea9717958cc10c9192df05c1fcf103a7caf7018d98fd0186bbe56bf6f123fcfb23c0e715cafd09e7f30798ff03a2d101fb977bd53be721dd210bfb41001a01b5019a010200000d8d02000c872c8709860aa0a9a5a8e707c2afacb7c303b5b8b78dcd0286bbbad4fb0189bdcfbee53ebef5cb8b25bfacf9ed0cbfe4a8cf0a8486ccf309c6eee98b03ac8299d10397cfcdd90280e7dc9755000601e401cd9edd26f4c89317acaba50c9da8fb0f000501e401aaf3f3018ea6d10187c2d96ce39524a18723c0e715e0d109f1df078cfb03a5f520000601e401a321dd210c8706001a01e4018c010005079f011021180c050103010116021602031501100005160116032f1e03070105030530030603040305011213000b0b95018d2c8d09860aa5b6bcf8ad07c68eacd8a103b79294a88f0287be8c9889018a8286b1973ede82f3b925d281deef0cc680caa50a8985dbb109cbcfbdb903add79ebb03999abf930281e7c5bd4b000501af0155f7ecbf2787f79117b7fad70ca3b48910000501af01acc8b1018eedbb018886936d99a724b38d23c0e715ebbb09f6d5078cfb03a7c720000601af01c121dd210c8d06001a01af0185010100000d8102000c912c91098607c8cdd7c3b503b8a3a7e4bb02889597efbd018aafd5d2e33ef2e18ead25debaa29b0cca93b6890a8cafe58509cee5a0ad03aee5a1d7039aa1e08f0282bce1814f000601af0194a0ab2794ebe517bfdaa30ca7bbbd0f000501af01add685018f9cd70188b38f6dbdb324bf9123c0e715f2d709f9f9078cfb03a8d320000601af01d521dd200c9106001901af010d80010200000cfb02000c972c97098607ccacd7e49303b9fd84fefd028997e9b2cb018af48cc5953f91eeb6db25f18f879d0cd0afd7df0a91aef3c309d3c5f4db03b0baa6c1039becd1c90283bccaa750000601ac01beee8d27a89ae317cba9d50cadc6cb0f000501ac01afaac3018fe3c10188f6c96df3c524d19723c0e715fdc109feef078cfb03aaa501f7f37bd53cf321dd200c972c001a01ad01fa010006048b019f2c9f098607d1abadbabb03bc9fabf7d5028ac680e1b3018bcfab88ad3fbbaaecc3268a808df50cd8d5afa70a988386eb09d9f1bac303b2d6acf9039dfb93c10284e781af45000501b00156f7d5e527c2848b17dae8ed0cb5d5b310000501b001b1c5eb0190c1f90189d0c16ebbdd24e99f23c0e7168bf90ebefb07aed303acbd02818b0181ed3d9b21dd200c9f2d001a01b001f1010100000ced02000ca32ca3098607d3ead8a5cf03bdb0bfb481028b9d8cb8e7018bfcfaa9f93fd08987b72696b8d1a10cdce89b8b0a9bad90bf09dd879db703b3e4b095039f82b4bd0285bc9cf34f000601ae019489d127cef8df17e2c8b90cb9dce70f000501ae01b2d3bf0190f1950189fdbd6edfe924f5a323c0e71693950ebefb07b18703adc90281df0181ed3daf21dd200ca32d001a01ae01ec01020000010700810ce502000cab2cab098603bfd2e6acd9028ccba3e7cf018cd898ed913ff9c5bd9f26afa9d7f90ce58df2d30aa281a3e709e3b2e39f03b680b6cd03a190f6b50286e6d3fb4d000601a701ccf1a927e8e28717f287d10cc1ebcf0f000501a701b4eee70191cfcd018ad7b56fa881258dab23c0e716a1cd0ebefb07b5ef03afe10283870181ed3dd721dd1f0cab2d001a01a701e401020000000caf2caf098603c0e3f9e985028da2afbf83018d85e88edd408ea3d89326bbe29ba50ce9a0deb70aa5abadbb09e6c8c69303b78eb9e903a29897b10287bbefbf46000501a10157e9a59527f5d6db17f9e79d0cc5f38310000501a101b5fcbb0191fee9018b84b16fcc8d2599af23c0e716a8e90ebefb07b8a303b0ed0283db0181ed3deb21dd1f0caf2d001a01a101df01000502ee010cbd2cbd0986028fd398b0f9018ea5bdc4a740d6edb6a926e7a886ff0cf7e2d7d50ab0fecfa109f1d4e0a903baffc58b03a5f1cae30289e68fed3a000601cd01ccdacf28a2ef811894f5e70cd48cf90f000501cd01b9eca10193a48b018ca1e370cab725c3bd23c0e716c28b0ebefb07c0d903b4d70286810181ed3eb123b51e0cbd2d001a01cd01d1010100001b080118301202010101101e030c050301020101140000002a0116020b1f03020103281703020101102e000a01a2010cc12cc10986018ed38ce5f340ebcbd19d26f3e0caab0cfbf5c3b90ab4a8d8f509f4eac39d03bc8dc8a703a6f8ebdf028abbabb101ab899dfd58e98ebb28afe3d5189cd5b30cd894ad07a0fccf03baf9f50193d3a7018ccedf70eec325cfc123c0e716c9a70ebefb07c38d03b5e30286d50181ed3ec523b51d0cc10be70b9f0983038101e701a5694d372321150f0b07050301130ccd0101019800310101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1439component_01Block10 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1439,1,true⟩,⟨1511,1,false⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1439component_01Block9 (.nil))
      27 110 0xda702000506019d01000506018d020100000d8702180e0a181714050513010a050200000d831900050601fb0100050601f30100050601ed0100050601e50100050601e10100050601d3020100000ccf021d030101011918210602071503150c0305081205021d00330101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1439component_01Block11 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1439,1,false⟩,⟨1511,1,false⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1439component_01Block10 (.nil))
      27 112 0xda702000506019d01000506018d020100000d87021a55020204010129070a0a0203010e050200000d831d00050601fb0100050601f30100050601ef0100050601e50100050601e10100050601d3020100000ccf02040501091004142d02012e01011008011005021b00330101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1439component_01Block12 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1439,1,true⟩,⟨1499,1,true⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      31 2344 0x1070081000be72bdb098615f4e3ffd6b509faf3a2e1bb07a6f6d59ce703a8fbe0f5e901fefdba93bf0185c7e7cda13cdae9a38f24b6bf95890c9295878309dfb7e2d709adc0d1eb039fe7f69d038f95c5f901f9beadab71b3cee55394e4b925e6c4f716d78fe10bf0d7bf05b39c91039eddd7018a9f9d0184daf96ac2b523c0e7239cdb15a6f109d7bf078cfb039d9501f7f37bd53b8321dd220be7019c001a01b401c3010005049c01b502000bf32be709860a8583a282d707aead87f0f303acabe0d69d028180d3cdab0186cfcaa2b53d98c4d5bb24dbc2e6bd0c9ec0f7bf09e9abeca309b781fac703a38ecee10392aba8ed01fbbbfc8772a6f2c953e9a9ad268cfbc316ee96f50bfce1ab05b8dae503a283a3018babe10185e1ed6baed923e4f3239cdb15bcc509e1ab07949703a0b901f9ef7bd53bbf21dd210bf30194001a01b501b4010200000dab02000bfb2bef09860a8be3a1c3bf07b3a6d4a8fb03aecbe0c1950282adb9f3f30187aa8c85ed3dc1d6f78324f49ac7b50ca6de97e709eff99dab09bdadc0af03a5a8b4b90394b9eae501fce585ef55000601b201a1d7a526a6cacb16fdc6ad0c84e7f305bcaf9d03a49cab018c89b90186bbe56bf6f123fcfb239cdb15cafd09e7f30798ff03a2d101fb977bd53be721dd210bfb40001a01b301aa01000602e901872bfb09860a95f3a0e4db07badd86fd8703b1fbe0a1c90284b0d3addf0188b1eedb813dffb2a9af25999e98e90cb38a88a309f9eda6f709c6eee98b03a8cf8cfd0397cfcdd901fee2d4cb4b000501b60154f69c9926cd81971794cdc10c90f1df10000501b601a7c1f7018d95fd0187c2d96ce39524a187239cdb15e0d10ebefb07a09b03a5f501fd930180e93ca321dd210c872d001a01b6019b01000502e9019502000c8d2c8109860a9afba0b5a907beb8a0a78d03b3d3e091e30285b2a08ad50188f5e085cb3e9ea082c525abe081c30cb9a080c109fee7abdd09cbcfbdb903aaa2b99f03999abf9301ffe1bbf94f000601b301a0bed326e09cbd17a0918b0c96f6d50f000501b301a994dd018ddc9f018886936d99a724b38d239cdb15ebbb0ebefb07a3e903a7c701fe910180e93cc121dd210c8d2d001a01b3019401000608d701912c8509860a9eaba095dd07c0f586c39103b4e3e0879f028688d39df90189a380f7a73eb2e993a925b88bf1ff0cbdaed0d50a828e84a109cee5a0ad03abafac8b039aa1e08f0280b680ed4b000601b001bcd5cf26ed848117a7e8e70c9af9f90f000501b001aaa1a1018e8b8b0188b38f6dbdb324bf91239cdb15f2d70ebefb07a69d03a8d301fee50180e93cd521dd210c912d001a01b0018f010100000d8902000c972c8b098607c4d09fed9703b6bbdff7b902878a9ffaef0189e6f2a1f13ed1d6ecbf25cacddad90cc3c4c8f30a8788898709d3c5f4db03ad82d8ad039becd1c90281b4e89b4f000501e70155e6f88927809fa717b3acb10ca0feef10000501e701abf487018ed1ad0188f6c96df3c524d197239cdb15fdc10ebefb07a9eb03aaa501ffe30180e93cf321dd200c972d001901e7010d880200050a9001030101011318051302740402012d0a050304020202160000000a0603010101023018100301021419030101100305011630000b0793019f2c93098607c9c9eca59f03b8dbdfe2b10288b786a1b7018ac1b485a93efae98e8725e3a5bbd10ccbe1e99b0a8dd5ba8f09d9f1bac303af9cbe85039dfb93c10282ddf28345000601ad019fa6812799eeaf17c2dbe90ca985b70f000501ad01ae8d8f018faf850189d0c16ebbdd24e99f239cdb168bf90ebefb07aed303acbd02818b0180e93d9b21dd200c9f2d001a01ad01ff01010000000ca32c97098607cc86d2c1a303b9ebdfd7ed02898db9b4db018aeed4f7853f8fb29eeb25efd1ac8d0ccff0b9af0a90fc92d309dd879db703b0a9b0f1039f82b4bd0283b2b6f74c000601b001bbbcfd27a6d5f317cab3c50cad88db0f000501b001af99d3018fddf10189fdbd6edfe924f5a3239cdb1693950ebefb07b18703adc90281df0180e93daf2391200ca32d001a01b001fb010100000cf302000cab2c9f098607d1809ef9ab03bc8bdfc2e5028aba9fdba3018bc996dabd3fb8c4c0b32688a98d850cd88dd9d70a97c9c3db09e3b2e39f03b2c396c903a190f6b50284dbc0df4f000501b00156f3eaf527c0a4fb17d9e2fd0cb58fa310000501b001b1b2db0190bbc9018ad7b56fa881258dab239cdb16a1cd0ebefb07b5ef03afe10283870180e93dd72391200cab2d001a01b001f2010200000cef02000caf2ca3098607d3bd8595af03bd9bdfb8a1028b90d2eec7018bf6b7cc993fcd8dd1972694d4fdc10cdc9ca9eb0a9af09c9f09e6c8c69303b3d089b503a29897b10285b085d34f000601a7019081f127cd8cbf17e1bad90cb992c70f000501a701b2bf9f0190eab5018b84b16fcc8d2599af239cdb16a8e90ebefb07b8a303b0ed0283db0180e93deb2391200caf2d001a01a701ee01020000000cbd2cb1098603c193df93b3028dbf85f285018d94eada9b40958dcbf526bfeec7930ceacfc2b10aa6b7d28d09f1d4e0a903b7bd9baf03a5f1cae30287d7f6e946000501d30157f2d2a327f9f6ed17fcaddb0cc79e8510000501d301b6ab8d01928eaf018ca1e370cab725c3bd239cdb16c28b0a9e850785df03b4d720000701d301b123911f0cbd06001a01d301df01010000050102010103134d060d0445010101011502194914000000340514012902010218021e0606030202102e000a02e7010cc12cb50986028e95b985a9018dc28bcbf740a9d6dcd926cc9ab7cf0ceede92c50aa9deaad109f4eac39d03b8ca8e9b03a6f8ebdf0288acbbdd3a000601a2018ee99f2886deb1188485b70ccba1a90f000501a201b7b7d10192bd9b018ccedf70eec325cfc1239cdb16c9a70aa1a90785df03b5e320000701a201c523911e0cc106001a01a201db010103000701a201d502000cc72cbb0986018e85fcf6c140c8c4b5ef26dedca0a90cf4f48ae30aaed8afb709f9cb97cb03ba9dbabd03a8c3dd990289aba38b01a9dbaab958b98bd92899f9d7188fc9810cd1a69f0799cca303b98ab7019383bd018d929971a4d525e1c7239cdb16d4910aa69f0785df03b7b501f5f70180e93ee323911d0cc70bdb0b9f0983038101e701a5694d372321150f0b07050301130cd401020000010700810cd3020f290906111010040401020203010e050ccd020301b8003b0101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1439component_01Block13 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1439,1,true⟩,⟨1499,1,false⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1439component_01Block12 (.nil))
      32 179 0xdc50200050601b50100050601ab01000506019d01000506019501000506019101000506018b020100000d81020201011207080e23080718180c0104050102121b00052e01fd0100050601f30100050601ef0100050601e1020100000cdd021d36190e0901180b0a0307050c010e050200000cd7021a2d1b09082300060101011304010908050101170216050cd5020300000cd502020101101903011b71050101042c180110050cd302032c003d0101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1439component_01Block14 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1439,1,false⟩,⟨1499,1,false⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1439component_01Block13 (.nil))
      32 180 0xdc50200050601b50100050601ab01000506019d01000506019501000506019101000506018b020100000d8102130a010101180810270103010101011206012110141d00053801fd0100050601f30100050601ef0100050601e1020100000cdd021201020201010115330b020402021a0111070b020406010118050200000cd7020f2d0f191502310d030107010c050cd5020300000cd502181913091e0102043601130202020e050cd3020353003d0101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1439component_01Block15 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1439,1,true⟩,⟨1493,1,true⟩],1545,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      28 1888 0x505d0019d02000c8d2bfb09860a95ddd293e707bacd9a8ec303b1f4c686cd0284acaa83fb0188afccefe53dfeaeca8b2598cf92ed0cb2efdbcf09f9d893f309cbcfbdb903a8c886d103999abf9301fedeb7974f000501b30154f4e7dd26ccaf9317949ca50c90d7fb10000501b301a7baf3018d93d1018886936d99a724b38d238ad515ebbb0ebefb07a3e903a7c701fe910180a73cc121dd210c8d2d001a01b3019c01000602e901912bff09860a998bf4c9f307bd88de82ff03b383fc98d1028582b0f5970188dcd6c9c93e92ed95e725a4f4d9f10cb6fc9dfb09fcfd93ef09cee5a0ad03a9d4b1a5039aa1e08f01ffb2d0e34b000601b60190f0a126d9908f179bf0890c94d9970f000501b601a8c6ef018dc2a50188b38f6dbdb324bf91238ad515f2d70ebefb07a69d03a8d301fee50180a73cd521dd210c912d001a01b60197010100000d9102000c972c8509860a9e91a89b8507c0e283f1d903b4db8db3d7028683bb9f810189a0a5909f3eb1cb87b125b7ad84b70cbd8f81bd0a81f4d3e909d3c5f4db03aba6f1a3039becd1c90280b0f79555000601ad01bafd8726eca1c917a7addf0c9adb810f000501ad01aa98e9018e88a30188f6c96df3c524d197238ad515fdc10ebefb07a9eb03aaa501ffe30180a73cf322ff210c972d001a01ad019001020000000c9f2c8d098607c5d98bdad103b6f9f9d7df0287afc981b90189fab8c3e73edac89ee925cff892bf0cc5a886950a88bed3e109d9f1bac303adbfc6cb039dfb93c10281d9aaad4c000501b40155f38e8f2785e3c117b6d5a70ca2ddb910000501b401acb0e1018ee5cb0189d0c16ebbdd24e99f238ad5168bf90ebefb07aed303acbd02818b0180a73d9b22ff200c9f2d001a01b4018701010000010700810d8302000ca32c91098607c894cfcf8d03b889afe9e3028885cff2d5018aa7c29dcb3eef86eac525dc9dd9c30cc9b4c8c10a8be3d3dd09dd879db703aecbf19f039f82b4bd0282adc3f953000601e3018f96d32792c4bd17bea98b0ca6ded50f000501e301adbcdd018f949f0189fdbd6edfe924f5a3238ad51693950ebefb07b18703adc90281df0180a73daf22ff200ca32d001901e3010d8201020000060006099101150201604502010c0902251b1608030f000508c8010b0d0c0801010129030502080603020201011213000b05d601ab2c99098607cd8bd7b88503baa89c8deb0289b1ddd58d018b81d5d1933f988481fd25f4e8e7cb0cd1cdcd990a92add3d509e3b2e39f03b0e4c6c703a190f6b50283d5f79145000601ad01c7a7db27ac86b517cdd0d30caee18d0f000501ad01afd4d5018ff1c7018ad7b56fa881258dab238ad516a1cd0ebefb07b5ef03afe10283870180a73dd722ff200cab2d001a01ad01f901000605ca01af2c9d098607cfc79bacc103bbb7d29fef028a87e4c6a9018baedfaaf73facc2cdd926818eaecf0cd5da8fc50a95d2d3d109e6c8c69303b1f0f19b03a29897b10284aa90dd45000501aa0156e3b09f27b8e7b117d5a4b70cb2e2a910000501aa01b0e0d10190a09b018b84b16fcc8d2599af238ad516a8e90ebefb07b8a303b0ed0283db0180a73deb22ff200caf2d001a01aa01f5010100000ce702000cbd2cab098603bfadcfdefd028cb4fcd2cb018cccc1a5953ff49dd6db26ac91e79d0ce485f7df0aa19493c309f1d4e0a903b5dc86c103a5f1cae30286d0eaa749000601a401c5ce8d27e5bae317f089d50cc0e6cb0f000501a401b4cac30191c3c1018ca1e370cab725c3bd238ad516c28b0a9e8507829103b4d720000701a401b122ff1f0cbd06001a01a401e6010200000ce302000cc12caf0986028d8b83c3e7018cf9cafef94088dca2b726b8b7aea10ce892ba8b0aa4b993bf09f4eac39d03b6e8b19503a6f8ebdf0287a583f343000501cf0157e1d6d127f29bdf17f7ddb90cc4e7e710000501cf01b5d6bf0191f295018ccedf70eec325cfc1238ad516c9a70aa1a907829103b5e320000701cf01c522ff1e0cc106001a01cf01e2010200001f050c0c182c01010116070f021013000614010402011009182d01010d0c15020e0b01100012000a02f301c72cb50986028e8c8dedd1018dbd99c5cf40a7ba948126caefd8e70ceea59dcd0aa9b0d3b909f9cb97cb03b8baf19303a8c3dd990288a3aaa5390006019b018be3b72885ad9918839b8f0ccae9d10f0006019b01a8b90192b893018d929971a4d525e1c7238ad516d4910aa69f190005019b01b5010007019b01e322ff1e0cc706001a019b01db01010000000cc92cb70986018dd3deb2c140b1d9b9ef26d182bca90cf0abbee30aab8393b709fb96898503b98186bd03a987add70288cdb78b01a984b0d75899e7d9288bddd7188785810cccea9f0795f48d03b7eeb70192cfbd018da8d771b6db25e7c9238ad516d7df0aa7f107829103b7fb01f4f90180a73eed22ff1d0cc90bd50b9f0983038101e701a5694d372321150f0b07050301130cd9010100001818050c07180f0201a8000501010130010d08010101011600000002182d0510010101010218021003050c010405031422000926010cd502031010100a01021e02030503010101020101010114050cd302031d002f0101000100
      (by decide) ⟨772, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1439component_01Block16 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1439,1,true⟩,⟨1493,2,false⟩],1495,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 187 0xddd0200050601cd0100050601bd0100050601b30100052001a5021b020501120625150a000678011f0f180412050200000d9d0b0005060199010005060191010005060189020100000d830700051e01fb020c080203222f06020403170a08140b1100072a01f70100050601e70100050601e30100051e01dd02100d1c4501020311040218090504070110050200000cdb020100000cd7020303020302015a050101074d07010101010118480d0704011805023b00430101000100
      (by decide) ⟨747, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1439component_01Block17 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1439,2,false⟩,⟨1493,1,false⟩],1495,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 191 0xddd0200050601cd0100050601bd0100050601b30100051e01a5026b0204181f062501010315031816010210050200000d9d190005060199010005060191010005060189020100000d830700052001fb02040318130511070f0a00064b01290709100400062c01f70100050601e70100050601e30100052001dd02070204020218180212075820101f0a08020612050200000cdb020100000cd7022907180b0d2302042a0006010101130104150c0101020407011a05020f00430101000100
      (by decide) ⟨747, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1439component_01Block18 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1439,1,false⟩],1495,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1439component_01Block14 (.cons fangEightIntervalAt1439component_01Block11 (.cons fangEightIntervalAt1439component_01Block8 (.cons fangEightIntervalAt1439component_01Block7 (.nil)))))
      29 66 0xd8d0200050601ff0100050601f90100050601f30100050601ed0100050601e50100050601e10100050601d70100050601d3020100000cc502010900370101000100
      (by decide) ⟨747, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1439component_01Block19 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1439,1,true⟩,⟨1489,1,true⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 2570 0xbe72bd1098615e288feb2df09f2b2d0dcf107a0d8aa90f503a690f09efb01fda3dcf8fd0184d5e1b9a33ca6fddfed2497b1ecdb0c87e5f9c909d78ecac509adc0d1eb039d84ee97038f95c5f901f7e9a8c170d2e3ef52cde2eb25c6a1a516c3e0e30be6c4fd05aecdf3039bfbc50189a9970184daf96ac2b523c0e722fed115a6f109d7bf078cfb039d9501f7f37bd53b8321dd220be70198001a01b701d101000601b701f32bdd098615f89993ddcb09fcb9fdaac507a888b19f9903a9bdff8e9701ffa59988c10185dcd096df3ce4a4b8f124bc95eef70c9487a4fd09e0fa99a909b781fac703a0a8dde30392aba8ed01f9e59ed571c5a59b53a1dfc725ecb78916dad49f0bf2c4c105b487ef039f9ea9018ab4e30185e1ed6baed923e4f322fed115bcc509e1ab07949703a0b901f9ef7bd53bbf21dd220bf30196001a01b201c101010000000bfb2be509860a83949b88fd07acfde0d3b103abdc8982ff0280d0ebe8990186b6c4d5873d8d93c9c924d4d8c5df0c9c9dc1f509e7c1f8c109bdadc0af03a2c0d2eb0394b9eae501fb8d988d52000501b50153d9ddaf2685f0a116e9f6c70bfac49910000501b501a1b5c1018b91eb0186bbe56bf6f123fcfb22fed115cafd09e7f30798ff03a2d101fb977ffb3be721dd210bfb2c001a01b501b7010005068601a902000c872bf109860a8d9bc7d6d107b4ade7e1d503af8997f29b0282d2a7f7dd0187bdb3b2c33dcabaa2cd24f9bcc7fb0ca8beeda909f1adc7a509c6eee98b03a5e4c2b70397cfcdd901fd898ea14f000601e601adda8b26ac86851780ea830c86c3dd0f000501e601a4d8a5018c9db70187c2d96ce39524a18722fed115e0d10ebefb07a09b03a5f501fd937ffb3ca321dd210c872c001a01e601a801020000110403010117011809200402280405110103010101011600000001010102180a0a1c18181206130302011030000a109d010c8d2bf709860a929f9dfdbb07b885eba8e703b0dfdfa9e90283d385ffbf018880eae1a13de98dcf8f258beec9890caecfc38309f6a3aed709cbcfbdb903a7b6ba9d03999abf9301fe8789ab4c000601b901d7d8b926bf90f7178ca3e10c8cc3bf0f000501b901a6a9d7018ce39d018886936d99a724b38d22fed115ebbb0ebefb07a3e903a7c701fe917ffb3cc121dd210c8d2c001a01b901a101000805c6010d9d02000c912bfb09860a95ccacecd707bac0c382f303b1eee4a49d0284a8efafab0188ade580b53dfdc597bb25988ff4bd0cb2dad1bf09f9c79ea309cee5a0ad03a8c2b4e1039aa1e08f01fedb868750000501b20154f3d7ad26cbedc31793f4f50c90c3ab10000501b201a7b5a3018d91e10188b38f6dbdb324bf9122fed115f2d70ebefb07a69d03a8d301fee57ffb3cd522f3210c912c001a01b2019c01000602e101972c8109860a9ad08393c107be98c6ca8503b3c5abdbeb0285a9cdb78d0188f19caf933e9c98c3fd25aac1f5cb0cb8eba79909febd85d509d3c5f4db03aa94acc7039becd1c901ffd981914b000601af019dd5db26def8b5179faed30c96c38d0f000501af01a986d5018dd7c70188f6c96df3c524d19722fed115fdc10ebefb07a9eb03aaa501ffe37ffb3cf322f3210c972c001a01af0195010100000d8d02000c9f2c89098607c38df5fe9d03b5e3b5d0d30286d5a096e50189cb90edbb3ec587d4d525c384ccb30cc181c4910a8584e4ed09d9f1bac303acaca1cf039dfb93c1028180fac94f000601ac01d5d3c326f8b1cd17aed0fb0c9ec2e50f000501ac01ab9ded018eb4cf0189d0c16ebbdd24e99f22fed1168bf90ebefb07aed303acbd02818b7ffb3d9b22f3200c9f2c001a01ac018c010006048e01a32c8d098607c5c8cdd8a903b6f2bacb870287ab89c6d10189f88b8ccf3ed9bf9d8125cfa5f7e70cc58cd2cd0a88a8d4b909dd879db703adb89c93039f82b4bd0281d4f7a545000501b30155f1d2b727858e9917b6a28f0ca2c2d110000501b301aca9b9018ee3930189fdbd6edfe924f5a322fed11693950ebefb07b18703adc90281df7ffb3daf22f3200ca32c001901b3010d87010104000707f701ff02000cab2c95098607cabdfd8cc103b990c4bfef0288d6dca6a9018ad1ffcaf73f82aeadd925e7e8cecf0ccda2efc50a8ef0b3d109e3b2e39f03afd0919b03a190f6b50282fcf0dd49000601af01a9d09f279ec7b117c5c4b70caac2a90f000501af01aec0d1018fc09b018ad7b56fa881258dab22fed116a1cd0ebefb07b5ef03afe10283877ffb3dd722f3200cab2c001a01af01fe01000503fe01fb02000caf2c99098607ccf8d4e6cd03ba9fc9baa30289acc5d695018afef9ea8b3f96e5f68525f489fa830cd1adfe810a9294a39d09e6c8c69303b0dc8bdf03a29897b10283d0edb949000501a60156c5cf9327aba3fd17cd95cb0caec29510000501a601afcc9d018feedf018b84b16fcc8d2599af22fed116a8e90ebefb07b8a303b0ed0283db7ffb3deb22f3200caf2c001a01a601fa01020000000cbd2ca7098603be949ae6d9028bd8f6bdcf018c9ca5d7913fdea8b39f269efed1f90cdfd4f0d30a9dd1e9e709f1d4e0a903b4c5f8cd03a5f1cae30285f6e1fb46000601a901a7cba927d7e88717e7f1d10cbcc1cf0f000501a901b3b4e7019191cd018ca1e370cab725c3bd22fed116c28b0a9e8506ffdd03b4d720000601a901b122f31f0cbd06001a01a901eb010100000ce702000cc12cab098603bfa39fe18d028caedfedbb018cc99ff6a53ff2dffbcb26ab9ffdad0ce3dfff8f0aa0f5d9b309f4eac39d03b5d1f39103a6f8ebdf0286caded749000601a301c3ca9d27e4c4d317efc2e50cc0c1bb0f000501a301b4c0b30191c091018ccedf70eec325cfc122fed116c9a70aa1a906ffdd03b5e320000601a301c522f31f0cc106001a01a301e601000501a301e102000cc72cb10986028dafbdf59d018d8cd7a5834091b3a88d26bdd1febb0ce9f0d4e90aa5ebc0e509f9cb97cb03b7a3eaf703a8c3dd990287c8d9e13d000601a301edc8cb27f7cfc517fafcc30cc6c19d0f000601a30191e5019285f7018d929971a4d525e1c722fed116d4910aa69f19000501a301b501000601a301e322f31e0cc706001a01a301e0010200000cdf02000cc92cb30986028ddab2cd93018da394b4cd409bcf8ca326c3e2d4950cebf69c870aa7bdb8cb09fb96898503b7e9e89903a987add70287f2d88f43000501a10157fbc88527fdfdeb17fee58d0cc8c19310000501a101b6d7cb01929d99018da8d771b6db25e7c922fed116d7df0aa7f106ffdd03b7fb20000501a1013eed22f31e0cc907001a01a101de01000801a1010cdb02000ccd2cb70986018dd08ed3e140b086d4cf26d083ffc90cf081aac30aaae1a89709feabebf903b8f5e2dd03aa8eced30288c6d4eb01a8cab4eb5897c6f9288adab71886b6a10cccc0ff0793b9a903b7e3970192cbdd018dd5d371dae725f3cd22fed116defb0aab9506ffdd03b98701f4a57ffb3f8122f31d0ccd0bd10b9f0983038101e701a5694d372321150f0b07050301130cda010200000107008101a1003d0101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1439component_01Block20 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1439,1,true⟩,⟨1489,2,false⟩],1491,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      37 140 0xdeb0200050601e30100050601d30100050601c30100050601b90100050601a90100052601a3020908040101011107132603050301010101111d010d09030118050200000d9d21000506019701000506018d020100000d890700050601ff0100050601fb0100050601ed0100050601e90100050601e10100050601df020100000cdb02010900470101000100
      (by decide) ⟨745, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1439component_01Block21 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1439,2,false⟩,⟨1489,1,false⟩],1491,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      37 149 0xdeb0200050601e30100050601d30100050601c30100050601b90100050601a90100051c01a3020904040101012b0431250b1502020e050200000d9d17000506019701000506018d010005060189020100000d8102170201010c190c141b30011503010e050cff020300000cfb2000050601ed0100050601e90100050601e30100050601df020100000cdb02010900470101000100
      (by decide) ⟨745, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1439component_01Block22 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1439,1,true⟩,⟨1487,1,true⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 2414 0x501be01c502000bf32bdb098615f4b6acc69509fadec2e5db07a6e7b9c28703a8f4ebccc901fef9a6fadf0185c5d1ae813cd9eae6af24b5f3a3e90c91fbe1a309dfa3bbf709b781fac7039fe193fd0392aba8ed01f9baa5cb71b1e2c55393b79925e5f69716d6e0c10bf0bedf05b390f1039ed6f7018a9cfd0185e1ed6baed923e4f322f8cf15bcc509e1ab07949703a0b901f9ef7fe53bbf21dd220bf3019a001a01b901c401020000010700810dbb02000bfb2be309860a81b7ccfda307abdbfcdbef03ab92c4a9e10280a4dc998701869fb6b1d93d82d2f3d724ceb1df810c9a90caab09e5ea8adf09bdadc0af03a1f8d8f50394b9eae501fae2829359000501b20153cbabb125ffaaff16e680990bf8bd8710000501b201a0eddf018af9f50186bbe56bf6f123fcfb22f8cf15cafd09e7f30798ff03a2d101fb977fe53be721dd210bfb2c001a01b201ba01000608da01872bef09860a8bbd9ca0cf07b38ae1c2cb03aebf89b5c50282a5ec86c30187a68df79d3dbfef87d324f38fb7e50ca6afe7f709efd480fb09c6eee98b03a59c80a90397cfcdd901fcddccff4b000601e6019f99d526a5ba9b16fcefdd0c84bac30f000501e601a48ffb018c85a90187c2d96ce39524a18722f8cf15e0d10ebefb07a09b03a5f501fd937fe53ca321dd210c872c001a01e601ab01010000140d0201161208180b06040201300c010204040214000000170202050625290302011918070b020102021230000a1096010c8d2bf509860a90c083f2a507b6e293f5f903b095abfbb70283a6b3fda10187e9b9d9ff3ddebd91d12585bea4970cacbfb6dd09f4c8fc8909cbcfbdb903a6edd48303999abf9301fddbb2b54c000601b201c990e726b8c1e91788a7bf0c8ab9a10f000501b201a5e189018ccb83018886936d99a724b38d22f8cf15ebbb0ebefb07a3e903a7c701fe917fe53cc122ed210c8d2c001a01b201a301000601b201912bf909860a93ecc8fe8907b99cb5c2ed03b1a498aa830283fc8eccb5018896ac9beb3df2f198a52591ddc1e30cb0c9eba109f7eca3bd09cee5a0ad03a7f9b6bf039aa1e08f01feafa0d94b000501b20154e58af326c59c9d178ff7ab0c8eb8b510000501b201a6ecbd018cf9bf0188b38f6dbdb324bf9122f8cf15f2d70ebefb07a69d03a8d301fee57fe53cd522ed210c912c001a01b2019f010006089101972bff09860a98efb0cfdf07bcf3e7f69b03b2fabaeff50284fcd6c3930188d9d7fecd3e91bfa2a325a48cae950cb6d9ba8709fce19ecb09d3c5f4db03a9cb8a99039becd1c901ffad868f4b000601af018f828526d8a3eb179baf8d0c94b7930f000501af01a8bdcb018dbf990188f6c96df3c524d19722f8cf15fdc10ebefb07a9eb03aaa501ffe37fe53cf322ed210c972c001a01af0197010100000d8f02000c9f2c87098607c1e8ab908303b59893cd8d0286a88be1bb0189b3bd82a53ebaa7afcb25bccae9ad0cbeeea38f0a83a7edb309d9f1bac303abe2cf91039dfb93c10280d4e2d74f000601af01c6f69d26f1d8d317aacee50c9cb5bb0f000501af01aad4b3018e9c910189d0c16ebbdd24e99f22f8cf168bf90ebefb07aed303acbd02818b7fe53d9b22ed200c9f2c001a01af018e010200000d8b02000ca32c8b098607c4a2ccdcf703b6a6fffbd90286fde6b0cf0189e0afc4913ecedbb69f25c8ea86f90cc2f8d7d30a86cb94e709dd879db703aceeb1cd039f82b4bd0281a8d0fb4f000501ac0155e2f0a926feb38717b29ed10ca0b4cf10000501ac01abdfe7018ecacd0189fdbd6edfe924f5a322f8cf1693950ebefb07b18703adc90281df7fe53daf22ed200ca32c001a01ac018a01000602db01ab2c93098607c9978ff6df03b8c4d8d8f10288a99bcef7018aba94c7e93ef7c3c3c725e1a8c2910ccb8dc0db0a8d91e3cf09e3b2e39f03af85f6c503a190f6b50282d0adc345000601af019ae4c12797e7ef17c1bea90ca8b2f70f000501af01adf6cf018fa7c5018ad7b56fa881258dab22f8cf16a1cd0ebefb07b5ef03afe10283877fe53dd722ed200cab2c001901af010d8102000507d501fd02000caf2c97098607cbd1b1c3d303b9d3c587bd0288fef69e8b018ae78789d53f8bf7ca9b25edc7dfdd0ccf97f59f0a90b58b8309e6c8c69303b091d98103a29897b10283a49be749000501a60156b6decd27a4c2a317c98e950cacb28b10000501a601af8283018fd681018b84b16fcc8d2599af22f8cf16a8e90a92c706fec303b0ed20000501a6013deb22ed200caf07001a01a601fc01020000000cbd2ca5098603bdc7c0aac7028baaf3b391018c8497f08f3fd3ade1c12698b587a70cddbcad8d0a9bf0d4f909f1d4e0a903b3faf1d303a5f1cae30285c9dde546000601a60198c9f727d0fed917e3e5cf0cbaaf910f000501a601b2e9f90190f8d3018ca1e370cab725c3bd22f8cf16c28b0a9e8506fec303b4d720000601a601b122ed1f0cbd06001a01a601ed01000601a601c12ca9098603bed6acd993028c80ce82a5018cb18ab1fb3fe7e1e89526a4d4a4f30ce1c6e1d10a9f93fcad09f4eac39d03b586d48f03a6f8ebdf02869dcc893f000601a001b4c48327ddd98d17ebb5bb0cbeaea50f000501a001b3f5ad0191a78f018ccedf70eec325cfc122f8cf16c9a70aa1a906fec303b5e320000601a001c522ed1f0cc106001a01a001e901000601a001c72caf0986028d8195f983018cf4b694dd4086aff29326b78391a50ce7d6b0b70aa488f7bb09f9cb97cb03b6d8a7e903a8c3dd9902879bb1bf39000601a001debb9527f0e0db17f6ed9d0cc4ad830f000501a001b5c6bb0191ece9018d929971a4d525e1c722f8cf16d4910aa69f1a000501a001b501000601a001e322ed1e0cc706001a01a001e301000601a001c92cb10986028dac83a0cd018d8aefb5d34090c9f5bd26bd92e08b0ce9dbcad90aa5dacb9509fb96898503b79e998703a987add70287c5a8d1390005019a0157ecb89b27f78df517fad5930cc6accd100005019a01b68c9501928487018da8d771b6db25e7c922f8cf16d7df0aa7f106fec303b7fb200005019a013eed22ed1e0cc907001a019a01e101010000000ccd2cb50986018db7e1f7bf40a4fdfc9126c9b1fdd70cede5ff9d0aa8fdf2c909feabebf903b8a9fbc303aa8eced302889996f501a8adb6f55888b2a72883e8a91882a4ff0ccaabe107929bf703b797c90192b2c3018dd5d371dae725f3cd22f8cf16defb0aab9506fec303b98701f3fb7fe53f8122ed1d0ccd0bcf0b9f0983038101e701a5694d372321150f0b07050301130cdd010100000cd70201011f01170301010101010e02011008010812050201b7003f0101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1439component_01Block23 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1439,1,true⟩,⟨1487,2,true⟩],1495,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      37 136 0xde50200050601d50100050601c50100050601bb0100050601ad0100052201a5020513071817010b060202030726020c020602030114050200000da11d000506019901000506018f01000506018b020100000d830700050601ff0100050601ef0100050601eb0100050601e50100050601e30100050601df020100000cd902010900470101000100
      (by decide) ⟨747, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1439component_01Block24 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1439,2,true⟩,⟨1487,1,true⟩],1495,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      37 136 0xde50200050601d50100050601c50100050601bb0100050601ad0100052201a502130501192219020403010101190d04050b0c010314050200000da11d000506019901000506019101000506018b020100000d830700050601ff0100050601ef0100050601eb0100050601e50100050601e30100050601df020100000cd902010900470101000100
      (by decide) ⟨747, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1439component_01Block25 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1439,1,false⟩],1489,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1439component_01Block18 (.cons fangEightIntervalAt1439component_01Block17 (.cons fangEightIntervalAt1439component_01Block16 (.cons fangEightIntervalAt1439component_01Block15 (.cons fangEightIntervalAt1439component_01Block21 (.cons fangEightIntervalAt1439component_01Block20 (.cons fangEightIntervalAt1439component_01Block19 (.nil))))))))
      20 1205 0xbd52bbf098615c0f0deb2bd09e3a7cde8b30795d09fbbbf03a18d99f89101faa1c2e1d701838bbbad893bcb83daa723e09be9b10bf5b3f8bb09c8ad94af099f9ed4e103988f86e5038ab4f1cb01f4efb7a36fa781ed51cfe7e1258d80cf16a1b3c90bd4c5d705a6b6f9039787af0187d7e5018390cb699fff238ad522fed11586b309c8dd07829103989f01f4f97bd53aa921dd220bd50198001a01b701e9010103000601c301c5098615cbf8e987f309e8aba48f9d0799a8a382d103a2e3e1afdf01fba2a0e9b90183cef2dbe73be9d786e923f2cdeabf0bfbc4ce9509cda2fbe13b000601c30199e0fecb04000601c301f5edb2ad6fe0a2c351f9e68f25a08bc116aceda70bdac5b905a993f70398d8e101889dcb24000a01c30122fed103001901c301d101001801c301e101001107d7010bdb2bc9098615d3af9bdbff09ebdba3efd1079be5899ed503a3f3e1a59b01fbf8d3fcdd0183fc93cdc33bfea097cd23fef9dafb0bffd39ea909d0c9d4a509a3ffa98f039aedf1b7038bffe38501f6c1f7a17086d98f5295fd8b25acf38516b4c5830bdec8dd05aafe930399e5a50188ccb70183d48569d691239cdb238ad515919d09cdd30785df0399f101f5f77bd53ac721dd220bdb0197001a01bb01db0101000001070081000be72bd5098615e9c6fef49b09f5e68b91f507a397d4fc8903a7a283dba701fdfae8d0b1018583b0daef3cbbdbfae124a3eab0870c8bf8e5ad09dab8d49909adc0d1eb039e92f1b3038f95c5f901f8bec48570f9c1eb52ea96d725d395f916cbc0af0beaccb105b0b9ff039d89990189d8b30184daf96ac2b523c0e7238ad515a6f109d7bf078cfb039d9501f7f37bd53b8321dd220be701a1001a01ba01cb010100000dbd02000bf32be1098615ffdee28cb709fff0f2b49907aacaa0d9bd03aad0a691b301fffcfda48501868acde89b3cf997ddf524c8db85930c989eacb109e4a7d48d09b781fac703a1b7f1af0392aba8ed01fabb90e971ecaac753beb0a325f9b8ed16e2bbdb0bf6d08505b5f5eb03a0ad8d018ae4af0185e1ed6baed923e4f3238ad515bcc509e1ab07949703a0b901f9ef7bd53bbf21dd220bf301a0001a01b601bc010200000db302000bfb2be909860a86cdb7a0b107afc1a8c2b503acef92b5bb0281a98b86bd0186e4e19be33da294f5ad24e1a6939b0ca0b7b18909eaf1d48509bdadc0af03a3d0c6d70394b9eae501fbe3c48155000501e90153f6c1ab2692fae516f1e3a30bfed2bd05b9c8b303a2c585018bc1d70186bbe56bf6f123fcfb238ad515cafd09e7f30798ff03a2d101fb970180a73be721dd210bfb42001a01e901b2010200001b0202020318051318110202032d020c05010101020101021800000001021901240f0c0402010101182b05011032000a01ba010c872bf509860a90d89ec2d507b6f3f49fe903b09db4ebc70283ab9fda910187ebfea98f3ddfd0d8c1258696e8a70cacdcf88d09f4e0d3f909c6eee98b03a6f5c6d30397cfcdd901fde090e501a984b0d754cadaf726b99dd91788decf0c8ad6910795f48d03a5e8f9018ccdd30187c2d96ce39524a187238ad515e0d10ebefb07a09b03a5f501fd930180a73ca321dd210c870bd50b9f0983038101e701a5694d372321150f0b07050301130da3010101b0001f0101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1439component_01Block26 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1439,1,true⟩,⟨1483,1,true⟩],1545,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 2014 0xc8d2bf109860a8d81cfdbf907b49ae5909d03af80c59ed30282cd8ff8e50187bad7cbbb3dc99c96d524f8dddab30ca89f9e9109f19496ed09cbcfbdb903a5dc87cf03999abf9301fd8484c94d000601b501ac81c326aba3cd1780aefb0c86a4e50f000501b501a4cfed018c9acf018886936d99a724b38d22eccb15ebbb0ebefb07a3e903a7c701fe917fb93cc122e1210c8d2c001a01b501a901000505f501a502000c912bf509860a90ad81a0ed07b6d49ac2e103b08f80b5cf0283a2cd86c90187e7bad2d73dddc999f92584f8dcaf0caca89ee509f4b6adf109cee5a0ad03a6e7b9fb039aa1e08f01fdd7d5fd4f000601e201c7f1ff26b7f9d11787fc970c8aa2c90f000501e201a5daf1018cc8fb0188b38f6dbdb324bf9122eccb15f2d70ebefb07a69d03a8d301fee57fb93cd522e1210c912c001a01e201a4010200001f03010b2105170c0402010102010101051317010c0d160000000f14010f215a05060e0302010c2c000b0b8e01972bfb09860a95ae8bc89b07baaaaacec703b1e4d998890284a2e8db9f0188aacf9dc13dfc8cdeef2597a19fa90cb2b5dfe309f9a9d0b709d3c5f4db03a8b8c5bd039becd1c901fed5908b4b000501b20154f1dad926cafad71793b0810c909f9f10000501b201a7abb7018d8ebd0188f6c96df3c524d19722eccb15fdc10ebefb07a9eb03aaa501ffe37fb93cf322e1210c972c001a01b2019d01000601b2019f2c8309860a9c84eed28307bf9d95b3cf03b481cfc6810285cde2f6e701898495abf93ea4e6e5b725afd7a3a10cbac7e18b09ffedfebf09d9f1bac303aacfaa95039dfb93c101fffcb2f34b000601ac01a9bbd126e4a6df17a2cab90c989ae70f000501ac01a9c1bf018deb950189d0c16ebbdd24e99f22eccb168bf90ebefb07aed303acbd02818b7fb93d9b22e1210c9f2c001a01ac019301000609ca01a32c87098607c1d6cae69303b5908adcfd0286a3a084cb0189b0f8b3953eb993e8db25bbf2a59d0cbed0e1df0a839095c309dd879db703abdadcc1039f82b4bd0280d084a745000601af01c5ac8d26f0fce317aa97d50c9c98cb0f000501af01aaccc3018e99c10189fdbd6edfe924f5a322eccb1693950ebefb07b18703adc90281df7fb93daf22e1200ca32c001a01af018f010100000d8702000cab2c8f098607c6c9b5cb9b03b7ad818af50287ce9aa093018a8abec1cd3ee1edefa325d4a8a9950cc6e2e3870a89d4c3cb09e3b2e39f03adf1c19903a190f6b50281f7a78f4f000501ac0155fd8d85278aa8eb17b9b28d0ca4949310000501ac01ace2cb018ef699018ad7b56fa881258dab22eccb16a1cd0a8fa306fc8f03afe120000601ac01d722e1200cab06001a01ac018601020000000caf2c93098607c982eafddf03b8bbbca1f10288a3d7adf7018ab7a1c8e93ef69af2c725e0c3ab910ccaebe3db0a8cf6dacf09e6c8c69303aefcf3c503a29897b10282caf8c34c000601a90198fdc12796feef17c0ffa90ca891f70f000501a901adedcf018fa4c5018b84b16fcc8d2599af22eccb16a8e90a92c706fc8f03b0ed20000501a9013deb22e1200caf07001901a9010d81010100000cf302000cbd2ca1098603bcae8bb2a3028aceed9e95018bd3fca28b3fbdb8be85268ba1f2830cd98ba6810a98aeab9d09f1d4e0a903b2e4e3df03a5f1cae30284efd5b94a000501a90156fac79327c3abfd17dbcdcb0cb68a9510000501a901b1d49d0190c6df018ca1e370cab725c3bd22eccb16c28b0a9e8506fc8f03b4d720000601a901b122e11f0cbd06001a01a901f201000501a901ef02000cc12ca5098603bdbcc6c99f028ba4aaabf9018c80dfa9a73fd1e5c1a92697bcf3ff0cdd94a6d50a9bd0c2a109f4eac39d03b3f0968b03a6f8ebdf0285c3a6ed43000601a30196b7cf27d0828117e39ae70cba87f90f000501a301b2dfa10190f58b018ccedf70eec325cfc122eccb16c9a70aa1a906fc8f03b5e320000601a301c522e11f0cc106001a01a301ee010200000ce902000cc72cab0986028ca4c680cf018cc3f3f4913ff0a9869f26a9e5b6f90ce3a1e7d30aa0c3e4e709f9cb97cb03b5c1a1cd03a8c3dd990286c0e0fb43000601ce01c0a0a927e3838717eeced10cc084cf0f000601ce01afe70191bacd018d929971a4d525e1c722eccb16d4910aa69f19000501ce01b501000601ce01e322e11e0cc706001a01ce01e801020000080202010318481812050e0c0c0000000207250512060e0202010201012e02010508060614002b000a02f101c92cad0986028ccfa4c7c1018cdaa5b7df3ffabfc7f126aff2f7f70ce5a6a7fd0aa294f0a909fb96898503b686fae303a987add70286eac9d539000601a001ce98c727e9ae8917f2b59f0cc283c10f000501a001b4f5a90191d1e3018da8d771b6db25e7c922eccb16d7df0aa7f106fc8f03b7fb20000501a0013eed22e11e0cc907001a01a001e501010000000ccd2cb10986028da4e1d5a5018d8788befb408eeccb9526bc8df9f30ce9afa8d10aa5b787ad09feabebf903b792ad8f03aa8eced30287be9b8901a7f3bb8957ea898327f6848d17fa82bb0cc681a5078fe19303b680ad0192808f018dd5d371dae725f3cd22eccb16defb0aab9506fc8f03b98701f3a77fb93f8122e11e0ccd0bcb0b9f0983038101e701a5694d372321150f0b07050301130ce101010000450219180c0c051001010118140103030b01040101041600000007432d02010406020403020101020e01ce00091d010cdb02040b20010c040f010904100310010e05021400330101000100
      (by decide) ⟨772, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1439component_01Block27 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1439,1,true⟩,⟨1483,2,true⟩],1495,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      37 196 0xdeb0200052201db02130102090c061818110619180b01010602020101141700053801cb0100050601c10100050601b10100050601ab0100050601a501000520019f020c010805012011181701182301070202010112050200000d951b0005060191010005060187020100000d830700050601f30100050601ef0100050601e90100052201e7021d0101021b1422030602060118180c010801010214050200000ce3020100000cdd02071705110c060202010201011404250c1005023700470101000100
      (by decide) ⟨747, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1439component_01Block28 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1439,2,true⟩,⟨1483,1,true⟩],1495,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      37 195 0xdeb0200051e01db020d0c2c16060b02040302012a100404081200063601cb0100050601c10100050601b10100050601ab0100050601a50100051e019f021504041a13062504061808111302020210050200000d95190005060191010005060187020100000d830700050601f30100050601ef0100050601e90100052001e7021504030f3805150317011302020a0806010112050200000ce3020100000cdd02110202020118150313180202012e010a02020301050101011805023d00470101000100
      (by decide) ⟨747, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1439component_01Block29 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1439,1,false⟩,⟨1483,1,false⟩],1485,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1439component_01Block26 (.cons fangEightIntervalAt1439component_01Block27 (.cons fangEightIntervalAt1439component_01Block28 (.nil))))
      19 1519 0xdfd02040403121e2904021812070b020301081014001a3c010dfd0202040005060103010101010102033030292a030301010203243c181302041e05021b000501fb010101000503af010101000c0cac0105320318110403180e050b0f0101010f000514010c01032a0314021a180c0202030104011011000b069f01cf2bb3098615aae2bcc2fd09d9a18feff3078ea0e9c0ff039de0affad101f8a09ce397018284d89bc93b8de2a3e723bbbafbf10be993d3fb09bec2b1ef099abe80b30394ebbba50388ea809101f2f3d6e36eb4caad50fbf2a124e6ee8f168ac2890bc8c79705a0fdb90393e4ef0186cca50182cd9168e9ed22f8cf22eccb14fbc909c3e706fec30396cd01f3fb7bd53a8b21dd220bcf0196001a01ba01fb010005098801f902000bd12bb5098615aeb8cccee309daf6e8d2ad078fbdc49aa1039ea7cdc68f01f8cafbaa8901829b89df973b97f8e5b923c1c8bcef0beb9894a509c093bdb1099c88f1ed0395b194bb0389add0cf01f39dbfbd6ec7cbb35189eabf24ed9991168ea8d70bcac68905a1f1a70394aab10186e3bb0182e3cf68fbf322fed122eccb14ff9709c5b906ffdd03979301f4a57bd53a9521dd220bd1019a001a01ba01f801000501ba01f302000bd52bb9098615b5e4ece6af09dea29a97a10791f6f9cce5039fb688dd8b01f9a0b8b7ed0182c7ece6b33baca5e8dd23cde3beeb0befa194f909c3b5d4b5099f9ed4e10396bcc6e7038ab4f1cb01f3f190f16eedcdbf51a5dafb24f9ef951695f5f30bcec3ed05a3d9830395b5b5018791e7018390cb699fff238ad522eccb1586b309c8dd07829103989f01f4f97bd53aa921dd220bd5019a001a01ba01f2010200000deb02000bdb2bbf098615c0e79d89e109e3a3a4becf0795cd89d8cb03a18be1bfc501faa0d48cc301838b81b19d3bcae9add323e08c81e50bf5aed5f709c8a8f6fb09a3ffa98f03988dd2a9038bffe38501f4eecaff6fa6d0d151cfc3d5258cf09b16a1a9dd0bd4c0c305a6b4cd039785fb0187d7a90183d48569d691239cdb22eccb15919d09cdd30785df0399f101f5f77bd53ac721dd220bdb01a0001a01f101ea010200001a01021918240604010112150202021002040501140000004003020101010f041d1810030102022d02011003010201021836000a05dc010be72bcb098615d6ebfdd0c509eda5b98dab079cf9a9f09703a4b79384b901fca18bb5ef018491aac6f13c87f0b7bf2484dd87d90c81c9d7f309d28fbc8709adc0d1eb039bafe9ad038f95c5f901f6e9bf9b7098d6f552a3958925b2f2a716b891b10be0b9ef05abebe1039aa7870188e2ad0184daf96ac2b523c0e722eccb15a6f109d7bf078cfb039d9501f7f37bd53b8321dd220be70197001a01b701d901000601b701f32bd7098615ecf0de97a909f7a7cddc8707a4a5ca87e303a7e2c4c9ad01fea1c2df9b018597d3dcc53cc4f7c1ab24a9ae8dcd0c8de4d9ef09dbf6819309b781fac7039ed280b10392aba8ed01f8e4b3b7718add9952f6e6bd25d8f4b316cef9850becb39b05b1a2f5039dc8930189edb10185e1ed6baed923e4f322eccb15bcc509e1ab07949703a0b901f9ef7fb93bbf21dd220bf30196001a01b201c901010000000bfb2bdf098609fdfeb0e5ef07a998b4eceb03a9ffbaf7a501ffccbcfae30185f199eafd3cedd1c7f324c1e491c50c95f6db9709e2baaf9b09bdadc0af03a0e8e5890394b9eae501fa8bd69f52000501b50153aec7b525f2a0bb16de93bd0bf4aee310000501b5019fde9b018aca890186bbe56bf6f123fcfb22eccb15cafd09e7f30798ff03a2d101fb977fb93be721dd210bfb2c001a01b501bf010100000db102000c872beb09860a8880c5b4cb07b0c4d584b703adaaecbc990281ccf4a48f0186f7c380d13daad8d1df24e6b597b90ca291dd9309eca0f4a709c6eee98b03a48afc8d0397cfcdd901fc86cabb01a7f3bb89548298e92698a2c716f4fb910c80a88f078fe19303a2ffa7018bd58d0187c2d96ce39524a18722eccb15e0d10ebefb07a09b03a5f501fd937fb93ca322e1210c870bcb0b9f0983038101e701a5694d372321150f0b07050301130db0010201b800230101000100
      (by decide) ⟨742, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1439component_01Block30 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1439,1,true⟩,⟨1481,1,true⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 2713 0xddd02000be72bc9098615d38cfdafe709ebcbdbf2e9079bd9d4bacd03a3eec9a6a301fbf5c5ca950183fac2f68b3bfdc1aa8523fec0e6830bffc0a28109d0bab79d09adc0d1eb039ae8e7df038f95c5f901f6bef1b97085a7f75294fb9325acb7fd16b4a1cb0bdeb69505aaf5db0399e09d0188cadf0184daf96ac2b523c0e722e6c915a6f109d7bf078cfb039d9501f7f37fa33b8321dd220be7019b001a01be01dc0100090cd401cd02000bf32bd5098615e98df6fff309f5cc93979d07a384d2aad103a799b187df01fdf5d0d1b9018580d4f3e73cbabdeee924a38bc2bf0c8bd9969509da9fa3e109b781fac7039e8ab6cb0392aba8ed01f8b9baad70f79ac352e8be8f25d2b3c116cb85a70beaadb905b0abf7039d80e10189d5cb0185e1ed6baed923e4f322e6c915bcc509e1ab07949703a0b901f9ef7fa33bbf21dd220bf3019a001a01bb01cc010200000dc302000bfb2bdd098615f7e3f2dffb09fca1e2da9507a7f6d0f5a903a9b5f69e8701ffa0adabd10185da8bc7cf3ce390f28124bbbdaae70c93e9e3cd09e0e2c1b909bdadc0af03a0a0eb930394b9eae501f9e0c0a55b000601b201a095b725ebdb9916da9d8f0bf2a7d10f000501b2019f96b9018ab2930186bbe56bf6f123fcfb22e6c915cafd09e7f30798ff03a2d101fb977fa33be721dd220bfb2c001a01b201c2010006049901872be909860a86a299fec907afa1cee5ad03ace0ddffc30281a0b8b2f50186e09dc5ab3da08db6e524e08887a30ca082d7e109eac7adfd09c6eee98b03a3c2b9ff0397cfcdd901fbdb89994b000501b20153f3d8b32691d6dd16f180eb0bfe9ef510000501b201a2b6fd018bbcff0187c2d96ce39524a18722e6c915e0d10ebefb07a09b03a5f501fd937fa33ca322db210c872c001a01b201b301010000000c8d2bef09860a8ba2b5d0e307b2f78dddaf03aeb691f0a10282a0bdf6c70187a3a6c4993dbecbd99724f2adb5c10ca68f91eb09efb9e49f09cbcfbdb903a593a1b503999abf9301fcd8add352000601b5019db9f126a4d4bf16fcb2d90c849ac70f000501b501a4879f018c82b5018886936d99a724b38d22e6c915ebbb0ebefb07a3e903a7c701fe917fa33cc122db210c8d2c001a01b501ab01000502e701a702000c912bf309860a8ecd9db29f07b5b08d82db03afc4b4bbb50282f5eca3d30187d081ee8d3dd2f59ae324fec6a9d50caa97b8c709f2dbb38b09cee5a0ad03a69ebbd9039aa1e08f01fdabf0cf4f000601b201b9a5c526b1a8ab1783fecd0c8897d30f000501b201a5928b018cb0d90188b38f6dbdb324bf9122e6c915f2d70ebefb07a69d03a8d301fee57fa33cd522db210c912c001a01b201a601000602e701972bf909860a93cdb984b907b985cbfadd03b199e8ac930283f5f1e7a50188938aecfb3df1b3bd952590ebd7f30cb0a3f2d109f7cde9ad09d3c5f4db03a7efa38f039becd1c901fea995894b000501b50154e3878326c4a68d178fb0bb0c8e93a510000501b501a6e2ad018cf68f0188f6c96df3c524d19722e6c915fdc10ebefb07a9eb03aaa501ffe37fa33cf322db210c972c001a01b5019f01000502e1019702000c9f2c8109860a9aa388c7b107bdf7cac5b503b3b6adc2bb0285a0cec1bd0188ecc1c0e33e9a86c0ad25a99dc09b0cb8b4c08909fe91878509d9f1bac303aa85d7d7039dfb93c101ffd09b814f000601ac019adeab26ddcde5179ec8a30c968dbd0f000501ac01a8f885018dd2d70189d0c16ebbdd24e99f22e6c9168bf90ebefb07aed303acbd02818b7fa33d9b22db210c9f2c001a01ac0196010006048e01a32c85098607c0b0c9eae103b4c4d08dcf0285f5fceec90189999cead73eaeb081f925b5b6b4af0cbcbce6e50a81b2d5f109dd879db703ab90f1fb039f82b4bd0280a3ddfd45000601af01b6c9ff26eaa1d117a694970c9a8ac90f000501af01aa82f1018e80fb0189fdbd6edfe924f5a322e6c91693950ebefb07b18703adc90281df7fa33daf22db200ca32c001a01af0191010100000d8902000cab2c8d098607c5a2c8b5b903b6e195a3f70287a0d9c8e10189f2d3bebf3ed783859125cde89cd70cc4cdb49d0a87f5f3c909e3b2e39f03ada7a6c303a190f6b50281cae3f54f000501b30155eea1a72783c9a917b5abff0ca284e110000501b301ac98c9018eddc3018ad7b56fa881258dab22e6c916a1cd0a8fa306faf503afe120000601b301d722db200cab06001a01b3018801000806ce010d8502000caf2c91098607c7dbc7dae503b7efb7ef8b0287f687f5ed018a9faee8b33eebacc6dd25da8190eb0cc8d5daf90a8b97c2b509e6c8c69303aeb2c0e703a29897b102829ea6f14a000601a6018a8cfb27909d9517bcf7f30ca681ed0f000501a601ada3b5018f8be7018b84b16fcc8d2599af22e6c916a8e90a92c706faf503b0ed20000501a6013deb22db200caf07001901a6010d8401020000000cbd2c9f098603bbe1b0f691028aa0ea93d7018bbbeebb893fb2bdeca72684d8a7b10cd6f2e2bb0a96cd96af09f1d4e0a903b299dce503a5f1cae30284c2d1a347000501a90156ebc5e127bcc2cf17d7c1c90cb3f7d710000501a901b189af0190ade5018ca1e370cab725c3bd22e6c916c28b0a9e8506faf503b4d720000601a901b122db1f0cbd06001a01a901f5010100000cf102000cc12ca3098603bcefd3c1a5028af698c0e3018be8c9e4fd3fc6e7adf32690f19bc50cdafb89970a99eee59b09f4eac39d03b3a4f78903a6f8ebdf028596949f49000601a90187b1b527c996bb17df8dbd0cb7f4e30f000501a901b2949b0190dc89018ccedf70eec325cfc122e6c916c9a70aa1a906faf503b5e320000601a901c522db1f0cc106001a01a901f001000501a901eb02000cc72ca9098603bec587b283028bf69e84b5018cabd2e3eb3fe5a5d0a526a396c9e30ce187c3a10a9ee19bbd09f9cb97cb03b4f5debf03a8c3dd99028693b8d943000601a301b192f327dc949d17eabfab0cbdf0b50f000501a301b3e4bd0191a1bf018d929971a4d525e1c722e6c916d4910aa69f1a000501a301b501000601a301e322db1f0cc706001a01a301ea01000502ca01e902000cc92cab0986028ca0f59afb018cc280b8e53fefbab18b26a9a383ed0ce38bd6cf0aa0b282f309fb96898503b5bbabd103a987add70286bd9a973d000601a701bf88dd27e2be9317eea5a50cbfeefb0f000501a701b4a9f30191b8d1018da8d771b6db25e7c922e6c916d7df0aa7f106faf503b7fb20000501a7013eed22db1e0cc907001a01a701e801020000010700810ce502000ccd2caf0986028cf6a3c887018ceedbe2d94083e3f2d726b5bbf8810ce793fdab0aa3d3d1df09feabebf903b6c6c5f503aa8eced3028790dd93470005019d0157daf4b127ef91ff17f5f1990cc3ec87100005019d01b5b4df0191e6f5018dd5d371dae725f3cd22e6c916defb0aab9506faf503b987200006019d018122db1e0ccd06001a019d01e4010005019d01df02000cd32cb50986018db1e4e1c740a2a2958926c7e1a69f0ceda0b7b50aa8c688810a838cc0a703b897adab03abd9c08d02888e81cd01a7d6bd935884d5ef28828fe11881a3870cc9e7d9078ec3e103b785810192acab018e998d7290f92685d322e6c916e9e50ab08b06faf503bad901f2fd7fa33f9f22db1d0cd30bc90b9f0983038101e701a5694d372321150f0b07050301130cde010200000cdd0204010101111d034c0410100c01040e050cdb020301b300450101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1439component_01Block31 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1439,1,true⟩,⟨1481,2,true⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 114 0xddd0200050601cd0100050601c30100050601b50100050601ad0100050601a90100050601a101000506019701000506019301000506018b020100000d850700050601f70100050601f30100050601eb0100050601e90100050601e50100050601df020100000cdd02010900450101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1439component_01Block32 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1439,2,true⟩,⟨1481,1,true⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 114 0xddd0200050601cd0100050601c30100050601b50100050601ad0100050601a90100050601a101000506019701000506019301000506018b020100000d850700050601f70100050601f30100050601eb0100050601e90100050601e50100050601df020100000cdd02010900450101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1439component_01Block33 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1439,1,false⟩,⟨1481,1,false⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1439component_01Block30 (.cons fangEightIntervalAt1439component_01Block31 (.cons fangEightIntervalAt1439component_01Block32 (.nil))))
      12 1070 0x956010f0407161a18150315031110010303010701121300075c010e010304010101180a0e0a1f07161a1005041213002060010e850200054401ff021d0202010127080e0c090204020202010101390402020404181b00051e01fd0202000801f601150417126315010302160311180816050200000df7020100000def02011d000901010b01e901cb2bad0986159fe08c9fcb09d4a085c8c5078acad9b599039c8ad7989701f7a0818ec10181c1c3d0df3aef9edef123a992b8f70be38692fd09b9cf8fa90997a89dbf03939aafe30387e2df9501f1f69cd56dfbc79b50d289c724d3ed8915ff8e9f0bc2cac1059ea1ef039294a9018686e30182a09568c5e122eccb22e6c914f4ad09c0c306fc8f0395c101f3a77bd539f721dd220bcb0196001901e9010e830101000002020f081616020d020402010102010119180d02040616000000501c11030202032a020104080b022e000c01e501cf2bb1098615a78b8a8fcf09d7caedaa81078d83d8dac5039d98f9e3ab01f7f5afbbcd0181ee9efad33b83c8a0bd23b5abad8b0be78eb9d909bcf0de95099abe80b30394a5ca870388ea809101f2c9dfd16ea1c2df50edf59b24e0c0f51686da930bc6c7cd05a089a303939f950186b5870182cd9168e9ed22f8cf22e6c914fbc909c3e706fec30396cd01f3fb7bd53a8b21dd220bcf0196001a01e501fd01010000051d0e181f02011404110401010116010101120000000601010a2618610a0b02192b05010e2a000a04af010bd12bb3098615aae0c987d109d9a0a19adf078ea098ad9b039de08b88f501f8a086d293018284cccfcd3b8ddd81a323bbb7e7950be992cd8709bec1c5cb099c88f1ed0394eb97990389add0cf01f2f3c18f6eb4c0c150fbeb8524e6eaeb168ac08d0bc8c69305a0fcfd0393e4cb0186cc990182e3cf68fbf322fed122e6c914ff9709c5b906ffdd03979301f4a57bd53a9521dd220bd10197001a01b701fb01010000000bd52bb7098615b28bc6f7d509dccb88fc9b0790d997d2c7039eeeadd48901f8f5b4ff9f0182b1a7f9c13ba286c2ef23c7d0dba90bed9af3e309c1e394b7099f9ed4e10395f6b1bd038ab4f1cb01f3c7848b6edabc855197d6d924f3bed716928c810bccc39f05a2e4b10394efb70186fabd018390cb699fff238ad522e6c91586b309c8dd07829103989f01f4f97bd53aa921dd220bd5019d001a01ba01f5010100000ded02000bdb2bbd098615bd8c83dfdb09e1cba4ceb50794aed6cac903a0c3e1c4e701f9f5bac2f10182f4b0f8af3bc0c4e5a123d9f689c70bf3a7aded09c6d5cad909a3ffa98f0397c798f3038bffe38501f4c4a8c56f93b5ab51c1b8972586bcb9169dbdef0bd2bef105a5bfbf0396bfd90187bff30183d48569d691239cdb22e6c915919d09cdd30785df0399f101f5f77bd53ac721dd220bdb0bc90b9f0983038101e701a5694d372321150f0b07050301130dec010201bd00150101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1439component_01Block34 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1439,1,true⟩,⟨1471,1,true⟩],1549,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      27 2321 0x60202020101011502010826025a19030119181914000000130d17011814010101010a21050c06030202122b000b0391018d2be509860a82c6b398f507acc4d8df8903abc29188a70280c1a3ebb10186aeb19fef3d89b9a5e124d2bbfd870c9bbed4ad09e6f5e79909cbcfbdb903a2a7a2b303999abf9301fafdfb854b000601b501d4d3d72683c8f916e8c5af0bf9e7b10f000501b501a19c99018b89b3018886936d99a724b38d22c8bf15ebbb0ebefb07a3e903a7c701fe917eb53cc122bd210c8d2c001a01b501b901000504f701b502000c912be909860a85eeaa899907aefbc9c2bd03accfb8d8b302819688b5850186dae5f79b3d9dd19ef524decaac930c9fc3b9b109ea94cd8d09cee5a0ad03a3b1c4af039aa1e08f01fbd0f5e94f000501dc0153f0a7a3269091ed16f08adb0bfde18510000501dc01a2a68d018bb7af0188b38f6dbdb324bf9122c8bf15f2d70ebefb07a69d03a8d301fee57eb53cd522bd210c912c001a01dc01b40102000004120718180413011618010511040e000000220c3e09090102010119170118010e26000b01e601972bef09860a8aea9cb1cf07b2cdf2d7cb03aea3b490c50282959fa3c301879db4fa9d3dbbf594d324f0dff2e50ca5cad0f709ef82e5fb09d3c5f4db03a580f7a9039becd1c901fccdadff4b000601e60199e4d526a2ff9b16fbb2dd0c83d7c30f000501e601a3f4fb018bfca90188f6c96df3c524d19722c8bf15fdc10ebefb07a9eb03aaa501ffe37eb53cf322bd210c972c001a01e601ad010100002430061e060401180104110515020e0000001303010202271b06050b022200050101012d0201140202011809000a0edf010c9f2bf709860a91ba8a929707b7bbd49eb303b0be83b0dd0283bee8b6eb0187f69ea8f53de4a586fb2588fcd0fd0cadd49aff09f5c0b1e309d9f1bac303a795bba1039dfb93c101fdf3a3c74c000601b501d18bed26bc9183178abdb50c8bcaeb0f000501b501a688e3018cd8a10189d0c16ebbdd24e99f22c8bf168bf90a85b706f4f303acbd20000601b5019b22bd210c9f06001a01b501a3010100000d9f02000ca32bfb09860a94e28182bb07b9f2c581e703b1cbab80e9028493cd80bf0188a2d380a13df8bd808f25958b80890cb1d9808309f8df97d709dd879db703a89fdd9d039f82b4bd01fec69eab55000501ac0154ecdfb926c8d9f7179282e10c8fc4bf10000501ac01a792d7018d869d0189fdbd6edfe924f5a322c8bf1693950a88db06f4f303adc920000601ac01af22bd210ca306001a01ac019e0100050bf1010cab2c83098607bee0a6c8cf03b3e5faa1810285bd9693e70188fbbcaef93ea0ecf2b725ada7dea10cb9e2ca8b09ff9ce3bf09e3b2e39f03aab4a19503a190f6b501ffec93f346000601ac01a486d126e1ebdf17a18db90c97b7e70f000501ac01a9a6bf018de295018ad7b56fa881258dab22c8bf16a1cd0a8fa306f4f303afe120000601ac01d722bd200cab06001a01ac019501000601ac01af2c87098607c19797ac8303b4f3a1f18d028691faddbb0189a7f186a53eb584ebcb25b9b68dad0cbde7af8f0a82bbc9b309e6c8c69303abbec39103a29897b10280bf8ed745000501ac0155bfda9d26eeb4d317a8d2e50c9bb1bb10000501ac01aab0b3018e9091018b84b16fcc8d2599af22c8bf16a8e90a92c706f4f303b0ed20000501ac013deb22bd200caf07001a01ac019101000601ac01bd2c95098607c9d7a287f903b8e1ecc9b70288badadfa1018ac3a9b7ff3efbd8d3d125e3e8b2970ccbf890dd0a8de7ae8909f1d4e0a903afa2ba8303a5f1cae30282e1bcb545000601ac01a0bee7279ab3e917c385bf0ca99ba10f000501ac01ae9389018fb183018ca1e370cab725c3bd22c8bf16c28b0a9e8506f4f303b4d720000601ac01b122bd200cbd06001901ac010d8101010000000cc12c99098607cc8e92ebad03b9ef9499c302898fbfa8f5018aefde8fab3f8ff0cce525eff6e1a30ccffcf5e10a918693fd09f4eac39d03b0acdbff03a6f8ebdf0283b4b7994d000601a901bc92b327a6fcdd17cacaeb0cad94f50f000501a901af9cfd018fdeff018ccedf70eec325cfc122c8bf16c9a70aa1a906f4f303b5e320000601a901c522bd200cc106001a01a901fd010100000cf702000cc72c9f098603bbc38fd1d5028a8ed697b3018bb2ad92ad3fae94c2c326828ca7f50cd6848da70a95f4aceb09f9cb97cb03b1fc8ef903a8c3dd990284b0efaf49000601a901e5cfe527b9ea8b17d5f2ed0cb38bb30f000501a901b0ebeb0190a3f9018d929971a4d525e1c722c8bf16d4910aa69f1a000501a901b501000601a901e322bd1f0cc706001a01a901f601000501a901f502000cc92ca1098603bc89e3b9db028ab988bc9d018bc8c7be833fb8a0bf8d268893bfbb0cd886bfe90a97c3dfe509fb96898503b2c19ff703a987add70284daace143000501a90156f3b9cb27c08ec517d9d5c30cb5889d10000501a901b1b0e50190baf7018da8d771b6db25e7c922c8bf16d7df0aa7f106f4f303b7fb20000501a9013eed22bd1f0cc907001a01a901f401000501a901f102000ccd2ca5098603bd978b89e7028b8ded85f1018bf4fc95af3fccb8b8a12694a1eec70cdc8ba4ed0a9ae2c5d909feabebf903b3cbc1f303aa8eced30285ada7c543000601a3018f8d9727ccd7b917e19aef0cb981f10f000501a301b2bad90190e8f3018dd5d371dae725f3cd22c8bf16defb0aab9506f4f303b98720000601a3018122bd1f0ccd06001a01a301f001000501a301eb02000cd32cab0986028c8d83f4af018cb7cb98b13feadcadff26a6b7b5990ce292bcb30a9fd0dec70a838cc0a703b59af4ed03abd9c08d0286a9dfdb3d000601a301b8cac927dfc4e717ecc2f10cbef8af0f000601a30189c70191aded018e998d7290f92685d322c8bf16e9e50ab08b06f4f303bad91f000601a3019f22bd1e0cd306001a01a301ea010200000ce902000cd52cad0986028cb7b69999018ccde5c4873ff4e8aac926acbeccdf0ce494eef50aa1a091c10a84d7b1e103b5e085eb03ac9d90cb0286d39d8d01a6c5c7c557c6b4af27e5e9a117f0a5c70cc0f5990788b0e703b4cec10191c4eb018eafcb72a2ff268bd522c8bf16edb30ab1dd06f4f303bb9f01f1ab7eb53fa922bd1e0cd50bbf0b9f0983038101e701a5694d372321150f0b07050301130ce8010201a600330101000100
      (by decide) ⟨774, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1439component_01Block35 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1439,1,true⟩,⟨1471,2,true⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 170 0xded0200050601db0100050601d10100050601c30100052001bb0221081f180e120106020202010216022b0501121500052201b50100053601af02060d06312e012c02010107030303020301010102141700051401a5020916020b08021b1709050b010c050200000da1150005060197010005060193020100000d830700050601ff0100050601f90100050601f70100050601f10100050601eb020100000ce902010900450101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1439component_01Block36 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1439,1,true⟩,⟨1471,1,true⟩],1473,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1439component_01Block34 (.nil))
      20 1803 0xbc92ba109861589df92cfbf09ca9fcea49107839fdbc5950398dfefb6db01f59ff6879d0180bbb1d3833ab2a29a8d2384c7dcbb0bd6ed9ee909afeaa2e50995ddac85038ff8e0f703879f8ed701effbd3e16d89d4cf4ffec6cb24adf1c515e8aac30bb6d39d0598ebd3038ef3e50184fbf7018289d768b3db22e6c922c8bf14f0df09bef106faf50394fb01f2fd7bd539ed21dd220bc90198001a01d60195010100001d0402230e160209060403012f010a0604030201141a000703aa010e9302000bcb2ba30986158db1bbe4cd09cbf3c9dca30784bb93f6ef0399a6c39ee101f5caa8ac870180d1cbfed93abcae96d7238acef4810bd8efd1ab09b1b9d5df0997a89dbf0390bdf1f50387e2df9501f0a591936d9cc1fd508cb0b124b495ff15ec8d990bb8d0870599dec9038fb8df018592f50182a09568c5e122eccb22c8bf14f4ad09c0c306fc8f0395c101f3a77bd539f721dd220bcb019b001a01ba0192010200000e8d02000bcf2ba709861594d68e8ee909cf9bc0ccc70786f284daa3039ab3eaeeed01f69f8cf5db0180fe80d6853ad0c68feb2396dda38d0bdcf4b6af09b4d8bbd3099abe80b30391c893f10388ea809101f0f88bf76dc29cd950a883fd24c0def315f3d2c50bbcc9db059bc4b50390c2d30185c0f10182cd9168e9ed22f8cf22c8bf14fbc909c3e706fec30396cd01f3fb7bd53a8b21dd220bcf01a0001a01ef018c010200000401480e070101012c01030c1100070c010114000000010501020101010415130518303f0702140319021502161c000b03a001d12ba909861598a8b7a3f709d0efbc84d907888dbd8bfd039afabed6f301f6c9bf9ac50181949b81db3adad28cb5239ce4bad30bdef6e8f109b6a7eecd099c88f1ed03928da4ef0389add0cf01f1a1c9a96dd58a8750b5ede324c783ad15f7b59b0bbec6c5059cb7ab039187cd0185d7ef0182e3cf68fbf322fed122c8bf14ff9709c5b906ffdd03979301f4a57bd53a9521dd220bd10196001a01b7018901010000000bd52bad0986159fcd89ce9309d497b2f4fd078ac4adefb1039c87e6a6ff01f79ea3e4990181c0cfd9873aeeea85c923a8f2e9df0be2fbcdf509b9c6d4c1099f9ed4e1039397c6eb038ab4f1cb01f1f4c48d6dfae4e350d1c1af24d3cca115fefac70bc2c099059e9d97039291c1018685eb018390cb699fff238ad522c8bf1586b309c8dd07829103989f01f4f97bd53aa921dd220bd5019d001901e9010e830101000012041b1815030e0601160319010211040117000516010706030414410c0e0a3f07010116263a02011213000a079f010bdb2bb3098615aac4858dbd09d993a59db3078e96d784bf039ddbe1df9101f89dbad2d70182839edc893b8d8dfba723bb88b0b10be982e5bb09beb4edaf09a3ffa98f0394e6f9e5038bffe38501f2f0fca36eb3aced50fafee124e6b9cf168aa2c90bc8b6d705a0f5f90393e0af0186cae50183d48569d691239cdb22c8bf15919d09cdd30785df0399f101f5f77eb53ac721dd220bdb0197001a01ba01fb01000504ac01eb02000be72bbf098615c0b1fc8c9109e38b89ee9f0795bba9aedb03a183d8cfb501fa9be8afd3018388bce28d3bc9d5e6e323dfb3bdd50bf59194c709c8919f8b09adc0d1eb039885dfd9038f95c5f901f4e9eccf6fa4bd8151cdf9c5258c94ab16a0f2cd0bd4a3d305a6a7bd0396fe8b0187d4d90184daf96ac2b523c0e722c8bf15a6f109d7bf078cfb039d9501f7f37eb53b8321dd220be7019a001a01ba01ea010200000ddb02000bf32bcb098615d69ff38ae509ed82eebf8b079cdffbd8f703a4abcfbfd901fc9a968ccf01848ddae8913c869dd29f2483decaf90c819fc3d309d1edd0e709b781fac7039ba4c5cd0392aba8ed01f6e2dcfb7095cd9552a0f4a925b1ef8716b7c2d10be090cf05abd981039a9be70188decd0185e1ed6baed923e4f322c8bf15bcc509e1ab07949703a0b901f9ef7eb53bbf22bd220bf301a0001a01b801da01000502ed010bfb2bd3098615e4e997df9d09f3d2dc9fd307a1cddd9fdf03a6c69edff101fdc3df9ff70184e6c496e93caecdc4c7249bfba9910c89a98ddb09d8ab9ccf09bdadc0af039db989c50394b9eae501f888d2c352000501b50152d89bc125cb80ef16c6cda90be883f710000501b5019cafcf0189bac50186bbe56bf6f123fcfb22c8bf15cafd09e7f30798ff03a2d101fb977eb53be722bd220bfb2c001a01b501cf010100000dc102000c872bdf098609fdcac0f0bf07a8f2afc9fb03a9ee95d09501ffc28cfcf30185ebe29ced3ceb95b08324c0a6b6b50c95b7bce709e287ceab09c6eee98b03a0d7efb90397cfcdd901fa81c2ef01a6c5c7c553ab96a525f0dbcb16dd9dad0bf3f0f30788b0e7039fcdab018ac4b90187c2d96ce39524a18722c8bf15e0d10ebefb07a09b03a5f501fd937eb53ca322bd210c870bbf0b9f0983038101e701a5694d372321150f0b07050301130dc0010201b800270101000100
      (by decide) ⟨736, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1439component_01Block37 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1439,2,true⟩,⟨1471,1,true⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 181 0xded0200050601db0100050601d10100050601c30100052801bb0203040203010102010101011818187004020112190511010601011a1d00052001b50100053a01af0204040201080f0130140101010b0e110502191400061a01a5021d0310430501030201010c0c15030904040812050200000da11b0005060197010005060193020100000d830700050601ff0100050601f90100050601f70100050601f10100050601eb020100000ce902010900450101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1439component_01Block38 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1439,1,false⟩,⟨1471,1,false⟩],1473,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1439component_01Block36 (.cons fangEightIntervalAt1439component_01Block35 (.cons fangEightIntervalAt1439component_01Block37 (.nil))))
      14 191 0x9018301090203150102111904120402010118181801121300100181010301010101020101020201184503163c07040102110403183009080202041e1f000d75011702021915011a160101300508040401010212001975010e97020005210195020605120726070c060207160215030c0d10050e93020300000e8f020100000e8b021d0103021207301106010e1c0301010e0b0135000520010e85020100000dfd020201312702072b02010103070602020201031205021e00190101000100
      (by decide) ⟨736, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1439component_01Block39 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1439,1,true⟩,⟨1459,1,true⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      26 2146 0xc972be309860a80a6ad9b8307aaf1bae0cf03aae28f8981028087d5ebe70186909ad6f93cfbddcab724ca9ec6a10c98dfc28b09e4dbfbbf09d3c5f4db03a1c9a995039becd1c901fac5cbf34d000601b201c1eed125fb83df16e3b5b90bf78fe70f000501b201a0bebf018aea950188f6c96df3c524d19722a4b315fdc109feef06edd703aaa520000501b2013cf32299210c9707001a01b201bd01000601b2019f2beb09860a86efa5d2ab07afda93899703acfab79bb90281afedf6ef0186e8a7a5f13da3e3a8bf24e2a1fed90ca0e0d4f309eb92e58709d9f1bac303a3dbccad039dfb93c101fbea949b4b000501b20153f8dc892693fba716f2b0b10bfefaef10000501b201a2d087018bc5ad0189d0c16ebbdd24e99f22a4b3168bf90a85b706edd703acbd20000601b2019b2299210c9f06001a01b201b301000601b201a32bef09860a8a93e1edff07b28ebf9dbb03ae86cba4d5028283f9fcb3018794adcdad3db7e697c324eea3daf50ca4e19ea709eeae99eb09dd879db703a4e4ddf9039f82b4bd01fcbcb8af4b000601b2019492e526a0b78b16f9eded0c82f0b30f000501b201a3d8eb018bf2f90189fdbd6edfe924f5a322a4b31693950a88db06edd703adc920000601b201af2299210ca306001a01b201af010006038801ab2bf709860a90dcdaa5a707b6f797c68303b09ef3b78d0283ac9287bb0187ecba9ca53ddfebf5cb2586a793ad0cace2b18f09f4e583b309e3b2e39f03a6f7819103a190f6b501fde180d74b000601d601cb809d26b9aed31788e8e50c8adbbb0f000501d601a5eab3018cce91018ad7b56fa881258dab22a4b316a1cd0a8fa306edd703afe120000601d601d72299210cab06001a01d601a5010100000401151b14100b011305131e0c00000003022b060513060a03030230140202011026000b078d01af2bfb098607b9abc3daa703b1ab87c0a90284809e8cff018898c0c3e13df3eee4cf2592a8efc90cb0e2fac309f880b89709e6c8c69303a88092dd03a29897b101feb3a4eb45000501ac0154e6b6f926c5eab71790a6a10c8ed0ff10000501ac01a6f397018cfbdd018b84b16fcc8d2599af22a4b316a8e90a92c706edd703b0ed20000501ac013deb2299200caf07001a01ac01a101000608e101bd2c89098607c1e2dea1a503b595cde0cb0286a6c8a0ad0189b2d6cdf33eb9f8e99d25bcaef2ab0cbee4fbb90a83a0b0f509f1d4e0a903abe090a703a5f1cae30280d3a3b145000601af01c6b6bb26f1bbd517aabdb30c9cacad0f000501af01aad1f5018e9ba7018ca1e370cab725c3bd22a4b316c28b0a9e8506edd703b4d720000601af01b12299200cbd06001a01af0191010100000d8d02000cc12c8d098607c4978ab5c903b6a1e1e9e70286fad4a5f10189dedcf5af3ecdfbd8a125c8b0cec70cc2e5c4ed0a86bbe5d909f4eac39d03ace9a1f303a6f8ebdf0281a5c7c54f000501af0155e1ed9726fdf7b917b1faef0ca0a1f110000501af01abdad9018ec8f3018ccedf70eec325cfc122a4b316c9a70aa1a906edd703b5e320000601af01c52299200cc106001a01af018c010200000d8702000cc72c93098607c7e5ccd3ff03b7f3fff7d10287f8e6ae97018aa0e6b0c93eebfffee725dab398f10cc8e6b2fb0a8ba4f4ef09f9cb97cb03aeb6fca503a8c3dd990282a0fde34f000601ad018affa12790d18f17bd97890ca692970f000601ad01a7ef018f8da5018d929971a4d525e1c722a4b316d4910aa69f19000501ad01b501000601ad01e32299200cc706001a01ad018601020000010700810d8502000cc92c95098603b8ba89fc9f0288a2ecb0f9018ab6e9c4a73ef681b6a925e0b486ff0ccae6d7d50a8cf2cfa109fb96898503aefbc58b03a987add70282ca8fed4d000601d00198dacf2796ef8117c0f5e70ca88cf90f000501d001adeca1018fa48b018da8d771b6db25e7c922a4b316d7df0aa7f106edd703b7fb20000501d0013eed22991f0cc907001901d0010d84010200002a013014032c120901020a000000781812060a0e050b0102040118250406010126000c01da01cd2c99098603b9c69e85bb0288f6f8b6bd018ae2efebe33f8a84a5ad25ecb5e39b0ccee7a1890a908e848509feabebf903b084d6d703aa8eced302839cb4813f000601da01b491ab27a3aae517c8b3a30cac82bd0f000501da01aef585018fd1d7018dd5d371dae725f3cd22a4b316defb0aab9506edd703b98720000601da018122991f0ccd06001a01da01ff0101000009060404010f2019120103010117160f03040501140000000a06030302184701051309070302020d0b021230000a03f3010cd32c9f098603bb98bc93a50289f58abee3018ba4f9a6fd3fa888cbf325feb8adc50cd4e88f970a94f7939b0a838cc0a703b1d2b18903abd9c08d028497ea9f40000601a601dda3b527b684bb17d3cfbd0cb1f2e30f000501a601b0c29b01909689018e998d7290f92685d322a4b316e9e50ab08b06edd703bad920000601a6019f22991f0cd306001a01a601f901000601a601d52ca1098603bbdec697f3028a9f90c1c5018bbafcbadb3fb28a83b52684b99bd30cd6e8b3f10a96c4edcd0a84d7b1e103b296f9ef03ac9d90cb0284c0fca93f000501a00156eafee327bca2ad17d7ae9b0cb3edc510000501a001b186cd0190acef018eafcb72a2ff268bd522a4b316edb30ab1dd06edd703bb9f20000601a001a922991f0cd506001a01a001f701000501a0010cdb2ca70986028b9da2c9eb018bfd85f5f53fd08ea9fb2696bbe5fd0cdce9a1ff0a9badfce30a89b8868f03b3e4d4a103ade882850285bcb2c701a597d481579490ed27cefc8317e2cab50cb9ddeb078180bb03b2d3e30190f1a1018ef38572d991269ddb22a4b316f89d0ab6d306edd703bcf101efaf7db13fc722991e0cdb0bb30b9f0983038101e701a5694d372321150f0b07050301130cf10101019d00310101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1439component_01Block40 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1439,1,true⟩,⟨1459,2,true⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 189 0xded0200050601e30100050601d30100050601cb0100052301c7021104020118121c0b0803020119040d1a020412050dc5020300000dbf1e00050601b50100050601b10100050601a70100051c01a30202030103184503040c08151a01010e050200000d9317000506018f010005060187010005060185020100000d810202040354070d00050a0118210404030101010101140b00051401fb02153003160b0803030118250c0c050200000cf9020100000cf302011d00450101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1439component_01Block41 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1439,1,true⟩,⟨1459,1,true⟩],1461,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1439component_01Block39 (.nil))
      28 2284 0x402020101030e03065f02431c2b2b060501120000000203020401010304011749184304010e2e1b090c0805162d000b04d301bf2b8b098614e1d5cde7a509b88480bacb06f5f1efa2b70392d6d5be9901f1cdccf28f7ec78ff2d139c39ebfdf22c1f8d9b90bc0d2f393099e80f2a7098de6f4e3038a80a68d0384ccfca101ecb3b0bb6bbaa1d54ee6bae923e8e0c715beed910ba0f68f058efbc10388fda70182ff8d018199a167d9bd22c8bf22a4b314ded909b6d706f4f303929d01f1ab7bd539bb21dd220bbf0195001a01b901b701000504d301a902000bc92b95098614f3de98ffb309c09f96ffdd06fbf4ddd5910395b587d59f01f39feafff97fb59fd5a739f5a5d5a922dffcffff0bcad4aad509a685b6a10995ddac85038cd7928b03879f8ed701ee818aed6c97e2834fab83cf2487f68115d1c6e70baadbf90593b5b7038bd3a10183f18b018289d768b3db22e6c922a4b314f0df09bef106faf50394fb01f2fd7db139ed21dd220bc90199001a01b601a8010006068e01cb2b97098614f7acdb9de909c1f1b58dc706fd8ef3dfa30395fb91d9ed01f3c9f182db7fcba2e98539ffa78ceb22e5fdee8d0bccd4cfaf09a7d390d30997a89dbf038d9bdaf10387e2df9501eeaa9cf76caabbd94fb8defd248e93f315d5a5c50bacd6db0594a7b5038c97d3018487f10182a09568c5e122eccb22a4b314f4ad09c0c306fc8f0395c101f3a77db139f721dd220bcb0195001a01e401a5010100000f04031840050508340504040c00000017043028030401180e01040202010f0301020202142a000a0ecb010bcf2b9b098614fec9dfdad509c595f1a99b06ffc39ff3c7039787a5e38901f49dfd889f7ff7a990c13a93a9fbef22f1ffcaa90bd0d598e309aaeec5b7099abe80b3038ea4ecbd0388ea809101eefcc18b6ccfef854fd495d9249acfd715dce3810bb0cc9f05968bb1038da0b70184b5bd0182cd9168e9ed22f8cf22a4b314fbc909c3e706fec30396cd01f3fb7db13a8b21dd220bcf0196001a01ba019f010100000e9d02000bd12b9d0986158298a1f98b09c6e88fb7850780ddb5fdd90397cdafe7d701f4c8838b8101808daca49f3a9dabb3b122f880b8b70bd2d5bdbd09acbc9fe9099c88f1ed038ee9b5a30389add0cf01efa5d3956ce2c8db4fe1f18724a0edc915e0c1df0bb2c7810596fdaf038de4e90184cca30182e3cf68fbf322fed122a4b314ff9709c5b906ffdd03979301f4a57db13a9521dd220bd101a0001a01ba019c010200000e9702000bd52ba109861589b5a6b5f709ca8ccbd2d9078391e291fd0398d9c3f0f301f59c8f90c50180b9b2cbdb3ab1aea2b523848294d30bd6d686f109afd7d4cd099f9ed4e1038ff2c6ef038ab4f1cb01eff7f7a96d87fc874ffda7e324ada9ad15e7ff9b0bb6bcc50598e1ab038eedcd0184f9ef018390cb699fff238ad522a4b31586b309c8dd07829103989f01f4f97db13aa92299220bd501a0001a01b7019601000602f501db2ba709861594a0ed919909cf83a5fc970786e0a4b0b3039aabe1fedd01f69aa198eb0180fbbc86f53acfb2c8fb239684defd0bdcd6f4ff09b4c0e3e309a3ffa98f0391c0a1a1038bffe38501f0f3adc76dc0898950a6b9ed24c0838315f39bb50bbcaceb059bb7a50390bae30185bea10183d48569d691239cdb22a4b315919d09cdd30785df0399f101f5f77db13ac72299220bdb0196001901be010e8d01010000010700810dfd02000be72bb3098615a9f7fac7dd09d8f0dacf93078dfda8ed9f039dd09e9ab101f896c5a9b70181ffcefda93b8bbb968723ba89f3d10be8d8d19b09be93828f09adc0d1eb0394dbd685038f95c5f901f2ea9a836eb0a38d50f8de8124e5b6af1689d3e90bc88db705a0e3990393d58f0186c7850184daf96ac2b523c0e722a4b315a6f109d7bf078cfb039d9501f7f37db13b832299220be701a5001a01b801fc01000507a5010bf32bbf098615bfcf87fea109e2de8fa28f07959aadaa8b03a0f4dab68501fa92e9ba83018383e1f3dd3bc7c3e39323de8f88a50bf4daadb709c7e5a0bb09b781fac70397f78ae90392aba8ed01f4e186bf52000501b80151cb8295258ae9db16a08c9d0bd3ee8310000501b80196efbb0187cfe90185e1ed6baed923e4f322a4b315bcc509e1ab07949703a0b901f9ef7db13bbf2299220bf32c001a01b801eb01000501b8010bfb2bc7098615ce8990f7f909e9a787d9b7079a8385d2d303a38d82c8bd01fbbb81c58b0183dbeec2d53befc9c19b23f692c0dd0bfcdbc09f09ce9c8a8309bdadc0af039a89ae810394b9eae501f685cee752000601b80181efcd25a3e1a316af87950bdbd98b0f000501b8019981830188ab810186bbe56bf6f123fcfb22a4b315cafd09e7f30798ff03a2d101fb977db13be72299220bfb2c001a01b801e101000601b801872bd3098615e3e09eaebd09f394bcacb307a1a08a8fbf03a6b1bee49101fdb7a5d5d70184e081b9893cabd28ea7249a97d5b10c88dd9cbb09d7eea8af09c6eee98b039da4e2e50397cfcdd901f7fcbba351000601b201d493e125c994cf16c5bfc90be7b9d70f000501b2019c9baf0189b3e50187c2d96ce39524a18722a4b315e0d10ebefb07a09b03a5f501fd937db13ca32299220c872c001a01b201d101010000000c8d2bd9098609f88b96d5f107a4eeccadf503a883dcf1fb01feb5b7ddfd0185a28af4a33cc9d6b4ed24ac9a9fdb0c8ede8ac909dcd7b7c509cbcfbdb9039ef2bd9703999abf9301f8f7f1c152000501cb0152fda5eb25dbeea516d0dbe30beda9fd10000501cb019de8c50189f897018886936d99a724b38d22a4b315ebbb0ebefb07a3e903a7c701fe917db13cc12299210c8d2c001a01cb01c901010000051804020d057816012f020513010e14000701ba010dc502000c912bdd098609fbafd2f1c507a7a2f8c29903a98ff0fb9701ff89c3e3c10185ce919bdf3cddd9a3f124b89bfbf70c92ded3fd09dff2eca909cee5a0ad039ffbcee3039aa1e08f01f9ca95d501a597d4815398dcc725e8aa8916d8999f0bf19fc1078180bb039ef1a9018aa5e30188b38f6dbdb324bf9122a4b315f2d70ebefb07a69d03a8d301fee57db13cd52299210c910bb30b9f0983038101e701a5694d372321150f0b07050301130dc4010201b300310101000100
      (by decide) ⟨730, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1439component_01Block42 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1439,2,true⟩,⟨1459,1,true⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 194 0xded0200050601e30100050601d30100050601cb0100051f01c70204040227067a0f040402311106020e050dc5020300000dbf1a00050601b50100050601b10100050601a70100051e01a302030102040403154007045f010e0a283910050200000d9319000506018f010005060187010005060185020100000d81021502020202032609191718010d041008050101011c00061c01fb02022f20080104040101310906010102010101010214050200000cf9020100000cf302012500450101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1439component_01Block43 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1439,1,false⟩,⟨1459,1,false⟩],1461,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1439component_01Block41 (.cons fangEightIntervalAt1439component_01Block40 (.cons fangEightIntervalAt1439component_01Block42 (.nil))))
      18 138 0xeb902110202030a251702110302012e0c070107011500147201040601220c25020403020107122f010f003a72010eb9021d030201190e0814040218062502030d0903121600052401a90100050601a70100051e01a102020602041b13051871070e20020c0c0110050200000e9d190005060197020100000e8f020100000dfd02010f00210101000100
      (by decide) ⟨730, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1439component_01Block44 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1439,1,true⟩,⟨1453,1,true⟩],1561,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      27 2017 0xdbd02000c9f2be509860a81c9f3b2b507abe9b2bec903ab98d190e70280a8b0d6f10186a1abe4af3d83c2b9a124cef4d5c70c9aa6f1ed09e5fbfed909d9f1bac303a1fed4f3039dfb93c101fae5ccc550000601b201ccc49725fff0b916e6a9ef0bf8d2f10f000501b201a0f3d9018afbf30189d0c16ebbdd24e99f2292ad168bf90a85b706ea8903acbd20000601b2019b2287210c9f06001a01b201bc0100060a8101a32be909860a84ecd2a3e107ae9cbcaba503aca49bb6cb0280fc90baad0186cd9af3f33d97bae39d24daf088ab0c9ea5adb909e995daf509dd879db703a3879ea7039f82b4bd01fbb7c5b14b000501e40153e7ecbb268ca5d516ede3b30bfcc6ad10000501e401a1fbf5018ba9a70189fdbd6edfe924f5a32292ad1693950a88db06ea8903adc920000601e401af2287210ca306001a01e401b7010100000602191413091502191304010c01050201010102140000000219013b072200050101011214170b011007000b0b9f01ab2bf109860a8bb29086b907b382d084dd03aebbb082930282a3d081a50187a4f992fb3dbfabb79524f2e6edf30ca6a2a4d109efc993ad09e3b2e39f03a598b18f03a190f6b501fcdbb7894b000601b2019ebd8326a5908d16fcd6bb0c84ada50f000501b201a48cad018c848f018ad7b56fa881258dab2292ad16a1cd0a8fa306ea8903afe120000601b201d72287210cab06001a01b201ad01000601b201af2bf509860a8ed4eef7e507b5b5d9f1b903afc6faa7f70282f7afe4e10187d0e8a2bf3dd3a3e19124fee2a0d70caaa0e09d09f2e2efc909e6c8c69303a6a0fac303a29897b101fdadaff54b000501ac0154b9e5a726b1c5a917848fff0c88a0e110000501ac01a594c9018cb1c3018b84b16fcc8d2599af2292ad16a8e90a92c706ea8903b0ed20000501ac013deb2287210caf07001a01ac01a901000606df01bd2c83098607bde8bcadfb03b3afbeac9502859cbf80f30188eaad98ed3e9988f48325a8d292b50cb89bb0e709fdfcf2ab09f1d4e0a903a9fefbb903a5f1cae301ffcc96ef45000601af0199b2a526dcffcb179e99ad0c95f4f30f000501af01a8f1ab018dd0b9018ca1e370cab725c3bd2292ad16c28b0a9e8506ea8903b4d720000601af01b12287200cbd06001a01af0199010100000d9502000cc12c87098607c09bc69ad703b4bb88d1f90285f09ee4af0189969ca8b13ead819dff25b4cdc5990cbc99ecb30a8196cec709f4eac39d03ab87c4ed03a6f8ebdf02809e8fdb4f000601af01b4dac926e9b4e717a5d2f10c99e8af0f000501af01a9f9c7018dfded018ccedf70eec325cfc12292ad16c9a70aa1a906ea8903b5e320000601af01c52287200cc106001a01af019401000501af018f02000cc72c8d098607c3e894fde103b68cb88acf0286edeeb9c90189d882ffd73ecaf5dcf925c6c6d1af0cc297c5e50a85fd98f109f9cb97cb03acd4b2fb03a8c3dd9902819984fd49000601af01ddd6ff26fc84d117b0e9970c9fd5c90f000501af01abc5f1018ec1fb018d929971a4d525e1c72292ad16d4910aa69f1a000501af01b501000601af01e32287200cc706001a01af018e010200000d8d02000cc92c8f098607c581d9f48f03b6d29d9dc1028797deaba70189edfac7b93ed4f1f1f725ccc4aae10cc496e3cb0a87ca86ff09fb96898503ad98d7d503a987add70281c281b34f000501a60155ebab9127829f9f17b4c5f90ca1cfa710000501a601ac89ff018ed8d5018da8d771b6db25e7c92292ad16d7df0aa7f106ea8903b7fb20000501a6013eed2287200cc907001a01a6018c01020000000ccd2c93098603b7dde7c3a50287ebbe8ee3018a99e9d6fd3ee8ea9bf325d8bfddc50cc8959f970a8ae3e39b09feabebf903aea1a18903aa8eced3028293fa9f46000601a60186d3b5278ed4bb17bbffbd0ca5c2e30f000501a601ad929b018f8689018dd5d371dae725f3cd2292ad16defb0aab9506ea8903b98720000601a6018122871f0ccd06001a01a6018701000504d4010cd32c99098603b9af96fbfb0288e98de3fd018adbd0aea33f86dedaed25eab8e9db0cce92f8c90a8fcaadc50a838cc0a703afee8f9703abd9c08d02838eefc140000601dc01afcfeb27a1a4a517c795e30cabaffd0f000501dc01aedec5018fca97018e998d7290f92685d32292ad16e9e50ab08b06ea8903bad920000601dc019f22871f0cd306001901dc010d810101000015051808102101020303010201010118240d12000000160401120606122803051810030505050204030301021633000b01d801d52c9b098603b9f4fc8eed028992fdd5db018af1c7f6853f90daefeb25f0b6c38d0cd09296af0a91979bd30a84d7b1e103b0b2b3f103ac9d90cb0283b7ebf73f000601d201bda3fd27a7bef317caf2c50cada9db0f000501d201afa2d3018fe0f1018eafcb72a2ff268bd52292ad16edb30ab1dd06ea8903bb9f20000601d201a922871f0cd506001a01d201ff010100001b1b18180f040505190d020f0901010210000000020119181602060d0102010118050e1109020101142e000a01a7010cdb2ca10986028a90cdaaf5018bb3aecdab3faecfaee52682afcfa30cd68fefe10a95fde5fd0a89b8868f03b1ffa1ff03ade882850284b2e19901a4c0da9f56e6a0b327ba8edd17d688eb0cb396f506fda8a503b0eefd0190a4ff018ef38572d991269ddb2292ad16f89d0ab6d306ea8903bcf101eeb17cef3fc722871e0cdb0bad0b9f0983038101e701a5694d372321150f0b07050301130cf90101019d002d0101000100
      (by decide) ⟨780, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1439component_01Block45 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1439,1,true⟩,⟨1453,1,true⟩],1461,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1439component_01Block44 (.nil))
      31 2471 0xbbf2b85098614d6ded2a7fb09b3888e929506f29fc68da9039182da868701f0ceb683d17e84c0efcf39a4faca8122afe392e70bbacbdbcd099992d9b9098de6f4e30388b0f3930384ccfca101ebb6f8a56b81d9cb4ebcfdb723d5f39915b3c58f0b9affd1058ca2df0387aeb90182ba93018199a167d9bd22c8bf2292ad14ded909b6d706f4f303929d01f1ab7cef39bb21dd220bbf0197001a01b601c101000513ea010bc92b8f098614e8dddc97ad09bb9efbadc306f89f9edd8f0393dfd3e4c101f29fe5bca77ef296d6b939d6e7b2f722cdd7d1e10bc4c7f0cb09a192ffff0995ddac85038b86aad503879f8ed701ed83e6b36bdee8dd4f81a29123f4f89f15c694f90ba4e0a70590daa9038a82ff0183abd5018289d768b3db22e6c92292ad14f0df09bef106faf50394fb01f2fd7cef39ed2287220bc90196001a01b901b1010005069201af02000bcb2b91098614ecaaaafab709bcf0aae69906f9b8e3d3bd0394a5b8f7b301f2c9d5ae857f888e9e9b39e0e3c7f522d3d5ab930bc6c78eb109a2dfee8d0997a89dbf038bcacfaf0387e2df9501edace2e96bf1b8c74f8ef6a323fb92ed15c9f1db0ba6da850591cbeb038ac78d0183c2af0182a09568c5e122eccb2292ad14f4ad09c0c306fc8f0395c101f3a77cef39f72287220bcb0199001a01b901ae010200000ea902000bcf2b95098614f3c3c8c0cb09c09389d7c506fbebedc0990395b1839d9701f39db591c17fb3fdaddf39f4dbf1f122dfd0ddf70bcac5c9fd09a5f9caa9099abe80b3038cd398e30388ea809101edfedbd56c96d89b4faa9ec72487c88915d1ab9f0baacdc10593aeef038bcfa90183efe30182cd9168e9ed22f8cf2292ad14fbc909c3e706fec30396cd01f3fb7cef3a8b2287220bcf019f001a01ba01a80100080abf01000bd12b97098614f79097a3d509c1e4b9909b06fd85b2b6c70395f6e8b08901f3c7a5839f7fc9f4f5c139fed886ef22e5ceb7a90bccc4e7e309a7c6b8b7099c88f1ed038d97bdbd0389add0cf01eea7d88b6ca9a8854fb7f2d9248de2d715d588810bacc79f0594a0b1038c93b7018486bd0182e3cf68fbf322fed12292ad14ff9709c5b906ffdd03979301f4a57cef3a952287220bd10197001a01e601a5010100001a2607030f0915020117190c010404041000000002010201010f1c2f03020101180f15070501122c000a0ac0010bd52b9b098614fea9b4e9e909c5879881c706ffb8bca3a3039782b2d5ed01f49b84e6db7ff5e485853a92d0b0eb22f1c9ea8d0bd0c3a3af09aae094d3099f9ed4e1038ea086f1038ab4f1cb01eef9d0f76ccec7d94fd39afd249a97f315dcc1c50bb0badb059683b5038d9bd30184b3f1018390cb699fff238ad52292ad1586b309c8dd07829103989f01f4f97cef3aa92287220bd50196001a01ba019f010100000e9702000bdb2ba1098615898fa1938709c9fba6abc90783858b86ad0398d3e28ec301f598d4bbf50180b7cadcab3ab0c4efe52383c2f6a30bd6c0fce109afc6defd09a3ffa98f038fecf4ff038bffe38501eff4c6996d86b7974ffc97b324ace7dd15e7d7eb0bb6a7f50598d7fb038ee7fd0184f7ff0183d48569d691239cdb2292ad15919d09cdd30785df0399f101f5f77cef3ac72287220bdb01a0001a01b7019601000602f201e72bad0986159edaf9e5c309d3e3c2ffcd078a9ea8ccc1039bf6c0ffef01f793f3e6a90181bb988af73aecadedd923a7b58ecf0be2bcafc509b993f3d109adc0d1eb039386d19b038f95c5f901f1eab0dd6df6969350ce909f24d287b115fe84b70bc282a9059e8187039280d10186809b0184daf96ac2b523c0e72292ad15a6f109d7bf078cfb039d9501f7f37cef3b832287220be70196001901bb010e8502000502f301f502000bf32bb9098615b4a6d2b7ff09ddcbdfd3d10791b7c692d5039f999ff19b01f98f9390dd0182bee5b9c33ba896ebcd23cba7a6fb0beeb7e2a909c2e188a509b781fac70396a0adb70392aba8ed01f3e09ba155000601b801a0898b24f7a7851694b1830bcddcdd0f000501b8019599a5018788b70185e1ed6baed923e4f32292ad15bcc509e1ab07949703a0b901f9ef7cef3bbf2287220bf32c001a01b801f401020000000bfb2bc1098615c2d98dc4a709e4919db6a907969dd9ec8d03a1b0b4bce301fab6d2d7d5018396c3d8cb3bd087bfc523e39e8cc30bf6b4d9c109c994c0dd09bdadc0af0398b1c09f0394b9eae501f5848cf958000501bb0151d6d9d3259091bd16a3a48b0bd5c3d510000501bb0197a9dd0187e39f0186bbe56bf6f123fcfb2292ad15cafd09e7f30798ff03a2d101fb977cef3be72287220bfb2c001a01bb01e9010100000ddb02000c872bcd098615d8a4e696e309edf9ba8aad079db6f7b2a103a4d393ae8f01fcb1f2828901849a9187973c8bf0bdb9248790a4ef0c82b08ca509d2e1d5b109c6eee98b039bcb9cbb0397cfcdd901f6f9f7bd5b000601b901a8d2bf25b5b19116b9d0d70be19e890f000501b9019ac2b10188ebbb0187c2d96ce39524a1872292ad15e0d10ebefb07a09b03a5f501fd937cef3ca32287220c872c001a01b901da01020000010700810dd302000c8d2bd3098609f2edc8b4af07a183c695ab03a6a4c2e6e501fdafc1d7a30184dbf7debd3ca9e4fcb3249989b1850c88ade5d709d7c89fdb09cbcfbdb9039d988ac903999abf9301f7f4ecdf59000601e401d1cef525c880fb16c4e6fd0be78ba30f000501e4019c8edb0189afc9018886936d99a724b38d2292ad15ebbb09f6d506ea8903a7c720000601e401c12287210c8d06001a01e401d2010200000a0604020218060c1f0c06040101300c07020202140000000b090302060f44030101011918160102102e000b01e601912bd7098609f690a7a5db07a3b6d0828703a7b08d8cc901fe83a1badf018587e6ee813cbddda6af24a584e3e90c8caca1a309dae1fbf709cee5a0ad039ea0d3fd039aa1e08f01f8c6e5cb4b000501e60152ecf79925d4b69716cca0c10beafedf10000501e6019d96f70189dcfd0188b38f6dbdb324bf912292ad15f2d709f9f906ea8903a8d320000601e601d52287210c9106001a01e601cd010100001f0401160213020318110101020101011818090301020406180000000102121e2007040102320d0901020e30000a01b9010c972bdd098609fb84b5cfdd07a7839ee59103a981bcc59f01ff80f18ff90185c9cdc5a73cdbd1e5a924b6fdefff0c92a9fad509dfc8c6a109d3c5f4db039fedc28b039becd1c901f9c1daed01a4c0da9f5395f3cf25e7868116d7b6e70bf0ebf906fda8a5039ee3a1018aa18b0188f6c96df3c524d1972292ad15fdc109feef06ea8903aaa501eeb17cef3cf32287210c970bad0b9f0983038101e701a5694d372321150f0b07050301130dc5010101af00350101000100
      (by decide) ⟨730, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1439component_01Block46 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1439,1,true⟩,⟨1453,2,true⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 220 0xdf70200050601eb0100050601db0100050601d30100054001cf021a013b06020700054c0115031107030905040301140b00051e01c7026908020202190f0915030b0802020114041809040408161900052401bd0100050601b90100051e01af021a0307104d142902010403010101010110050200000dab19000506019b01000506019701000506018f01000506018d010005060189010005060183020100000d81020508040a1118240802010117180c01060102030114050200000cfb02100401071020210602180711070b080202021205023900450101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1439component_01Block47 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1439,2,true⟩,⟨1453,1,true⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 219 0xdf70200050601eb0100050601db0100050601d30100053f01cf02010101010c0c0612018e0119210f010e1200052201c7020d040401010118182903020101240504020109040403020101011a1d00052601bd0100050601b90100052001af02061e01301401010116030b06060104050c0412050200000dab1b000506019b01000506019701000506018f01000506018d010005060189010005060183020100000d810202041f2f14020201230105050112070110050200000cfb02130601180c050601230204020202013d040403011405023700450101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1439component_01Block48 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1439,1,true⟩,⟨1453,1,false⟩],1455,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1439component_01Block45 (.cons fangEightIntervalAt1439component_01Block46 (.nil)))
      19 327 0xed70210020202032a062b0101010117100a0c0501030414050ed5020300000ec32100050601b30100050601b10100050601ab0100050601a70100052201a1022103170c1e060109030503010101011811070d0c14050200000e99020100000e87020125001a01010801db011a050316024102041a01181602010e0f000701c4010ed502000bb32af9098622979fcae3e914c192f9d5bf09a99ff1be9106eb86a8c795038ddffb94db01eed396d99d7d80f3c18338e991cc8d228bf0fabb0baed0a8e9098fc5c4e50984a5cc8703859796f70381b799ad01e9c18de16a91facf4deb84cb23b0d3c5159d98c30b8fa59d0586f9d3038495e50181b1f7018092ad66ed9922a4b32292ad14c98509aceb06edd7038ef901efaf7bd538ff21dd230bb30bad0b9f0983038101e701a5694d372321150f0b07050301130ed4010201bd00070101000100
      (by decide) ⟨727, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1439component_01Block49 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1439,1,false⟩],1455,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1439component_01Block43 (.cons fangEightIntervalAt1439component_01Block38 (.cons fangEightIntervalAt1439component_01Block33 (.cons fangEightIntervalAt1439component_01Block29 (.cons fangEightIntervalAt1439component_01Block25 (.cons fangEightIntervalAt1439component_01Block22 (.cons fangEightIntervalAt1439component_01Block23 (.cons fangEightIntervalAt1439component_01Block24 (.nil)))))))))
      20 712 0x1512010100000def020107000805ee010df302000bd12bb9098615b5e8d3dd8709dea3f7c1c90791f89bf4ad039fb6d2c0c301f9a0e4d9f50182c883feab3bacb0ade523cde9e8a30befa3a2e109c3b7acfd099c88f1ed0396bd8eff0389add0cf01f3f1bc996eede19751a5e9b324f9f5dd1695f9eb0bcec5f505a3d9fb0395b5fd018791ff0182e3cf68fbf322fed122f8cf14ff9709c5b906ffdd03979301f4a57bd53a9521dd220bd1019b001a01ba01f201000501ba01ed02000bd52bbd098615bd97b8c3e309e1d0bccdad0794b2bdc1a103a0c5beef8f01f9f6bfa9890182f4f6c0973bc0e4b4b923da8985ef0bf3add7a509c6dad4b1099f9ed4e10397c8f1bb038ab4f1cb01f4c5aabd6f93f0b351c1e3bf2586d091169dc9d70bd2c58905a5c2a70396c1b10187c0bb018390cb699fff238ad522f8cf1586b309c8dd07829103989f01f4f97bd53aa921dd220bd5019a001a01ba01ec01000501ba01e502000bdb2bc3098615c89dcfdded09e6d3a49f83079889eff4cf03a29be1b58101faf7879fe70183b8a2a2f93bdfb2beb723ecb7f2a10bf9bda68b09cbcfcfbf09a3ffa98f03999ac595038bffe38501f5c38ff36fcd879d51ebdad12599d7df16a981b90bd8c3e705a89ee9039892bf018886950183d48569d691239cdb22f8cf15919d09cdd30785df0399f101f5f77bd53ac721dd220bdb019a001a01ba01e4010200000dd502000be72bcf098615dea9fe928109f0d8f3c2af079fb8d4dbab03a5c8a6c0e501fcf8978da30184bef9e8bd3c9cced2b3249195cb850c85dcc3d709d5b9c5db09adc0d1eb039cbdecc9038f95c5f901f7bedadf70bfb4f152bfc8f525bfe6fb16bff0fd0be4c1a305add7ed039bb4db018991c90184daf96ac2b523c0e722f8cf15a6f109d7bf078cfb039d9501f7f37bd53b8321dd220be70bcf0b9f0983038101e701a5694d372321150f0b07050301130dd4010201bd00250101000100
      (by decide) ⟨727, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1439component_01Block50 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1439,1,true⟩,⟨1451,1,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      34 2731 0xded02000bfb2bbf098615bef3e1dde109e2b4cfaacf0794fbf5f4cb03a0e6efe3c501fa8ac388c30182ffb5b59d3bc5c6e9d323dcf7a5e50bf4a7e1f709c7bcd2fb09bdadc0af0397e9c6a90394b9eae501f4d8f6ff56000501b80151c8a7d52589cc9b169faddd0bd3bcc310000501b80196e1fb0187cba90186bbe56bf6f123fcfb228cab15cafd09e7f30798ff03a2d101fb977cd93be72281220bfb2c001a01b801ec01000605da01872bcb098615d4bbd3b9c509ec9b8ed4ab079c93f1939703a48984f1b901fc85b690ef018482ebcbf13c81a5a2bf2480e394d90c80a186f309d1888f8709c6eee98b039b82daad0397cfcdd901f6ceb69b51000601b8019a928925aee5a716b5d6b10bdf94ef0f000501b80199fa870188d3ad0187c2d96ce39524a187228cab15e0d10ebefb07a09b03a5f501fd937cd93ca32281220c872c001a01b801dd01000613ba018d2bd1098615df9fcca7b709f18eaea999079fdfeee2bd03a5da8fb8b301fd82efd5850184c4c6d79b3c9f94bef52492d98c930c869dd9b109d5eded8d09cbcfbdb9039ccfa4af03999abf9301f7c995e951000601b501c387a325c1b1ed16c0eadb0be581850f000501b5019bc68d018997af018886936d99a724b38d228cab15ebbb09f6d506e8ef03a7c720000601b501c12281220c8d06001a01b501d50100050ba201d102000c912bd5098609f4b0c3b78d07a292c2c28103a6e5c192af01fdd6c0d7e90184f0ae89b73cb389a799249ed2b18f0c8a9bbb8509d987819109cee5a0ad039dd7d5db039aa1e08f01f89b809d4f000501b50152deaadf25cde4f116c8a2f70be8f3e910000501b5019cce910189c4db0188b38f6dbdb324bf91228cab15f2d709f9f906e8ef03a8d320000601b501d52281210c9106001a01b501d001000504a001c902000c972bdb098609f9a3e38bfb07a5dec091a703a8b6cbd9a901fed3fa9bff0185b28994e13cd0f8c3cf24b0c8a8c90c90988dc309ddecdf9709d3c5f4db039fa49fdd039becd1c901f995dfeb4f000601b201879ff925e0b1b716d3b7a10beedfff0f000501b2019e9a97018a88dd0188f6c96df3c524d197228cab15fdc109feef06e8ef03aaa520000501b2013cf32281210c9707001a01b201c8010006078c019f2be3098609ffe88da7e307aac3e7d0af03aacdaf8da101fffb9ca1c7018689d7f9993cf8e2949724c8baf2c10c9893d0eb09e49f879f09d9f1bac303a1b582b5039dfb93c101fab9b4d34b000601b901bde6f125f997bf16e2a7d90bf6c5c70f000501b901a0aa9f018ae3b50189d0c16ebbdd24e99f228cab168bf90a85b706e8ef03acbd20000601b9019b2281210c9f06001a01b901bf010103000702ee01bb02000ca32be709860a838aa2b5d707acf6bbaff303abd8e0e79d0280ceeda4ab0186b5bfabb53d8cd6fcbb24d4b497bd0c9c91b2bf09e7b89ba309dd879db703a2bdb3e1039f82b4bd01fb8b9f874f000501b50153d98aad2685cac316e9dff50bfab8ab10000501b501a1b2a3018b90e10189fdbd6edfe924f5a3228cab1693950a88db06e8ef03adc920000601b501af2281210ca306001a01b501ba01000506fc01b102000cab2bef09860a89ceccd1bf07b1dbe2eefb03adefc49b950281f68fa9f301878d8e8fed3db4c0cd8324eca6e1b50ca48cf5e709edeac3ab09e3b2e39f03a4ce96b903a190f6b501fcaef3ef4f000601b9018fd1a5269eb0cb16f8d0ad0c829df30f000501b901a3c2ab018bebb9018ad7b56fa881258dab228cab16a1cd0a8fa306e8ef03afe120000601b901d72281210cab06001a01b901b001000901b901ad02000caf2bf309860a8cf0e1dfb307b48eb6cebf03aefaf5f5910282c9e0acd70187b8f5c2893dc8b5b5a724f8a086b10ca88ad7bb09f183d7af09e6c8c69303a5d6c7e503a29897b101fd80dea34f000501b30154aaf4e126aae3cf178088c90c8690d710000501b301a4caaf018c98e5018b84b16fcc8d2599af228cab16a8e90a92c706e8ef03b0ed20000501b3013deb2281210caf07001a01b301ac01000906ec019d02000cbd2c81098607bcbfdbdced03b2e2e3f0830284eebbf6b50188d29fb1eb3e8e8ea2a525a288c7e30cb682eda109fc9bddbd09f1d4e0a903a9b3f4bf03a5f1cae301ff9f92d949000601ac018ab0f326d6969d179a8dab0c93e2b50f000501ac01a8a6bd018db7bf018ca1e370cab725c3bd228cab16c28b0a9e8506e8ef03b4d720000601ac01b12281200cbd06001a01ac019c01000606e601c12c85098607bef2afbcb103b3ee95c9ff0285c28cf9990188fe86e4873ea2838ac925ae81ecdf0cba80cef509ffb4f1c109f4eac39d03aabca5eb03a6f8ebdf01fff0fd8d45000601af01a5d4af26e2c9a117a1c5c70c97d5990f000501af01a9aec1018de4eb018ccedf70eec325cfc1228cab16c9a70aa1a906e8ef03b5e320000601af01c52281200cc106001a01af0197010100000d9102000cc72c8b098607c2bead8bd703b5bfa090f90286bfc6bdaf0189bfe1efb13ebff2a6ff25bff7e4990cbffda1b30a849acfc709f9cb97cb03ac88efed03a8c3dd990280ebdcdb4f000601af01cec9c926f595e717acd9f10c9dc1af0f000501af01aafac7018ea8ed018d929971a4d525e1c7228cab16d4910aa69f1a000501af01b501000601af01e32281200cc706001a01af019001000501af018f02000cc92c8d098607c3d7d6fbb903b684f8fdf70286e9aefee10189d5d5c8bf3ec9ecdb9125c5f4b6d70cc1fc929d0a85e799c909fb96898503accd88c303a987add7028194d1f549000601af01dc9ba726fbafa917b0b5ff0c9fbae10f000501af01abbec9018ebfc3018da8d771b6db25e7c9228cab16d7df0aa7f106e8ef03b7fb20000501af013eed2281200cc907001a01af018e010200000d8b02000ccd2c91098607c68aaadafd03b790aad7f30287bd8081c5018a81bcfadb3edde1c3b525d1eddbd30cc5f9f3f10a8980adcd09feabebf903add5b9ef03aa8eced30281e6bca94f000501ad0155f7bee32787e2ad17b7ee9b0ca3adc510000501ad01acc6cd018eecef018dd5d371dae725f3cd228cab16defb0aab9506e8ef03b98720000601ad01812281200ccd06001a01ad018a01020000010700810d8502000cd32c97098603b8e1b59eed0288bab9c5db018ac39886853efbd0dfeb25e3e3d38d0ccbf6c6af0a8de68bd30a838cc0a703afa283f103abd9c08d0282e19bf74d000601a601a0b3fd279aaef317c382c50ca999db0f000601a60192d3018fb0f1018e998d7290f92685d3228cab16e9e50ab08b06e8ef03bad91f000601a6019f22811f0cd306001a01a6018401020000000cd52c99098603b9a78e8beb0288e4a2878d018ad98bdf933f85cb93fd25e9e0a5cb0ccdf5b7990a8fb2d5d50a84d7b1e103afe69cc703ac9d90cb02838a919146000601a001ae85db27a0c8b517c6ded30cab938d0f000501a001aed6d5018fc7c7018eafcb72a2ff268bd5228cab16edb30ab1dd06e8ef03bb9f20000601a001a922811f0cd506001901a0010d8102000501a0010cdb2c9f09860289e1dbcba3018b9ae6eabd3fa3bab0b325fbd69d850cd3f289d70a9498b3db0a89b8868f03b1b2e6c903ade88285028484f0df01a4a3dca956d6faf527b394fb17d1f2fd0cb0ffa306fc8af303b0a2db01908bc9018ef38572d991269ddb228cab16f89d0ab6d306e8ef03bcf101ee877cd93fc722811e0cdb0bab0b9f0983038101e701a5694d372321150f0b07050301130cfb0101019d00410101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1439component_01Block51 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1439,1,true⟩,⟨1451,2,true⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 132 0xdf9020302010d0c260a1001062a070d08030110050200000def1a00050601df0100050601d70100050601d10100050601cb0100050601c10100050601bb0100050601b30100050601ad01000506019d01000506019901000506019301000506019101000506018b010005060185020100000d83020100000cfd02010f00450101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1439component_01Block52 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1439,1,true⟩,⟨1451,1,true⟩],1453,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1439component_01Block50 (.nil))
      24 1940 0xee302000bad2af1098621ffa0e8a4d114b2e0bec99709a2dab3dbb906e6a094eddd038bc8e6c99301edabd792a57ca995a1fb38c1a0f89521f3fa94f30ba6d3b1d10989928cad08ffc4f7d9038386848f02ffeca7f301e89d9c8969c7bba74db4b4832397e98d158ea5bb0b87bea50583b3cb038285ad0180d78f7fcef366b7872292ad228cab14be9b09a7f506ea89038da701eeb17bd538e121dd230bad019f001a01bf01e2010005039201d902000bb32af7098622919cdcb18f14bdc4b7b78909a7cdd3b0a706e9ec92bd83038d99f1908d01eea990d6bb7ceaf0ada538df9094cb2285f08cad0bacd0848f098df7eab30984a5cc870384d2ce910381b799ad01e997fbd769ffa0f94ddda99d23aab5d31599b9e50b8daabb058687d50383d1b301819b91018092ad66ed9922a4b3228cab14c98509aceb06edd7038ef901efaf7bd538ff21dd230bb3019f001a01d301d80102000015051305140202181701041410080c0b0101121800070bfb010ec502000bbf2b83098614d38ca992ed09b1b492da8306f1848ddbcf0390bc869e8101f0a483dee77deea6c3f9399aeecdb722a9dbfba10bb8c9a98b0997c3a6bf098de6f4e30387ebe2950384ccfca101eb8dbaf36aeeec9d4eaf93d123cfcedf15afe2b90b9982e7058bafe90386e9bf0182a395018199a167d9bd22c8bf228cab14ded909b6d706f4f303929d01f1ab7cd939bb21dd220bbf019a001a01b901c401000505de01b502000bc92b8d098614e5889d9fab09b9c9c7bce506f782df8ab9039398c2bef701f1f58ea5e17edbe981bf39ccd2d29122c7cb97d70bc2c3dd9d099fc298c90995ddac85038ac0ddc303879f8ed701ecda84f56bcbeafb4ef3aca723eecea915c2aeff0ba2e1e1058fe6cf0389bdc9018394c3018289d768b3db22e6c9228cab14f0df09bef106faf50394fb01f2fd7cd939ed2281220bc90199001a01b601b401000605de01cb2b8f098614e8d49aeed109bb9ad283df06f89c88fa9b0393de9babf501f29ef6e7937ef1dcdacd39d6cd86a322cdc7ea950bc4c2ce8709a18ee2cb0997a89dbf038b84f6990387e2df9501ed82fa8f6bdeb7c14f80fe8523f4e7eb15c68b8d0ba4db930590d7fd038a81cb0183ab990182a09568c5e122eccb228cab14f4ad09c0c306fc8f0395c101f3a77cd939f72281220bcb0195001a01b601b1010005098d010bcf2b93098614efec968d9d09bebce791d306facedcd9df0394e9cd85f101f2f2c7e9f77f9dc48ce939eac1eec722d9c18f910bc8c0afdb09a4a7f6cf099abe80b3038c8da7c50388ea809101edd4e4c36c83d0cd4f9ca1c124819aef15cdc3a90ba8cdf70592bad9038b89cf0183d8c50182cd9168e9ed22f8cf228cab14fbc909c3e706fec30396cd01f3fb7cd93a8b2281220bcf0196001a01b901ab010100000ea902000bd12b95098614f3b893dcc309c08df1d8cd06fbe886c9c10395afa5f2ef01f39cb0aba97fb3b7e5f739f4bca2d922dfbde1cf0bcabfa0c509a5f4c0d1099c88f1ed038cd1c09b0389add0cf01edfdd9dd6c969d934fa9f39f2487b4b115d19fb70baac7a90593ac87038bcdd10183ef9b0182e3cf68fbf322fed1228cab14ff9709c5b906ffdd03979301f4a57cd93a952281220bd1019f001a01b901a8010200000ea302000bd52b99098614fad08efb8f09c3b086e6c106fe9adaa9850396bad7cceb01f3f081ae8d7fdf9f98933a88b18afd22ebb786cb0bcebd829909a98dd4d5099f9ed4e1038dd9f1c7038ab4f1cb01eecfc4916cbbb69f4fc596db2493e7b515d8d7d30baeba8d05958ee3038cd5d501849cc7018390cb699fff238ad5228cab1586b309c8dd07829103989f01f4f97cd93aa92281220bd5019f001a01b701a201020000000bdb2b9f09861585b487e98109c8a3a6bbaf0781e6d7f8ab03988be293e501f4edbaf2a30180a0faa3bd3aa6a0a7b322fdacfe850bd4b9d4d709adf3b2db09a3ffa98f038fa6bbc9038bffe38501efcaa3df6cf39bf14fee8bf524a6b3fb15e3ebfd0bb4a6a30597e2ed038ea1db0184e0c90183d48569d691239cdb228cab15919d09cdd30785df0399f101f5f77cd93ac72281220bdb019d001a01be019901010000010700810e8902000be72bab0986159afbf9c4e509d289e5e58b0788fed396f7039badf7a1d901f6e8adfacf0181a4b0ba913ae1fee09f23a198ecf90be0b2f9d309b7beeee709adc0d1eb0392bfcfcd038f95c5f901f1bfe2fb6de2e79550bff6a924cbcd8715fa94d10bbffecf059d8b810391b9e70185e8cd0184daf96ac2b523c0e7228cab15a6f109d7bf078cfb039d9501f7f37cd93b832281220be701a4001901f0010e8801020000031c111a0109020103020101020101013d040404140000000603050f0c12030315110301010101300c08010101021635000a01bf010bf32bb7098615b0c3eba0c909dbf0a58ee7079096ceb5c3039ed08cafcd01f8e3a182fb0182a7e6d0e53b9ddd998b23c584dbed0becac9ecf09c18aaaf309b781fac70395d8e3d10392aba8ed01f3b5a29701a4a3dca95191e0dd24f0e6931690bda50bcbd6fb06fc8af30394d1f30186f0d10185e1ed6baed923e4f3228cab15bcc509e1ab07949703a0b901f9ef7cd93bbf2281220bf30bab0b9f0983038101e701a5694d372321150f0b07050301130df7010101b500270101000100
      (by decide) ⟨726, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1439component_01Block53 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1439,2,true⟩,⟨1451,1,true⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 134 0xdf9024107180a0a040b010c110403181503090f0112050200000def1c00050601df0100050601d70100050601d10100050601cb0100050601c10100050601bb0100050601b30100050601ad01000506019d01000506019901000506019301000506019101000506018b010005060185020100000d83020100000cfd02010f00450101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1439component_01Block54 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1439,1,true⟩,⟨1451,1,false⟩],1453,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1439component_01Block52 (.cons fangEightIntervalAt1439component_01Block51 (.nil)))
      20 118 0xee30200050601d90100052701c702040101011602121e110302010118090807090602060216050ec5020300000eb72200050601b30100050601ad0100050601ab0100050601a501000506019b020100000e8b020102140402011818140201010e051d0c0a01010114050e8902032200250101000100
      (by decide) ⟨726, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1439component_01Block55 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1439,1,false⟩,⟨1451,1,false⟩],1453,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1439component_01Block54 (.cons fangEightIntervalAt1439component_01Block53 (.nil)))
      20 112 0xee50200050601d90100052501c7020202020101010117021815016c0b03181514070114050ec5020300000eb72000050601b30100050601ad0100050601ab0100050601a501000506019b020100000e8b02170116311304010119170e040202030110050e8902031e00250101000100
      (by decide) ⟨726, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1439component_01Block56 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1439,1,true⟩,⟨1447,1,true⟩],1545,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 2479 0xc8d2bcd098615d7c9bff6a309edcffa92ed079d98bffce103a4c5a8dbcf01fca9cbd0c9018495e4c8d73c89f3c3f92485f8c2af0c81fdc0e509d2b987f109cbcfbdb9039bbdd7fb03999abf9301f6f1e7fd53000601b501a5f7ff25b493d116b8f2970be0ecc90f000501b5019ab4f10188e6fb018886936d99a724b38d2280a715ebbb09f6d506e6bb03a7c720000601b501c121f5220c8d06001a01b501db01000505d501d702000c912bd1098609f0f0fbd9f1079fcaa7c1f503a5d0a99dfb01fcfcff91fd0184c1bcc0a33c9de1a8ed2491edcbdb0c85f9eec909d5d18bc509cee5a0ad039cc5d997039aa1e08f01f7c3b5c14f000601b501c191eb25c0c2a516c0a7e30be4ddfd0f000501b5019bbcc5018994970188b38f6dbdb324bf912280a715f2d709f9f906e6bb03a8d320000601b501d521f5210c9106001a01b501d60100050bf201cf02000c972bd7098609f5e2be84b707a39582e9d303a7a0ea81bd01fdfa8cb48b01858380b3d53cbbc6809b24a3dd99dd0c8bf4b39f09dab5918309d3c5f4db039e91db81039becd1c901f8bde9e74f000501b90152e9f8cd25d388a316cbb8950beac88b10000501b9019d88830189d8810188f6c96df3c524d1972280a715fdc109feef06e6bb03aaa520000501b9013cf321f5210c9707001a01b901ce01020000010700810dc502000c9f2bdf098609fca4c192bf07a7f8d1f3fb03a9b6eb869501ffa0f3b6f30185dab0a2ed3ce3a1ca8324bbc7acb50c93ed8ee709e0e598ab09d9f1bac303a0a1ddb9039dfb93c101f9e184ef59000601b201a0aca525ebe5cb16daa3ad0bf2aaf30f000501b2019f97ab018ab2b90189d0c16ebbdd24e99f2280a7168bf90a85b706e6bb03acbd20000601b2019b21f5210c9f06001a01b201c401000602e701a32be3098609ffc5c2d9c307aaaab9b98f03aac1ebc8c101fff4a6f8a7018686889ab93cf78faef724c7bcb5e10c97e9bccb09e3fd9bff09dd879db703a1a9ded5039f82b4bd01fab2d2b34b000601b501bbc69125f8949f16e1d8f90bf69ca70f000501b501a09eff018adfd50189fdbd6edfe924f5a32280a71693950a88db06e6bb03adc920000601b501af21f5210ca306001a01b501bf01000506a301b702000cab2beb09860a8687c5e7cb07af8e88c3b703acd7eccd9902819b8dfb8f0186ddb889d13d9eeaf8df24dfa6c8b90c9fe2989309eaada3a709e3b2e39f03a3b9e18d03a190f6b501fbd5edbb4f000501b20153f1f9e92690f1c716f0c4910bfdff8f10000501b201a2aea7018bba8d018ad7b56fa881258dab2280a716a1cd0a8fa306e6bb03afe120000601b201d721f5210cab06001a01b201b601000607cc01af2bef09860a89a8c7aecf07b1bff088cb03ade2ed8fc50281eec1bcc301878990819d3db2d8ddd324eb9bd1e50ca3dec5f709edc5a6fb09e6c8c69303a4c1e2a903a29897b101fca7baff4b000601e2018d93d5269da09b16f7f9dd0c81f0c30f000501e201a3b5fb018be7a9018b84b16fcc8d2599af2280a716a8e90a92c706e6bb03b0ed20000501e2013deb21f5210caf07001a01e201b1010100000102030102020101031c295720010101012d020114010202180000001003051b12012b28000601010143061004000b01da01bd2bfd098607b9ee9abad103b1c9aef7df028492b5e1b90188a283e3e73df898fee92594f5b2bf0cb1d1e69509f8d9b3e109f1d4e0a903a89de6cb03a5f1cae301fec58aad45000501da0154ecae8f26c8c3c11791f5a70c8fbdb910000501da01a790e1018d85cb018ca1e370cab725c3bd2280a716c28b0a9e8506e6bb03b4d720000601da01b121f5200cbd06001a01da01a1010100003c2a0906040418140405020306040101020212000000150201011007073c0301012b1c030e2a000a09b2010cc12c81098607bca081ffe503b2d4afba8b0284e5e9a2ed0188cddbdbb33e8c86e3dd25a0eabbeb0cb5ce93f909fbf1b7b509f4eac39d03a9a5e7e703a6f8ebdf01ff96d7f146000601af0187c7fb26d4f2951799aaf30c93aeed0f000501af01a898b5018db2e7018ccedf70eec325cfc12280a716c9a70aa1a906e6bb03b5e320000601af01c521f5200cc106001a01af019d01000506d6019702000cc72c87098607bfeadda7c303b4a4f09dcd0285e2f6c4fb01898f9fcee53ea9ebbb8b25b2da89ed0cbbc8d8cf0a80d5bcf309f9cb97cb03aaf1e9d103a8c3dd990280918c9749000601af01b0aedd26e7b89317a4bba50c9998fb0f000501af01a9e3f3018df6d1018d929971a4d525e1c72280a716d4910aa69f1a000501af01b501000601af01e321f5200cc706001a01af0196010200000d9502000cc92c89098607c183d18a8d03b4eab0bee302868cd0a5d50189a58bcacb3eb3e2adc525b8d4cec30cbdc6efc10a82a1bedd09fb96898503abb5ea9f03a987add70280b9f2f94f000601ac01bdfbd326edcfbd17a8968b0c9b91d50f000501ac01aaa7dd018e8d9f018da8d771b6db25e7c92280a716d7df0aa7f106e6bb03b7fb20000501ac013eed21f5200cc907001a01ac019401000505a1010ccd2c8d098607c3b5b8cfa103b5f5b1818f0286e083e7890189d0e3c2973ec7d092b925c4c9d7ef0cc1c39da50a85b9c2b109feabebf903acbdebbb03aa8eced302818bc0bd46000501a60155d995bf26f9fe9117afcbd70c9f838910000501a601abafb1018ebabb018dd5d371dae725f3cd2280a716defb0aab9506e6bb03b98720000601a6018121f5200ccd06001a01a6018f01000601a601d32c93098603b7c5f1e4d10287dd918997018a92a7b5c93ee5b4e9e725d6b9a5f10cc7bde1fb0a8a9dc7ef0a838cc0a703ae89eda503abd9c08d028285f4e33f000601a60181fca1278cc48f17badc890ca4ed970f000501a601acfaef018efea5018e998d7290f92685d32280a716e9e50ab08b06e6bb03bad920000601a6019f21f51f0cd306001a01a6018901010000000cd52c95098603b88bb285e7028886eae9f1018aa893b1af3eefabdca125dcb3eac70cc9bbf8ed0a8be9c9d90a84d7b1e103aecdedf303ac9d90cb0282aedbc546000601a9018fc9972792dbb917beb6ef0ca6e5f10f000501a901adbed9018f94f3018eafcb72a2ff268bd52280a716edb30ab1dd06e6bb03bb9f20000601a901a921f51f0cd506001a01a90187010100000d8102000cdb2c9b098603b9dbf2e9a9028983f88bff018ae9d7a4e13f8d90b3cf25eea3b8c90ccfb6bdc30a90cdcf970a89b8868f03b099efdd03ade882850283a98feb01a3e9e0bd56b8aff927a5a1b717c9c7a10caccfff06f9d08f03af8a97018fd8dd018ef38572d991269ddb2280a716f89d0ab6d306e6bb03bcf101edb37cad3fc721f51f0cdb0ba70b9f0983038101e701a5694d372321150f0b07050301130d80010201ac00390101000100
      (by decide) ⟨772, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1439component_01Block57 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1439,1,true⟩,⟨1447,2,true⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 193 0xdff02040101013018090502010401013a04040202031600077d01f50100050601e50100050601dd0100050601d70100050601d10100052101c702170a120702300906020730100104010310050dc5020300000dc11c00050601b70100050601b30100053801a302110919100701150219180d0407010e1100051c019f021502051c14150c06020501012d0101150201010114050200000d971d000506019501000506019101000506018b010005060189020100000d8302010900450101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1439component_01Block58 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1439,1,true⟩,⟨1447,1,true⟩],1449,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1439component_01Block56 (.nil))
      27 2475 0x20201010f0a1615027601033d0902021011000704e8010eed02000bab2aeb098621eda4f4989314a7fcc5dba5099de79486cb06e2d4979eb70389f7dc829901ecae9dce8f7be7ba96d138a3b1dbdf21e2849db90ba0d6df930984acaea708fdfa869f0381b9ba8d02ffa8d7b501e7a2bcbb698fd5d54d8bbee923859cc7158391910b81d28f0580dfc10380b9a70180938d7fb8b566a581228cab2280a714bacd09a6a306e8ef038ce101ee877bd538d721dd230bab019f001a01bb01ec010006098a01ad2aed098621f3a1b7858514abc7a18383099fb7d4ea8d06e3ed8b8181038abd9ca3af01ecd7f7aee97bfda692b738ada8ce9921e7fee28f0ba2d4f6850985f8b09108ffc4f7d90381fdbadb02ffeca7f301e7cba39d69a29bd34d998bdf238bb3f11586ebf70b83cae90581d0c70380fd910180a9db7fcef366b7872292ad2280a714be9b09a7f506ea89038da701eeb17bd538e121dd230bad019a001a01bf01e901000504dd01df02000bb32af30986228596ffcbdb14b6a7b2fa9d09a4a99794d306e7b7e6a8df038c8ddd86f101edd584d0f77cbeea85e938cb8da5c721f9eeb0910ba8cfbadb098adcb5cf0984a5cc870383c9bcc50381b799ad01e8c5d7c369d9edcd4dc1f2c1239df9ef1591fca90b89b4f70584a3d90382c8cf0180edc5018092ad66ed9922a4b32280a714c98509aceb06edd7038ef901efaf7cad38ff21dd230bb3019f001a01e801de0102000006010201010117021815571b02020202012b0203020a0904180000000501010212150d15543903310c2e000b0bf101bf2aff098614cbe7d6e8d109ae8c9be9df06eecd9cf89b038faedecdf501efcf9f95937dc1f1eccd3986d6d4a3229dcdcc950bb4c4c4870994a4c0cb098de6f4e30386e1c0990384ccfca101eabac08f6ac991c14e93c08523c385eb15a89d8d0b9589930589c9fd0385dfcb0181f599018199a167d9bd22c8bf2280a714ded909b6d706f4f303929d01f1ab7cad39bb21f5220bbf0195001a01b601cb01000605de01c92b89098614dddd9fafa709b69edfdba906f4c9dfe58d03928a9ff3e301f19fdff8d57eaf8dd7cb39b8a990c522bbb2a3c30bbebbb6c1099ca0c9dd0995ddac850389b5c39f03879f8ed701ec86c1f96ba5efb74ed7c0d323e1fabd15bae38b0b9ee4d5058dff9b0388b2dd0182e69f018289d768b3db22e6c92280a714f0df09bef106faf50394fb01f2fd7cad39ed21f5220bc90195001a01b901bb01000505de01b902000bcb2b8b098614e1a7fad78509b7efa0beeb06f5e2d3c7d70392cfe094f901f1c9b9d9af7ec4f9d3b139c2a082ff22c1ace8990bc0b9cdb3099deccbc70997a89dbf0389f9c3ed0387e2df9501ecafa8db6bb8b5b54ee58dc923e891e715bebdf10ba0ddaf058ef0a10388f6c70182fced0182a09568c5e122eccb2280a714f4ad09c0c306fc8f0395c101f3a77cad39f721f5220bcb0199001a01b901b801000505de01b302000bcf2b8f098614e8bdb1a6c109bb90a285ef06f894bb8ceb0393dae0d7a501f29ced9ae37ef0d1cafd39d68de7f322cda1f1c50bc4b5fb9709a184cf9b099abe80b3038b81c5890388ea809101ed80f69f6bddc1b14f80a7b523f4c0bb15c5f3bd0ba4cee30590d2ad0389fe9b0183aa890182cd9168e9ed22f8cf2280a714fbc909c3e706fec30396cd01f3fb7cad3a8b21f5220bcf0199001a01b601b20100050986010bd12b91098614ec888cce9f09bce0e2e9b106f9adaeefb50394a0a0f8bb01f2c6c6fbbd7f86bdc6e339e084daad22d39cb69b0bc6b4928909a2d0d185099c88f1ed038bc5c5d70389add0cf01eda9dd816bf087af4f8df4ab23fad7e515c9cea30ba6c7bd0591c3b3038ac2850183c0d70182e3cf68fbf322fed12280a714ff9709c5b906ffdd03979301f4a57cad3a9521f5220bd10196001a01b601af0100050988010bd52b95098614f39dc39ddb09c081e4b0b506fbdf96b4c90395aba1bae701f399fabcf17fb295beaf39f3f2bfa122df91bfc70bcab0bfed09a5e8d4d9099f9ed4e1038ccdc6f3038ab4f1cb01edfbaac56c9593ab4fa98e97248786b915d183ef0baab8f10593a5bf038bc9d90183edf3018390cb699fff238ad52280a71586b309c8dd07829103989f01f4f97cad3aa921f5220bd50196001a01b901a9010100000ea102000bdb2b9b098614fdfdd594f509c4f3a6dafb06ffa9f1dca70396fbe29ea901f49787deff7ff3d9b1e13a91d796cf22f1818dc90bd0ab84c309aaccda9709a3ffa98f038e99c8dd038bffe38501eef5deeb6ccce5a54fd1f4f92499ccb715dc94a10bb0a2ff0595f8d1038d95970184b1dd0183d48569d691239cdb2280a715919d09cdd30785df0399f101f5f77cad3ac721f5220bdb019f001a01ba01a0010200000e8f02000be72ba709861593bdf983a909ced6abb0870786bfa8abe3039a9ce3e5ad01f691a2a39b0180f6e198c53acda0c5ab2394e0a9cd0bdca08def09b494e59309adc0d1eb0391b1ccb1038f95c5f901f0eac7b76dbc899950a3c2bd24bed8b315f2b5850bbbf79b059b9ef50390ac930185b9b10184daf96ac2b523c0e72280a715a6f109d7bf078cfb039d9501f7f37cad3b8321f5220be701a0001901ec010e8e010200000b0507011918180c06040101160213030101090402040303180000001603181204181501020528070a0d0e31000a04b2010bf32bb3098615a8fe9cf1dd09d8b9b08593078dd4defb9f039dbde5acb101f88bbce7b70181f9e8ffa93b88e9f48723b8bfc5d10be895979b09bddcf08f09b781fac70394c9d0850392aba8ed01f2dfb08352000501bb0150f5908124e3e4af1688d5e90bc7cbb710000501bb0193c38f0186c1850185e1ed6baed923e4f32280a715bcc509e1ab07949703a0b901f9ef7cad3bbf21f5220bf32c001a01bb01fd010100000df302000bfb2bbb098615b7a98a90d509defbb3939b0792b8ae85c7039fd3e6b18901f9b2a3ea9f0182d198eec13bb0c5bdef23d0a9d8a90bf08df2e309c48cf7b709bdadc0af0396d9d2bd0394b9eae501f482cb8b5b000601b801abc3d924fcc1d71697c1810bcfae9f0f000501b80195d2b701879bbd0186bbe56bf6f123fcfb2280a715cafd09e7f30798ff03a2d101fb977cad3be721f5220bfb2c001a01b801f201020000000c872bc7098615cce9adff8909e8deb7e8a70799cde4d58303a2f4e7f88d01fbacbeaebb0183d4a0d5a53bec8eeccb23f488f4ad0bfc82fc8f09cdd582b309c6eee98b0399f1d6910397cfcdd901f5f7b3d701a3e9e0bd51fd919d25a1cdd316ade1e50bdb82bb06f9d08f0398e9b30188a3910187c2d96ce39524a1872280a715e0d109f1df06e6bb03a5f501edb37cad3ca321f5220c870ba70b9f0983038101e701a5694d372321150f0b07050301130de3010101bb00330101000100
      (by decide) ⟨724, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1439component_01Block59 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1439,2,true⟩,⟨1447,1,true⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 203 0xdff02120730230204041b11050b02020301010304121600056f01f50100050601e50100050601dd0100050601d70100050601d10100052701c70215010219111f0b020404032d0101010b02040401020116050dc5020300000dc12200050601b70100050601b30100053c01a302010201010101011801430518301106011749090804041619000518019f02120202022d170907020404071418180110050200000d9719000506019501000506019101000506018b010005060189020100000d8302010900450101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1439component_01Block60 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1439,1,true⟩,⟨1447,1,false⟩],1449,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1439component_01Block58 (.cons fangEightIntervalAt1439component_01Block57 (.nil)))
      22 117 0xeef020206015d1506450117032f0f16030206010112050eed020300000eeb1f00050601e10100052201cd0205010101023317015f170101111e030a0603020214050200000ebd1d00050601b90100050601b30100050601b10100050601ab0100050601a1020100000e9102010900290101000100
      (by decide) ⟨724, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1439component_01Block61 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1439,1,false⟩,⟨1447,1,false⟩],1449,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1439component_01Block60 (.cons fangEightIntervalAt1439component_01Block59 (.nil)))
      22 115 0xeef020b0c14063a0b020112061106010a0303010812050eed020300000eeb1f00050601e10100052001cd022a0e18230204030201010d0b15010103100712050200000ebd1b00050601bb0100050601b30100050601b10100050601ab0100050601a1020100000e9102010900290101000100
      (by decide) ⟨724, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1439component_01Block62 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1439,1,false⟩],1441,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1439component_01Block61 (.cons fangEightIntervalAt1439component_01Block55 (.cons fangEightIntervalAt1439component_01Block49 (.cons fangEightIntervalAt1439component_01Block48 (.cons fangEightIntervalAt1439component_01Block47 (.nil))))))
      24 105 0xed7020f0406170c0e121a0101010107111816020112050ed5020300000ec31f00050601b30100050601b10100050601ab0100050601a70100052201a1020312061701160204090402020101010c24090f0114050200000e99020100000e87020125002d0101000100
      (by decide) ⟨720, rfl⟩ (by decide +kernel)
end

theorem fangEightIntervalAt1439component_01_closed : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1439,1,false⟩],1441,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  fangEightIntervalAt1439component_01Block62

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1.H3 := by
  change rawFangClosedBelow [(3, 1, true), (5, 1, true), (7, 1, true), (11, 1, true), (1439, 1, false)] 1441 3 (10 ^ 21)
  exact box_closedBelow_iff_raw.mp fangEightIntervalAt1439component_01_closed
