import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R3_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1
-- Source: OddWeirdSubproblems engine reused from merged Erdos470 proofs on github.com/open-math-agents/oma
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
private abbrev CB (b : Box) : Prop := b.ClosedBelow (10 ^ 21)
private abbrev P3 (e5 : ℕ) (f5 : Bool) (rest : List Slot) : List Slot := ⟨3,4,true⟩ :: ⟨5,e5,f5⟩ :: ⟨37,1,false⟩ :: ⟨43,1,false⟩ :: rest
private abbrev C1 : Prop := CB ⟨P3 2 false [⟨67,1,false⟩],69,4⟩
private abbrev C2 : Prop := CB ⟨P3 2 false [],75,5⟩
private abbrev MK {b : Box} {cuts : List Box} (hcuts : ClosedBelowCuts (10 ^ 21) cuts) (fuel count value : ℕ) (hlo : 1 < b.next) (hodd : Odd b.next) (hc : checkTwoTailBandBlock (10 ^ 21) fuel b cuts count value = true) : CB b := checkTwoTailBandBlock_closes hcuts fuel count value hlo hodd hc
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b0 (x : C1) (y : C2) : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,true⟩,⟨73,2,true⟩],193,4⟩ :=
  MK (.nil) 53 1145 0x020223c105970082020223e5058c0082020224b204d500820202269504ab0082020225bf049f0082020226a3049a0082020226bc048f0082020226b1048000820202268803fc0082020223e503e80082020213c803dd008202020dd303d3008202020bb603ca0082020209f003c70082020208bd03bf0082020207ea03ba0082020206eb03b80082020205c103ac0082020204eb039e0082020204d4039b0082020204bf039900820202048b03960082020203dd038b0082020203bf03870082020203ac03810082020203a302ff00820202039502fd00820202038402fa0082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020202020226c303ef0082020225ec03e500820202278903e10082020226dd03d80082020225b803cd0082020213bf03c9008202020bf003b80082020209a803b00082020207dc03a70082020206fa03a00082020206ac039e0082020205de03970082020205b703930082020204f8039100820202049a03870082020203e702fc0082020203d802f90082020203cb02f70082020203a902f500820202038a02ec0082020202f602e80082020202e802e30082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020227a003c900820202269f03c50082020218f503be00820202119403b3008202020bf703b00082020208c903a1008202020793039900820202069603920082020205d6038b0082020205a203890082020204eb03830082020204cf02ff0082020204a002fd0082020203d902f50082020203b102ea0082020203a602e800820202039b02e600820202038002e40082020202e602dc00820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202020202020202020206a303860082020205bd02ff0082020204f102f90082020204c802f30082020204a602f100820202048102ec0082020203ee02e80082020203cd02e700820202039902df0082020202fa02d60082020202f202d30082020202ea02d20082020202d402d00082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202020202020202020203a002d000820202039302cd0082020202fc02cb0082020202d802c50082020202c302bd00820000000000000000000000000000000000000202038602c80082020202f102c70082020202cf02c10082020202ba02b9008200000000000000000000000000000202020202c702bd00820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008f600 (by decide) ⟨96, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b1 (x : C1) (y : C2) : CB ⟨(P3 2 true [⟨73,2,true⟩]),157,4⟩ :=
  MK (.cons (b0 x y) (.nil)) 86 1433 0x02020ded0be5008202020ffb0bd30082020212fc0bb90082020215b10ba00082020216830b980082020219aa09aa0082020219ca0985008202021af208c3008202021af508a6008202021de5079a008202021f8206ba008202021feb06a0008202021ff006940082020220bd05fd00820202218505df0082020220e205d60082020221a305ad0082020221bb05980082020221a505850082020221fe04f40082020222b104ee00820202228a04df0082020221cc04d60082020221ae04d200820202209c04bd0082020211fe04a5008202020fde049f008202020e82049c008202020ad904960082020208c204830082020207b303fc0082020206e003f20082020206bd03f000820202068a03ec0082020205cd03e600820202059b03df0082020204f703da0082020204dd03d50082020204c503d20082020204a703ce00820202049103c90082020203fd03c60082020203e303c10082020203d303bb0082020203c503ba0082020203b803b500820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020213af0bb70082020216810b9e0082020218a00a830082020218ff09d3008202021b820898008202021be107fc008202021d8c07c8008202021da407b1008202021fc906c100820202218305f10082020221c105dc00820202219b05d10082020221f805be0082020221d405a50082020222af059d00820202238a04fa0082020222f604e80082020222c904d80082020223b504c900820202239404c40082020222b204b700820202238d04af0082020221d504ab0082020210ce0499008202020bda0484008202020adb03fe0082020209f103fc00820202088e03f70082020206e503e600820202068803e00082020205cf03d60082020205b703d500820202059203d10082020204e703cc0082020204c203c60082020204a603c100820202049203bd00820202048003ba0082020203e903b60082020203d703b10082020203c703af0082020203b203ab0082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020202020202020220e9069b0082020221be068b0082020221d505ec0082020222b605de0082020223ad05990082020224dc04e500820202248904d70082020223e104d00082020224e904c30082020225b704b200820202258f04ac00820202259e049400820202259804870082020221f103fb0082020216e803f10082020211b103ed008202020dbb03e4008202020bf303de0082020209df03db0082020207a003ce00820202069103be0082020205ec03ba0082020205cc03b80082020204fd03b40082020204b903a800820202049003a30082020203f5039c0082020203e9039a0082020203d603980082020203c003940082020203ac038f00820202039d038b00820202039103880082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020000000000000000000000000000000000000000000000000b9600 (by decide) ⟨78, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b2 (x : C1) (y : C2) : CB ⟨(P3 2 true [⟨73,2,true⟩]),127,4⟩ :=
  MK (.cons (b1 x y) (.nil)) 109 1287 0x020203b00c8e0082020204ad0c860082020206940bf60082020206fd0bef008202020bb90bc3008202020ee30b9b008202020fea0b8e0082020210970b880082020210fa0afb0082020212a10aea0082020212d30ae40082020214ae0ac80082020215930aa40082020215cb09dc0082020216bb099e0082020216c3098b00820202179c08d80082020217c808b90082020217b308aa0082020218a707ea0082020218fe07a200820202199a0790008202021986078800820202199606f80082020219ea06c60082020219af06b4008202021a8106980082020219ee0693008202021a8b0689008202021a8705fb008202021a9605ea0082020219ac05de0082020218d705d300820202188605cc00820202179905c10082020213db05b50082020210cf05af008202020dc505a4008202020c8b0596008202020afb0594008202020a8505880082020209c305860082020208fa05800082020208bb04fb0082020207f004f50082020207b804ee00820202079f04ea00820202078804e80082020206d104e500820202069604db0082020205f704d50082020205dc04d20082020205c304cc0082020205b004c900820202059104c50082020204fb04be0082020204e004bd0082020204c204b20082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020600020202020202020205d40ca00082020209dc0c83008202020c970bf0008202020f910bd60082020211fb0bbc0082020212f20bb40082020216a00afd0082020217880aca0082020217ee09f00082020218da09c9008202021ba70893008202021da80799008202021dc806f9008202021dfc06ea008202021e8106cf008202021eea06aa008202021f97069f008202021fd605ed008202021ff905d40082020220ba05be0082020220a405aa00820202208505a30082020220ef05920082020220b30587008202022095058100820202218904ea008202021fc804cd008202021efa04c60082020219c604c30082020210a804bc008202020bde04a70082020209db049f0082020208cf049300820202089704910082020207c6048c0082020206eb04860082020206a203fe0082020205ee03f80082020205c903f30082020205a803ef00820202058003ea0082020204e203e40082020204c803e10082020204a603dc00820202049103d50082020203ff03d40082020203ef03ce0082020203e503cd0082020203d903ca0082020203ce03c800820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a8400 (by decide) ⟨63, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b3 (x : C1) (y : C2) : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨73,2,true⟩,⟨103,1,true⟩],317,3⟩ :=
  MK (.nil) 146 913 0x020206840ab80082020207c10a9c0082020208900a900082020208f909fd00820202098609f90082020209b709f20082020209ed09e8008202020aac09da008202020ade09d0008202020afe09c6008202020b9809c0008202020bba09b6008202020bf009aa008202020bfe09a4008202020ca80998008202020cc8098a008202020cd80987008202020cee08fa008202020cfb08f7008202020d8b08ef008202020d9608ea008202020da808e3008202020db808d9008202020dc208d4008202020dce08d2008202020dbf08cd008202020dda08bf008202020df208b6008202020df408b2008202020de708a9008202020df508a5008202020e88089f008202020e8d0892008202020e8d0890008202020e9307ff008202020e9807f9008202020e8b07f0008202020de507eb008202020dcc07e5008202020db407e4008202020d8507de008202020cd807d6008202020cb707d1008202020ca207cc008202020c8e07cb008202020bef07c6008202020bd707c1008202020bc807be008202020ba707bc008202020af607b3008202020adb07ac008202020acf07aa008202020aba07a7008202020aa207a3008202020a92079f0082020209f7079d0082020209d907950082020209c607920082020209ae078e00820202098f07890082020208f107830082020208d506fe0082020208b906f70082020208a506f200820202089306ef00820202088506eb0082020207f506e90082020207e206e40082020207d506e10082020207c606df0082020207b706da0082020207a106d800820202078506d00082020206ed06cb0082020206dd06c50082020206d106c40082020206c406be0082020206be06bd008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000078e00 (by decide) ⟨158, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b4 (x : C1) (y : C2) : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨73,2,true⟩,⟨97,1,true⟩],337,3⟩ :=
  MK (.nil) 145 910 0x02022f0ab70082020201c10aa40082020201dc0aa00082020202910a990082020202db0a8e0082020203b60a800082020203f509f50082020204af09eb0082020204d609e500820202058b09db0082020205cc09ce0082020205e809c80082020206a109bc0082020206e009ae0082020206ef09ab0082020207a7099d0082020207ae099a0082020207ca09920082020207e3098d0082020207f5098500820202089b08fb0082020208ae08f60082020208ad08f30082020208c008ee0082020208ea08e000820202098108d700820202098d08d20082020209a308c90082020209ad08c50082020209b708bf0082020209ce08b20082020209d308b00082020209f1089e0082020209f80898008202020a84088f008202020a8f0889008202020a950884008202020a930882008202020a9907fd008202020a9307f4008202020aa407ef008202020aac07ea008202020aa707e8008202020aa507e3008202020aad07de008202020aaf07db008202020ab607d9008202020aab07d0008202020ab807c8008202020ab407c7008202020aab07c4008202020ab207bf008202020ab607bb008202020abd07ba008202020aa507b1008202020a9207ae0082020209f807aa0082020209d707a50082020209b8079e00820202099907990082020208fc07920082020208e6078d0082020208d4078a0082020208c507860082020208b407830082020208a006ff00820202089206fb00820202088206f90082020207f206f40082020207db06f20082020207bd06ea0082020207a306e400820202079306de00820202078506dd0082020206f806d80082020206f206d70082020206eb06d50082020206df06d400820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000078b00 (by decide) ⟨168, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b5 (x : C1) (y : C2) : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨71,2,true⟩],223,4⟩ :=
  MK (.nil) 42 1063 0x020225ee03f60082020225c303f10082020224f103e80082020225b903dc008202021dd203d8008202020f8003c6008202020b9103bd0082020208f703b40082020207f503ac00820202079203aa0082020206b103a3008202020681039e0082020205b4039c0082020204c5039200820202048903860082020203f903830082020203ea03810082020203c402fe0082020203a002f500820202038a02f10082020202fb02eb0082020202f402ea008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020224ef03e800820202268603df0082020224e503d30082020216ea03cf008202020d8403be008202020a8103b500820202089903ad0082020207ab03a50082020206d503a30082020205ff039c0082020205d5039800820202059003960082020204ac038c0082020203f503800082020203e602fd0082020203d802fc0082020203b402f900820202039302ef0082020202fe02ec0082020202f002e60082020202e902e500820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202020202020202099203a60082020207c6039e0082020206bc03970082020205f503900082020205bd038e00820202058203870082020204e403830082020204b203820082020203e702f90082020203bc02ee0082020203b002eb0082020203a502ea00820202038802e70082020202ee02df0082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020202020204d802f60082020204b402f400820202048d02ef0082020203f902eb0082020203d702ea0082020203a102e200820202038102d80082020202f802d60082020202f002d50082020202da02d20082000000000000000000000000000000000000000000000000000000000000000000000202020203f002e70082020203de02e40082020203bf02e200820202038e02db0082020202f102d20082020202e902cf0082020202e102ce0082000000000000000000000000000000000000000000000000020203cd02df0082020203b002dd00820202038202d60082020202e702cd0082020202df02cb0082020202d702ca00820000000000000000000000000000000000000000020203a602da0082020202fa02d30082020202e002cb0082020202d902c80082020202d102c70082000000000000000000000000000000000202020202cf02c30082020202c802c100820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008a400 (by decide) ⟨111, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b6 (x : C1) (y : C2) : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,true⟩,⟨71,2,true⟩],191,4⟩ :=
  MK (.cons (b5 x y) (.nil)) 62 1061 0x02021ff306ab0082020220ee068a00820202218505fb0082020222b205b10082020223d004f90082020223d604ea0082020223e904e300820202239a04d50082020223fb04c20082020223d504bd00820202249c04a30082020224b704950082020223cc04890082020220d703fe0082020216ca03fa0082020210b103f0008202020e9003ea008202020b9803e700820202088303d90082020206d603c90082020206ab03c400820202068503c20082020205aa03be0082020204dd03b10082020204ae03ac00820202049003a500820202048303a30082020203ee03a00082020203d5039c0082020203c003970082020203af03940082020203a20390008202020397038e008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202218405fa00820202218505ec00820202228505a40082020223f804ef0082020223e104e00082020223b904d90082020222ec04cc0082020223cb04ba0082020224c504b40082020224f5049b0082020224ef048e00820202239d0482008202021ad503f70082020213c403f4008202020edc03ea008202020cef03e4008202020ab103e10082020207cd03d30082020206b103c300820202068903bf0082020205e603bd00820202059203b90082020204ca03ac00820202049e03a700820202048103a00082020203f5039e0082020203e2039c0082020203ca03980082020203b503930082020203a5038f008202020399038c00820202038e038a008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020202020224f404a40082020225aa0498008202022581049300820202259a048800820202258e03fa0082020225d803f6008202021da103e20082020211b803d7008202020cca03ce008202020ad503c50082020209a703c200820202088603ba0082020207bb03b50082020206c703b30082020205a903a80082020204d9039a0082020204c303970082020204b003950082020203fe03920082020203d203870082020203b503830082020203a302fd00820202039a02fc00820202038d02fa0082020202fd02f60082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008a200 (by decide) ⟨95, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b7 (x : C1) (y : C2) : CB ⟨(P3 2 true [⟨71,2,true⟩]),167,4⟩ :=
  MK (.cons (b6 x y) (.nil)) 82 1405 0x020212ad0bb40082020215920b9c0082020215f10b9400820202198b09b30082020219b6098d008202021aa008ca008202021ae008ac008202021d9d079f008202021ee906be008202021f8306a4008202021fd70697008202021fe306810082020220a705e20082020220c805d900820202218905b00082020221a1059a00820202218b05870082020221e304f60082020221fa04f10082020221ef04e20082020221b104d800820202219304d400820202208204bf0082020212c004a700820202109004a0008202020eaa049d008202020af004970082020208d104850082020207be03fe0082020206e903f30082020206c503f100820202069103ed0082020205d403e70082020205a103e00082020204fc03db0082020204e103d70082020204c903d40082020204ab03cf00820202049403ca00820202048003c70082020203e603c20082020203d603bc0082020203c803bb0082020203ba03b60082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020217c90aa40082020217fb09f1008202021af408ae008202021bd30890008202021ca407da008202021cd807c2008202021ec906ce0082020220c705fc0082020220eb05e600820202218a05dc00820202219e05c80082020221c305ae00820202219f05a60082020221bb05820082020222c804f00082020222b804df0082020221d504d000820202238204cb0082020222a104bd0082020222fb04b50082020221c404b100820202128b049f008202020cb60489008202020ba70483008202020ab204810082020208b903fb00820202078403eb0082020206a003e40082020205e403db0082020205ca03d90082020205a303d50082020204f603d00082020204cf03ca0082020204b203c500820202049d03c100820202048a03be0082020203f203ba0082020203e003b50082020203cf03b30082020203b903ae008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020202021d8607ae008202021def0797008202021edd06ec008202021efe06d90082020220f105fc00820202229205b90082020221de05a60082020222b8059d0082020222ba058d00820202238a04f700820202239d04f00082020222be04d20082020223a504c20082020223da04b30082020223d504a60082020223b304a20082020222920497008202021db8048f008202021383048c008202020bb203fc0082020208ed03e90082020208a203e40082020207e203e10082020206d003dd0082020205dc03ce00820202059903c80082020204ef03c00082020204dc03be0082020204c003bb00820202049f03b600820202048203b10082020203ec03ac0082020203dc03a90082020203cd03a60082020203ba03a30082020203ac039e0082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000afa00 (by decide) ⟨83, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b8 (x : C1) (y : C2) : CB ⟨(P3 2 true [⟨71,2,true⟩]),157,4⟩ :=
  MK (.cons (b7 x y) (.nil)) 95 1143 0x020207a40c900082020209e70bfd008202020d810be2008202020fdf0bc90082020210e30bc00082020214b10b990082020215910b920082020216970aeb0082020216f00abc0082020219e508e5008202021bc407d9008202021c9607b4008202021cd307a3008202021ce30784008202021ddf06da008202021dbf06ce008202021edf0697008202021f9005fb008202021f9d05e2008202021fdd05cc008202021fbf05c5008202021ff005b1008202021fb605a500820202209005a0008202021fcb058500820202208b04e7008202021fbc04df008202021ef004db00820202178304d4008202020eed04bd008202020be004b5008202020a9804a70082020209ca04a50082020208dd04a00082020207e5049900820202078704900082020206c6048a00820202069804850082020205f004810082020205bf03fc00820202059b03f50082020204fc03f20082020204d303ec0082020204bc03e50082020204a703e400820202049403de00820202048803dc0082020203fa03d90082020203ee03d70082020203dd03d30082020203d003cf0082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020dca0be00082020210c50bc600820202139e0bad0082020213ee0ba50082020217b90aa70082020217ed09f900820202198109aa0082020219a10987008202021c8307e3008202021def06f3008202021e9406d6008202021ece06c8008202021efb06ae008202021f8d068c008202021fbd068200820202208405d40082020220c305bd0082020220ab05a700820202219205950082020220f3058f00820202209704fe00820202219004f40082020221c304ef0082020220e704d8008202021ca404be00820202178a04b70082020213c904b4008202020dd304ad008202020aa504990082020208da04920082020207e804860082020207ba04840082020206f604800082020206a903f90082020205ea03f20082020205bd03ec00820202059c03e700820202058003e40082020204dc03df0082020204c103da0082020204aa03d700820202048b03d10082020203f803cb0082020203e803ca0082020203d903c40082020203d003c30082020203c503c0008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008f400 (by decide) ⟨78, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b9 (x : C1) (y : C2) : CB ⟨(P3 2 true [⟨71,2,true⟩]),137,4⟩ :=
  MK (.cons (b8 x y) (.nil)) 109 1326 0x02021b0cb10082020201b30ca80082020206cf0bfe0082020207c30bf700820202099d0be7008202020a830bdf008202020e9a0bb40082020211ae0b8c0082020212910b800082020212d60af90082020213bf0aed0082020214b70adc0082020214e40ad600820202169509dd00820202178509990082020217db08df00820202189008ad0082020217f9089d0082020218f307f300820202198507d90082020219bd07cd0082020219ff0798008202021ac406da008202021a9806cb008202021ae206c4008202021ab706b6008202021adc068c008202021b9a05fc008202021b9005e4008202021afc05df008202021b8d05d6008202021ad305ca0082020219d305bb0082020218eb05b100820202178205a700820202139805a0008202020fd40597008202020dc9058c008202020c840587008202020aaa04fd0082020209bb04f10082020208e104ef00820202089404e50082020207e804e30082020207b704dd00820202078b04d90082020206d604d40082020206ad04cd00820202069b04ca00820202068a04c80082020205e104c50082020205b404bc00820202059c04b600820202058704b40082020204f304af0082020204e404ac0082020204cc04a90082020204ba04a20082020204a404a1008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020202020202d80cae0082020205b40c9b0082020209830c80008202020c8c0be6008202020cf70bdd0082020211960bb60082020211e20bae0082020212fa0b9f0082020213e40b980082020216f40a9f0082020219af08e40082020219f808b40082020219db089e008202021aee07f6008202021baf07c2008202021bcc07b2008202021cf406ee008202021ce106cc008202021dce06ad008202021dea0692008202021e9c068a008202021eac05f3008202021eb205e4008202021ed605dd008202021ee605bf008202021ee5059a008202021ef90591008202021edf058d008202021eae0584008202021cba04ea0082020212f304e0008202020f9504d0008202020ded04cd008202020c9204c8008202020ab304c000820202099104b60082020208a604af0082020207dd04a900820202079f04a40082020206d6049e0082020206a104970082020205f504930082020205bc048d00820202059c04850082020204ff04830082020204e603fc0082020204d603fb0082020204c403f70082020204b303f400820202049e03f000820202048e03ec00820202048603e90082020203ff03e80082020203ed03e6008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000aab00 (by decide) ⟨68, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b10 (x : C1) (y : C2) : CB ⟨(P3 2 true [⟨71,2,true⟩]),127,4⟩ :=
  MK (.cons (b9 x y) (.nil)) 118 1442 0x0202058b0bec0082020209900bc3008202020aa00bb6008202020ae60bb0008202020beb0ba3008202020d990b91008202020dd30b8b008202020fcd0aee0082020210ce0ade0082020211bf0ace0082020212a70abf0082020212bb0aba0082020213820aab0082020213c00aa20082020213e20a9d0082020214be09df0082020215d708f10082020215ee08d60082020215dc08ca00820202168b08b20082020216df07ea0082020216f207d00082020216e407a900820202179e07a20082020217a307940082020217bf07810082020217c106e90082020217c706d90082020217de06ca0082020217cd06c00082020217e706b20082020217e506a100820202178c069900820202168d068a0082020215bc05f90082020214ef05f600820202149605e600820202129805e300820202109d05db008202020ed705d5008202020d8005ce008202020bed05c4008202020baf05bf008202020af605bd0082020209f705b80082020208f705ab0082020208b805a400820202088205a00082020207d105990082020207ad05950082020206f405900082020206cd058600820202069d05850082020205eb04f80082020205cf04f40082020205b504ee0082020205a304ea00820202059804e600820202058d04e50082020204fa04e20082020204e804dc0082020204db04d900820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202450ca10082020201c80c990082020203bd0c890082020204b00c810082020209810bd5008202020ce30bac008202020de80b9f008202020ea30b99008202020f950b8d0082020210b20afb0082020210e60af50082020212cb0ad90082020213bf0ac900820202149a0ab90082020214f30a9300820202159109fc0082020215eb09bf008202021684099a00820202168d09890082020216f408bd0082020217e307e900820202188607d400820202188b07cb00820202189707b80082020218da06ff0082020218e906ea00820202199106cb00820202198e06c50082020218e906ba00820202198106aa00820202199906970082020219a706890082020219a605fd0082020218d205f50082020217e305e900820202178805db0082020216b105d50082020212b405c8008202020fe905ba008202020df905b7008202020cbe05aa008202020bd905a7008202020aed05a0008202020a91059c0082020209a705950082020208da058d0082020208b8058900820202089905870082020207cf058300820202078204f80082020206db04f10082020206b804ee00820202069804e800820202068004e50082020205da04e00082020205bf04d800820202059e04d70082020204fa04cc0082020204e504c80082020204d304c30082020204c604bf00820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b9f00 (by decide) ⟨63, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b11 (x : C1) (y : C2) : CB ⟨(P3 2 false [⟨71,2,true⟩,⟨113,1,false⟩]),247,3⟩ :=
  MK (.nil) 145 907 0x0202020201930bc20082020202d40bb10082020204830ba00082020205a30b900082020205d40b8a0082020206e10afb0082020207b70af10082020207db0aec00820202099f0ad4008202020aed0ab5008202020bb20aac008202020bce0aa8008202020bfa0aa0008202020d940a84008202020dcc09f8008202020ea809e6008202020ea609e2008202020ed309db008202020ef009d0008202020fa909c3008202020fc809b9008202020fcf09b0008202020fed09a900820202109509a00082020210a209940082020210b4098e0082020210bf09830082020210de08f50082020210f008f20082020210e908e500820202118408e200820202118508db00820202118808d600820202118208cb00820202119b08b400820202118808a90082020210ff08a40082020210ec089a00820202118707fd0082020211b007ec0082020211af07e30082020210fa07d30082020210d007cc00820202108607c1008202020fcf07ac008202020f8507a9008202020eb1078e008202020dfc0786008202020dc906f9008202020da406f1008202020d8d06ea008202020cf506e8008202020cc806e1008202020bf206d6008202020ba706d0008202020af906ca008202020acf06c8008202020a9606c20082020209ea06bc0082020209d206b900820202099d06b70082020208d506ad0082020208b206a50082020208a106a300820202088706a00082020207ea069c0082020207d806970082020207ba069600820202079b068d008202020789068b0082020206f106870082020206d506820082020206bb05fc0082020206a305f700820202068d05f10082020205fe05ed0082020205f105ea008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020200078800 (by decide) ⟨123, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b12 (x : C1) (y : C2) : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨71,2,true⟩,⟨103,1,true⟩],337,3⟩ :=
  MK (.nil) 145 911 0x020203970ab400820202049d0aa10082020204b70a9d0082020204e80a960082020205ab0a8b0082020205fd09fd0082020206b609f20082020206eb09e800820202079109e20082020207bf09d80082020207f809cc00820202089409c50082020208b109b900820202098109ab00820202098909a80082020209b5099a0082020209c609970082020209e0098f0082020209ee098a008202020a880982008202020aa008f8008202020aaf08f3008202020ab708f1008202020abf08ec008202020adf08de008202020af708d4008202020b8208d0008202020afc08c7008202020b9908c3008202020b9608bc008202020bb108b0008202020bac08ae008202020bcf089c008202020bd20896008202020bd4088c008202020bd90887008202020bda0881008202020bd50880008202020bdb07fa008202020be907f2008202020bd907ed008202020bea07e7008202020bf307e6008202020bf207e1008202020bf107dc008202020be707d9008202020be207d7008202020bc507ce008202020baa07c6008202020b9c07c5008202020b8607c2008202020aed07bd008202020adc07b9008202020abf07b7008202020aa007af008202020a8c07ac0082020209f207a80082020209d207a30082020209b2079c00820202099407970082020208f707900082020208e1078b0082020208cf07880082020208c007840082020208af078100820202089b06fd00820202088d06f90082020207fd06f70082020207ed06f20082020207d606f00082020207b906e800820202079f06e300820202078f06dc00820202078106db0082020206f406d60082020206ee06d50082020206e706d30082020206db06d200820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000078c00 (by decide) ⟨168, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b13 (x : C1) (y : C2) : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨71,2,true⟩,⟨101,1,true⟩],337,3⟩ :=
  MK (.nil) 145 910 0x0202470ac10082020201db0aae0082020201f60aaa0082020202aa0aa30082020202f50a980082020203d20a8900820202049209ff0082020204cd09f50082020204f209ee0082020205a609e40082020205e809d800820202068209d10082020206c209c500820202078209b700820202078a09b40082020207c109a60082020207d209a30082020207ed099b0082020207f3099600820202089d098e0082020208bd09830082020208cd08fe0082020208d508fc0082020208e208f700820202098e08e90082020209a708df0082020209b108db0082020209ba08d20082020209c608cd0082020209d608c70082020209eb08ba0082020209f408b8008202020a8408a6008202020a9a08a0008202020aab0897008202020aa60891008202020aac088c008202020aa7088a008202020abe0884008202020ac607fc008202020ac607f6008202020acb07f1008202020ac607f0008202020acf07eb008202020acc07e6008202020acf07e3008202020aca07e1008202020ad207d7008202020acc07d0008202020adc07ce008202020ad307cb008202020ad607c7008202020ade07c2008202020ada07c1008202020aba07b8008202020aa607b5008202020a8b07b10082020209ea07ac0082020209ca07a50082020209ab07a000820202098e07990082020208f807940082020208e507900082020208d6078d0082020208c4078a0082020208b007850082020208a20782008202020891078000820202088106fb0082020207ea06f90082020207cb06f10082020207b106eb0082020207a106e500820202079306e400820202078606de0082020206ff06dd0082020206f906db0082020206ec06da00820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000078b00 (by decide) ⟨168, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b14 (x : C1) (y : C2) : CB ⟨(P3 2 false [⟨71,2,true⟩]),97,4⟩ :=
  MK (.cons (b10 x y) (.cons (b11 x y) (.cons (b12 x y) (.cons (b13 x y) (.nil))))) 136 1138 0x000002023209fe00820202018409f10082020201aa09eb0082020201f109de0082020202c409cf0082020202d309cc00820202039c09be0082020203ab09bb0082020203d109b30082020203eb09ae00820202049009a60082020204b9099b0082020204ce09960082020204dc09930082020204ef098e0082020205a709800082020205c708f60082020205d708f20082020205ef08e800820202068208e400820202069508dd0082020206bc08d00082020206c308ce0082020206de08bc0082020206fe08b600820202079008ac00820202079e08a60082020207ab08a10082020207ad089f0082020207b108990082020207c808900082020207cf088b0082020207ce08860082020207dc08840082020207e307ff0082020207ea07fa0082020207e507f70082020207ee07f50082020207f707eb00820202088007e40082020207fc07e200820202088507df00820202088d07da00820202088c07d600820202088907d400820202088f07cc00820202088907c900820202089e07c500820202089707bf0082020208a507b800820202089907b30082020208a807ac0082020208a707a70082020208ab07a30082020208a5079f0082020208a0079d0082020208a407980082020208a907940082020208a307920082020208ab078d008202020893078b0082020207f407830082020207d806fd0082020207c706f60082020207b906f50082020207ab06f00082020207a406ef00820202079d06ed00820202079006ec0082020206f606e60082020206e406df0082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020200000000000202050ae600820202510ade0082020202bd0ac000820000000000000000000000000000000000000202060000000202060000000000000002020202020002020202020002020000020202020200000002020202000000000202020202020202000002020202020202020000000002020202020202020202e4008202021202dd008200000000000000000000020202020a02e1008202021902d900820000000000000000020200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008ef00 (by decide) ⟨48, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b15 (x : C1) (y : C2) : CB ⟨(P3 2 true [⟨61,1,false⟩]),331,4⟩ :=
  MK (.nil) 48 1151 0x020206bc03ea0082020205cf03d50082020204dc03b900820202038d02f400820202038602f00082020200800202080002020080020208000202008002020800020203f003a100820000000000000000000000000000000000000000020202ed02e6008202020700020202020202020204de03ce0082020204a203bb0082020203dd03a30082020203a8038d0082000000000000020204c003ca00820202048903b70082020203ca039f008202020399038a0082000000000000020202020202020203ea03b90082020203c103a80082000000000202020202020000000002020000020202020202000002020000020200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020202e702e3008202020700020202020202020204cb03c900820202049203b60082020203d1039e00820202039e03890082000000000000020204af03c40082020203fb03b20082020203bf039b00820202039003850082000000000000020202020202020203dd03b40082020203b703a30082000000000202020202020000020200000202020202020000020200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020202020202020202020202020202020202020202020202020202020202020202020202020202020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020202020202020202020202020202020202020202020202020202020202020202020202020200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202020203ec03ad0082020203c4039c00820202039403870082000000000000020202020202020203ac039e00820000000002020202020200000202000002020202020200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020202020202020203a4039b0082000000000202020202020000020200000202020200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202020202020202020202020202020202020202020200000000000000000000000000000000000000000000000000000000000000000000000002020202020202020000020200000000000000000000000000000000000000000000020202020202020202020000000000000000000000000000000002020202000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008fc00 (by decide) ⟨165, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b16 (x : C1) (y : C2) : CB ⟨(P3 2 true [⟨61,1,false⟩]),311,4⟩ :=
  MK (.cons (b15 x y) (.nil)) 57 968 0x02020492039a008202020600020203f50398008202020600020203d7038f008202020600020203c1038c008202020600020203b20386008202020600020203ab0385008202020600020202020202038002fb0082020206000202020202020202020202020202020202020202020202020202020202020202020202020202020200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020203e80393008202020700020208dc048600820202079f03ef0082020205e903d10082020203d1038d0082020203b80382008204ef020000020204ee0402000002020080020208000202008002020800020200800202080002020080020208000202049d03b6008200000000000000000000000000000000000000000000000000000000020207c603ff0082020206b603e80082020205a303cb0082020203bc038900820202039c02fb008202020080020208000202008002020800020200800202080002020080020208000202048e03b100820000000000000000000000000000000000000000000000000202038202f0008202020700020202fa02ee00820202070002020202020205a503e10082020204db03cd00820202048803b30082020202fb02f90082020203c9039b008200000000000000000202058003dc0082020204bd03c90082020203f203af0082020203b8039700820000000000000202020202020202049703cb0082020203e703b80082020203b003a00082000000000000020202020202020203ca03bc0082000000000202000000000202020202020000020200000202020202020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020203c50388008202020600020203b10384008202020600020203a202ff0082020206000202039b02fd00820202060002020202020202020202020202020202020202020202020202020202020202020202020202020202020202020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007c500 (by decide) ⟨155, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b17 (x : C1) (y : C2) : CB ⟨(P3 2 true [⟨61,1,false⟩]),293,4⟩ :=
  MK (.cons (b16 x y) (.nil)) 67 1125 0x020204ec03b8008202020600020204e003b5008202020600020204d503b4008202020600020204b403b10082020206000202049303a8008202020600020203fa03a4008202020600020203e9039e008202020600020203e1039d008202020600020203d3039a0082020206000202020203b00392008202020600020203a3038f0082020206000202020202020202020202020202020202020202020202020202020202020202020202020202020202020202000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020204a3039e008202020700020210bf04a8008202020bf4048e0082020208bf03eb0082020204a003a0008202020495039c008202020080020208000000020205f7040aeff1cefcfaa0c31c9b98fac9cde505ace588a1d701f28484d357fcd569932b0908030100020202fb040300000000020205d90402ef020100020202ec04030000020200800202080002020080020208000202008002020800020200800202080004ed020000020204ec0402000004dd020000020204dc04020000020204cc03cd00820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020203f20397008202020700020209b0048f0082020207d803f700820202068d03d70082020203e303940082020203c003850082000002020587040100000202008002020800020200800202080002020080020208000202008002020800020204b003bc0082000000000000000000000000000000000000000000000000000000000202088404870082020206e203f00082020205c103d10082020203cd03910082020203a402ff008202020080020208000202008002020800020200800202080002020080020208000202049f03b600820000000000000000000000000000000000000000000000000202038a02f40082020207000202038102f1008202020700020202f202ed0082020207000202020205c303e90082020204f203d400820202049903b900820202038a03800082020203d603a0008200000000000000000202059a03e40082020204d203cf00820202048203b40082020203c4039d0082000000000000020202020202020204a903d10082020203f703be0082020203bc03a60082000000000000020202020202020203d703c20082020203b203b10082000000000202020203c003bc0082000000000202020202020000020200000202020202020202000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008e200 (by decide) ⟨146, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b18 (x : C1) (y : C2) : CB ⟨(P3 2 true [⟨61,1,false⟩,⟨283,1,false⟩]),313,3⟩ :=
  MK (.nil) 64 1023 0x020226a104d50082020214c104b6008202020c8e048f00820202058003c30082020204c203ad008202020080020208000000020207bf0408f78de4fe9b8ba90193eb89fe86b2f912c4dca3a0fad338e9de95c5dd1a92d494f527d6da8d42c58302bbb903df2d09010c030100020203df040300000791020000020207900403c9020100020203c80404000002020080020208000202008002020800020200800202080002020080020208000000020205eb040af88d94c0a8a5e133dfca8a8a82e558a89eedae8f02ea8fc8cb038cbcb301dac701871908030100020202f50403000005d5020000020205d404020000020200800202080002020080020208000202059e03ed0082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202049c03a700820202070002020dff04b8008202020ac6049c0082020207e303f80082020204b903b70082020203e60396008206950200000202069404038d0201000202038a0404000002020080020208000202008002020800020200800202080002020080020208000597020000020205960402000000000202058304010000020204f203d9008200000000000000000000000000000000000000000000000000000000000000000000000002020b9a04af0082020208f104940082020206ea03f100820202049f03b30082020203c8038e008202020080020208000202008002020800020200800202080002020080020208000000020204ff0401000004ef020000020204ee04020000020204de03d300820000000000000000000000000000000000000000000000000000000000000000020203ab0383008202020700020203a203810082020207000202039102fc008202020700020202fc02f6008202020700020206ee048c0082020205f403f40082020204f703d50082020203d003a100820202049c03ba00820000000000000000020206b004860082020205c603ef0082020204d603d00082020203c1039d00820202048403b6008200000000000000000202020202020202058d03f10082020204c703dc0082020203fa03c00082020203be03a700820000000000000202020202020202049d03e00082020203ed03cc0082020203b403b200820000000000000202020203ff03d90082020203d403c500820000000002020202020200000000020200000202020202020202020202020202000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fc00 (by decide) ⟨156, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b19 (x : C1) (y : C2) : CB ⟨(P3 2 true [⟨61,1,false⟩,⟨277,1,false⟩]),313,3⟩ :=
  MK (.nil) 66 1073 0x0202278b04e30082020219d204c3008202020dde049a00820202059c03cd0082020204cf03b20082020200800202080000000202088b04048902010002020485040300000000020207d50403eb020100020203ea04030000020200800202080002020080020208000202008002020800020200800202080000000202069904038d0201000202038c0403000005ff020000020205fe040b969585fdf3a1bf0bc0abd0d099a95fcbf7c9ed8d01e6dac8e2ab01abccc5a302dea5f709bbeb0ae96f090a030100020202ff0404000002020080020208000202008002020800020205c303f6008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020204a803ac0082020207000202109b04c5008202020be104a70082020208b504820082020204d203c00082020203f1039a008206c7020000020206c604089de295b7faded302aafcf2b7e1f79119e4aeeb8b81d310e0c7fbd9fd09e7d3a2ad05ba8b830df19303a3510f05030c030100020203a30404000002020080020208000202008002020800020200800202080002020080020208000000020205b90401000005a5020000020205a40402000002020080020208000202058603e100820000000000000000000000000000000000000000000000000000000000000000000000000000000002020ccb04bc0082020209dd049f0082020207a903fb0082020204b703bc0082020203d203930082020200800202080002020080020208000202008002020800020200800202080005a1020000020205a00402000000000202058d04010000020204fb03db00820000000000000000000000000000000000000000000000000000000000000000020203b50387008202020700020203ab03850082020207000202039a03800082020207000202038402fa008202020700020207ad04970082020206a303fe00820202059603de0082020203e403aa0082020204b403c100820000000000000000020206e604910082020205ef03f80082020204f303d90082020203d503a600820202049a03bd00820000000000000000020202020202020205af03fb0082020204e303e400820202048e03c70082020203a003990082020203ce03ad00820000000000000000020202020202020204b403e900820202048003d40082020203c303b9008200000000000002020202049403e10082020203e503cd008200000000020202020202020203da03d40082000000000202000000000202020202020202020202020202020200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008ae00 (by decide) ⟨156, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b20 (x : C1) (y : C2) : CB ⟨(P3 2 true [⟨61,1,false⟩]),277,4⟩ :=
  MK (.cons (b17 x y) (.cons (b18 x y) (.cons (b19 x y) (.nil)))) 74 1531 0x020206b603e3008202020700020227bf05aa0082020223d00582008202021b8a04d000820202069f03e500820202068e03df0082020200800202080013f1020000020213f00409fd020100020209f80404000002020080020208001195020000020211940408cf020100020208ca040400000202008002020800000002020cb704069d0201000202069b040300000bbb02000002020bba040891a2ebffd1f3cf01839593ccddcebd06d19fdb9ee28b08a1d498c1ff05e3e493f912df83b706a3810f8f2d1b0a030100020205dd04040000020200800202080002020080020208000202008002020800020200800202080008bb020000020208ba0409f2ebe1b8ecb5a31189a9b081b1af07aced8f80b90febf6d9bf0af489bb02d6ad01872503010a0301000202049d0404000000000202088904048902010002020484040300000202008002020800020200800202080002020080020208000000020206f50403bb020100020203ba04030000020206e204a500820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020205b803cf008202020700020228ae04ef0082020222fa04ce0082020211c304a30082020205b603d10082020204f203ba00820202008002020800000002020ad90405b3020100020205ac04030000020200800202080008d3020000020208d20404ad020100020204a90404000008950200000202089404048b0201000202048a04040000020200800202080002020080020208000202008002020800020200800202080006c3020000020206c20403a3020100020203a10404000006a5020000020206a4040399020100020203920404000002020080020208000202008002020800020205e303fe008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020204de03b40082020207000000000000000000000000000000000000000202068903de008202020600020205cc03d5008202020600020205a203cb0082020206000202059503c80082020206000202058903c6008202020600020204e603c3008202020600020204c103ba008202020600020204a703b60082020206000202049403af0082020206000202048b03ae008202020600020203fc03ac008202020600020203e903a8008202020600020203d603a4008202020600020203c703a00082020206000202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020205aa03ca008202020700020227e104e1008202021ea304c1008202020efb049800820202059903c70082020204e503b5008202020080020208000000020209d704098e96f8dce4f4b530cdd0f681d2930ea0dccfa9831184f9dad50aa0cefd028fb709890905030a030100020204eb04030000020200800202080007fd020000020207fc040489020100020203fe040400000000020207c70403e7020100020203e304030000020200800202080002020080020208000202008002020800020200800202080006910200000202069004038d020100020203880404000005f7020000020205f6040b8a95a285bafda719ede583f5afad018af7ee91cab90189ee8091b94aabc2c3028ca79d07eee72dad079d2d0f030c030100020202fb0404000002020080020208000202008002020800020205bc03f4008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020204d103b0008202020700000000000000000000000000000000000000000000000bf800 (by decide) ⟨138, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b21 (x : C1) (y : C2) : CB ⟨(P3 2 true [⟨61,1,false⟩,⟨271,1,false⟩]),313,3⟩ :=
  MK (.nil) 66 1080 0x020227fa04f30082020222b004d1008202020ffd04a60082020205ba03d70082020204dc03b60082020200800202080008e9020000020208e80404b9020100020204b40404000008a9020000020208a804049d0201000202049404040000020200800202080002020080020208000202008002020800020200800202080006cf020000020206ce0403af020100020203a70404000006b1020000020206b0040399020100020203980404000002020080020208000202008002020800020205ed0480008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020204b403b1008202020700020213b504d2008202020dae04b400820202099a048d0082020204ed03ca0082020203fc039e00820783020000020207820408d0e0e3eee9c98301e79d97f0bfe2d10c9db4cbb0efe753f6848be1b72bff80acd50182fa86ff02aedea30196eb06ad1b05010c030100020203c104040000020200800202080002020080020208000202008002020800020200800202080005e3020000020205e20402f5020300000000020205cb040100000202008002020800020205a903eb00820000000000000000000000000000000000000000000000000000000000000000000000000000000002020eb804c9008202020ae604ab0082020207f404850082020204d003c60082020203dc03970082020200800202080002020080020208000202008002020800020200800202080005c7020000020205c60402000005b1020000020205b00402000002020080020208000202059103e40082000000000000000000000000000000000000000000000000000000000000000000000000020203be038b008202020700020203b40389008202020700020203a303850082020207000202038c02fe008202020700020207f904a20082020206da04880082020205bb03e70082020203fa03b30082020204ce03c900820000000000000000020207a7049c00820202069f048300820202059403e20082020203ea03af0082020204b203c500820000000000000000020202020202020205d7048500820202058203ee0082020204a503d00082020203b303a20082020203df03b500820000000000000000020202020202020204cf03f300820202049503dd0082020203d403c100820000000000000202020204ac03eb0082020203f803d60082020203bd03ba0082000000000000020202020202020203ed03dd0082000000000202020203e003d90082000000000202020202020202020202020202020200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008b500 (by decide) ⟨156, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b22 (x : C1) (y : C2) : CB ⟨(P3 2 true [⟨61,1,false⟩,⟨271,1,false⟩]),277,3⟩ :=
  MK (.cons (b21 x y) (.nil)) 47 1253 0x020226ff05d00082020223be05a3008202021bf504ec0082020206d503f50082020206c303ef008202020080020208000000020220f70410bf020100020210bb040300000202008002020800000002021a8b040789cc93c7f2bfb3018fd8cce4d6d3df42b38de1e8a30286a9d2c5bf078bc0c0931182e4f30cfbef05a3512503010c03010002020d8504030000020200800202080010c5020000020210c40408a5020100020208a2040400000eed02000002020eec0407b9020100020207b60404000002020080020208000202008002020800020200800202080002020080020208000a9702000002020a9604058d0201000202058b0404000009d1020000020209d00404e9020100020204e80404000002020080020208000202008002020800020200800202080000000202088304048902010002020481040300000202008002020800020207bb04bd00820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020206c803e8008202020700020227d705bd0082020224b50593008202021bd604de0082020206c303ef0082020206a003e50082020200800202080018f7020000020218f6040cbd02010002020cbb0404000002020080020208000000020214e5040ad102010002020ab20403000002020080020208000e9f02000002020e9e0408e9b2d7a6e990c903e8cb9cc6e3d37cf5cb80af02a1ced2df0183ca9d03f1bb09891b03010a0301000202078f040400000cfd02000002020cfc0406c7020100020206be04040000020200800202080002020080020208000202008002020800020200800202080009a1020000020209a00404d1020100020204d00404000008e7020000020208e60408dbe3e6f2f4a3ed019da7a0918587ff03b1c9d6d8d1ef03c0a986d6dd0af7818ffb14b1aba30c80f506d119090a030100020204b3040400000202008002020800020200800202080002020080020208000000020207b90403df020100020203dc040300000202008002020800020206fa04b10082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020205c803d40082020207000202278104ff0082020223dd04dc0082020215ab04af0082020205d503dc00820202058003bf008202020080020208000c8102000002020c80040681020100020206800404000002020080020208000000020209bd0404df020100020204de040300000000020208f30408d19ea880bcc4b30190a3cb9fb0edfb02effec98a9dcb05baecfa89c70485dc99bf01f5dfc101a0cd02d11b090a030100020204b90403000002020080020208000202008002020800020200800202080002020080020208000000020206fd0403c1020100020203be0403000006dd020000020206dc0403af020100020203ae04040000020200800202080002020080020208000202008002020800020205f3048900820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020204ec03b9008202020700000000000000000000000000000000000000000009e200 (by decide) ⟨138, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b23 (x : C1) (y : C2) : CB ⟨(P3 2 true [⟨61,1,false⟩,⟨241,1,false⟩]),331,3⟩ :=
  MK (.nil) 75 1099 0x020226e805b00082020222b105870082020213fb04d400820202069104830082020204bb03b70082000002020bf5040681020100020205fa04030000020200800202080002020080020208000202008002020800020200800202080008db020000020208da0408e9dcbecbea92e7019fa2eeb1a6bbdd11b8d68af585ed04c0c2bbdaa5028980dddb0d8e8103952d05010a030100020204ad0404000008a7020000020208a604049d020100020204930404000002020080020208000202008002020800020200800202080000000202078b0403c9020100020203c504030000020206f604a90082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202268f05a3008202021dac04fc008202020ede04cb0082020205ed03fe00820202049703b00082020200800202080002020080020208000202008002020800020200800202080000000202089b04049d0201000202048d040300000000020207ed0403f7020100020203f604030000020200800202080002020080020208000202008002020800020206e104a100820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020203f603a3008202020700020203eb03a1008202020700020203d7039c008202020700020203be039500820202070002020eee04f0008202020b8404cf00820202088404a40082020204ff03e90082020203a4038c008206a9020000020206a8040399020100020203940404000002020080020208000202008002020800020205e603ff00820000000000000000000000000000000000000000000002020ce204e80082020209eb04c70082020207b1049d0082020204eb03e5008202020390038600820202008002020800020205e503f900820000000000000000000000000000020202020202020208c104cb00820202078d04ad0082020205dd04870082020204a603d60082020204e603e500820000000000000000020202020202020206aa04b30082020205c204980082020204d303f40082020203e203c900820202048203d5008200000000000000000202020205e904a9008202020590048e0082020204af03ec0082020203cc03c20082020203e703ce00820000000000000000020202020202020204fc04970082020204ba03fe0082020203ef03de00820000000000000202020204e604930082020204a803fa0082020203e203db00820000000000000202020202020202020202020202020200000000000002020202020200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c800 (by decide) ⟨165, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b24 (x : C1) (y : C2) : CB ⟨(P3 2 true [⟨61,1,false⟩,⟨241,1,false⟩]),283,3⟩ :=
  MK (.cons (b23 x y) (.nil)) 44 982 0x020225cc06c20082020222ec0687008202021b8805bf0082020207a704ad00820202069c048200820000020255bd042adf02010002022ade040300000000020235ef041af902010002021af7040300000202008002020800020200800202080002020080020208000202008002020800000002021499040a9102010002020a8c0403000012930200000202129204098b02010002020989040400000202008002020800020200800202080002020080020208000d9902000002020d980406d5020100020206cc0404000002020080020208000202008002020800020200800202080002020ad005840082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202069603f0008202020700020226a805ec0082020223b205bd008202021ace058100820202079504970082020205d003da0082020200800202080028b1020000020228b004149f020100020214980404000002020080020208000000020215a7040ad702010002020ad3040300000000020212cb0409a9020100020209a50403000002020080020208000202008002020800020200800202080002020080020208000be702000002020be60405f5020100020205f304040000000002020b890405c5020100020205c4040300000202008002020800020200800202080002020080020208000000020209810404c1020100020204c0040300000202008002020800020208a604cf008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020205b903d4008202020700020226e705db0082020223a805ae008202021ba004f50082020206f204920082020205a703d10082020200800202080000000202129b0409930201000202098d0403000010990200000202109804088f0201000202088c0404000002020080020208000202008002020800020200800202080002020080020208000ae502000002020ae40405b3020100020205b2040400000a9702000002020a9604058d0201000202058b040400000202008002020800020200800202080002020080020208000000020208b304049d02010002020499040300000202008002020800020207e404c4008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020204fa03cb0082020207000000000000000000000000000000000000000000000007d300 (by decide) ⟨141, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b25 (x : C1) (y : C2) : CB ⟨(P3 2 true [⟨61,1,false⟩]),241,4⟩ :=
  MK (.cons (b20 x y) (.cons (b22 x y) (.cons (b24 x y) (.nil)))) 88 1186 0x020206f404c3008202020700020206e704b6008202020700020206d204a9008202020700020206c8049d008202020700020224d106fc0082020221e406b9008202021ae005e80082020207a304b90082020206bc0499008202020080020208000202008002020800020200800202080002020080020208000000020221e9041183020100020210f4040300001cb902000002021cb8040e9f02010002020e9c0404000002020080020208000202008002020800020200800202080011f5020000020211f40408ff020100020208fa04040000020200800202080002020080020208000202008002020800000002020dbd0406df020100020206de0403000002020ca805a5008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020225ab06de0082020222c4069f008202021acc05d30082020207aa04b30082020206bf048d0082000002020484ad0402829902010002020282960403000071d1020000020271d00438f3020100020238e80404000002020080020208000202008002020800020200800202080002020080020208000000020219930408adc389d2b5a5d718efd9c3b3ec8525baf681c8a711a7da8ecb06b1c7ed0489c501810903010a03010002020cc904030000168702000002021686040b8f02010002020b83040400000202008002020800020200800202080002020080020208000f9302000002020f920407cb020100020207c90404000002020080020208000202008002020800020200800202080002020bed059400820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020206a704860082020207000000000000000000000000000000000000000000000000000000020202020600020202020600020206fa048b008202020600020206f4048a008202020600020206e10484008202020600020206fd0480008202020600020206f703fe008202020600020206b103f60082020206000202068203ea008202020600020205f303e7008202020600020205e503e5008202020600020205bd03e20082020206000202059303d8008202020600020204f503d4008202020600020204df03cd008202020600020204d503cc008202020600020204c403c9008202020600020204ae03c50082020206000202049903c00082020206000202048803bd008202020600020202020202020203ce03af008202020600020202020202020202020202020202020202020202020202020202020202020202020202020202020202000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020202020600000000000000000000000000000000000000000000000000099f00 (by decide) ⟨120, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b26 (x : C1) (y : C2) : CB ⟨(P3 2 true [⟨61,1,false⟩]),229,4⟩ :=
  MK (.cons (b25 x y) (.nil)) 72 1243 0x020206e505860082020206f804fe00820202078c04fb00820202079a04ee0082020207b604e70082020207b404e00082020207c704d90082020207bf04d70082020207cf04d00082020207d204cc0082020207d604ca0082020207d604c00082020207ba04b30082020207d804af0082020207d104ad00820202079c04aa0082020206e5049e0082020206bd04990082020206a1049100820202069304900082020205fd048d0082020205e004880082020205c404830082020205ae03ff00820202059c03fa00820202058b03f80082020204f403f40082020204e103ef0082020204cf03ec0082020204b603e80082020204a603e200820202049603e100820202048703db0082020203fe03da0082020203f203d70082020203e703d50082020203d803d10082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020600020206fd04f300820202078604f00082020207a304e40082020207a904dc0082020207bb04d50082020207b504cf0082020207c304cd0082020207c904c60082020207c104c20082020207ba04c00082020207c604b60082020207d504a90082020207c204a50082020207b004a40082020206fd04a00082020206c804950082020206a1049000820202068504880082020205f804870082020205e304840082020205c703ff0082020205ac03fa00820202059703f600820202058503f20082020204f503ef0082020204de03eb0082020204cc03e60082020204bb03e40082020204a203df00820202049303d900820202048403d80082020203f603d30082020203ed03d20082020203e103cf0082020203d703cc0082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020206000202078704e000820202079004d40082020207a104cd0082020207af04c60082020207b404c00082020207b304be0082020207ba04b80082020207bd04b40082020207b604b20082020207bf04a80082020207a4049b008202020793049800820202078104960082020206d0049300820202069e04870082020205f904830082020205df03fb0082020205d303fa0082020205be03f70082020205a403f300820202058a03ed0082020204f603e90082020204e503e50082020204d503e30082020204c003df0082020204af03da00820202049f03d800820202048703d30082020203f803ce0082020203ea03cc0082020203dd03c70082020203d403c60082020203ca03c3008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020206000000000000000000000009d800 (by decide) ⟨114, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b27 (x : C1) (y : C2) : CB ⟨(P3 2 true [⟨61,1,false⟩,⟨223,1,false⟩]),337,3⟩ :=
  MK (.nil) 87 1069 0x020225a905f90082020222a205c80082020218fe058b0082020206ea04a80082020204c303c100820202008002020800020200800202080002020080020208000202008002020800000002020cd30408c1d5a383c7f4a90188f885f79bf5bb0588ddd0fdf9ff11c4a1a9bad35bdd8bbaf3018f9dccb70ccbc30cb70f010a030100020206a9040300000be902000002020be80405f5020100020205f4040400000202008002020800020200800202080002020080020208000000020209bf0409e6d285f9a0a3fb4bbfc19e93baf902a4c2d8caf39f04e4cff597fb169ca7ece309e6a2e11faf851bf505a33d05010c030100020204df040300000202008002020800020208db04d70082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202049e03b40082020207000202049203b1008202020700020203fe03ac008202020700020203e203a50082020207000202239805b90082020214eb058f008202020c9d04db0082020205eb04910082020203c6039c00820000020208d30404ad020100020204a904030000020200800202080002020080020208000202008002020800020207ab04af0082000000000000000000000000000000000000000000000000000002021c8805ae0082020210f90586008202020ae304d30082020205d3048c0082020203b0039500820202008002020800020200800202080002020080020208000202078604a80082000000000000000000000000000000000000000000000202039e038f0082020207000202038f038b008202020700020202020daf058a008202020a9804e60082020207ca04b800820202058203fc008202020684049000820000000000000000020202020202020208d604ed00820202079b04cc0082020205e604a20082020204b303ed0082020204ec03fd008200000000000000000202020207df04e10082020206c704c10082020205af049800820202049a03e70082020204c503f500820000000000000000020202020202020206a804cb0082020205c004ad0082020204d204870082020203e503da00820202048103e60082000000000000000002020202068504c70082020205a504a90082020204be04830082020203f303e3008200000000000002020202020202020202020202020202000000000000000002020202020200000000020202020202020200000000020200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008aa00 (by decide) ⟨168, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b28 (x : C1) (y : C2) : CB ⟨(P3 2 true [⟨61,1,false⟩,⟨223,1,false⟩]),307,3⟩ :=
  MK (.cons (b27 x y) (.nil)) 41 979 0x020224b406d70082020222810699008202021ac105ce0082020207ee04c20082020205db03ed00820000020201eb9b04078faf808f97d6f55ab880ed8f8bc70abc9cffd2fcb52898a6fee6c5129394f7b90abdc49114f2a1018725010a030100020275cd040300000000020259fb042d9302010002022cfd04030000020200800202080002020080020208000202008002020800020200800202080017e3020000020217e2040bf302010002020bf1040400000000020214fd040ad102010002020abe040300000202008002020800020200800202080002020080020208000ed102000002020ed00407a9020100020207a80404000002020080020208000202008002020800020200800202080002020bc40590008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020205c803e6008202020700020224de06c10082020222860686008202021ab905be0082020207db04bc0082020205bf03e3008251ed020000020251ec04298d020100020228f60404000034b5020000020234b4041a9f02010002021a9a04040000020200800202080002020080020208000202008002020800020200800202080013ff020000020213fe0407c082e8ce8091c101b1e489f280839f068ddbabeeeae97e96cff2912087a0b918b7c71dfd01b905010a030100020209ff040400000000020211fd0408ff020100020208fe04030000020200800202080002020080020208000202008002020800000002020d8d0406c7020100020206c6040300000202008002020800020200800202080002020add05830082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020205ad03dd008202020700020225b5068900820202229005d5008202021a99059600820202079504ac0082020204e903c9008200000202189f040c9102010002020c8f040300000202008002020800020200800202080002020080020208000202008002020800000002020ded0406f7020100020206f604030000000002020ced0406b7020100020206b6040300000202008002020800020200800202080002020080020208000a9502000002020a9404058d0201000202058a040400000202008002020800020209a204e10082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007d000 (by decide) ⟨153, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b29 (x : C1) (y : C2) : CB ⟨(P3 2 true [⟨61,1,false⟩,⟨223,1,false⟩]),241,3⟩ :=
  MK (.cons (b28 x y) (.nil)) 46 939 0x02021cf70ae3008202021c8709c90082020216b4089e00820202078d058c0082020206c904f3008202020cbdc9079d0082000000000000000000000000020206c404da008202020700020206b804cc008202020700020206b604bf008202020700020206aa04b2008202020700020220ee0898008202021ff707bd00820202198206d20082020207ca04e700820202069e04ae008202020080020208000202008002020800000002024bf90425fd020100020225fc04030000020200800202080002020080020208000202008002020800000002021fdf040ff702010002020fef040300000202008002020800000002021987040cc702010002020cc304030000020216e105fc0082000000000000000000000000000000000000000000000000000000000000000000000000000000000000020222ca07ee0082020220bb079a00820202199606b60082020207de04e000820202069d04a200820000020202f6c70407e6feb0bdc4b1ef1ddda5dccbb187649fbbf0e7f7088091bcdee50ac595f49909bab8872783018725010a030100020201bba304030000020200800202080002020080020208000202008002020800000002022ae70415b5020100020215b30403000002020080020208000202008002020800020200800202080017ff020000020217fe040c8702010002020bff0404000002020080020208000000020213fb040996f9d1e9d6c1ef13cbf8efbbe1d5258e8d85c3b5179fb7d4f10dda85b91e94f715d7018709050a030100020209fd04030000020212bd05e500820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020693049a008202020700020222fa07c90082020220d006fa0082020219e0069d0082020207d904da008202020688049600820192a302000002020192a204499b020100020249910404000050b9020000020250b80428a10201000202289c040400000202008002020800020200800202080002020080020208001e9902000002021e98040f8d02010002020f8c040400000202008002020800020200800202080002020080020208000000020213b70409e1020100020209db040300000202008002020800020210da05d10082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020205fd048400820202070000000000000000000000000000000000000000000000000000000000000000000000000007a800 (by decide) ⟨120, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b30 (x : C1) (y : C2) : CB ⟨(P3 2 true [⟨61,1,false⟩,⟨211,1,false⟩]),337,3⟩ :=
  MK (.nil) 97 1086 0x020223f106ca0082020220df068e0082020219c305c50082020207d104c70082020204e303cd0082020200800202080002020080020208000202008002020800020200800202080015bd020000020215bc040ae502010002020ade040400000000020213950409cd020100020209ca04030000020200800202080002020080020208000202008002020800000002020ddd0406f1020100020206ee040300000202008002020800020200800202080002020b92058800820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020204bd03c0008202020700020204b003bd0082020207000202049b03b8008202020700020203fd03b10082020207000202249c05fd00820202208005cb0082020214a4058d0082020206c204af0082020203e003a800820c8502000002020c8404068502010002020682040400000202008002020800020200800202080002020080020208000000020209d10404e9020100020204e804030000020209ac04d900820000000000000000000000000000000000000000000000000000000000000202248205f0008202021eff05c00082020210ca05840082020206a804aa0082020203c903a100820202008002020800020200800202080002020080020208000993020000020209920404cb020100020204c904040000020208f004d100820000000000000000000000000000000000000000000000000000020203b6039a008202020700020203a60396008202020700020203910390008202020700020217d105c5008202020f9d059a008202020a8704e40082020205cd04990082020207c004b6008200000000000000000202020202020202020202020aad05940082020208ab04ef0082020206c004bf0082020204d904820082020205aa049700820000000000000000020202020202020207f804fb0082020206d904d80082020205bb04ac00820202049e03f50082020204ce0486008200000000000000000202020207c104f50082020206b204d30082020205a004a800820202049003f10082020204bb04820082000000000000000002020202020202020202020202020202020204f904c80082020204b704aa008200000000020204d904bd008200000000020204c604ba008200000000020202020202000000000202020202020202000000000202020200000202000002020202000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008bb00 (by decide) ⟨168, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b31 (x : C1) (y : C2) : CB ⟨(P3 2 true [⟨61,1,false⟩,⟨211,1,false⟩]),293,3⟩ :=
  MK (.cons (b30 x y) (.nil)) 44 909 0x020205dd04930082020207000202228707bf00820202209b06f20082020219ab06960082020207f604e30082020205c803fa008202020080020208000000020268af040897f0b299c19aa10e9581ced4cfcf1ab6e9a5b7df62a8b284d31987e9fb04e8b907e71903010a030100020234970403000041f3020000020241f20407e398dcfff585f15185acd79184d30397f5c5b5c7f7069dbc9fcdd30d9ec6b58308a1a3eb03fa8901811b010a030100020220f904040000020200800202080002020080020208000202008002020800000002021bf1040dfb02010002020df8040300000202008002020800020200800202080002020080020208000202008002020800020210aa05cb008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020205b603f4008202020700020222ea07a30082020220bd06da0082020219ae068300820202088a04dd0082020205b903f100820202008002020800020200800202080038ff020000020238fe041ccb02010002021cbf04040000000002022b9b0415cf020100020215cd0403000002020080020208000202008002020800020200800202080016e9020000020216e8040bbf02010002020bb404040000020200800202080002020080020208000202008002020800020200800202080002020eb905bc008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020205b303ea008202020700020223d806de008202022181069f0082020219b605d300820202088004cc00820202058d03d600820000020272970407d8affda3f8818f42abe6d1baf58f7aa7dd9fe7a978a7c3c1d956bfc6b315b8d30d95510f030a0301000202398b040300000202008002020800020200800202080002020080020208000202008002020800000002021997040ccd02010002020ccb04030000000002021689040b8f02010002020b8404030000020200800202080002020080020208000202008002020800000002020f930407cb020100020207c9040300000202008002020800020200800202080002020c880594008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000078a00 (by decide) ⟨146, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b32 (x : C1) (y : C2) : CB ⟨(P3 2 true [⟨61,1,false⟩]),211,4⟩ :=
  MK (.cons (b26 x y) (.cons (b29 x y) (.cons (b31 x y) (.nil)))) 120 1434 0x020213d10dae0082020214a80cb20082020212810ab400820202069805cc0082020205ed05b900820202048df309f70082000000000000000000000000020205fb05ad008202020700020205ff05a700820202070002020681059b0082020207000202068c058a008202020700020219970ced0082020219800bab0082020214f309c10082020206ec05b10082020205ff05850082020201819a089900820000000000000000000000000202069104eb0082020207000202068d04dd0082020207000202068804cf0082020207000202068504c200820202070002021efa09b9008202021dc708c10082020217e507b80082020207d2058a0082020205f904be008202020080020208000186ef02000002020186ee0443c1020100020243b70404000002020080020208000202008002020800020237e506ce0082000000000000000000000000000000000000000000000000000002021fed0982008202021e9f089400820202189707950082020207d805830082020205ee04b100820202020208000202008002020800020200800202080002020080020208000000020238e5041cb502010002021cb20403000002020080020208000202299b06b20082000000000000000000000000000000000000000000000000000000000000020205ea04a9008202020700020220a608d1008202021ee307ec0082020218d106f60082020207ef04fc0082020205ee04a500820cb4db02000002020cb4da04069ab10201000202069aad040400000202008002020800020200800202080002020080020208000202008002020800020200800202080024c5020000020224c40412a3020100020212a20404000002021fec06990082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020206b2059a008202020700020206c30594008202020700020206c30589008202020700020206c104f90082020207000000000000000000000000000000020206e00591008202020600020206e6058c008202020600020207880583008202020600020207800581008202020600020207aa04f4008202020600020207ab04ec008202020600020207b104e5008202020600020207c804de008202020600020207d004dc008202020600020207cb04d6008202020600020207d204d1008202020600020207dc04cf008202020600020207cb04c5008202020600020207cb04b8008202020600020207e904b4008202020600020207e304b2008202020600020207ad04af008202020600020206f504a3008202020600020206cc049e008202020600020206af0496008202020600020206a104940082020206000202068b0491008202020600020205ed048d008202020600020205d10487008202020600020205ba0483008202020600020205a803ff00820202060002020202020204ec03f3008202020600020202020202020204a003e500820202060002020202048703de008202020600020202020202020203d403d1008202020600020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b9700 (by decide) ⟨105, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b33 (x : C1) (y : C2) : CB ⟨(P3 2 true [⟨61,1,false⟩]),197,4⟩ :=
  MK (.cons (b32 x y) (.nil)) 95 1167 0x020203bc06ac0082020204d006950082020205c605ff0082020205dd05f80082020205f405f500820202068e05ef0082020206bd05e50082020206c805e20082020206f905d300820202079305cb00820202079905c30082020207bd05bb0082020207c905b80082020207cb05b00082020207ce05ac0082020207e805a90082020207fb059d0082020207fb058e008202020886058a0082020208940588008202020891058400820202089504f60082020208a404f000820202089c04e700820202089604e500820202088a04e20082020207e304dd0082020207bd04d600820202079f04d100820202078704cd0082020206f004ca0082020206d004c50082020206b704bf00820202069f04bc0082020205fd04b70082020205e704b00082020205d204af0082020205be04a80082020205b104a70082020205a204a300820202059304a10082020204fe049d0082020204ee04980082020204e604960082020204de04950082020204ca04920082020204b2048c0082020204a40487008202020497048500820202048a0481008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020600020204e6068d0082020205d205f80082020205f105f100820202068305ee00820202069e05e70082020206c605de0082020206cc05db00820202078305cc00820202079c05c40082020207a905bb0082020207bd05b40082020207cd05b10082020207c805aa0082020207e805a50082020207e105a20082020207f905970082020207ff0587008202020890058300820202088a058100820202089104fd0082020208a104f000820202088e04ea00820202089804e100820202089204df0082020207f504dc0082020207cf04d70082020207aa04d000820202078c04cb0082020206f504c70082020206de04c40082020206c004bf0082020206a704b900820202068f04b70082020205ed04b10082020205d804aa0082020205c404a90082020205b004a30082020205a304a1008202020594049e008202020585049b0082020204f204970082020204e104930082020204d904900082020204d2048f0082020204be048d0082020204a60486008202020499048200820202048c04800082020203ff03fc00820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020600000000000000098c00 (by decide) ⟨98, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b34 (x : C1) (y : C2) : CB ⟨(P3 2 true [⟨61,1,false⟩,⟨193,1,false⟩]),367,3⟩ :=
  MK (.nil) 105 1029 0x020220f30797008202021ea406d000820202188205fb0082020207e504e300820202048c03bb00820000020225a10412d5020100020212d004030000020200800202080002020080020208000202008002020800000002021585040ad102010002020ac2040300000202008002020800020200800202080002020fc305b500820000000000000000000000000000000000000000000000000000000000000000000000000000020220d40785008202021ed306c10082020217f105ee0082020207c604de0082020203f303b400820202008002020800020200800202080002020080020208000000020212e90409bd020100020209b4040300000202008002020800020200800202080002020ea405aa008200000000000000000000000000000000000000000000000000000000000000000000020203df03ad008202020700020203ce03a8008202020700020203b603a2008202020700020221a706c8008202021e8b068c00820202159a05c30082020206da04cb0082020203a103990082020200800202080002020c8105870082000000000000000000000000000002020202020202021ed6069800820202148605e3008202020bfa05a10082020205f004ba0082020208c104ea008200000000000000000202020218e60684008202020fda05d1008202020aa105930082020205ce04b20082020207cf04de0082000000000000000002020202020202020eac05e2008202020adf05b30082020207f104f900820202058804a300820202069c04c800820000000000000000020202020d8105da0082020209fd05ac0082020207bb04f40082020204f704a00082020205fa04c40082000000000000000002020202020202020202020202020202020206ed059e0082020205f404f70082020204f604c60082000000000000020206b105900082020205c704eb0082020204d704bc00820000000000000202068f058b0082020205ad04e70082020204c404b90082000000000000020202020202020205c204fb0082020204f204d9008200000000020205ab04f80082020204e004d5008200000000020202020202020200000000000000000202020200000202000002020202020200000000020202020000020202020202000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000088200 (by decide) ⟨183, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b35 (x : C1) (y : C2) : CB ⟨(P3 2 true [⟨61,1,false⟩,⟨193,1,false⟩]),271,3⟩ :=
  MK (.cons (b34 x y) (.nil)) 43 947 0x020218eb0cd60082020218ca0b980082020214c309b40082020207a305c60082020205ae04d80082020208a596088f0082000000000000000000000000020219ff0c8a0082020219c50acb00820202159008fd0082020207c805bf0082020205ab04cb008202020bd29207e60082000000000000000000000000020205a804c200820202070002021aea0bb4008202021a940a880082020215b508cd0082020207df05b70082020205a304be008202020288c707c100820000000000000000000000000202059f04ab00820202070002021dca09c0008202021cc308c60082020216fb07bc008202020888059c00820202058904910082020200800202080000000202019eb70408b1e488b1a7aeeb45aee8b2e88ad1039ec4e6ff94d3028ff6a680c350d8e7d902b3b11b030803010002024f9b04030000020200800202080002024d8d06d10082000000000000000000000000000000000000000000000202058a048b00820202070002021ea60993008202021ca408a200820202178c07a100820202089105950082020205820487008202020080020208000000020201aaa5045597020100020255920403000002020080020208004685020000020246840423830201000202238204040000020236cf06bb008200000000000000000000000000000000000000000000000002020581048100820202070002021f8b08a8008202021ddb07c90082020217d506db00820202088f05830082020204ea03eb008202020080020208006783020000020267820433c7020100020233c1040400000202008002020800020200800202080002020080020208000000020223d50411ef020100020211ea0403000002021cc1068400820000000000000000000000000000000000000000000000000000000000000000000002021fda088a008202021dd607b10082020217e606c80082020208a204fd0082020204e403e200820202008002020800020200800202080002020080020208003cad02000002023cac041e9702010002021e9604040000020200800202080002020080020208000202008002020800000002021cd3040eb702010002020ea904030000020217ec05f4008200000000000000000000000000000000000000000000000000000000000000000000000000000000020204d403d4008202020700020204cd03d2008202020700020204c003cc008202020700020204ad03c500820202070000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007b000 (by decide) ⟨135, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b36 (x : C1) (y : C2) : CB ⟨(P3 2 true [⟨61,1,false⟩]),191,4⟩ :=
  MK (.cons (b33 x y) (.cons (b35 x y) (.nil))) 161 1180 0x020203a09a28bb008202020486921fea0082020202e706c60082020206000202048d06ae008202020600020205900697008202020600020205b40690008202020600020205c6068d008202020600020205e306860082020206000202069105fc0082020206000202069c05f9008202020600020206da05ea008202020600020206f505e10082020206000202079705d9008202020600020207a205d1008202020600020207ac05ce008202020600020207c605c6008202020600020207cf05c1008202020600020207d305bf008202020600020207e105b20082020206000202088105a30082020206000202088b059e00820202060002020889059c0082020206000202089505980082020206000202089a058a008202020600020208920584008202020600020208a404fb0082020206000202089e04f9008202020600020208a304f5008202020600020208a204f0008202020600020207fa04e9008202020600020207da04e4008202020600020207c004df008202020600020207a804dc0082020206000202078704d7008202020600020206ec04d10082020206000202020202020202068004c00082020206000202020205dd04b80082020206000202020202020202059604a900820202060002020202058504a500820202060002020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020202df06b9008202020700020202fb06b0008202020700020204ba0eae0082020207fb0da90082020209ea0b980082020205a2d411e10082000000000000000002020ac30dfc008202020cfb0cfb008202020d930af1008202020896830de400820000000000000000020204e105cc008202020700020204e405c6008202020700020204f705b90082020207000202058a05a8008202020700020211b40db80082020212cb0cbc0082020210d90abc0082020206a805f10082020209e3a90ad3008200000000000000000000020205a40587008202020700020205a804f8008202020700020205ac04ea008202020700020205a104dc00820202070000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000099900 (by decide) ⟨95, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b37 (x : C1) (y : C2) : CB ⟨(P3 2 true [⟨61,1,false⟩,⟨181,1,false⟩]),373,3⟩ :=
  MK (.nil) 117 1022 0x02021db508a9008202021c8f07cb0082020216b206dc008202020898058600820202048703c2008202020080020208006abf02000002026abe0435a70201000202359f0404000002020080020208000202008002020800020200800202080002022489068400820000000000000000000000000000000000000000000000000000000000000000020203fe03bb008202020700020203ec03b6008202020700020203d303b000820202070002021eb907d5008202021c93078400820202169606a40082020207cf04f20082020203bc03a7008202020080020208000202008002020800020215a505d70082000000000000000000000000000000000000020203ab03a30082020207000202020202021eca0794008202021c9306cd0082020213eb05f90082020206d704e0008202020dc705b300820000000000000000020202021ec406f9008202021aef06b70082020212cd05e60082020206b104d7008202020bb505a40082000000000000000002020202020202021c9606cc0082020214a30690008202020c8405c60082020205e104c70082020208c6058900820000000000000000020202021bb906c20082020211d90687008202020b8905bf0082020205ce04c400820202088705830082000000000000000002020202020202020202020202020202020209e405f40082020207fb05c30082020206a305870082020204a404a100820202059604d400820000000000000000020208ed05e20082020207ab05b40082020205f104fa0082020204f404c90082000000000000020208ad05dd0082020206ff05af0082020205d404f60082020204df04c50082000000000000020202020202020207a305c900820202069c059d00820202059204e70082000000000000020206fb05c40082020205ff05990082020204fe04e4008200000000000002020202020202020202068e05af0082020205ac0587008200000000020205fe05ac0082020205a0058300820000000002020202020205c405a10082000000000202020205ae059a00820000000002020202020200000000020202020000020202020202000000000202020200000000020200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fb00 (by decide) ⟨186, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b38 (x : C1) (y : C2) : CB ⟨(P3 2 true [⟨61,1,false⟩,⟨181,1,false⟩]),223,3⟩ :=
  MK (.cons (b37 x y) (.nil)) 64 934 0x020202940eb60082020206840db10082020208bf0b9e0082020206839e13dd00820000000000000000020203cd05e3008202020700020203dd05dd008202020700020203f205d00082020207000202048d05be00820202070002020a9b0df0008202020cc20cf0008202020cec0ae70082020202c8ff0df100820000000000000000020204b6059c008202020700020204c4058d008202020700020204cc04fe008202020700020204d204f0008202020700020213830d8b0082020213e30c920082020211ba0a990082020206f505f60082020202c0c009ef008200000000000000000000020214b10cf90082020214f60c810082020212890a8a00820202079205ed0082020204db04de008202020aa7a109b30082000000000000000000000000020204d804d5008202020700020215bb0ce70082020215e90bf00082020212d009fd0082020207a605e50082020204d504d100820202088e9408fe0082000000000000000000000000020204dd04bd008202020700020219920bfe0082020218dc0ac20082020214c508f70082020207e105c80082020204d504a30082020204f4c307e10082000000000000000000000000020204cf049c008202020700020219ef0bb800820202199c0a8c0082020214d308d00082020207f205c10082020204cd04980082020202b3da07c30082000000000000000000000000020204c8049100820202070002021bbb0a94008202021aa4098a0082020215af07ef00820202088205ae0082020204bb03fb0082020202b6a306f9008200000000000000000000000002021bf509e8008202021af508e70082020215e107d500820202089005a70082020204b303f20082020202959306e40082000000000000000000000000020204aa03e4008202020700020204a603e10082020207000202049a03db0082020207000202049503d400820202070002021dc808c2008202021bf107e00082020216ac06ed00820202089f058b00820202048d03c90082000002020287bb040183e702010002020183dd040300000202008002020800020200800202080002020080020208002d9902000002022d980416d1020100020216cc04040000020222a406920082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007a300 (by decide) ⟨111, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b39 (x : C1) (y : C2) : CB ⟨(P3 2 true [⟨61,1,false⟩,⟨173,1,false⟩]),211,3⟩ :=
  MK (.nil) 169 904 0x020202b4e236fb0082020202ff06ea008202020600020203b306e2008202020600020203cd06de008202020600020203fb06d7008202020600020204b906cc008202020600020204cf06c8008202020600020205a706b8008202020600020205cf06ae008202020600020205f506a500820202060002020698069b008202020600020206ab0699008202020600020206cc0690008202020600020206df068a008202020600020206e506880082020206000202078905fa008202020600020207af05e9008202020600020207c005e4008202020600020207c405e2008202020600020207d405dd008202020600020207d905cd008202020600020207f305c7008202020600020207fe05bc008202020600020207f905ba0082020206000202088705b60082020206000202088c05b10082020206000202089505a90082020206000202088e05a400820202060002020890059e00820202060002020885059b00820202060002020893059600820202060002020897058f0082020206000202088c058c00820202060002020202020207a804fc0082020206000202020206fe04f3008202020600020202020202020206a604e200820202060002020202069204de00820202060002020202020202020202020202020202020204d804bb008202020600020204be04b100820202060002020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000078500 (by decide) ⟨105, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b40 (x : C1) (y : C2) : CB ⟨(P3 2 true [⟨61,1,false⟩,⟨167,1,false⟩]),233,3⟩ :=
  MK (.nil) 175 904 0x02020496851dee0082020203c206ea008202020600020203da06e7008202020600020204c106d5008202020600020204f406cb008202020600020205a006c1008202020600020205cc06b8008202020600020205d406b50082020206000202068006ac0082020206000202069606a60082020206000202069c06a3008202020600020206ca06960082020206000202078506830082020206000202079305fe0082020206000202078d05fc008202020600020207a405f7008202020600020207c505e7008202020600020207cb05e0008202020600020207cb05d6008202020600020207c605d4008202020600020207e005cf008202020600020207f205c9008202020600020207f405c2008202020600020207fd05bc008202020600020207ed05b60082020206000202088405b30082020206000202088205ad008202020600020207ff05a60082020206000202088c05a30082020206000202088b059c0082020206000202020207ed05930082020206000202020207bf058a008202020600020202020202020206e204f80082020206000202020206cb04f4008202020600020202020202020202020202020202020202058404cf008202020600020204e804c5008202020600020204d604c2008202020600020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000078500 (by decide) ⟨116, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b41 (x : C1) (y : C2) : CB ⟨(P3 2 true [⟨61,1,false⟩,⟨163,1,false⟩]),449,3⟩ :=
  MK (.nil) 119 907 0x0202020219ac08ee0082020217e908840082020212fd078900820202078d05880082020219b706a8008200000000000000000202020219a408dc00820202188807f50082020212be06fe0082020206f505840082020215c0069f0082000000000000000002020202020202020202020202020202020217a507d50082020214850784008202020c9e06a50082020205a404de0082020208d305d700820000000000000000020216a307b700820202118606eb008202020ae8069100820202058704d30082020207f505c700820000000000000000020215d107ae008202020fa406e4008202020a8a068b0082020204f404d00082020207c205c200820000000000000000020202020202020210db078d008202020c8206c80082020208c605f40082020206d105af008200000000000002020f950786008202020b9906c100820202089005ef0082020206b005ab0082000000000000020202020202020202020bce06e500820202099106a50082020206fd05d70082020205d30598008200000000000002020b9606de0082020208ee06a00082020206e905d30082020205c50594008200000000000002020202020209d806ce0082020207f3069100820202069e05c7008202020593058a008200000000000002020202099806c30082020207c8068800820202068305c000820000000000000202020202020202089a06b50082020206f105fb0082020205cb05b60082000000000000020207f406ac0082020206d605f40082020205b905af008200000000000002020202020207a0069f00820202069a05e9008200000000020202020202020206ba0689008200000000020206ab0686008200000000020202020202068205fc00820000000000000000020202020202000002020202000002020000020202020202020202020202020200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000078800 (by decide) ⟨224, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b42 (x : C1) (y : C2) : CB ⟨(P3 2 true [⟨61,1,false⟩,⟨163,1,false⟩]),251,3⟩ :=
  MK (.cons (b41 x y) (.nil)) 63 914 0x020202ca05c0008202020700020202e605b0008202020700020202fe05a0008202020700020203930591008202020700020206ba0de50082020209ad0ce5008202020abc0adf0082020206e8ef1080008200000000000000000202089b0dd2008202020ae20cd3008202020ba60ad00082020207a1da0ee500820000000000000000020203ae04f5008202020700020209e60dbf008202020c8c0cc2008202020ca00ac10082020207cffa0de600820000000000000000020203c104dc00820202070002020ef50cfa0082020210860c82008202020eec0a8c0082020206d306960082020203b1ee0b8d008200000000000000000000020203cc04b900820202070002020ffb0cea0082020211850bf3008202020fb409ff0082020206e8068f0082020208d5990ad0008200000000000000000000020203cd04ae008202020700020212a80cbd0082020212f20bc90082020210ce09dc00820202079405f90082020204caf509c1008200000000000000000000020213980caf0082020213d10bbc0082020210f609d10082020207a805f200820202058ab7099b008200000000000000000000020203c703fe008202020700020203c703fb008202020700020203c103f5008202020700020203bf03ed008202020700020215f00bed0082020215e60aff008202021297099d0082020207c405d30082020202efbb0888008200000000000000000000020216ba0be00082020216800adf0082020212a1098c0082020207d905cd00820202038ab007f1008200000000000000000000020203b303d3008202020700020203b103ce008202020700020203ae03c7008202020700020217d70af300820202178a09d60082020212ce08a80082020207ef05b7008202020aa3b707a5008200000000000000000000020203a303b90082020207000202039803b00082020207000202020218b609f50082020217d608f100820202138307dd0082020207f505a3008202020585c306ea0082000000000000000000000202020218ea09c20082020217c208c80082020213a307be0082020207ef059a0082020264b906d20082000000000000000002020202000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000078f00 (by decide) ⟨125, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b43 (x : C1) (y : C2) : CB ⟨(P3 2 true [⟨61,1,false⟩,⟨157,1,false⟩]),479,3⟩ :=
  MK (.nil) 117 905 0x0202020202020202020202020202020217be08d40082020214e707ee008202020ed506f80082020205d904f5008202020bd5069b008200000000000000000202178f08ae0082020213f207cf008202020e8306e00082020205b904ea008202020aaf068700820000000000000000020216ba08a30082020213a907c5008202020dcf06d80082020205a504e70082020209d8068100820000000000000000020202020202020214e207f90082020211ef07a3008202020bbc06bd0082020204f204da0082020208a205eb008200000000000000000202149a07f00082020210e8079b008202020adc06b70082020204e104d70082020207ef05e6008200000000000000000202020202020202020211e207c6008202020cc706f80082020208e8069b0082020206e505cf0082000000000000020210e007bf008202020c8506f20082020208c706960082020206d105cb00820000000000000202020202020dd007aa008202020aab06e00082020207d4068700820202068b05bf0082000000000000020202020cd3079d0082020209e206d50082020207ac05ff0082020205f105b8008200000000000002020202020202020aee078b0082020208d506c60082020206da05f20082020205bb05ae008200000000000002020aac07800082020208aa06bd0082020206c005eb008200000000000002020202020209a006f10082020207ce06b000820202068705e00082000000000000020202020202020207fe06d60082020206de0698008200000000020207e806d20082020206cd069500820000000002020202020207ab06c60082020206a1068b0082000000000202079c06c30082020206960688008200000000020202020202020206c706b20082000000000202020200000202000002020202020202020202020202020000020200000202000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000078600 (by decide) ⟨239, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b44 (x : C1) (y : C2) : CB ⟨(P3 2 true [⟨61,1,false⟩,⟨157,1,false⟩]),271,3⟩ :=
  MK (.cons (b43 x y) (.nil)) 66 935 0x0202690e860082020204d60d840082020207ab0af90082020205aebf158100820000000000000000020202e20df30082020206a20cf20082020208b00ae90082020205ef8c12fd00820000000000000000020202e00581008202020700020204c70de00082020207da0ce00082020209a40adb0082020206a0fe11af00820000000000000000020202fa04e700820202070002020aa80d9a008202020cb00c9f008202020ca10aa40082020207c6f20da6008200000000000000000202039404c30082020207000202039204c00082020207000202039404b800820202070002020eb60cdb008202020fba0be6008202020ea609f30082020206d206960082020208b6f60b8a00820000000000000000000002020ef50ccd0082020210ac0bd8008202020ed709e80082020206df068f0082020208cc870ad60082000000000000000000000202039c04870082020207000202039d04840082020207000202039c03fe0082020207000202039a03f6008202020700020212bd0c890082020212e70b9a00820202109109b40082020207a705ee008202020997aa0994008200000000000000000000020212fc0bfd00820202139d0b8e0082020210c409aa0082020207ae05e80082020203b48708f70082000000000000000000000202039003dc0082020207000202038c03d70082020207000202038b03cf008202020700020214c50bce0082020214b30ae200820202119c09850082020207c105d20082020209c3bc08960082000000000000000000000202038203c1008202020700020202fc03b9008202020700020202f703ae008202020700020215d20ba300820202159c0a9f0082020211c108dd0082020207d605bd0082020209d2fb07ce0082000000000000000000000202020215fd0b8b0082020215c609e90082020211dc08b60082020207d205b30082020201e1f307af008200000000000000000000020202020202020216dc0a9b0082020215f909900082020211ec07f40082020207d305a100820202699b06fc008200000000000000000202020216fe0a8300820202168508fd0082020211fb07e50082020207ba059c008202023bf706f10082000000000000000002020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007a400 (by decide) ⟨135, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b45 (x : C1) (y : C2) : CB ⟨(P3 2 true [⟨61,1,false⟩]),157,4⟩ :=
  MK (.cons (b36 x y) (.cons (b38 x y) (.cons (b39 x y) (.cons (b40 x y) (.cons (b42 x y) (.cons (b44 x y) (.nil))))))) 114 996 0x020222f15dad008202024ced5cf900820202019cb65c92008202020289ca3e900082020202aca136ce0082020203c69922d5008202020495b51ce10082020202a105ad008202020700020202ba059e0082020207000000000000000000000000000000000000000000000000000000000000000000020201cb81549700820202029b9f3b900082020202c28433d2008202020389f829b60082020203ed9920a000820202048c871e8d0082000000000000000000000000000000000000000000000000020257e25df10082020202e1c92f8e0082020203aea5268a0082020203d0d622ea008200000000000000000000000000000000000000000000020204078c0082020259078200820202018006fe0082020202cf06e40082020203f206cc00820202049e06c50082020204b406c10082020204de06ba00820202059206b00082020205a606ac0082020205f2069c00820202069106930082020206be068a0082020206e006810082020206e605fe0082020206fe05f600820202079305f000820202079c05ee0082020207b805e10082020207e005d00082020207eb05cb0082020207e405c90082020207eb05c400820202088305b500820202088705af00820202089205a500820202089a05a3008202020893059f00820202089f059a0082020208a105920082020208a5058d00820202089f0588008202020894058400820202088404ff0082020207e504f90082020207c804f600820202079e04f000820202078404e80082020206eb04e70082020206d204e00082020206c304de0082020206b004da00820202069e04d700820202068504d30082020205f104ce0082020205e804cb0082020205de04ca0082020205c504c80082020205a804c000820202059804bc00820202058804b90082020204f804b50082020204ec04b20082020204d604af0082020204c604a90082020204b104a800820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020600020233965ee40082020270815ea50082020201e28b4cf4008202020297f33dc400820202020204afa81d830082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007e100 (by decide) ⟨78, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b46 (x : C1) (y : C2) : CB ⟨(P3 2 true [⟨61,1,false⟩,⟨151,1,false⟩]),541,3⟩ :=
  MK (.nil) 106 915 0x0202159f09d40082020214a808d7008202020eca07c90082020205f20583008202020fc706db008200000000000000000202159c09c500820202148c08cb008202020e9507bf0082020205dc04ff008202020e8906d3008200000000000000000202020202020202159d098e0082020212ca089e008202020d8c079d0082020205a504f2008202020ba106b9008200000000000000000202158009820082020212890894008202020cdf079600820202059204ee008202020ac406b20082000000000000000002020202020202020202138f08cc0082020210ba07e8008202020bcc06f30082020208d806970082000000000000020212e708c200820202109707e0008202020bb406ed0082020208b80692008200000000000002020202020211cb08a7008202020f9107c9008202020a9506db0082020207c80684008200000000000002020202118d0897008202020e9f07bc0082020209cf06d10082020207a005fb008200000000000002020202020202020fff0880008202020c8107a90082020208c506c20082020206d005ef008200000000000002020fc107f2008202020bb1079d00820202089c06b80082020206b705e700820000000000000202020202020d9707df008202020a8a078d0082020207c206ab0082020205ff05dd008200000000000002020202020202020ae007bd0082020208cc06f00082020206d40694008200000000000002020ab707b80082020208b206ec0082020206c40691008200000000000002020202020209cd07a90082020207ec06df00820202069906870082000000000000020209b307a50082020207da06dc00820202068f06840082000000000000020202020202020208a7078f0082020206fa06c900820000000002020202020207d907800082020206c306bc0082000000000202020207c006f90082000002020202020202020202020202020000020200000202000002020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000079000 (by decide) ⟨270, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b47 (x : C1) (y : C2) : CB ⟨(P3 2 true [⟨61,1,false⟩,⟨151,1,false⟩]),283,3⟩ :=
  MK (.cons (b46 x y) (.nil)) 78 923 0x0202020202cb0d810082020204daf1188e0082000000000000020202a704f3008202020700020204f40dbb0082020207ed0cbe00820202099d0abe008202020694f210f600820000000000000000020202cc04cf0082020207000202069e0daa0082020208f00caf0082020209ed0ab10082020206b9b40fed00820000000000000000020202d204c4008202020700020209cd0cfb008202020bca0c83008202020bce0a8c008202020799ce0dbe0082000000000000000002020ac90cec008202020cac0bf5008202020c880a810082020207b0ce0cf200820000000000000000020202e30492008202020700020202e7048e008202020700020202e80489008202020700020202e7048000820202070002020e9f0ca8008202020fac0bb6008202020de409cb0082020206d9068c0082020207b6d60adf00820000000000000000000002020ef80c9b008202020ff50baa008202020ea209c10082020206e106860082020204cca10ab7008200000000000000000000020202e703e5008202020700020202e603e0008202020700020202e003d8008202020700020210f20beb0082020211b10afd008202020f8f099c00820202078c05ee0082020204bdb609b5008200000000000000000000020202dd03ca008202020700020202d703c1008202020700020202d403b7008202020700020212b10bbf0082020212bd0ad5008202020fd908fa0082020207a305d90082020206cde408d50082000000000000000000000202020212de0bab0082020212e90ac2008202020fe508ea00820202079d05ce0082020202e4c708ae008200000000000000000000020202020202020213e40b840082020213b10a9e00820202108b08cc0082020207a905bb0082020208f9a107ed0082000000000000000000000202020213fd0afb0082020213d20a950082020210a908c50082020207b205b70082020203ea9307df00820000000000000000000002020202020202020202020202020202020215940a870082020214a40980008202020fa007e8008202020694058e0082020212d606f300820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000079800 (by decide) ⟨141, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b48 (x : C1) (y : C2) : CB ⟨(P3 2 true [⟨61,1,false⟩]),139,4⟩ :=
  MK (.cons (b45 x y) (.cons (b47 x y) (.nil))) 112 1455 0x02020307c9008202021a07c500820202018507b5008202020284079f0082020202a407990082020202b407960082020202d107900082020203ab06fc0082020203cd06f500820202048006e800820202048c06e500820202049c06e00082020204b806d90082020204d506d00082020204e506c90082020204ff06c200820202058806be00820202059c06b70082020205ae06af0082020205b906ab0082020205c506a30082020205e006990082020205dd06970082020205f3068e0082020205ef068c0082020205fa0687008202020685068400820202068d05fe00820202069205f800820202069105f400820202069705f300820202069b05ef0082020206a405e60082020206a305e00082020206ad05dd0082020206b405d70082020206b005d40082020206b305d00082020206b805c70082020206b505c60082020206bd05ba0082020206b405b60082020206be05b00082020206b605ac0082020206aa05a900820202069f05a800820202068905a40082020205f4059e0082020205e5059b0082020205db05980082020205d105960082020205c305930082020205b805900082020205b1058e0082020205a2058d00820202058b058700820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202060002023c07bc00820202018d07b10082020201d707a600820202029a079c0082020202af07980082020202ea078e00820202038d078800820202039f07840082020203ef06f50082020204c806e10082020204df06db0082020204ec06d800820202058306d30082020205c406c10082020205dc06b900820202068006ad00820202068106ab00820202069106a60082020206a106a00082020206b806970082020206c606900082020206c9068a0082020206d506860082020206de06800082020206ec05f80082020206f305f50082020206f805ed00820202078505e400820202078c05e200820202078905da00820202079505d800820202079505d300820202079605d000820202079405cb00820202079f05c500820202079605c200820202079305c000820202078b05bd00820202079605b40082020207a705af0082020207a705ac00820202079105a60082020206ff05a40082020206e005a00082020206c905980082020206aa0596008202020686058b0082020205f005880082020205da05820082020205cb04ff0082020205c104fb0082020205b704fa0082020205a404f700820202059204f100820202058504ee0082020204fc04eb0082020204f404ea0082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020206000202095ce30082020225eb5cb10082020201d0f24eb40082020202aab135c30082020202fc96298a0082020203c6c721ce0082020203dcb71fdf008202020202049e941baa00820000000002020281058e0082020207000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bac00 (by decide) ⟨69, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b49 (x : C1) (y : C2) : CB ⟨(P3 2 true [⟨61,1,false⟩,⟨137,1,false⟩]),285,3⟩ :=
  MK (.nil) 199 905 0x02025f9d57fb0082020201ecf83e96008202020291af35a80082020202a2c231ea0082020202c38c2c960082020203a8f7208d0082020203ced51cf50082020203bf06f4008202020600020203c906f2008202020600020203dd06ed008202020600020203f706e50082020206000202049a06dc008202020600020204b006d5008202020600020204c606ce008202020600020204d406ca008202020600020204dd06c3008202020600020204f406bb0082020206000202058406b70082020206000202059806af008202020600020205b206a5008202020600020205b506a3008202020600020205c8069a008202020600020205c90698008202020600020202020202020205e806830082020206000202020205f505fe008202020600020202020202020202020202020202020202069905d00082020206000202069a05c40082020206000202020202020202020206a005b2008202020600020206a005ae0082020206000202020202020202020205d8059d008202020600020205cc059a008202020600020202020202059e059000820202060002020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000078600 (by decide) ⟨142, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b50 (x : C1) (y : C2) : CB ⟨(P3 2 true [⟨61,1,false⟩,⟨127,1,false⟩]),631,3⟩ :=
  MK (.nil) 109 935 0x020208c70a9e0082020209b709c00082020208e007fd00820202059bd20bca008200000000000000000202020208e30a920082020209ca09b40082020208e607f300820202059dcc0baa008200000000000000000202020202020202098a0a800082020209e709a40082020208ed07e5008202020596e90aff008200000000000000000202099e09f50082020209f909990082020208f807dc0082020205a18a0ae50082000000000000000002020202020209bf09e4008202020a85098a00820202098507cf008202027fba0ac10082000000000000020202020202020209ed09c5008202020aa708ed00820202099007b70082020228870a830082000000000000020209ed09c0008202020aa208e800820202098d07b30082020223f909fa00820000000000000202020202020a8309b1008202020aac08da00820202098307a8008202021bd809e0008200000000000002020a8909ad008202020aac08d60082020208f407a4008202021a8a09d8008200000000000002020202020202020a9d0995008202020abf08c1008202020897079200820202138c09b300820000000000000202020202020aa60984008202020ac208b00082020207da078400820202109509980082000000000000020202020aa708fc008202020aaf08a90082020207c506fe008202020fa8098c0082000000000000020202020202020202020202020202020ab108d80082020209b50887008202020bee08db008200000000020202020ab608d40082020209a50884008202020bcb08d6008200000000020202020a9e08c50082020208e707f6008202020ad308c4008200000000020202020202020209cc08b40082020208a007e60082020209dc08b00082000000000202020202020202098108a30082020207e007d60082020208fd089d008200000000020202020202020208c708960082020208bd088f00820000020208b408930082020208a8088c00820000020202020202000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007a400 (by decide) ⟨315, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b51 (x : C1) (y : C2) : CB ⟨(P3 2 true [⟨61,1,false⟩]),127,4⟩ :=
  MK (.cons (b48 x y) (.cons (b49 x y) (.cons (b50 x y) (.nil)))) 200 1587 0x020231e453fa00820202409d53db008202025c9e539e008202020183dd52c50082020201b4d449e00082020201d69e3d920082020201f5ef34ba008202020289b730830082020202a5c82adf0082020202c8d325ba0082020202d8a923aa0082020202f7ab1fea008202020399e51cba0082020203a0871bf00082020203beaf19b20082020203c4d318fa00820202018603c8008202020700020202020202550c840082020203bc0b940082020203f7a014f500820000000000000202020201960bfa0082020203f10b8b00820202048bd51493008200000000000002020202020202020202020202020202020205850b9f0082020206ee0ab70082020207b808e10082020204e0ec0fa400820000000000000000020205ed0b870082020207bc0aa10082020207e508ce0082020204eee60eb1008200000000000000000202068e0aff0082020207d60a9a0082020207ee08c80082020204f6f40e9000820000000000000000020202020202020206fa0ae20082020208a909fe00820202089e08b1008202020582d30d9a00820000000000000000020207980ada0082020208bd09f70082020208a808ab008202020586ca0d81008200000000000000000202020202020202020208800ab800820202098b09d70082020208cc08910082020203cb970c9200820000000000000000020208930ab200820202099909d10082020208d4088c008202020598810bff008200000000000000000202020200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020214fd56be00820202018ddc54d10082020201bbd14af6008202020280d7359700820202028da332ae0082020202a5d82dcd0082020202c7e0288a0082020202f4a422d8008202020391ad1fcf0082020203aced1d900082020203bdef1bda0082020203d6e419ef0082020203b906e1008202020600020203cc06dc008202020600020203e606d40082020206000202048306ca0082020206000202048506c8008202020600020204a206be008202020600020204a406bc008202020600020204b606b600820202060002020202020204d406a60082020206000202020204e206a1008202020600020202020202020202020202020202020202020205af05e5008202020600020205b005e1008202020600020202020202020205c405d1008202020600020205c205cd0082020206000202020202020202020205cb05bb008202020600020205ca05b800820202060002020202020205c905ae0082020206000202020205c805a80082020206000202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cb000 (by decide) ⟨63, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b52 (x : C1) (y : C2) : CB ⟨[⟨3,4,true⟩,⟨5,3,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨61,1,true⟩],787,4⟩ :=
  MK (.nil) 49 949 0x02020daa08ca008202020ced08bf008202020cbe08bd008202020c9108b4008202020bfc08b3008202020be808af008202020bc108ae008202020afb08a5008202020acc089b008202020abd0898008202020aaf0896008202020a8608930082020209e008890082020209d408860082020209c8088500820202099d08820082020208f507f50082020208e307f30082020208c807ee0082020208b007e80082020208a007e400820202089407e100820202088607de0082020207ef07db0082020207dc07d400820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202020202020bbc089f008202020ba9089d008202020b97089a008202020af40899008202020ab50891008202020a8a08860082020209fd08830082020209f008820082020209cb07ff0082020209a807f600820202099d07f300820202099307f20082020208eb07ef0082020208c607e30082020208b507e000820202089d07db00820202088607d60082020207f807d10082020207ed07cf0082020207df07cc0082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020202020af30890008202020ad2088f008202020a9608870082020209ed07fd0082020209e007fa0082020209d407f90082020209b007f600820202098f07ec00820202098507ea0082020208fa07e80082020208d407e60082020208b107da0082020208a107d700820202088a07d30082020207f407cd0082020207e607c90082020207db07c70082020207ce07c400820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202020202020202020202020202020208a907c60082020208a007c400820202088007c20082020207e107b70082020207d307b50082020207bf07b00082000000000000000000000000000000000000000000000202020207f807be0082020207da07b30082020207cc07b10082020207b807ad0082000000000000000000000000000000000202020207b107a400820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007b200 (by decide) ⟨393, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b53 (x : C1) (y : C2) : CB ⟨[⟨3,4,true⟩,⟨5,3,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨61,1,true⟩],733,4⟩ :=
  MK (.cons (b52 x y) (.nil)) 73 1239 0x020213e009cb0082020213b809c600820202138a09bb0082020212ea09b40082020212c409af00820202129f09a50082020211ea09a00082020211870990008202020fee0985008202020f9808f9008202020ed708f7008202020e9908ed008202020dfd08eb008202020de108e8008202020dad08e6008202020ccf08dd008202020c9108d1008202020bfd08cd008202020bea08cc008202020bb608c9008202020b8508be008202020af508bb008202020ae708b9008202020ab008b60082020209fd08a80082020209e608a50082020209c608a00082020209a70899008202020994089400820202098508920082020208f3088e0082020208d8088b0082020208c008830082020208b408800082020208a507fd00820202089507fa00820202088607f6008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020202020212b0099c00820202128b09980082020211e7098e0082020211a5098a008202020ff508fa008202020ef008f0008202020ea408e4008202020dea08e2008202020db308d9008202020d9a08d7008202020d8108d3008202020cd308d2008202020bfe08c9008202020bc608bd008202020bb408ba008202020ba308b8008202020af308b5008202020ac608ab008202020ab808a8008202020aab08a60082020209f808a30082020209ca08960082020209b50893008202020997088e0082020208fb08880082020208e908830082020208db08800082020208ca07fd0082020208b107f900820202089b07f200820202088f07ef00820202088207ec0082020207f307e900820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020211f909900082020211d509870082020210f20983008202020fcb08f3008202020eca08e9008202020e8208dd008202020dca08dc008202020d9508d2008202020cfc08d1008202020ce408cd008202020cb708cb008202020be608c3008202020baf08b7008202020b9e08b4008202020b8d08b2008202020adf08af008202020ab308a5008202020aa608a2008202020a9908a00082020209e8089e0082020209bb08900082020209a6088d00820202098808880082020208ed08820082020208dc07fd0082020208ce07fb0082020208be07f70082020208a507f400820202088f07ec00820202088407ea0082020207f707e70082020207e807e4008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020202020202000000000000000000000000000000000000000000000000000000000000000009d400 (by decide) ⟨366, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b54 (x : C1) (y : C2) : CB ⟨[⟨3,4,true⟩,⟨5,3,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨61,1,true⟩],691,4⟩ :=
  MK (.cons (b53 x y) (.nil)) 92 1039 0x020217930acd0082020216c90abf0082020216810aad0082020215cb0aa000820202159e0a960082020214fa0a8d0082020214cf0a8700820202149e09fb0082020213fc09f30082020213d409ed0082020213ad09e20082020212f409dd0082020212ab09cc0082020211ec09c00082020211c409b20082020211a309b00082020210db09a50082020210b309a300820202108d099f008202020fc7099d008202020ec90993008202020df60986008202020ddc0982008202020dc30980008202020cff08fd008202020cc008f1008202020cac08ed008202020c9908ec008202020bd408e8008202020b9408d9008202020af808d6008202020acf08d0008202020aaa08c9008202020a9208c30082020209ff08c10082020209ea08bd0082020209c808b90082020209ac08b000820202099d08ae00820202098c08aa0082020208f808a70082020208e608a20082020208d0089f0082020208bd08980082020208b108960082020208a9089300820202089c0892008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202020202020202149809dc0082020213f509d40082020213cc09ce00820202139e09c40082020212fd09bc0082020212d709b70082020212b209ad0082020211fc09a80082020211b7099800820202109d098d008202020fc40981008202020eff08fe008202020ebf08f5008202020ea108f3008202020e8408ef008202020dce08ed008202020ced08e4008202020cac08d8008202020c9808d4008202020c8508d3008202020bce08cf008202020b9b08c4008202020b8c08c1008202020afc08c0008202020ac408bd008202020a9008ae0082020209f808ab0082020209d708a60082020209b808a00082020209a4089a008202020994089800820202098208940082020208e608910082020208ce08880082020208c108860082020208b208830082020208a2088000820202089207fb0082020207ff07f8008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000088c00 (by decide) ⟨345, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b55 (x : C1) (y : C2) : CB ⟨[⟨3,4,true⟩,⟨5,3,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨61,1,true⟩],661,4⟩ :=
  MK (.cons (b54 x y) (.nil)) 107 1291 0x020218860bcb0082020218850bc10082020218830bb30082020217f80ba20082020217ee0b8c0082020217cc0afc0082020217810ae90082020216c90adb00820202169a0ad00082020215f30ac60082020215c70ac00082020215940ab30082020214f00aaa0082020214c60aa400820202149d0a980082020213e20a9200820202139609ff0082020212d309f20082020212aa09e300820202128809e10082020211e609d50082020211d609d30082020211c509cf0082020211a509cd0082020210cd09c2008202020fe109b3008202020fc109b0008202020fa109ae008202020eca09aa008202020dfb099d008202020de30999008202020dcb0997008202020cf50994008202020ca80983008202020c850980008202020bd408f9008202020ba708f2008202020b8b08ec008202020af508e9008202020adb08e5008202020ab308e1008202020a9208d7008202020a8008d50082020209ec08d10082020209d508cd0082020209c008c80082020209a608c400820202099008bd00820202098308bb0082020208f908b80082020208ea08b60082020208db08b10082020208d208b00082020208c108ad0082020208b408a700820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020218800ba50082020218870b9700820202188e0b860082020217e20af20082020217960ae20082020216cc0ad00082020216950ac20082020215e70ab80082020215c10aae0082020215950aa80082020214e30a9b0082020214c00a920082020214970a8d0082020213ef0a810082020213b509fc0082020212ea09e90082020212a909dd00820202128009cf0082020211df09cc0082020211bd09c10082020211ad09bf00820202119d09bb0082020210ec09b9008202020fda09ae008202020ef909a0008202020edc099c008202020ec0099b008202020df10997008202020da9098a008202020d930987008202020cfe0985008202020caf0982008202020be808f1008202020bc808ee008202020b9b08e8008202020af108e1008202020ad708db008202020ac208d8008202020aaa08d4008202020a8508d00082020209e608c70082020209d508c40082020209c308c00082020209ad08bd00820202099908b800820202098108b40082020208ec08ae0082020208e008ab0082020208d608a80082020208c808a70082020208bb08a20082020208b208a10082020208a2089d008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020202000000000000000000000000000000000a8800 (by decide) ⟨330, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b56 (x : C1) (y : C2) : CB ⟨[⟨3,4,true⟩,⟨5,3,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨61,1,true⟩],631,4⟩ :=
  MK (.cons (b55 x y) (.nil)) 123 1513 0x020217b60cb30082020217d10cb00082020217dc0cab0082020217c00ca40082020217d10c9d0082020217c70c9b0082020217e40c8d0082020217d20c880082020217ee0c810082020217fa0bf00082020217f70bd90082020217f50bc70082020217f40bb20082020217d20ba20082020217a10b960082020216f90b8b0082020216ca0b840082020216940af60082020215ef0aeb0082020215c30ae50082020215990ad80082020214db0ad200820202148b0abd0082020213c50aae00820202139a0a9e0082020212f60a9c0082020212d20a8f0082020212c10a8d0082020212b00a8800820202128e0a850082020211cd09f900820202119e09ea00820202118e09e60082020210ff09e30082020210d209df00820202108309d1008202020fe309cd008202020fc409cb008202020ed409c7008202020df109b5008202020dc509b1008202020d8709ab008202020ccf09a2008202020cac099c008202020c900999008202020bf10994008202020bc00990008202020b970985008202020b820982008202020ae908fe008202020ace08fa008202020ab408f5008202020a9508f10082020209fb08e90082020209eb08e70082020209df08e30082020209ce08e20082020209bd08dc0082020209b208db00820202099d08d700820202098e08d20082020208ff08d10082020208f108cb0082020208e808ca0082020208ce08c70082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202020217cf0c9d0082020217e10c950082020217eb0c8e0082020217e20c8c0082020217f20bfb0082020217ff0bf10082020217f50be200820202188a0bcf0082020218880bb80082020217fe0ba70082020217d30b930082020217990b840082020216e90af90082020216c20aee0082020216940ae70082020215df0ad90082020215bb0ad00082020215900ac90082020214e60abd0082020214a90ab70082020213db0aa30082020213960a950082020212ec0a850082020212c90a830082020212a609f700820202129509f400820202128409f00082020211e309ed0082020211a309e20082020210f509d30082020210e509cf0082020210d109cd008202020fea09c9008202020f8d09bb008202020ef109b7008202020ed609b5008202020df209b2008202020d9909a0008202020cf1099d008202020cb90996008202020c86098e008202020be60988008202020bcc0985008202020baf0980008202020b8308fc008202020add08f2008202020ac908ef008202020ab308eb008202020a9a08e7008202020a8208e20082020209e508de0082020209cd08d70082020209be08d40082020209b308d10082020209a208d000820202099308ca00820202098908c90082020208f508c50082020208e708c00082020208d908bf0082020208cc08ba0082020208c408b9008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020202020200000000000000000000000000000000000000000be600 (by decide) ⟨315, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b57 (x : C1) (y : C2) : CB ⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨61,1,true⟩],613,4⟩ :=
  MK (.cons (b56 x y) (.nil)) 136 959 0x020216ef0ce90082020216ff0ce600820000020217960cd70082020217890cca0082020217af0cc70082020217b20cc20082020217a40cbb0082020217ba0cb40082020217b10cb10082020217bc0ca30082020217d70c9e0082020217bc0c980082020217c60c8f0082020217c10c830082020217e40bfb0082020217ea0be50082020217e00bd40082020217e80bc70082020217cf0bbb00820202179f0bb40082020216e80ba40082020216c10b9a0082020216940b920082020215e80b850082020215a80afe0082020214d60ae800820202148e0ad90082020213e20ac70082020213bd0ac50082020213980ab70082020213870ab50082020212f50aaf0082020212d20aad00820202128f0aa00082020211de0a900082020211cf0a8b0082020211bf0a890082020211910a840082020210e409f50082020210d609f10082020210c709ef00820202108709eb008202020f9109d8008202020edd09d4008202020e9409cd008202020dd209c4008202020da909bd008202020d8909ba008202020ce409b5008202020cac09b0008202020bfd09a5008202020be509a2008202020bc9099e008202020baa099a008202020b8c0994008202020ae90990008202020acb0988008202020ab90985008202020aac0981008202020a980980008202020a8508fa0082020209f908f80082020209e108f50082020209d008ef0082020209c008ee0082020209b108e80082020209a708e700820202098a08e30082020208f108da0082020208ea08d80082020208e408d70082020208da08d50082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020200020202020205b3008200000000000002020905af008200000000000002020b05ae0082000000000000020202020805b0008202020a05af008202021605a90082000000000000000000000202000000000000000000000000000000000000000000000000000000000000000007bc00 (by decide) ⟨306, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b58 (x : C1) (y : C2) : CB ⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨61,1,true⟩,⟨577,1,true⟩],615,3⟩ :=
  MK (.nil) 145 905 0x020216910d9b0082020216870d9800820000020216be0d880082020216c70cfb0082020216d00cf90082020216dd0cf40082020216db0cec0082020216f90ce40082020216f00ce200820202178a0cd300820202178d0ccf0082020217800cc70082020217a20cbe0082020217850cb30082020217940caa0082020217ab0c9f0082020217b60c9600820202179e0c900082020217b20c890082020217a20c850082020217a80bfd0082020217c60bf70082020217c50bf30082020217970beb0082020216d30be70082020215fb0bd00082020215af0bbf0082020215800bab0082020214d80ba80082020214b20b9800820202149f0b9500820202148c0b8f0082020213e70b8c0082020213a00afe0082020212ec0aeb0082020212db0ae60082020212cb0ae300820202129a0ade0082020211ea0acd0082020211db0ac80082020211cb0ac60082020211900ac10082020210d60aab0082020210ba0aa70082020210910a9f008202020fea0a95008202020fd00a8d008202020fbb0a89008202020fa20a84008202020eda09fe008202020e9809f2008202020df609ee008202020dcf09e9008202020da409e4008202020cfc09de008202020ccc09d9008202020ca309d0008202020c8c09cd008202020bfa09c9008202020bdf09c7008202020bc609c0008202020bb609bf008202020b9709bb008202020b8109b4008202020aec09b3008202020ad709ac008202020aca09ab008202020aa509a7008202020a85099d0082020209fd099a0082020209f509990082020209e809970082020209d909930082020209c709900082020209b7098c0082020209a9098800820202098b098500820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000078600 (by decide) ⟨307, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b59 (x : C1) (y : C2) : CB ⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨61,1,true⟩],577,4⟩ :=
  MK (.cons (b57 x y) (.cons (b58 x y) (.nil))) 149 973 0x020215b20dc60082020215b00dbd0082020215d70db40082020215e80db20082020215ec0da90082020216870da1008200000000000000000000000000000000000000000000000002020200020202020202020216e60cf60082020216ec0cf10082020216e30cee00820000020216f10cdf0082020217a60cd200820202179d0ccf00820202178a0cca0082020217b30cc30082020217a60cbc00820202179d0cb90082020217d20cab0082020217c80ca60082020217da0c9f0082020217b70c960082020217de0c8b0082020217bc0c820082020217d80bf80082020217e60be60082020217e50bd90082020217ed0bcd0082020217bc0bc50082020217850bb50082020216de0baa0082020216b00ba30082020216840b950082020215c30b8e0082020214f00af70082020214a80ae80082020213fb0ad60082020213d50ad30082020213b10ac600820202139f0ac300820202138d0abe0082020212ea0abb0082020212a60aae0082020211f50a9d0082020211e50a990082020211d50a960082020211a70a920082020210f90a820082020210eb09fe0082020210dc09fc0082020210a309f8008202020fd009e4008202020f9809e0008202020ecb09d9008202020e8509d0008202020dd909c9008202020db709c6008202020d9109c1008202020cd509bc008202020ca409b1008202020c8a09ae008202020bed09a9008202020bcc09a5008202020bad099f008202020b88099b008202020ae90993008202020ad70990008202020ac9098c008202020ab4098b008202020aa00984008202020a9309830082020209fb08ff0082020209e908f90082020209d908f80082020209c808f20082020209be08f10082020209a008ee00820202098608e40082020208ff08e20082020208f908e10082020208ee08df0082020208e208db008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ca00 (by decide) ⟨288, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b60 (x : C1) (y : C2) : CB ⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨61,1,true⟩,⟨571,1,true⟩],615,3⟩ :=
  MK (.nil) 145 905 0x020215f10da40082020216890da100820000020216a20d910082020216bb0d840082020216b20d810082020216ca0cfc0082020216d40cf50082020216df0ced0082020216d60ceb0082020216e70cdc0082020216d60cd700820202178b0cd00082020216fc0cc60082020217960cbb0082020217820cb20082020217ae0ca70082020217aa0c9e0082020217910c980082020217a50c910082020217950c8d0082020217a10c850082020217af0bff00820202179f0bfb0082020217b60bf30082020216f10bef0082020216990be10082020215cc0bd300820202159c0bbe0082020214f40bbb0082020214cd0bab0082020214ba0ba80082020214a70ba20082020214820b9f0082020213ba0b900082020213860afd0082020212f50af70082020212e40af50082020212b20aef0082020212820ade0082020211f30ad90082020211e30ad70082020211a70ad20082020210ec0abb0082020210d00ab70082020210a70aae008202020fff0aa4008202020fe50a9c008202020fcf0a98008202020fb60a93008202020f8d0a8d008202020ed60a81008202020eb109fd008202020e8809f8008202020dda09f3008202020daf09ec008202020cfc09e8008202020cd209de008202020cb909db008202020ca509d7008202020c8a09d5008202020bef09ce008202020bde09cd008202020bbd09c8008202020ba609c2008202020b9009c0008202020afa09ba008202020aed09b8008202020ac609b5008202020aa409a9008202020a9c09a7008202020a9309a6008202020a8509a30082020209f509a00082020209e3099d0082020209d209980082020209c309950082020209a4099200820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000078600 (by decide) ⟨307, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b61 (x : C1) (y : C2) : CB ⟨[⟨3,4,true⟩,⟨5,3,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨61,1,true⟩,⟨547,1,true⟩],643,3⟩ :=
  MK (.nil) 146 913 0x020215e00da50082020215e50da00082020215fc0d980082020215ed0d910082020216870d8e0082020216aa0cff0082020216990cfa0082020216bc0cf30082020216b90ce90082020216c70cde0082020216cd0cd40082020216e50cc90082020216e50cc00082020216ce0cba0082020216f90cb30082020216f70caf0082020216d80ca60082020216f10ca00082020217850c9c0082020217820c940082020216f30c900082020216ea0c820082020216c50bf80082020216930bed0082020215ea0beb0082020215c10be20082020215ad0be00082020215990bdc0082020214f20bdb0082020214a70bd20082020213f00bc50082020213df0bc20082020213cd0bc000820202139a0bbd0082020212e70baa0082020212d70ba50082020212c70ba20082020212880b9d0082020211cb0b840082020211ae0aff0082020211830af50082020210d90aea0082020210be0ae10082020210a70add00820202108d0ad7008202020fe20ad1008202020fbd0ac3008202020fa90abf008202020f910ab9008202020ef50ab4008202020eda0aac008202020eb90aa7008202020e9c0a9d008202020e8a0a99008202020dfc0a94008202020dd90a93008202020db70a8b008202020da10a89008202020cf80a85008202020cda09fd008202020cbe09fc008202020ca309f4008202020c9209f3008202020be209ef008202020bb809e3008202020bad09e0008202020ba309df008202020b9209dc008202020afe09d8008202020ae809d5008202020ad309d0008202020ac109cc008202020a9b09c80082020209fd09bc0082020209ee09bb0082020209d909b50082020209c509b10082020209b409ac008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000078e00 (by decide) ⟨321, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b62 (x : C1) (y : C2) : CB ⟨[⟨3,4,true⟩,⟨5,3,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨61,1,true⟩,⟨541,1,true⟩],647,3⟩ :=
  MK (.nil) 146 913 0x020215d30daa0082020215e40da20082020215f10d9a0082020215f90d970082020216840d8800820202168a0d830082020216a00cfc0082020216a80cf20082020216af0ce70082020216c60cdd0082020216c40cd20082020216a40cc90082020216e00cc20082020216d60cbc0082020216c60cb80082020216ea0caf0082020216e10ca90082020216d10ca50082020216e30c9d0082020216f70c980082020216df0c8b0082020216e50c810082020216b30bf50082020216890bf30082020215df0bea0082020215cb0be80082020215b70be50082020215900be30082020214c40bda00820202148d0bce0082020213fb0bca0082020213e90bc80082020213b50bc50082020213820bb90082020212f20bb60082020212e10bb40082020212a20bb10082020211e40b980082020211c60b9300820202119b0b890082020210f00afe0082020210d50af50082020210be0af00082020210a40aea008202020ff90ae4008202020fd30ad5008202020fbe0ad1008202020fa60acb008202020f8a0ac6008202020eef0abe008202020ecd0ab9008202020eb00aae008202020e9e0aab008202020e900aa6008202020dfa0aa4008202020de60a9c008202020dd80a9a008202020db10a96008202020d920a8e008202020cf40a8c008202020cd70a85008202020cc50a84008202020c9109ff008202020be509f3008202020bd909f0008202020bce09ef008202020bbc09ec008202020ba709e8008202020b9009e4008202020af909df008202020ae709db008202020abf09d8008202020a9e09cb008202020a8f09ca0082020209f909c40082020209e409c00082020209d309bb0082020209c609b7008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000078e00 (by decide) ⟨323, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b63 (x : C1) (y : C2) : CB ⟨[⟨3,4,true⟩,⟨5,3,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨61,1,true⟩,⟨523,1,true⟩],679,3⟩ :=
  MK (.nil) 146 905 0x020215cb0d980082020215db0d8f0082020215f00d830082020215f90cf90082020215ee0cee00820202168a0ce50082020216910cde0082020216920cd70082020216a10cd30082020216a80cca0082020216920cc40082020216830cc00082020216b80cb70082020216b60cb30082020216be0ca50082020216ae0c9b0082020216b20c8f0082020216ab0c8d0082020216bf0c840082020216aa0c820082020216960bfe0082020215ed0bfd00820202159e0bf30082020214e50be70082020214d30be30082020214c00be200820202148a0bde0082020213d60bd20082020213c50bcf0082020213b40bcd0082020212f20bca0082020212b20bb90082020212940bb60082020211e70bb00082020211bb0ba800820202119e0ba20082020211870b9e0082020210ec0b9a0082020210bf0b950082020210980b8b0082020210830b88008202020fea0b84008202020fcd0aff008202020fb10afa008202020f8e0af4008202020eef0ae9008202020edd0ae5008202020ece0adf008202020eb80ade008202020ea30ad5008202020e940ad3008202020df90ace008202020de40ac5008202020dd00ac4008202020dbd0abc008202020db00aba008202020d8a0ab5008202020ce80aa8008202020cdf0aa5008202020cd60aa3008202020cc80aa0008202020cb60a9c008202020c9d0a98008202020c820a93008202020bec0a8f008202020bbc0a8b008202020b9509fd008202020b8309fb008202020ae909f5008202020ad009f1008202020abc09eb008202020aac09e8008202020a9b09e4008202020a8409e00082020209f209da0082020209e809d70082020209db09d4008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000078600 (by decide) ⟨339, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b64 (x : C1) (y : C2) : CB ⟨[⟨3,4,true⟩,⟨5,3,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨61,1,true⟩,⟨463,1,true⟩],751,3⟩ :=
  MK (.nil) 144 909 0x020213c30daf0082020213d60da80082020213cd0da40082020213e30d9b0082020213f10d970082020213ff0d880082020213e90cfd0082020214990cf10082020214970cef0082020214a40ce500820202149e0ce30082020214ab0cdf0082020214a90cdd0082020214a40cd30082020214a80cc60082020214b10cc20082020214bb0cc00082020214be0cbc00820202149f0cb00082020214b90cac0082020214c40caa0082020214b80ca70082020214b00c950082020214c10c9200820202148e0c8b0082020213dd0c830082020213bc0bfc0082020213a20bf90082020213830bf40082020212d10bef0082020212a40be400820202128c0be10082020211f00bdc0082020211d00bd80082020211b00bd20082020211880bcd0082020210e60bc40082020210d10bc20082020210c00bbd0082020210a80bbc00820202108f0bb5008202020fff0bb3008202020fe00baf008202020fc90ba8008202020fb30ba7008202020f9c0ba0008202020f8e0b9e008202020ee30b9a008202020ebd0b8e008202020eb30b8c008202020ea90b8b008202020e980b88008202020e840b84008202020dee0b80008202020dd80afb008202020dc50af8008202020d9b0af4008202020cf80ae6008202020ce70ae5008202020ccd0adf008202020cb50adb008202020c9f0ad5008202020c900ad1008202020bfe0ace008202020be40ac9008202020bd00ac3008202020bc40ac0008202020bb60abd008202020bac0aba008202020ba30ab9008202020b8e0ab5008202020af50aaf008202020ad70aaa008202020ac10aa0008202020abb0a9f008202020ab10a9d008202020aa80a9a008202020aa00a990082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000078a00 (by decide) ⟨375, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b65 (x : C1) (y : C2) : CB ⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨61,1,true⟩],463,4⟩ :=
  MK (.cons (b59 x y) (.cons (b60 x y) (.cons (b61 x y) (.cons (b62 x y) (.cons (b63 x y) (.cons (b64 x y) (.nil))))))) 84 1335 0x020201e510fa0082020203d410df0082020204e710cd0082020205ab10c40082020206b110b30082020206ef10ab0082020207cb109f0082020208f3108600820202098d1083008202020ae60fe0008202020ba60fd5008202020c920fc3008202020ccb0fb8008202020cf70fae008202020d930faa008202020dc10fa0008202020e970f90008202020ec30f86008202020eec0efc008202020efd0ef9008202020fa80eef008202020fc60ee6008202020fd40ee0008202020ff00edd00820000020210b60ecb0082020210e30ebc0082020210f40eb90082020211830eb40082020211a20eab0082020211bf0ea30082020211c50ea00082020211f70e900082020212800e8a00820202129a0e820082020212a10df80082020212c90deb0082020212e50de10082020212fc0dd50082020213980dcb0082020213a80dc40082020213ac0dbd0082020213bc0db80082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202020202020000020202000202020202020202020210b80ee90082020210e20edf0082020211c00ece0082020211dd0ec40082020212850eba00820202129f0eb70082020212c10ead0082020212f80e9d0082020212ea0e940082020213b50e8b0082020213c00e880082020213ce0dff0082020213ed0df60082020214860df000820202148a0ded00820000020214b30ddd0082020214cd0dcf0082020214c50dcc0082020214f60dc70082020214fe0dbf0082020215920db70082020215940db40082020215a50da50082020215b30da0008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020212850ebf0082020212c50eae0082020212f30ea40082020212fd0e9b0082020212f40e980082020213be0e8e0082020213f10dff0082020214950df600820202149c0ded0082020214ae0dea0082020214c00de10082020214ea0dd80082020214d80dd30082020214d00dd000820000020215a70dbf0082020215b90db20082020215c50daf008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020212f20ea40082020212fc0e9a0082020213ae0e910082020213c80e8e0082020213dc0e840082020214920df50082020214b40dec0082020214c50de30082020214d30de00082020214e60dd70082020215800dcf00820202158b0dc90082020215960dc600820000020215c60db60082020215ce0da80082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020000020202000202020214df0dde00820202158f0dcf0082020215a40dc60082020215b10dbd0082020215a80dbb0082020215cf0db20082020215ee0daa008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ab400 (by decide) ⟨231, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b66 (x : C1) (y : C2) : CB ⟨[⟨3,4,true⟩,⟨5,3,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨61,1,true⟩,⟨457,1,true⟩],761,3⟩ :=
  MK (.nil) 144 909 0x020213a10daf0082020213b90da60082020213ad0da20082020213ca0d930082020213d70d880082020213e40cfc0082020213de0cfa0082020213fc0cef0082020213f60ced0082020213e90ce90082020214800ce70082020214890cde0082020214910cd000820202148f0ccc0082020214890ccb0082020213fd0cc70082020214970cba00820202149b0cb60082020214950cb50082020214990cb10082020214a00c9f0082020214a50c9c00820202149a0c950082020213fe0c8d0082020213dd0c860082020213c20c830082020213a30bfe0082020212f00bf90082020212c30bee0082020212ab0beb00820202128e0be60082020211ed0be20082020211cd0bdc0082020211a50bd70082020211820bce0082020210ed0bcb0082020210dc0bc70082020210c30bc50082020210aa0bbe00820202109a0bbd008202020ffb0bb8008202020fe30bb1008202020fcc0bb0008202020fb60ba9008202020fa70ba8008202020efc0ba4008202020ed50b98008202020ecb0b95008202020ec10b94008202020eb00b91008202020e9c0b8d008202020e850b8a008202020def0b84008202020ddc0b81008202020db10afd008202020d8d0aef008202020cfc0aee008202020ce30ae8008202020cca0ae4008202020cb40ade008202020ca40ada008202020c920ad7008202020bf80ad2008202020be40acb008202020bd80ac9008202020bc90ac6008202020bbf0ac3008202020bb60ac1008202020ba10abe008202020b880ab8008202020ae90ab2008202020ad30aa9008202020acd0aa8008202020ac20aa6008202020aba0aa3008202020ab10aa2008202020aa70a9f008202020aa10a9d0082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000078a00 (by decide) ⟨380, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b67 (x : C1) (y : C2) : CB ⟨[⟨3,4,true⟩,⟨5,3,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨61,1,true⟩,⟨433,1,true⟩],787,3⟩ :=
  MK (.nil) 143 907 0x020211f70dc10082020212850db60082020212950da90082020212900da70082020212a40d9c0082020212b20d9a0082020212a60d960082020212b80d940082020212c30d8a0082020212c10cfc0082020212ce0cf90082020212c90cf70082020212be0cf30082020212df0ce60082020212e50ce20082020212ed0ce00082020212ef0cdc0082020212f70cca0082020212fa0cc70082020212ea0cc00082020213820cb70082020213800cb00082020212f60cad0082020213830ca80082020213820ca30082020213850c9700820202138a0c940082020212fb0c8f0082020212ec0c8b0082020212ca0c850082020212a00c800082020211fb0bf70082020211e40bf40082020211d30bef0082020211b80bee00820202119e0be600820202118d0be50082020210ec0be10082020210d30bd90082020210bb0bd80082020210a30bd10082020210940bcf008202020fe60bcb008202020fbd0bbf008202020fb20bbc008202020fa80bbb008202020f960bb8008202020f810bb4008202020ee90bb0008202020ed10bab008202020ebd0ba7008202020e900ba3008202020dea0b95008202020dd80b94008202020dbd0b8e008202020da30b89008202020d8c0b83008202020cfb0b80008202020ce80afc008202020ccd0af7008202020cb80af0008202020cab0aee008202020c9b0aeb008202020c910ae7008202020c870ae6008202020bf10ae3008202020bd60adc008202020bb50ad7008202020b9e0acd008202020b980acc008202020b8d0aca008202020b840ac7008202020afb0ac6008202020af00ac3008202020aea0ac1008202020ae40ac0008202020ad30abd008202020ac40ab7008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000078800 (by decide) ⟨393, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b68 (x : C1) (y : C2) : CB ⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨61,1,true⟩],433,4⟩ :=
  MK (.cons (b65 x y) (.cons (b66 x y) (.cons (b67 x y) (.nil)))) 98 1090 0x020212118c0082020201ab10fb0082020201f410f20082020202dd10e50082020204a110cc0082020204be10c80082020206bf10a500820202078e109900820202088710870082020208cc0ffc00820202098e0ff10082020209a30fed0082020209e10fe3008202020ab70fd1008202020af60fc7008202020ba90fbd008202020bbc0fba008202020bef0fb0008202020c970fa7008202020cba0fa0008202020cca0f9d0082000002020d9a0f8a008202020ddc0efb008202020de60ef8008202020e800ef2008202020ea00eea008202020eb60ee1008202020ece0ede008202020f880ecd008202020f9b0ec8008202020fb80ec0008202020fd90eb50082020210800ea800820202109b0e9d0082020210c60e900082020210db0e870082020210f50dff0082020211830df800820202118a0df30082020211970dea0082020211ab0de30082020211bc0dde0082020211c50dd50082020211b90dd000820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202020202020202091192008202026111880082020202d710ed0082020203ed10db0082020204b610d20082020205be10c10082020205fe10b90082020206dc10ac00820202088810940082020208a51090008202020a850fed008202020ac80fe2008202020bb20fd0008202020bec0fc5008202020c9b0fbb008202020cbd0fb7008202020cf10fad008202020dba0f9c008202020df20f92008202020e9f0f89008202020eac0f85008202020eda0efc008202020f830ef2008202020f930eec008202020f9b0ee90082000002020feb0ed70082020210a30ec80082020210aa0ec50082020210c30ec00082020210d70eb70082020210f70eaf0082020210fe0eac0082020211b70e9c0082020211bc0e960082020211d90e8e0082020211ef0e840082020212930df70082020212830ded0082020212cc0de00082020212de0dd70082020212ed0dcf0082020212ec0dc80082020213860dc400820202138c0dba0082020213a10db40082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020202000000000000000000000000000000000000000000000008bf00 (by decide) ⟨216, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b69 (x : C1) (y : C2) : CB ⟨[⟨3,4,true⟩,⟨5,3,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨61,1,true⟩,⟨421,1,true⟩],797,3⟩ :=
  MK (.nil) 142 905 0x020210f70dce0082020211930dc100820202118d0dbf0082020211aa0db40082020211b20db20082020211a80dae0082020211bd0dac0082020211cc0da20082020211dc0d940082020211d20d900082020211e20d8e0082020211e70d8a0082020211f60cfd0082020211fb0cf90082020211f60cf70082020211f70cf300820202128b0ce10082020212810cdd0082020211ed0cd60082020212990cce0082020212960cc70082020212980cc30082020212a30cbe00820202129d0cb90082020212a20cae0082020212aa0caa00820202129b0ca50082020212a80ca10082020212ab0c9a0082020212af0c960082020212af0c8c0082020212a50c890082020212930c850082020211f80c830082020211dd0bfc0082020211cc0bfa0082020211a90bf60082020211900bef0082020210f70bed0082020210df0be60082020210cf0be40082020210a00be0008202020ff60bd4008202020feb0bd1008202020fe00bd0008202020fcd0bcd008202020fb80bc9008202020f9f0bc5008202020f870bc0008202020ef20bbc008202020ec40bb8008202020e9d0baa008202020e8a0ba8008202020dee0ba2008202020dd30b9d008202020dbc0b97008202020daa0b94008202020d970b90008202020cfb0b8b008202020ce50b84008202020cd80b82008202020cc80afe008202020cbd0afb008202020cb30afa008202020c9c0af6008202020c810af0008202020bdf0aea008202020bc70ae0008202020bc10adf008202020bb50add008202020bac0ada008202020ba30ad9008202020b980ad6008202020b910ad4008202020b8b0ad3008202020afa0ad0008202020aeb0aca008202020ae20ac900820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000078600 (by decide) ⟨398, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b70 (x : C1) (y : C2) : CB ⟨[⟨3,4,true⟩,⟨5,3,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨61,1,true⟩,⟨397,1,true⟩],811,3⟩ :=
  MK (.nil) 143 907 0x02020eca0df2008202020ef30de7008202020efa0de5008202020f810de1008202020f840ddf008202020f9d0dd4008202020fb50dc6008202020fbb0dc2008202020fb60dc0008202020fca0dbc008202020fde0dae008202020fe50daa008202020fe90da8008202020fee0da4008202020ffe0d9200820202108a0d8e0082020210810d8700820202109f0cfe00820202109a0cf70082020210aa0cf30082020210a70cee0082020210b00ce90082020210b90cdd0082020210b00cd90082020210b40cd40082020210c60ccf0082020210c30cc90082020210c70cc40082020210d10cba0082020210d30cb70082020210d20cb30082020210cd0cb10082020210d90ca90082020210d50ca80082020210db0ca30082020210cb0c9c0082020210c70c9a0082020210db0c930082020210d70c910082020210d70c8d0082020210da0c800082020210dd0bfd0082020210d90bfc0082020210c60bf90082020210af0bf50082020210950bf1008202020ffb0beb008202020fe50be7008202020fb40be3008202020f8b0bd5008202020ef70bd4008202020eda0bcd008202020ebd0bc8008202020ea40bc2008202020e920bbe008202020dfd0bba008202020ddf0bb5008202020dc80bae008202020dba0bac008202020da90ba8008202020d9e0ba5008202020d930ba4008202020cfb0ba0008202020cde0b99008202020cba0b93008202020ca10b89008202020c9a0b88008202020c8e0b86008202020c840b83008202020bfa0b82008202020bef0afe008202020be80afc008202020be10afb008202020bce0af9008202020bbf0af3008202020bb60af2008202020b8b0aee008202020ae10add008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000078800 (by decide) ⟨405, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b71 (x : C1) (y : C2) : CB ⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨37,1,false⟩,⟨43,1,true⟩,⟨61,1,true⟩],397,4⟩ :=
  MK (.cons (b68 x y) (.cons (b69 x y) (.cons (b70 x y) (.nil)))) 92 1011 0x02020e10f50082020201a410e20082020201f910d60082020202cb10cb0082020202e510c70082020203b210bc0082020204ac10aa0082020204f010a00082020205b210950082020205c6109200820202068310880082020206c00ffd0082020206e40ff70082020206fa0ff300820000020207e50fe00082020208b90fd00082020208c90fcd0082020208e80fc70082020209960fbe0082020209be0fb50082020209ca0fb2008202020aa00fa0008202020ab80f9a008202020adf0f92008202020b8d0f87008202020bc40ef9008202020bee0eee008202020c9b0ee1008202020cc00ed6008202020cd80ecf008202020cf40ec7008202020d830ec2008202020da10eb8008202020db40eb1008202020dc00eac008202020de40ea2008202020df00e9e008202020e9e0e8d008202020eb70e82008202020ecf0df500820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020200020202000202020202022f118400820202028010ea0082020202a010e60082020204b210c200820202058510b700820202068810a40082020206d21099008202020797108e0082020207ae108a0082020207f00fff0082020208d90fee00820202098f0fe30082020209c70fd90082020209dd0fd6008202020a940fcc008202020ac70fc2008202020ae60fbc008202020af80fb90082000002020bcd0fa6008202020c980f96008202020ca50f93008202020cbd0f8d008202020ce00f84008202020d810efc008202020d8e0ef9008202020dd50ee8008202020dea0ee2008202020e810eda008202020eb00ecf008202020edb0ec1008202020efe0eb7008202020fa10eaa008202020fab0ea0008202020fc60e98008202020feb0e91008202020ff50e8c0082020210900e830082020210950dfb0082020210a50df70082020210c10ded0082020210cd0de90082020210ee0dd900820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202000000000000000000000000000000000000000007f000 (by decide) ⟨198, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b72 (x : C1) (y : C2) : CB ⟨[⟨3,4,true⟩,⟨5,3,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨61,1,true⟩,⟨373,1,true⟩],827,3⟩ :=
  MK (.nil) 144 909 0x02020bea0e99008202020be60e97008202020c8d0e8c008202020cb10dfd008202020cbd0df9008202020cbe0df7008202020cc20df3008202020ce40de4008202020cf10de0008202020cf60dde008202020cf40dda008202020d9c0dc7008202020dac0dc3008202020dbb0dbc008202020dc60db2008202020dd60dab008202020dd50da7008202020ddf0da2008202020de80d9d008202020dfa0d90008202020e810d8d008202020e860d88008202020e860d82008202020e8f0cfc008202020e930cf7008202020ea10ced008202020ea60cea008202020eab0ce5008202020eaf0ce3008202020eb60cdb008202020eb80cda008202020eb50cd5008202020ec30ccd008202020ebf0ccc008202020ec60cc4008202020ec20cc3008202020ecb0cbe008202020eb40cb1008202020ead0cae008202020ed90cac008202020ed20caa008202020ed30ca5008202020eda0ca1008202020edb0c9b008202020edc0c97008202020ee10c93008202020eda0c84008202020ee60c83008202020ee80bfc008202020ee70bf7008202020eea0bf0008202020ee60bed008202020edd0be9008202020ed00be4008202020eb80bdc008202020ea90bda008202020e970bd6008202020e8b0bd2008202020dff0bd1008202020de50bce008202020dc70bc6008202020da00bc1008202020d860bb6008202020cfe0bb5008202020cf10bb3008202020ce70baf008202020cdd0bae008202020cd00bab008202020cc90ba9008202020cc20ba8008202020cae0ba5008202020c9d0b9f008202020c940b9e008202020be60b9a008202020bba0b88008202020bad0b85008202020b9e0b82008202020b840afe0082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000078a00 (by decide) ⟨413, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b73 (x : C1) (y : C2) : CB ⟨[⟨3,4,true⟩,⟨5,3,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨61,1,true⟩,⟨367,1,true⟩],827,3⟩ :=
  MK (.nil) 144 909 0x02020aee0ea8008202020af80ea5008202020b960e9a008202020bbc0e8b008202020bbc0e87008202020bc90e85008202020bd40e81008202020bf80df3008202020bfd0def008202020c840ded008202020c920de9008202020caf0dd5008202020cc10dd1008202020cd00dca008202020cde0dc0008202020ceb0db9008202020cf40db5008202020d800db0008202020d870daa008202020d9d0d9e008202020d960d9a008202020da60d95008202020da60d90008202020db70d89008202020dc00d84008202020dcc0cfa008202020dce0cf7008202020dd10cf2008202020dd40cf0008202020ddc0ce8008202020de20ce7008202020de60ce2008202020dea0cda008202020dee0cd9008202020df00cd1008202020ded0cd0008202020dfb0ccb008202020e800cbe008202020dfa0cbb008202020e880cb9008202020e810cb6008202020e840cb2008202020dfb0cae008202020e900ca8008202020e8e0ca4008202020e8c0ca0008202020e970c91008202020e9c0c8f008202020e8f0c89008202020e9c0c83008202020e9d0bfd008202020ea20bf9008202020e9c0bf5008202020e900bf0008202020e970be8008202020ea00be6008202020e970be2008202020e9f0bdf008202020e9d0bdd008202020e820bda008202020de30bd3008202020dbc0bcd008202020da10bc2008202020d990bc1008202020d8c0bbf008202020d820bbb008202020cf80bba008202020ceb0bb7008202020ce30bb4008202020cdc0bb3008202020cc80bb1008202020cb70baa008202020cad0ba9008202020bff0ba6008202020bd20b94008202020bc50b91008202020bb60b8e008202020b9b0b8a0082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000078a00 (by decide) ⟨413, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b74 (x : C1) (y : C2) : CB ⟨[⟨3,4,true⟩,⟨5,3,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨61,1,true⟩,⟨337,1,true⟩],863,3⟩ :=
  MK (.nil) 145 911 0x020206900ecf0082020206c20ec00082020206ce0ebc0082020206d60eba0082020206e50eb60082020207a40ea10082020207b00e9d0082020207c40e950082020207e10e8b0082020207f80e840082020207fe0e800082020208910dfa0082020208a00df50082020208bc0de80082020208c90de40082020208d40ddf0082020208e00dd90082020208f20dd20082020208fe0dcd0082020209920dc20082020209990dbf00820202099f0dba00820202099d0db80082020209b80db00082020209bc0dae0082020209c40da90082020209d10da10082020209cf0da00082020209e40d980082020209e50d960082020209ee0d91008202020a850d83008202020a850d80008202020a8a0cff008202020a8c0cfc008202020a900cf7008202020a9c0cf3008202020aa40ced008202020aa60ce8008202020aae0ce4008202020ac20cd4008202020abf0cd3008202020acd0ccc008202020acc0cc6008202020ad90cc0008202020ad70cbc008202020ada0cb7008202020ae30cb2008202020ae60caa008202020aef0ca8008202020aed0ca4008202020af40ca0008202020af20c9f008202020af50c9b008202020afc0c93008202020afb0c8d008202020b880c82008202020b880c81008202020b870bff008202020b850bfb008202020b830bfa008202020b8e0bf6008202020b890bf4008202020b900bf3008202020b910bf1008202020b900bea008202020b930be8008202020b900be5008202020b980bd2008202020b970bcf008202020b9c0bcc008202020b9b0bc7008202020b9f0bbe008202020ba10bb8008202020ba20bb1008202020b9e0baf008202020b9c0bae008202020b980bac00820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000078c00 (by decide) ⟨431, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b75 (x : C1) (y : C2) : CB ⟨(P3 3 false [⟨61,1,false⟩]),337,4⟩ :=
  MK (.cons (b71 x y) (.cons (b72 x y) (.cons (b73 x y) (.cons (b74 x y) (.nil))))) 80 1096 0x000002021f0ff7008202024e0fee008202027a0fe60082020201970fe10082020201cf0fd60082020201f70fce0082020202920fc90082020202c40fbe0082020202dc0fb90082020203ae0fa70082020203e60f9b0082020204a30f8d0082020204ad0f8a0082020204de0efe0082020204e50efc0082020204f70ef70082020205830ef50082020205af0eea0082020205e90eda0082020205f70ed60082020205ff0ed300820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202020002020200020200000202020002020200020202021510c8008202022c10c500820000020201b210b100820202029a10a00082020202ad109d0082020202d5109700820202038e108d0082020203c510840082020203d610810082020204be0fee0082020204dd0fe800820202058d0fdf0082020205c90fd40082020206910fc50082020206c60fba0082020207860fac0082020207b70fa10082020207d70f990082020207f80f920082020208910f8c0082020208bb0f820082020208d60efa0082020208ec0ef50082020209910eeb0082020209a40ee60082020209db0ed6008202020a850eca008202020ab10ebc008202020ab90eba008202020add0eae008202020ae40eac00820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002021810d3008202026110c90082020201a810be0082020201d610b70082020201ec10b400820000020202ec10a00082020203cf10900082020203e3108c00820202048810860082020204bd0ffd0082020204f30ff30082020205820ff00082020205e40fde0082020206830fd80082020206b10fcf0082020206ea0fc40082020207af0fb50082020207e00faa00820202089c0f9c0082020208cb0f920082020208e80f8a00820202098d0f8200820202099d0efd0082020209c70ef30082020209e30eeb0082020209f10ee6008202020a980edc008202020aa90ed7008202020adf0ec6008202020b880ebb008202020ba50ead008202020bb80eab008202020bd80e9f008202020bde0e9d0082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202000002020200020202000202000000000000000000000000000000000000000000000000000000000000000000000000000008c500 (by decide) ⟨168, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b76 (x : C1) (y : C2) : CB ⟨[⟨3,4,true⟩,⟨5,3,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨61,1,true⟩,⟨331,1,true⟩],881,3⟩ :=
  MK (.nil) 145 911 0x020205a50ecd0082020205ac0eca0082020205bb0ec60082020205fe0eb200820202068b0eae0082020206a50ea60082020206c20e9c0082020206da0e940082020206e40e900082020206f40e8a0082020207840e850082020207aa0df80082020207b30df40082020207b90dee0082020207ce0de90082020207dc0de20082020207ed0ddd0082020208840dd200820202088c0dcf0082020208970dca00820202089c0dc80082020208ad0dbf0082020208af0dbe0082020208bc0db90082020208cc0db00082020208cc0daf0082020208de0da70082020208e10da50082020208ea0da00082020209830d920082020209840d8f00820202098b0d8e0082020209900d8b0082020209970d860082020209a00d820082020209a80cfc0082020209b00cf70082020209b10cf30082020209c90ce30082020209c70ce10082020209d80cda0082020209db0cd50082020209e20cce0082020209e70cca0082020209ef0cc60082020209f50cc00082020209fb0cb9008202020a800cb60082020209fa0cb2008202020a830cae008202020a810cad008202020a870ca9008202020a8e0ca1008202020a990c9b008202020a970c90008202020aa00c8f008202020aa20c8d008202020aa50c89008202020aa30c88008202020aa40c84008202020aaa0c82008202020aab0c81008202020aab0bfe008202020ab10bf7008202020aaf0bf6008202020ab20bf3008202020ab60be0008202020ab00bdc008202020abf0bd9008202020abf0bd5008202020abe0bcb008202020ac30bc6008202020ac80bbe008202020ac50bbc008202020ac30bbb008202020abf0bb9008202020ac90bb6008202020ac80bb200820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000078c00 (by decide) ⟨440, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b77 (x : C1) (y : C2) : CB ⟨[⟨3,4,true⟩,⟨5,3,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨61,1,true⟩,⟨313,1,true⟩],911,3⟩ :=
  MK (.nil) 145 911 0x020201cf0ee20082020201f00ed90082020202960ecf0082020202b30ec70082020202c20ec30082020202d70ebd0082020202eb0eb80082020203990eaa0082020203a60ea60082020203b80ea10082020203ca0e9b0082020203e00e940082020203f20e8e0082020204930e8400820202049d0e800082020204ac0dfb0082020204b10df90082020204ca0df00082020204cf0def0082020204dd0de90082020204f30de10082020204f60ddf00820202058d0dd70082020205910dd500820202059c0dd00082020205c10dc20082020205c50dbf0082020205cc0dbd0082020205d30dba0082020205de0db50082020205e70db10082020205f40dab0082020206800da60082020206880da20082020206a90d910082020206ad0d900082020206b80d890082020206c60d830082020206ce0cfc0082020206da0cf80082020206dd0cf30082020206e60cee0082020206f70ce60082020206fa0ce30082020207810cdf0082020207870cdb0082020207890cda0082020207900cd600820202079b0cce0082020207a50cc80082020207b40cbc0082020207b50cbb0082020207b90cb80082020207bd0cb50082020207bc0cb30082020207c00cb00082020207c40cad0082020207c70cac0082020207c40caa0082020207d10ca30082020207d00ca10082020207d20c9e0082020207ed0c8a0082020207eb0c870082020207f30c830082020207f10bff0082020208800bf50082020208840bf00082020208880be800820202088a0be60082020208880be50082020208850be300820202088c0be00082020208930bdb0082020208900bd90082020208950bd80082020208960bd50082020208970bcf00820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000078c00 (by decide) ⟨455, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b78 (x : C1) (y : C2) : CB ⟨[⟨3,4,true⟩,⟨5,3,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨61,1,true⟩,⟨307,1,true⟩],937,3⟩ :=
  MK (.nil) 144 907 0x02025d0ed9008202026d0ed50082020201840ecf00820202019a0eca0082020201cc0ebc0082020201d90eb80082020201ee0eb20082020202810ead00820202029a0ea50082020202ad0ea00082020202d00e950082020202dc0e910082020202ec0e8c0082020202f20e8a00820202038d0e820082020203920e800082020203a10dfb0082020203bb0df20082020203c00df00082020203d80de80082020203dc0de60082020203ea0de100820202048f0dd30082020204990dd000820202049b0dce0082020204a50dcb0082020204b10dc60082020204bb0dc10082020204cb0dbb0082020204d60db70082020204e20db20082020205870da200820202058a0da00082020205990d990082020205a50d930082020205b30d8c0082020205bc0d880082020205c50d830082020205d00cfe0082020205de0cf60082020205e10cf30082020205ea0cef0082020205f10ceb0082020205f50ce90082020205fb0ce50082020206850cde0082020206930cd70082020206a50ccc0082020206a70cca0082020206aa0cc80082020206ad0cc40082020206b20cc30082020206b60cbf0082020206bb0cbd0082020206bd0cbc0082020206bf0cb90082020206c60cb20082020206c40cb10082020206cd0cad0082020206e90c990082020206ec0c960082020206f00c920082020206f60c8e0082020206ff0c840082020207850bfe0082020207870bf700820202078f0bf50082020207900bf40082020207910bf10082020207910bee0082020207930bea00820202079a0be800820202079a0be700820202079b0be40082020207a20bde0082020207a70bd90082020207a70bd80082020207a90bd60082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000078800 (by decide) ⟨468, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b79 (x : C1) (y : C2) : CB ⟨(P3 3 false [⟨61,1,false⟩]),277,4⟩ :=
  MK (.cons (b75 x y) (.cons (b76 x y) (.cons (b77 x y) (.cons (b78 x y) (.nil))))) 80 1120 0x0202130ceb008202021b0ce800820202240ce4008202022f0ce000820202470cd500820202530ccf00820202650cc700820202690cc5008202026c0cc400820202700cc200820202770cbe0082020201800cba0082020201850cb80082020201870cb700820202018e0cb300820202019a0cad0082020201a50ca80082020201a70ca60082020201ab0ca40082020201ad0ca30082020201b10ca10082020201b70c9e0082020201c20c980082020201cd0c920082020201d40c8e0082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020200020202000202010db3008202020d0daf00820202110dae008202021c0daa00820202320da100820202440d9b00820202620d8f00820202660d8d008202026c0d8b00820202760d8700820202790d850082020201820d820082020201880cff00820202018b0cfe0082020201910cfb0082020201a30cf40082020201a60cf20082020201ae0cef0082020201dc0cda0082020201e30cd60082020201ea0cd30082020201f40cce0082020202890cc40082020202940cbe0082020202a30cb60082020202a70cb40082020202a90cb30082020202ad0cb10082020202b30cad0082020202bb0ca90082020202bf0ca70082020202c10ca60082020202c70ca20082020202d10c9c0082020202da0c970082020202dc0c960082020202e00c940082020202e10c930082020202e40c900082020202e90c8d0082020202f20c8700820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020200020202000202140eec008202023d0ee100820000000000000000000000000000020202000202020002023a0f86008202024d0f8200820202560eff00820202690efb0082020201bf0ee60082000000000000000000000000000000000000000000000000020202000202020000000202220fe0008202023e0fdb00820202740fd000820202018e0fcb0082020201e50fb900820202029f0fad0082020202e20f9e0082020202ec0f9c0082020203a00f900082020203aa0f8d0082020203be0f890082020203c70f860082020203f70efb0082020204b50eeb0082020204c60ee70082020204cd0ee40082020204df0ee00082020205950ed1008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008dd00 (by decide) ⟨138, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b80 (x : C1) (y : C2) : CB ⟨(P3 2 true [⟨61,1,false⟩,⟨113,1,true⟩]),883,3⟩ :=
  MK (.nil) 163 906 0x020202cbdd12df0082020202ccb912d10082020202cdc0128c0082020202cef511ff0082020202ccca11e60082020202020202020202020202020202020202020202020202020202020202020202020202020202020202020256d00f9f0082020246b60f95008202023c990ef80082020239f90ef20082020237ef0eef0082020234df0ee90082020231ba0ee0008202022e920ed7008202022ba20ecc00820202298d0ec40082020224f30ebc0082020221f90e9f0082020220d60e9d008202021efa0e90008202021db60e87008202021c9a0dfb008202021bae0df4008202021aba0dee0082020219a30de50082020218b40dd80082020217f40dd40082020217ab0dce0082020216fc0dc80082020216cf0dc60082020215f00dc00082020215860db400820202148c0dab0082020213bd0d9b0082020213a60d990082020213820d960082020212e60d910082020212ca0d8f0082020212a90d8a0082020212960d870082020212830d850082020211d20d820082020211aa0cf80082020211930cf70082020210ad0cf2008202020fd10cd9008202020fb80cd4008202020f9b0cd0008202020ee90ccb008202020eb70cbf008202020e8f0cb8008202020df20cb0008202020de90cad008202020ddf0cac008202020dd10ca9008202020dbc0ca6008202020dab0ca1008202020da30c9f008202020d980c9e008202020d810c9a008202020ce50c93008202020cd60c8e008202020ccf0c8d008202020cc80c8b008202020cc10c89008202020cb60c87008202020ca20c84008202020c880bfe00820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000078700 (by decide) ⟨441, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b81 (x : C1) (y : C2) : CB ⟨(P3 2 false [⟨61,1,false⟩]),109,4⟩ :=
  MK (.cons (b51 x y) (.cons (b79 x y) (.cons (b80 x y) (.nil)))) 109 1046 0x00000202020002020006b2008202020406b1008202020a06ae008202021306aa008202021c06a7008202021f06a5008202022f069e0082020235069c008202023c0698008202024606940082020252068e008202025b068a00820202650684008202026d0680008202027205fd008202027805fa008202027b05f800820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020200020206000202060000000202020002020200020201f649be0082020220af48d100820202259548bf008202024d9947a400820202599e46f2008202026cb146a00082020276e245f0008202020181a145c0008202020184ee45b100820202018ead42e700820202019deb3baa0082020201a69037d80082020201ae9c34c40082020201b1a933c90082020201b8df30f60082020201bfad2ec90082020201c4e82d930082020201c7ab2cbd0082020201d4db28f40082020201df9826b60082020201e0c025fc0082020201e4df258e0082020201eac423f30082020201eed122e40082020201f19222b70082020201fb9820c00082020201fd8e1ff6008202020282b81f8d008202020287d31e8b00820202028dd41cf8008202020293c01c8d008202020299841b9200820202029de91ab90082020202a0cc19f90082020202a2e619bd0082020202a5c419970082020202a8d418ce0082020202ab9e189b0082020202abcc17fa0082020202aee117bb0082020202b286179d0082020202b6d116bb0082020202b9a215fb0082020202bcdb15b30082020202bda815a80082020202baeb14f10082020202ba8914e70082020202c28214d20082020202c1dd14c80082020202c4e414970082020202c2fa13d70082020202c68513c60082020202c7f213be0082020202c6af13ad0082020202cad812f60082020202c99812e70082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202060000000202060000000202020200000000020202000202020002020202000ca9008202020d0ca300820202160c9f00820202220c9900820202280c9600820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000089300 (by decide) ⟨54, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b82 (x : C1) (y : C2) : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨61,1,true⟩,⟨103,1,true⟩],2081,3⟩ :=
  MK (.nil) 145 911 0x020232e518d40082020232ab18d10082020231f218cd00820202318418ca008202022fc618bf008202022ed318b2008202022dc818b0008202022cc3189f008202022c8b189c008202022bc61896008202022b9d1892008202022acf18900082020229de18860082020228c417fe0082020226e117ec0082020225d617d50082020225a717d10082020224e617cb0082020223fd17c40082020223b217b500820202239917b30082020222ea17b000820202228e17a90082020221cc179b0082020221b6179900820202218c17960082020220dd178f0082020220b5178a0082020220941785008202021fe21782008202021fb716f8008202021ef016f6008202021ea116e5008202021e8b16e0008202021df516df008202021ddb16da008202021dc116d7008202021d8e16d2008202021cdd16c8008202021cc616c3008202021cb816c1008202021ca516bf008202021c8e16bb008202021bf816b8008202021bd016b4008202021baa16ab008202021b9116a7008202021ae916a3008202021ac51699008202021ab21696008202021a9016920082020219eb168a0082020219d216850082020219c1168100820202198e15ff0082020218c715ee00820202189c15e300820202188115dd0082020217f015d80082020217e115d60082020217d615d20082020217cb15d10082020217a415cd0082020216f715c10082020216e615ba0082020216cf15b90082020216b215b00082020216a315ac00820202169115a90082020215f315a30082020215d8159c0082020215cb15960082020215c515950082020215b815930082020215a9158f00820202159d158c008202021593158900820202158c158700820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000078c00 (by decide) ⟨1040, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b83 (x : C1) (y : C2) : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨61,1,true⟩,⟨103,1,true⟩],1483,3⟩ :=
  MK (.cons (b82 x y) (.nil)) 146 913 0x020272bf23c00082020272be23ad0082020272aa23a40082020272eb239200820202738c22f70082020273b522c300820202738322900082020273d821f000820202749621c10082020274cb21aa0082020274dd219b0082020274a321840082020274d620e700820202758520d90082020275ba20bd00820202759420af0082020275db20800082020275b51ff30082020275e41fe000820202769c1fda0082020276851fcd0082020276981fba0082020276b21fb40082020276b61fa20082020276d31f840082020276861ecb0082020277891eba0082020276e51eaf0082020276d21eaa0082020277951deb0082020277a11de100820202778f1ddc0082020277c61dc30082020277bc1da60082020277cb1da10082020277d51d8a00820202778f1cf80082020277ce1cea0082020277991cdd0082020276e51cd00082020277911caa0082020277c31c9d0082020277a01c950082020277e41c910082020276aa1bf90082020274f31be60082020273d01bcf00820202728f1bc00082020270a41ba3008202026f8a1b8a008202026ebe1b80008202026e901af9008202026de31af6008202026db71aef008202026cde1aec008202026bbc1adb008202026abb1ac80082020269e51abe0082020268bd1ab50082020262c51a99008202025cf81a960082020257f919fe00820202529619fb008202024cad19dc0082020249e419d40082020247b219c90082020245e419c10082020244ee19bc0082020243fb19b900820202429f19b40082020240ad19a9008202023eab19a1008202023cf51995008202023bc8199200820202398719860082020236e318f50082020235af18e90082020233f118e2008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000078e00 (by decide) ⟨741, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b84 (x : C1) (y : C2) : CB ⟨(P3 2 true [⟨61,1,false⟩,⟨103,1,true⟩]),919,3⟩ :=
  MK (.cons (b83 x y) (.nil)) 145 911 0x02020b9939a4008202020ff638fd0082020213c738de0082020215ad38ce0082020217fa38b7008202021abe38a000820202209437ec0082020221dd37dd00820202248037c700820202269e37b20082020229913795008202022b983780008202022fa436d60082020230cb36c80082020232b936b300820202339036ac008202023695368b0082020236e136840082020238c335f0008202023baf35cf008202023bf235c8008202023ec935a8008202023ee935a20082020240d8358e0082020244fd34d600820202468434ca0082020246bf34c30082020247ac34b70082020248d934a50082020249ff3493008202024be033fb008202024d8033e9008202024e9633d70082020252a933980082020252d533920082020254bb32f60082020255d632e00082020257b332c40082020258b632b40082020259a532a4008202025acc328e008202025ca031ee008202025cb031e4008202025dce31d4008202025eaa31c5008202025ed131bf008202025fb131b00082020260fa31920082020261dc30e500820202648d2f9200820202649b2efc0082020264a72ed00082020265b22e9100820202659e2dfc0082020266812dbe0082020266b32d970082020266cc2d830082020266c82cdc0082020267e62bec0082020268ba2bda0082020268dd2ba5008202026bd92993008202026bf128e7008202026cbe28bb008202026cae2883008202026e9b278c008202026ee126cd008202026fa525fa008202026ff325e3008202026fdf25d7008202026fda25c10082020270a2259f0082020270bf24f400820202719124df00820202719624d40082020271b124b50082020271d023fa00820202729f23ca00820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000078c00 (by decide) ⟨459, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b85 (x : C1) (y : C2) : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨61,1,true⟩,⟨101,1,true⟩],2621,3⟩ :=
  MK (.nil) 146 905 0x020230841ce8008202022efa1cdc008202022e811cce008202022dc61cc5008202022da91cc3008202022cf11cbf008202022cb11cb8008202022bfc1cb2008202022bd01cad008202022bb61ca9008202022b9d1ca7008202022af31ca3008202022ab91c9e008202022a8a1c970082020229f21c930082020229d31c920082020229961c8c0082020228ea1c840082020228be1c820082020227ff1bf90082020227d51bf30082020227991bef0082020226cb1be40082020226871bdb0082020225dc1bd20082020225c51bd00082020225a71bcb0082020225961bc80082020224e31bc70082020224911bba0082020223e11baf0082020223c71bac0082020223a41ba80082020223811ba20082020222e81b9d0082020222b41b9a0082020221f81b8d0082020221cf1b870082020221ac1b800082020221921afc0082020220f51af80082020220d01af20082020220a31aeb008202021ff11ae3008202021fcf1ad9008202021fbc1ad7008202021fa61ad3008202021f971acf008202021ee21acd008202021eaf1abb008202021e9b1aba008202021dfe1ab4008202021dea1aaf008202021dce1aac008202021db21aa4008202021da01aa1008202021d821a9c008202021ce71a95008202021cce1a91008202021cb71a8a008202021ca91a88008202021c861a84008202021bde19f9008202021bcf19f3008202021bb819f2008202021b8419e9008202021ae019db008202021ad919d9008202021ac919d8008202021ab519d1008202021aaa19ce008202021a9819cc008202021a8419c60082020219f519c30082020219e919be0082020219dc19bc0082020219bd19b8008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000078600 (by decide) ⟨1310, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b86 (x : C1) (y : C2) : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨61,1,true⟩,⟨101,1,true⟩],1999,3⟩ :=
  MK (.cons (b85 x y) (.nil)) 146 913 0x0202538524f00082020253af24e50082020253b224cf0082020253b624bf00820202539d24a5008202025392249f0082020253cc24850082020253cd23e20082020253d223ca0082020253d823bb0082020253b6239f0082020253ac239a0082020253e323910082020253d9238c0082020253e922f50082020253f922da0082020253ef22d60082020253f522b30082020253eb22af0082020253cd22a20082020253b9229a0082020253af22950082020253f222810082020253ca21f10082020251fe21cd0082020250f9219f0082020250cb2198008202025089218d008202024f9c20fe008202024eca20e2008202024eaf20de008202024dfa20d7008202024d9020c9008202024cc220ae008202024ca820ab008202024bf420a4008202024bb92097008202024b86208e008202024add2084008202024a9a1ffe0082020249e11feb0082020249801fe80082020248901fc60082020247f01fbd0082020247d11fba0082020247aa1fb10082020247831fab0082020246b61fa30082020245eb1f8f0082020245c51f860082020245af1f810082020245911efe0082020244ec1ef60082020244c71ef00082020244861ee80082020243c51ed800820202439a1ed00082020242d31ec80082020242941eb60082020241f21eb10082020241b41eaa0082020240f01e9b0082020240c11e910082020240a01e8a008202023fbd1e85008202023d911de6008202023b8b1dd10082020239ee1dc60082020239891dbd0082020238b81db90082020237f81db20082020237ba1db00082020235e91daa0082020233fe1d920082020233a31d860082020232b21d840082020231a21cf40082020230dd1cec008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000078e00 (by decide) ⟨999, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b87 (x : C1) (y : C2) : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨61,1,true⟩,⟨101,1,true⟩],1427,3⟩ :=
  MK (.cons (b86 x y) (.nil)) 144 909 0x02023dc62eb6008202023ddb2eb2008202023e902eaa008202023ec52e9d008202023fa62e8d008202023fd82e85008202023fef2e8100820202409b2df50082020241a32ddd0082020242902dc900820202429d2dc50082020242ad2dbd0082020242d02db90082020242ed2db100820202439a2da60082020244952d8f00820202458f2cf80082020245c42ce90082020246a02cd30082020246dc2cc70082020246fc2cc00082020247ab2cb50082020247e42ca70082020247e22c9f0082020248a22c910082020248b62c8a0082020249af2bf10082020249c42bea0082020249e52be00082020249fc2bdc0082020249fb2bd5008202024aa92bcb008202024ac62bc7008202024ab42bbd008202024b882bac008202024c8d2b8a008202024c902b81008202024cb72afa008202024ccb2af7008202024dbb2ad0008202024dab2ac9008202024d9f2ac6008202024dfe2ab6008202024eb32aa3008202024ea72aa0008202024ed52a90008202024f822a84008202024f8229fb008202024fa029f1008202024faf29e8008202024fe129cd008202024fe329c400820202508f29be0082020250a129bb0082020250c629a90082020250d9299b0082020250ea298900820202519a28fe0082020251b628e70082020251d028b50082020251df289e0082020251c8288f0082020251bd288700820202528027f80082020251f527f100820202528827cd00820202529027a20082020252ba278d00820202529926f90082020252cf26bd0082020252e626b60082020252ee26840082020252e325fd00820202539325bb00820202539f25a90082020253aa25920082020253a5258100820202539024f60082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000078a00 (by decide) ⟨713, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b88 (x : C1) (y : C2) : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨61,1,true⟩,⟨97,1,true⟩],3109,3⟩ :=
  MK (.nil) 142 905 0x02021a8c208c008202021a892086008202021a932084008202021a991ffa008202021aab1fe9008202021aae1fe6008202021ab01fe5008202021ab91fdd008202021aba1fda008202021ab51fd7008202021abe1fcf008202021ac41fcc008202021acc1fc7008202021acc1fc4008202021ac41fbf008202021ad91fb1008202021ad71fb0008202021ae01fae008202021ade1fac008202021ae31fa5008202021af11f94008202021aee1f93008202021af61f8f008202021af81f8c008202021af81f88008202021af41f86008202021afe1f82008202021afc1f81008202021afa1efa008202021af61ef7008202021b891ef0008202021b861eef008202021b871ee9008202021b8e1ee8008202021b901edf008202021b931ede008202021b991ed4008202021b941ed1008202021b971ec5008202021ba21ebc008202021ba11eb8008202021ba61eb6008202021ba41eb5008202021ba81eb2008202021ba61eb1008202021baf1ea5008202021bac1ea0008202021bb41e9a008202021bb21e97008202021bb21e91008202021bb01e90008202021bb61e8e008202021bb91e8b008202021bb81e89008202021bb81e86008202021bb61e81008202021bb41e80008202021bbc1df9008202021bb21df4008202021bc11df3008202021bbb1ded008202021bc31de6008202021bbe1de3008202021bba1de1008202021bc11dde008202021bc41dd9008202021bc51dd6008202021bca1dd3008202021bbf1dcb008202021bc91dc5008202021bc71dc4008202021bc31dc2008202021bce1dba008202021bcf1db7008202021bcb1db5008202021bce1db1008202021bd01dac008202021bc81da800820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000078600 (by decide) ⟨1554, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b89 (x : C1) (y : C2) : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨61,1,true⟩,⟨97,1,true⟩],2473,3⟩ :=
  MK (.cons (b88 x y) (.nil)) 147 907 0x0202138c23fe00820202139723fa0082020213d423e20082020213fa23d200820202149223c90082020214a723c20082020214b023be0082020214bc23b90082020214be23b70082020214c923b20082020214fa239e008202021593239400820202159123920082020215b623840082020215c022fe0082020215cb22fa0082020215e222f00082020215f822e400820202168d22dc00820202168f22da00820202169322d70082020216a522d00082020216a922cb0082020216b122c60082020216bf22c30082020216bd22c10082020216c122be0082020216d322b90082020216de22b30082020216e322af0082020216e922ae0082020216eb22a900820202178022a1008202021781229f00820202178e229700820202179b22910082020217a2228e0082020217b622830082020217c521fb0082020217d421f10082020217d821f00082020217de21eb0082020217e421e80082020217e621e70082020217fb21da00820202188a21d000820202189321cd00820202188c21c80082020218a221c20082020218a921bd0082020218ae21ba0082020218c121ad0082020218c821a70082020218d421a00082020218dc219b0082020218e121970082020218ea21910082020218f3218a008202021982218100820202198e20f700820202198e20f400820202199220f000820202199d20ec00820202199b20ea0082020219b220d70082020219b020d50082020219c220ce0082020219c820c90082020219cb20c60082020219d320bd0082020219ce20ba0082020219db20b40082020219e620ac0082020219ee20a80082020219ee20a00082020219e9209d0082020219fd20990082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000078800 (by decide) ⟨1236, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b90 (x : C1) (y : C2) : CB ⟨(P3 2 false [⟨61,1,false⟩]),97,4⟩ :=
  MK (.cons (b81 x y) (.cons (b84 x y) (.cons (b87 x y) (.cons (b89 x y) (.nil))))) 137 1489 0x000002023328dd008202024128da0082020201b328c40082020201c128c20082020202d728a50082020202fe289d0082020203b328930082020203d9288b0082020203f328860082020203ff288300820202049827fe0082020204ca27f40082020204ef27ec0082020205ab27e00082020205b727dd0082020205f127d10082020206c227bf0082020206f927b300820202079a27ac0082020207db279d0082020207e6279b0082020207fb279600820202088627940082020208ba27880082020208f726f900820202098126f70082020209d026e40082020209da26e20082020209f626db008202020a8926d6008202020a9326d4008202020ac226c9008202020ae726bf008202020bb726ab008202020c9e2690008202020caf268c008202020cc82685008202020ce825fc008202020da825eb008202020db025e9008202020dbf25e5008202020dde25dc008202020e9a25cb008202020ea225c9008202020eb025c4008202020ecd25bc008202020ee025b6008202020ef725af008202020f8525ab008202020faf259f008202020fb6259d008202020fff2586008202021092258000820202109424fe0082020210ab24f80082020210b924f40082020210cc24ee0082020210f624e000820202118824da00820202119324d600820202119724d40082020211a924ce0082020211b624ca0082020211c924c50082020211ea24b90082020211fb24b300820202128b24ad0082020212b024a00082020212bb249c0082020212cc24970082020212ea248b0082020212fe2484008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020201c635980082020202e1358c0082020203ae35860082020204c534f90082020206a434e70082020207fe34d5008202020a9a34bc008202020bea34aa008202020db434990082020212f733d80082020213b533d30082020215e333b60082020217cc33a00082020219e63384008202021b8b32f3008202021ca632e3008202021dfb32cd0082020220a932ad00820202218e32a30082020222a232930082020223ad32830082020223dc31fe0082020224e931ee0082020226f331d00082020228ca31b6008202022bb2318a008202022bdb3185008202022cb130fb008202022d9430ec008202022dc930e7008202022eac30d9008202022ef430cf008202022fa330cb008202022fe730c10082020231bf30a50082020231e230a00082020232c630920082020236e12fc50082020237b32fb70082020238882faa0082020238fb2f98008202023ae82ef1008202023be32edc008202023d9a2ebf0082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020200000000000202059d39d50082020207a039c400820000000000000000000000000000020207068e008202020e068b008202021506880082020219068600820202210682008202022705ff0082000000000000000000000000000000000000000000000000000002020600020206000000000000000000000000000bce00 (by decide) ⟨48, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b91 (x : C1) (y : C2) : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨59,2,true⟩],317,4⟩ :=
  MK (.nil) 37 905 0x020209c70491008202020895048a0082020207b103fe00820202078703fc0082020206ca03f800820202068403f20082020205cb03eb0082020205a103e500820202058303e00082020204e803dd0082020204c703d90082020204ae03d300820202049803d00082020203fb03cb0082020203ea03c50082020203da03c40082020203cc03be0082020203c303bd00820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202079603f80082020206c703ed0082020206a603eb0082020205f603e80082020205bc03e200820202058d03db0082020204ea03d60082020204d003d20082020204ba03cf00820202049d03ca00820202048803c50082020203f503c20082020203db03be0082020203cc03b80082020203be03b700820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020206a303e700820202068503e50082020205d803e10082020205a303dc0082020204f703d50082020204d603d00082020204be03cc0082020204a903c900820202048e03c50082020203fa03c00082020203e703bd0082020203cf03b80082020203c103b30082020203b403b2008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020205d503db0082020205ad03d80082020204fe03d20082020204d603cc0082020204b903c70082020204a303c300820202049003c00082020203f703bc0082020203e503b70082020203d403b50082020203be03b00082020203b003ab0082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202020202020202048b03b80082020203f803b40082020203e803b10082020203d303ad0082020203c303a90082020203b403a60082000000000000000000000000000000000000000000000000020203ed03b00082020203dd03ad0082020203c903a90082020203ba03a50082020203ac03a2008200000000000000000000000000000000000000000202020203bb03a30082020203ad039f0082000000000000000002020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000078600 (by decide) ⟨158, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b92 (x : C1) (y : C2) : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨59,2,true⟩],293,4⟩ :=
  MK (.cons (b91 x y) (.nil)) 50 1031 0x020218f304e00082020218b604d90082020217fb04d50082020214f404ce008202020df904b8008202020b9604af0082020209e004a200820202099904a00082020208b4049b0082020207c404940082020206ec048c0082020206af048600820202068304800082020205dd03fd0082020205ae03f700820202058c03f10082020204ee03ee0082020204c703e80082020204b103e100820202049d03e000820202048a03da0082020203ff03d80082020203f203d50082020203e503d30082020203d603cf00820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020217a704be0082020215fc04bb008202020ee304b4008202020af604a00082020209920498008202020896048c0082020207e3048a00820202079a04850082020206c703ff00820202068303f70082020205d303f20082020205b003ed00820202059203e90082020204ec03e50082020204d003df0082020204b703dc00820202049703d600820202048403d00082020203f303cf0082020203e303c90082020203d903c80082020203ce03c500820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020213d404b4008202020dd904ae008202020aa9049a0082020208dc04920082020207ea04860082020207bb04840082020206f804800082020206aa03fa0082020205eb03f20082020205be03ed00820202059d03e800820202058003e40082020204dd03e00082020204c203da0082020204aa03d700820202048b03d20082020203f903cb0082020203e903ca0082020203d903c50082020203d003c30082020203c503c000820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020d9c04aa008202020a8604970082020208c3048f0082020207d604840082020207a904810082020206e803fd00820202069d03f70082020205e003f00082020205b403ea00820202059403e50082020204f803e20082020204d503dd0082020204bb03d80082020204a403d500820202048603cf0082020203f403c90082020203e403c80082020203d503c20082020203cc03c10082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000088400 (by decide) ⟨146, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b93 (x : C1) (y : C2) : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨59,2,true⟩],277,4⟩ :=
  MK (.cons (b92 x y) (.nil)) 60 1039 0x020218f605cd0082020218e005c60082020218de05a90082020218df05870082020218b704fe0082020219ac04fa0082020217fb04f20082020215bc04d9008202020fc504d0008202020cf604c1008202020bfa04be008202020ad404b90082020209a504b20082020208a204a80082020207ca04a200820202078c049b0082020206d8049700820202069904920082020205ec048b0082020205c5048700820202059304810082020204f603f90082020204dd03f80082020204c603f10082020204b803ef0082020204a703ec00820202049803e900820202048503e60082020203f603e10082020203ef03df0082020203e903de0082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202198c05ba00820202198d059d0082020218b204fc00820202199204f40082020218fe04f00082020217d004e80082020212e904d0008202020e8d04c7008202020bf504b9008202020b8b04b60082020209fb04b10082020208e104aa0082020207ec04a000820202079c049a0082020206e404940082020206b404900082020205fa048b0082020205d004840082020205ac04800082020204fd03fa0082020204e203f30082020204cb03f10082020204b503eb0082020204a803e900820202049803e600820202048a03e30082020203f803e00082020203ea03db0082020203e303d9008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020218f605980082020219a504f70082020219a404ef0082020218e704eb0082020217ba04e40082020211e004cc008202020dbf04c3008202020bbd04b5008202020adb04b20082020209d404ad0082020208c304a60082020207d3049d00820202078704960082020206d204900082020206a3048d0082020205ec04870082020205c404800082020205a003fd0082020204f303f70082020204d903f00082020204c203ee0082020204ad03e80082020204a003e600820202049103e300820202048303e00082020203f203dd0082020203e403d80082020203dd03d60082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000088c00 (by decide) ⟨138, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b94 (x : C1) (y : C2) : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨59,2,true⟩],241,4⟩ :=
  MK (.cons (b93 x y) (.nil)) 83 1335 0x0202158608c50082020215cb089000820202168307e20082020216b707ba0082020216a207ae0082020216ea078c0082020216f406f70082020217a206ee0082020217c506c20082020217db068f0082020217f2068200820202188e05fc00820202188705f10082020218a905cd0082020218a605bf0082020217ef05ab0082020217bb05a70082020216e705a00082020215f805950082020213940588008202020fe904ff008202020dee04f7008202020cb004f1008202020ae704e90082020209e204e00082020208f904db0082020207fc04d20082020207b804c800820202078004c60082020206ce04bd0082020206b104bc00820202069004b60082020205f204b30082020205cc04ae0082020205b004a80082020205a304a600820202059604a40082020204f804a10082020204d7049a0082020204c504950082020204b504920082020204a6048e00820202049a048c0082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020202020217c006b30082020217f206aa00820202188b069100820202189d06810082020218b705fa0082020218d005d90082020218ee05b20082020218c505a80082020218b105a30082020218e5059a0082020217df04fe0082020216d304f30082020212f504e30082020210f504e0008202020eb704da008202020c8404d1008202020aaf04c70082020209a704c00082020208cc04b90082020207ff04b40082020207a804ae0082020206e904a60082020206b404a20082020205f2049b0082020205cc04930082020205ac049100820202058f048a0082020204fd04880082020204e904840082020204d604810082020204be03fd0082020204ac03f80082020204a303f600820202049b03f500820202048703f20082020203f003ec0082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202020218be05f00082020218c305e20082020218df05db0082020218ed05bc0082020218ec05980082020218fc058f0082020218e7058b0082020218bf058200820202178504e80082020212bb04de008202020ef104cf008202020dcf04cc008202020bfb04c6008202020aa204be00820202098404b500820202089b04ae0082020207d304a700820202079604a30082020206cf049d00820202069b04960082020205ef04920082020205b7048b00820202059704830082020204fb04820082020204e203fb0082020204d303f90082020204c103f50082020204b003f300820202049c03ef00820202048b03ea00820202048403e80082020203fc03e70082020203ea03e50082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ab400 (by decide) ⟨120, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b95 (x : C1) (y : C2) : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨59,2,true⟩],223,4⟩ :=
  MK (.cons (b94 x y) (.nil)) 96 1197 0x02020ee80ab0008202020f850aaa008202020fdb0a9e0082020210f40a8e0082020211a10a890082020212bf09ef0082020213a109e00082020213ea09a80082020214b408ef0082020214bc08de0082020214ec08ae0082020215ab089100820202159708840082020215f207c80082020216a107850082020216d606f40082020216dd06ec0082020216ee06dd00820202178906ae00820202178e069d00820202179206830082020217af05fe0082020217ac05f40082020217aa05e70082020216e805d700820202168c05cb0082020215c205c10082020214fb05ba00820202148605b00082020210e005a4008202020ebb059f008202020c8a0594008202020af405870082020209fd058500820202099b04fa0082020208e304f80082020208a504f10082020207ef04ee0082020207ad04e80082020206fd04e00082020206e704dd0082020206d204db0082020206a104d80082020205ec04ce0082020205d104c90082020205b804c60082020205a204c000820202059004be0082020204f404ba0082020204e004b30082020204c704b100820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020ffc0a9e0082020210c30a930082020211d40a830082020211fa09fd00820202138909e30082020213ef09af0082020214c008f30082020214ed08be0082020214f708af0082020215a108830082020215db07e80082020215dd07dc0082020216b607a50082020216e206e60082020216f206d60082020216df06cf00820202178d06c10082020217ad06950082020217b406850082020217aa05ec0082020217c905e70082020217d805df0082020217a505d20082020216b505c30082020215da05b800820202159205ae0082020214cc05a70082020210d7059e008202020eab0593008202020cd0058d008202020ae205830082020209ea04f700820202098904f50082020208b704ea00820202088804e80082020207d304e20082020207a504df0082020206ec04d90082020206c204d20082020206af04cf00820202069d04cd0082020205f204ca0082020205c304c10082020205aa04bb00820202059404b900820202058004b30082020204f004b10082020204d604ad0082020204c404a60082020204ad04a500820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202020202020000000000000000000000000000000009aa00 (by decide) ⟨111, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b96 (x : C1) (y : C2) : CB ⟨(P3 2 true [⟨59,2,true⟩]),193,4⟩ :=
  MK (.cons (b95 x y) (.nil)) 127 1466 0x02026f0bc80082020204f30ba000820202068c0b930082020206d20b8d0082020207d70b8100820202098e0aef0082020209c70ae9008202020bc10acd008202020cc90abd008202020dbb0aae008202020ea80a9f008202020ebf0a9a008202020fa30a8c008202020fd20a83008202020fe109fe0082020210e709e80082020211eb09cb00820202128d09c30082020212a309bf0082020212ba09b800820202139508ef00820202139d08cd00820202139d089c0082020213ec08930082020213d008820082020213fe07e900820202149807cc00820202149907b80082020214b207a50082020214b807990082020214a607880082020214c206f40082020214c006ea0082020214bc06d80082020214bb06c30082020213f206bf0082020213ab06ac0082020212fe06a90082020212c7069f00820202129206980082020211cb068f00820202119006830082020210f405fe00820202109805fb008202020e8b05f6008202020c9505e6008202020ba305dd008202020ac305d90082020209f005d00082020209b405cc0082020208d905c600820202089b05bb0082020207d205b900820202078805aa0082020206df05a50082020206ba059e0082020206a1059a008202020691059600820202068305940082020205e705900082020205ce058a0082020205bd05860082020205b205830082020205a8058200820202059904fe00820202058e04fb00820202058704f900820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202020202020af00ae1008202020bf90ad5008202020cb20acf008202020da00ac3008202020ea40ab2008202020edf0aad0082020210a10a9200820202118d0a830082020211da09f400820202129e09e60082020212d409e10082020213a009d40082020213c609b00082020213d6099e00820202149d08d000820202159007f90082020215a307e400820202159107da0082020215b107c60082020215e9078c00820202168e06f700820202168906d60082020215f906d00082020216a906c50082020215f906b50082020216b706a10082020216a506930082020216b2068600820202169405fe0082020215b005f20082020214de05e400820202149005dd0082020213a105d00082020210f105c1008202020ee205bf008202020d9205b1008202020ca205af008202020bac05a7008202020ac805a30082020209d5059c00820202098205930082020208de058f0082020208bc058d0082020207ee058900820202079c04fe0082020206f304f70082020206ce04f40082020206ac04ee00820202069304eb0082020205eb04e60082020205cf04de0082020205ac04dc00820202058704d10082020204f104ce0082020204de04c80082020204d004c50082020204c804c200820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bb700 (by decide) ⟨96, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b97 (x : C1) (y : C2) : CB ⟨(P3 2 true [⟨59,2,true⟩]),181,4⟩ :=
  MK (.cons (b96 x y) (.nil)) 136 1636 0x02025a0bc20082020201ac0bbb0082020202c60baf00820202049b0b9c0082020204de0b960082020207840af90082020208a20ae90082020209b10ad9008202020aae0aca008202020ad90ac5008202020bc80ab6008202020bf30aad008202020caa0aa8008202020dc30a91008202020ed909f3008202020f8909eb008202020f9909e7008202020fb609df0082020210b309c40082020210dc09ba0082020211a609a800820202119a09a50082020211a3099e0082020211d409940082020211ee098700820202129108f000820202129d08d60082020212af08c50082020212a408ae0082020212cd08910082020212b508830082020212da07ea0082020212ee07ce0082020212e207c90082020212d207af0082020212c707ab0082020212f7079d0082020212ec07940082020212e007880082020212a206f800820202128406f10082020211e606ed00820202119a06e60082020210bf06d200820202108c06c6008202020fda06c0008202020faa06b5008202020f8406b0008202020e8306a8008202020ce8069a008202020bbe0697008202020a9d06840082020209c805fe0082020208ff05f50082020208cf05ef0082020208b105ea00820202089605e80082020207e405e30082020207b805db00820202079a05d700820202078705d20082020206f605d10082020206dd05cd0082020206ca05c80082020206bf05c60082020206a705c400820202068405bd0082020205f305b70082020205eb05b60082020205de05b30082020205cf05b00082020205c605ad0082020205b605ac00820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202048c0ba70082020205a50b9b0082020205ed0b940082020206f30b880082020208af0af60082020208e50af0008202020ad60ad4008202020bf20ac4008202020ce00ab5008202020dd70aa6008202020df50aa1008202020ec20a93008202020f9b0a89008202020fae0a850082020210ad09ef0082020211b209d20082020211de09ca0082020211ec09c60082020211f909be0082020212e2099300820202138208ef0082020213b608bb0082020213a808b100820202138c089f0082020213bf08850082020213f507e60082020213f507d100820202148b07bd0082020213f007b00082020214a0079f00820202148d07890082020214a006ff0082020214a806ec00820202149906d600820202148c06d20082020213c506bf00820202139706bb0082020212e006b00082020212ab06aa0082020211e306a00082020211a7069400820202118b068e0082020210ef068b008202020fce0685008202020da405f6008202020c9c05ec008202020bac05e7008202020acd05de008202020a8805da0082020209a005d40082020208da05c800820202088905c70082020207b705b700820202078905b20082020206e005aa0082020206c505a60082020206b405a20082020206a405a0008202020686059c0082020205eb05960082020205d905920082020205cd058e0082020205c2058d0082020205b2058a0082020205a6058600820202059e058400820202058f05830082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ce100 (by decide) ⟨90, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b98 (x : C1) (y : C2) : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨59,2,true⟩,⟨167,1,true⟩],257,3⟩ :=
  MK (.nil) 145 911 0x020201c20ba20082020202f10b9100820202048f0b810082020204c20afc0082020205ce0aed0082020206a60ae30082020206cb0ade00820202088b0ac60082020209eb0aa7008202020aa10a9f008202020ab70a9b008202020aec0a92008202020c8109f7008202020cbe09eb008202020d9909d9008202020d9609d5008202020dbc09ce008202020dec09c4008202020ea109b7008202020ebb09ad008202020ed309a3008202020eed099d008202020f8f0994008202020f9a0988008202020fba0982008202020fcf08f7008202020fe308e9008202020fd908e7008202020ff808da00820202108a08d700820202108208cf00820202108508ca0082020210a208c300820202109b08b900820202109f08b500820202109608b20082020210aa08ae00820202108c08a00082020210b8088f0082020210a708860082020210b607f50082020210a507ed008202020fdd07e1008202020fa707cb008202020edf07c8008202020e8c07ab008202020dd807a2008202020da60794008202020d82078c008202020ceb0785008202020cd40782008202020ca806fb008202020bfd06ef008202020bdf06e9008202020bcb06e2008202020bb706e0008202020b9306da008202020adf06d4008202020ac106d0008202020a8306ce0082020209ae06c400820202098506bb0082020208f206b90082020208d406b60082020208b306b100820202089e06ad0082020207fc06ab0082020207d806a30082020207c406a00082020207a9069c00820202078906960082020206ec06900082020206d1068b0082020206b906850082020206a7068100820202069905fd00820202068d05fa00820202068005f800820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000078c00 (by decide) ⟨128, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b99 (x : C1) (y : C2) : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨59,2,true⟩,⟨163,1,true⟩],277,3⟩ :=
  MK (.nil) 146 913 0x020203bf0afe00820202049d0af40082020204c90aef0082020206930ad70082020208840ab70082020208c20aaf0082020208db0aab0082020209950aa2008202020ac00a86008202020aff09fb008202020bde09e8008202020bf009e4008202020bff09dd008202020cbe09d3008202020ceb09c5008202020d8809bc008202020db809b2008202020dcb09ac008202020de409a2008202020e920996008202020e980990008202020eaf0985008202020ee108f7008202020ed808f4008202020f8008e7008202020efd08e4008202020f9108dd008202020f8608d8008202020f8a08d0008202020fa008c7008202020fb608c2008202020fb408bf008202020fb708bb008202020fbb08ad008202020fcb08a4008202020fd008a0008202020fd40898008202020fc40893008202020fc2088d008202020fd70881008202020f8d07ff008202020eb807ee008202020e8307e6008202020dd007d6008202020dab07cd008202020d9307c4008202020cfc07c1008202020ccf07b9008202020ca307ac008202020c8407a4008202020bef079d008202020bdb079a008202020bbe0793008202020ba6078d008202020b980788008202020af80786008202020ac806fa008202020aaf06f0008202020aa206ee008202020a8e06eb0082020209f706e50082020209de06e00082020209af06de0082020208fd06d40082020208e106d10082020208bd06cd00820202089306c70082020207ec06bf0082020207c906ba0082020207aa06b300820202079306ae00820202078106ab0082020206f206a70082020206e206a50082020206cf06a00082020206c3069d0082020206b5069a0082020206a70696008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000078e00 (by decide) ⟨138, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b100 (x : C1) (y : C2) : CB ⟨(P3 2 true [⟨59,2,true⟩]),163,4⟩ :=
  MK (.cons (b97 x y) (.cons (b98 x y) (.cons (b99 x y) (.nil)))) 144 939 0x02024a0ba30082020201f40b930082020202a90b8d008200000000000000000000000000000202010bb300820000000000000202110bbd008202025b0bb70082020203a90b990082020204d70b890082020205f70af80082020207830ae90082020207b70ae40082020208b10ad50082020208fc0acb0082020209a50ac6008202020ad40aaf008202020c880a90008202020cc70a88008202020cdf0a84008202020d9109fc008202020e9809e0008202020ec609d5008202020f8b09c3008202020f9e09c0008202020fb709b9008202020fcc09af008202020ff009a200820202108509980082020210b5098f0082020210b309890082020210dc09800082020210f008f40082020210f708ee00820202118808e30082020211a008d600820202119508d00082020211a208b000820202119808aa0082020210fa08980082020211b9088d00820202119b07fd0082020211c207e90082020211c007e00082020211b607db0082020211c707d20082020211a107b90082020210eb07aa0082020210b707a30082020210850795008202020fdd078e008202020f970785008202020ee306f3008202020e9d06f0008202020dcd06d8008202020d9b06d1008202020cda06c5008202020bfc06be008202020bc406b8008202020b9106b6008202020ab606b00082020209e806a60082020209b406a0008202020995069b0082020208f706990082020208ce06940082020208af068f00820202089d068c0082020207f7068a0082020207c106810082020207a605fa00820202079a05f900820202078605f60082020206f005f20082020206e205ee0082020206cb05ed0082020206b205e50082020206a405e300820202069105df0082020205fa05db0082020205e605d5008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202000000000000000000000000000007a800 (by decide) ⟨81, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b101 (x : C1) (y : C2) : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨59,2,true⟩,⟨157,1,true⟩],317,3⟩ :=
  MK (.nil) 146 913 0x020206a00abb0082020207e40a9e0082020208ab0a930082020209910a800082020209ab09fc0082020209d409f5008202020a8709ea008202020ac009dc008202020af809d2008202020ba209c9008202020bb709c2008202020bdf09b9008202020c8309ad008202020c9909a7008202020caf099b008202020ce7098d008202020ceb098a008202020d8a08fc008202020d8208fa008202020dac08f2008202020dab08ed008202020dbd08e5008202020dd808db008202020ddd08d6008202020dd508d4008202020ddf08cf008202020e8108c1008202020e8a08b8008202020e8c08b4008202020e8b08ab008202020dfd08a7008202020e9c08a1008202020e9b0895008202020ea70893008202020eae0881008202020ea007fb008202020e9307f2008202020dec07ed008202020dd407e8008202020dbb07e6008202020d8c07e1008202020cdf07d8008202020cbe07d3008202020ca907ce008202020c9407cd008202020bf607c8008202020bdd07c3008202020bcf07c0008202020bae07be008202020afc07b5008202020ae107ae008202020ad507ac008202020ac007a9008202020aa707a5008202020a9707a10082020209fc079f0082020209de07970082020209cc07940082020209b30790008202020994078b0082020208f607850082020208da07800082020208be06f90082020208a906f400820202089806f100820202088a06ed0082020207f906eb0082020207e606e60082020207d906e30082020207ca06e00082020207bb06dc0082020207a506da00820202078906d20082020206f006cd0082020206e106c60082020206d406c50082020206c806c00082020206c206bf008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000078e00 (by decide) ⟨158, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b102 (x : C1) (y : C2) : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨59,2,true⟩,⟨151,1,true⟩],331,3⟩ :=
  MK (.nil) 146 913 0x020204cb0ab800820202059f0aac00820202069c0a990082020206b40a950082020206e10a8e00820202079d0a830082020207ed09f50082020208a009eb0082020208d109e10082020208ec09da00820202099909d10082020209ca09c40082020209e909be008202020a9509b2008202020acc09a4008202020ad009a1008202020afa0993008202020b820990008202020b9b0988008202020baa0983008202020baa08fb008202020bd908f1008202020bdd08ec008202020bd708ea008202020bf508e5008202020c8a08d7008202020ca008ce008202020c9b08c9008202020ca708c0008202020cb408bc008202020cbb08b6008202020cd008a9008202020cca08a7008202020cd50895008202020ce60890008202020ce60886008202020ce40881008202020cec07fb008202020ce607f9008202020cf507f4008202020ce907eb008202020ce807e6008202020ce807e1008202020cd207e0008202020cb207db008202020c9907d6008202020c8a07d3008202020be707d1008202020bb307c8008202020b9807c0008202020b8b07bf008202020af507bc008202020adc07b7008202020acb07b3008202020aaf07b2008202020a9007a90082020209fd07a60082020209e307a20082020209c3079d0082020209a4079600820202098607910082020208e9078b0082020208d407860082020208c207820082020208b306fe0082020208a206fc00820202088e06f700820202088106f40082020207f106f10082020207e106ed0082020207ca06eb0082020207ad06e300820202079306dd00820202078406d70082020206f606d60082020206e906d10082020206e306d00082020206dd06ce008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000078e00 (by decide) ⟨165, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b103 (x : C1) (y : C2) : CB ⟨(P3 2 true [⟨59,2,true⟩]),137,4⟩ :=
  MK (.cons (b100 x y) (.cons (b101 x y) (.cons (b102 x y) (.nil)))) 142 1026 0x0202430a9f00820202710a980082020201b20a8e0082020202830a810082020202a909fa0082020202ef09ee0082020203c209df0082020203d209dc00820202049a09cd0082020204a609cb0082020204cc09c20082020204e609bd00820202058709b40082020205b509aa0082020205cb09a50082020205d109a20082020205e8099d00820202069f098e0082020206bf09850082020206cd09800082020206ed08f70082020206fa08f200820202078b08eb0082020207b108de0082020207af08dc0082020207df08c90082020207ef08c30082020207f708b900820202088a08b400820202089808ae00820202089808ac0082020208a708a70082020208b3089d0082020208bb08980082020208c108930082020208c408910082020208c9088c0082020208c908870082020208d208840082020208d608820082020208e207f80082020208df07f00082020208db07ef0082020208ee07eb0082020208f007e70082020208e607e20082020208f407e10082020208ed07d80082020208f907d500820202098007d10082020208fb07cb0082020208fb07c40082020208ff07bf0082020208fe07b800820202098c07b300820202098207af00820202098b07ab00820202098507a80082020208f807a30082020208e907a00082020208d8079d0082020208c607980082020208ad079600820202088d078e0082020207f107880082020207df07810082020207d107800082020207c306fb0082020207bc06fa0082020207b506f80082020207a706f700820202078d06f10082020206fa06ea0082020206f406e80082020206ed06e70082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020600000002020600020201b50aeb0082020202820ae20082020202a70ade0082020202ee0ad5008200000000000000000000000000000000000002025b0b8e00820202018d0b890082020202f00af10082020204fe0ad10082020205c00ac80082020205e10ac400820000000000000000000000000000000000000000000000000000000000000000000000000000000007ff00 (by decide) ⟨68, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b104 (x : C1) (y : C2) : CB ⟨(P3 2 true [⟨59,2,true⟩]),127,4⟩ :=
  MK (.cons (b103 x y) (.nil)) 131 1513 0x02021a09bb008202024b09b1008202026309ac00820202018f09a30082020201a4099e0082020201c209970082020201fa098900820202028309870082020202cd08f40082020202e308ed00820202038608e300820202039a08dd0082020203ac08d70082020203b208d50082020203c408d00082020203dd08c60082020203ef08c10082020203fe08bb00820202048308b900820202048d08b400820202049e08af0082020204a508ab0082020204a808aa0082020204c0089f0082020204d108970082020204d608950082020204df08920082020204e7088d0082020204ef08890082020204f3088700820202058407fe00820202058907fb00820202059007f600820202059b07f00082020205a407e90082020205ac07e40082020205b507dd0082020205bf07d70082020205bf07d30082020205ba07cf0082020205cc07cd0082020205d007c70082020205d607c40082020205d207c10082020205da07bc0082020205de07ba0082020205e607b10082020205e907ab0082020205f207a40082020205f007a30082020205f5079d0082020205f3079c0082020205f8079a0082020205f607990082020205fa07930082020205f5078c0082020205fe078a00820202068007890082020205fe078600820202068206ff00820202068406fd00820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002022709e9008202023809e6008202026809de00820202018609d80082020201b209d00082020201e909c500820202028209c000820202028f09bd0082020202a809b80082020202eb09a9008202020395099f0082020203aa099a0082020203d009900082020203e0098c0082020203fb09850082020204aa08f70082020204ad08f50082020204ef08e20082020204fe08dc00820202059e08d20082020205a808cc0082020205bb08c60082020205c008c40082020205d008bf0082020205e308b50082020205f108b00082020205fe08aa00820202068108a900820202068b08a3008202020694089e008202020694089b0082020206a008990082020206b1088f0082020206bf08870082020206bc08850082020206c308820082020206ce07fd0082020206d307f90082020206d007f70082020206df07ee0082020206e007eb0082020206e107e70082020206f107e10082020206f907da0082020206f307d400820202078407cd00820202078a07c800820202078d07c400820202078d07c000820202078b07be00820202079207b900820202079207b500820202079307b200820202079307ad00820202079b07ab00820202079b07a20082020207a1079d00820202079f079600820202079d0795008202020792078f0082020207a4078e0082020207a4078c0082020207a3078b00820202079d07850082020207a306fe00820202079c06fc00820202079606fb00820202078306f900820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000be600 (by decide) ⟨63, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b105 (x : C1) (y : C2) : CB ⟨(P3 2 false []),55,5⟩ :=
  MK (.cons (b2 x y) (.cons (b3 x y) (.cons (b4 x y) (.cons (b14 x y) (.cons (b90 x y) (.cons (b104 x y) (.cons x (.cons y .nil)))))))) 37 410 0x00000000000000000202060000000202060002020107b3008202020407b2008202020807b0008202021e07a5008202022207a3008200000000000000000000000000000000000002020000020200000202000000000202020202020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020500020205000000000002020202060000000000020206000000000000000000000000000000020205000202050000000000020200000202020200000000000000000000000000000000020202000202020206000000020206000000020206000000000000000202060002023f0b8b00820202710b860082020202d50aee0082020204e20ace0082020205a70ac50082020205c70ac100820000000000000000000000000000000000000000000000000000020206000202020206000000020206000000000000000000000000000000000000000000000000000000000000000000000002020200020205000202050000000000000000000000000000000000039700 (by decide) ⟨27, rfl⟩ (by decide +kernel)
theorem target_gH4_closed (x : C1) (y : C2) : CB ⟨(P3 2 false []),55,5⟩ := b105 x y
end OddWeirdSubproblems
open OddWeirdSubproblems
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R3_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro ⟨h1, h2⟩
  change rawFangClosedBelow [(3, 4, true), (5, 2, false), (37, 1, false), (43, 1, false)] 55 5 (10 ^ 21)
  exact box_closedBelow_iff_raw.mp (target_gH4_closed (box_closedBelow_iff_raw.mpr h1) (box_closedBelow_iff_raw.mpr h2))
