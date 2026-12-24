import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R3_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private abbrev P3 (e5 : ℕ) (f5 : Bool) (rest : List Slot) : List Slot := ⟨3,4,true⟩ :: ⟨5,e5,f5⟩ :: ⟨37,1,false⟩ :: rest
private abbrev C1 : Prop := CB ⟨P3 2 false [⟨47,1,false⟩],49,5⟩
private abbrev C2 : Prop := CB ⟨P3 2 false [⟨61,1,false⟩],63,5⟩
private abbrev C3 : Prop := CB ⟨P3 2 false [],69,6⟩
private abbrev C4 : Prop := CB ⟨P3 2 false [⟨67,1,false⟩],85,5⟩
private abbrev MK {b : Box} {cuts : List Box} (hcuts : ClosedBelowCuts (10 ^ 21) cuts) (fuel count value : ℕ) (hlo : 1 < b.next) (hodd : Odd b.next) (hc : checkTwoTailBandBlock (10 ^ 21) fuel b cuts count value = true) : CB b := checkTwoTailBandBlock_closes hcuts fuel count value hlo hodd hc
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b0 (w : C1) (x : C2) (y : C3) (z : C4) : CB ⟨(P3 3 false [⟨67,1,false⟩,⟨83,1,false⟩]),167,4⟩ :=
  MK (.nil) 48 955 0x0202020202000202020202000202020202000202020202000202020202000202020202000202020202000202020202000202020202000202020202000202020202020202020202000202020202020200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020202020002020202020002020202020002020202020002020202020002020202020002020202020002020202020002020202020002020202020202020202020002020202020000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020202060002020202020002020202020002020202020002020202020002020202020002020202020002020202020202020202020202000202020202020202020202020200020202020200020202020202020002020202020002020202020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020202020200020202020200020202020200020202020200020202020200020202020202020202000000000000000000000000000000000000000000000002020202020002020202020002020202020002020202020002020202020202020202020202000202020202020202020202020200020202020200020202020202020002020202020002020200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020202020600020202020600020202020200020202020202020202020202020002020202020202020202020202000202020202000202020202000202020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020202020202020202020202000202020202020202020202020200020202000202020202000202020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202020202000202020202020202020202020202020202000202020002020000000000000000000000000000000000000000000000000000020202020200020202000202020202000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007b800 (by decide) ⟨83, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b1 (w : C1) (x : C2) (y : C3) (z : C4) : CB ⟨(P3 3 false [⟨67,1,false⟩,⟨83,1,false⟩]),149,4⟩ :=
  MK (.cons (b0 w x y z) (.nil)) 59 905 0x02023e01aa008202024101a600820000000000000202020002020600020202ed03930082020251aa06890082020202000202020002020385038b0082020254f005c900820202020002020200020202020200020202020200020202020200020203a802f700820202018901ce0082020205000202020002020200020202020200020203c102eb00820202018f01c80082020205000202020002020200020202020200020202020200020202020200020202020200020202020200020202020200020202020200020202020202020002020202020202020202020202000202020202000202020202020200020202020202020002020202020202000202020202000202020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202039803840082020258c5058e00820202020002020200020202020200020202020200020202020200020203b802f000820202018a01ca0082020205000202020002020200020202020200020202020200020202020200020202020200020202020200020202020200020202020200020202020200020202020202020202000202020202020202020202020200020202020200020202020202020002020202020202000202020202020202020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020202020200020202020200020202020200020203cf02e900820202019101c700820202050002020200020202000202020202000202020202000202020202000202020202000202020202000202020202000202020202000202020202000202020202020202020002020202020202020202020202000202020202000202020202020200020202020202020002020202020202000202020202000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000078600 (by decide) ⟨74, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b2 (w : C1) (x : C2) (y : C3) (z : C4) : CB ⟨(P3 3 false [⟨67,1,false⟩,⟨83,1,false⟩]),127,4⟩ :=
  MK (.cons (b1 w x y z) (.nil)) 85 1221 0x020203b012e3008202020200020211c312ad008202020200020215c4129d008202020200020227a40fe30082020202000202019a03c0008202022a8c0ebe00820202020002020200020201c503b70082020231d80bdf00820202020002020200020201e803af0082020238c209ff00820202020002020200020202020200020202020200020202020200020202b403990082020246e3079a00820202020002020200020202020200020202d6038c008202024ca7069c0082020202000202020002020202020002020202020002020202020002020202020002020202020002020202020002020202020002020202020002020202020002020202020202020202020202000202020202000202020202020200020202020202020002020202020202000202020202020202020002020202020203e3039c0082020203cb03980082020203b603930082020203a6039000820202039a038c00820202038f038a00820000000000000000000000000000000000000000000000000202020002020200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002021afd128900820202020002021ea111f9008202020200020201b403bc008202022ee60cdb00820202020002020200020201c303b90082020231e90bee00820202020002020200020201ea03b10082020238f209fb008202020200020202000202028b03a9008202023f8708d6008202020200020202000202020202000202020202000202020202000202020202000202020202000202020202000202020202000202020202000202020202000202020202000202020202000202020202000202020202000202020202000202020202000202020202020202020202020200020202020200020202020202020002020202020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202019b03c2008202022ab20eb900820202020002020200020201e803b20082020239a80a8100820202020002020200020201f703af008202023bdd09bd008202020200020202000202029a03a70082020240ba089c00820202020002020200020202ba039f00820202468f07a9008202020200020202000202020202000202020202000202020202000202020202000202020202000202020202000202020202000202020202000202020202000202020202000202020202000202020202000202020202000202020202000202020202000202020202020202020202020200020202020200020202020202020002020202020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020202020600000000000000000000000000000009c200 (by decide) ⟨63, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b3 (w : C1) (x : C2) (y : C3) (z : C4) : CB ⟨(P3 2 false [⟨67,1,false⟩,⟨83,1,false⟩]),113,4⟩ :=
  MK (.cons (b2 w x y z) (.nil)) 68 1359 0x0202279e2d9800820202629d2898008202020202020205000202020002020200020202020202050002020200020202000202018312d4008202020200020204f112c400820202020002020fa312970082020202000202188611ec00820202020002021d9911d00082020202000202249410bd008202020200020202020200020201a803b2008202022bda0cff008202020200020202000202020202000202020202000202020202000202020202000202020202000202020202000202020202000202020202000202020202000202020202000202020202000202020202020202020202020200020202020200020202020202020002020202020202000202020202020200020202020202020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202020205000202020205000202020205000202020205000202020205000202020205000202020205000202020205000202020205000202020205000202020205000202020205000202028101dd008202020500020201f701db008202020500020201ee01d9008202020500020205000202050002020500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202020205000202020205000202020205000202020205000202028301ca0082020203b301e70082000002020500020201f001c60082020202e701e10082000002020500020201e201c30082020202bc01db0082000002020500020202020500020202020500020201f001cf008202020500020201dd01cd008202020500020201ce01c70082020205000202050002020500020205000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020202020500020202020500020202020500020202020500020202020500020202020500020202020500020202020500020201e301ca008202020500020201d201c80082020205000202050002020500020205000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020202020500020202020500020202020500020202020500020202020500020202020500020202020500020201d301c3008202020500020201c501c2008202020500020205000202050002020500000000000000000000000000000000000000000000000000000000000000000000000000000000000202020206000202029a01ca0082020201f801c50082020201e301c10082020201d201be0082020201c201ba008200000000000000000000000000000000000002020600020201ca01b60082020201f801c50082000002020500020201be01b30082020201e301c10082000002020500020202020500020201c201ba0082020205000202050002020500020205000000000000000000000000000000000000000000000000000000020201b601af0082020201d701bc0082000002020500020201c801ba008202020500020201b901b60082020205000202050002020500000000000000000000000000000000000000020201bf01b60082020205000202050002020500000000000000000000000000020205000202050000000000000000000202050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000acc00 (by decide) ⟨56, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b4 (w : C1) (x : C2) (y : C3) (z : C4) : CB ⟨(P3 2 false [⟨67,1,false⟩,⟨83,1,false⟩,⟨103,1,false⟩]),127,3⟩ :=
  MK (.nil) 118 1043 0x02020202020205000202020002020200020200000202050002020200020202000202000002020500020202000202020002020000020205000202020002020200020202020202050002020200020202000202048b129200820202020002020be211ea00820202020002020e8e11de008202020200020218aa11a200820202020002021a89119600820202020002021dad118000820202020002021efd10f50082020202000202019103a500820202278a0de60082020202000202020002020202020002020202020002020202020002020202020002020202020002020202020002020202020002020202020202020202020002020202020002020202020202000202020202020200020202020202020002020202020202020200020202020202020202020202020002020202020002020cd104ec008202020bb204e7008202020a8604df00820202099204d60082020208b504d10082020207c604c900820202078904bf0082020206d604bd0082020206a904b400820202068e04b30082020205ef04ae0082020205d404ab0082020205b104a600820202059704a000820202058b049d0082020204ff049c0082020204e304990082020204c404920082020204b3048d0082020204a4048b008202020496048600820202048b04840082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202020002020200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202029b01f50082020201ac01b60082020260bd02e600820000000000000202050002020500020202020500020202020500020202020500020202020500020202b401e10082020201b001a70082020210a502a500820000000002020500020202a801dc00820202088d029a00820000020205000202029601d80082020205e902910082000002020500020202020500020202020500020202020500020201db01cd0082020202f301fd0082000002020500020202020500020201c701c70082020202b901f20082000002020500020202aa01ef0082020205000202028f01ee008202020500020201ed01e600820202050002020500020205000202050002020500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000089000 (by decide) ⟨63, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b5 (w : C1) (x : C2) (y : C3) (z : C4) : CB ⟨(P3 2 false [⟨67,1,false⟩,⟨83,1,false⟩]),101,4⟩ :=
  MK (.cons (b3 w x y z) (.cons (b4 w x y z) (.nil))) 78 1183 0x02020202020205000202020002024da304af0082020205000202020002020202020205000202020002026401a300820202060002020500020205000202020002020202020205000202020002026701a200820202060002020500020205000202020002020202020205000202020002026b019f0082020206000202050002020500020202000202419b2c9000820202569f2beb00820202020202020500020202000202020002020202020205000202020002020200020202020202050002020200020202000202020202000202048f1281008202020200020206cc11f4008202020200020211b011b7008202020200020213a711ac008202020200020216df1195008202020200020218c0118a0082020202000202219510ca00820202020002020202020002020202020002020202020002020202020002020202020002020202020002020202020002020202020002020202020202020200020202020200020202020202020002020202020202000202020202020200020202020202020202000202020202020202020202000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002027401960082020206000202050002020500020202020500020202020500020202020500020202020500020202020500020202020500020202020500020202020500020202020500020202020500020202020500020202020500020202020500020202bc01f50082020205000202029e01f3008202020500020201f801eb0082020205000202050002020500020205000202050002020500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020202020202050002020200020261019d008202020700020205000202050002020200020202020202050002020200020262019a00820202070002020500020205000202020002020202020205000202020002026201950082020207000202050002020500020202000000000000000000000000000202020267019900820202050002020200020202020001e3008202020801e1008202021101dd008202021a01d9008202021c01d8008202022801d2008202022901d1008202022d01cf008200000000000000000000000000000000000000000000000000000000020202000202020202020202020202020202020202020202020202ea01f20082020202c101f00082020202a101e800820202029501e600820202028901e40082020201f401e2008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202060002020600020202026d01930082020272018b00820000000000000000020205000202020002020600000000000000000000000000099c00 (by decide) ⟨50, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b6 (w : C1) (x : C2) (y : C3) (z : C4) : CB ⟨(P3 2 false [⟨67,1,false⟩,⟨83,1,false⟩,⟨97,1,false⟩]),127,3⟩ :=
  MK (.nil) 128 1113 0x020230e02bef008202020000020205000202020002020200020202020202050002020200020202000202020202020500020202000202020002020202020002020000020205000202020002020200020201e511e5008202020200020203f711d9008202020200020207fa11c2008202020200020209ed11b7008202020200020213d810f600820202020002021b9310bb00820202020002021dcb10a900820202020002021ece109f008202020200020220c80ff10082020202000202239a0ea9008202020200020223af0df1008202020200020202020200020202020200020202020202020202000202020202000202020202020200020202020202020002020202020202000202020202020202020002020202020202020202020202000202020202000202020202022ad405e5008202021e8805d70082020217b605d10082020211de05c4008202020fa905b6008202020dc705b3008202020c9605a6008202020bb605a4008202020ace059d0082020209f7059800820202099105920082020208c705890082020208a6058500820202088705830082020207c005800082020206f504f50082020206cf04ee0082020206ad04eb00820202068e04e50082020205f704e20082020205d104dd0082020205b704d500820202059704d40082020204f404c90082020204e004c50082020204cd04c00082020204c004bd00820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020200020202000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202028901fc008202021dd103910082000000000202050002020500020202020500020202020500020202020500020202020500020202a601e70082020201b001ac00820202429702c1008200000000000002020500020202a801e30082020201ad01a900820202159202b400820000000002020500020202a701df008202020ab802aa0082000002020500020202020500020202020500020202020500020201e901d30082020203db02910082000002020500020202020500020202020500020202ea0281008202020500020202c302800082020205000202029301f7008202020500020201fc01ef008202020500020201f501ed0082020205000202050002020500020205000202050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008d600 (by decide) ⟨63, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b7 (w : C1) (x : C2) (y : C3) (z : C4) : CB ⟨(P3 2 true [⟨67,1,false⟩,⟨79,2,true⟩]),89,4⟩ :=
  MK (.nil) 52 943 0x02022601cc008202023401c8008202023b01c6008202024501c3008202024b01c1008202025201bd008202026701b3008202026d01b0008202027201ac008202027301ab008202027901a5008202027701a40082000000000000000000000000000000000000000000000000000000000000000000000000000000000202060002023b8706ce008202023eef068f00820202459e05ae0082020247a005880082020232b704cb0082020201fc028900820202030002020288028500820202030002020202020202020202020202020202020202020202020202020202039402960082020202cc028b0082020202ab02820082020202a1028000820202029801fe00820202028a01fc00820202028001f90082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002025701af008202025e01ac008202025d01aa008202026601a7008202026e019d0082020271019b0082020277019800820202750197008200000000000000000000000000000000000000000000000000000202060002024c9104ba00820202509704a00082020201f1029100820202030002020293028100820202030002020202020202020202020202020202020202020202020202020202020202c6028000820202029501f70082020201fe01f00082020201f601ee0082020201f001ed008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002026301a00082020267019e00820202720195008202026f0192008200000000000000000000000000000202060002020202060002026d018d0082020272018b008200000000000000000202060002020202020202020202020202020202020202020202020201ec01d50082020201e301d30082020201dc01d1008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020202020202020202020202020202020201d101c20082020201c201c100820000000000000000000000000000000000000000000002020202020201c701bd00820000000000000000020200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ac00 (by decide) ⟨44, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b8 (w : C1) (x : C2) (y : C3) (z : C4) : CB ⟨(P3 2 false [⟨67,1,false⟩]),79,5⟩ :=
  MK (.cons (b5 w x y z) (.cons (b6 w x y z) (.cons (b7 w x y z) (.cons w (.cons x (.cons y (.cons z .nil))))))) 60 1123 0x0202020202020101f3008202020601f1008202020801f0008200000000000000000000020202020201fb008202020501fa008202021501f3008202022201ec008202022601ea008200000000000000000000000000000000000002020202020202020f028400820202150283008202022401fe008202023101f9008202023801f6008202024201f2008202024b01ed008202024d01ec008202025801e6008202025b01e5008202025e01e2008202025d01e10082000000000000000000000000000000000000000000000000000000000000000000000000000000000000020202020202020202026001e9008202026901e4008202026e01e2008202027401de008202027901da008202027b01d9008202027f01d300820202018101d200820202018101d000820000000000000000000000000000000000000000000000000000000000000000020202027b01d900820202018201d500820202018401d200820202018201d100820202018b01cb00820202018a01ca0082000000000000000000000000000000000000000002020202020200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202020002020401db008202021701d7008202021f01d5008202022d01d1008202023301cf008202023e01cb008202025a01c0008202026001bd008202026601b8008202026901b7008202027001b1008202027201b0008202027501ac00820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020206000000000000000202020002020500020205000202020228de09a600820202020002020202309007bf0082020202000202020233f006ef0082020202000202020239e105f7008202020200020202023cbf05c9008202020200020202023fa4058000820202020000000202020002020200020242c403e9008202020202020202020202020202020202020202020202020202020202049902a30082020203c702a10082020202ee02950082020202c6028c0082020202ba02890082020202af028800820202029f0285008202020294028200820202028602810082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202060002020600020202020202050002020200020244b6059f00820202050002020200020200000202050002020200020247aa04f60082020205000202020002020202020205000202020002024cf404b60082020205000202020002020202020205000202020002024eeb049c0082020205000202020002020202020205000202020002025a01990082020207000202050002020500020202000000000000000000000000000000000000000000000000000000000000000000000008e000 (by decide) ⟨39, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b9 (w : C1) (x : C2) (y : C3) (z : C4) : CB ⟨(P3 2 true [⟨67,1,false⟩,⟨73,2,true⟩]),97,4⟩ :=
  MK (.nil) 57 1027 0x020226e10bf5008202022bb70ab400820202348108b20082020237ad07d9008202023de806d2008202024d9c04da0082020251e404b2008202020202020202020202020202020202020202020202020202020202020203fe02b70082020203b402ab00820202039f02a700820202038c02a60082020202f202a30082020202df029e0082020202c8029d0082020202af029600820202029f0293008202020291028f00820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002023f01bd008202024a01ba008202024e01b8008202025501b5008202026801aa008202026a01a8008202026f01a4008202027101a30082020274019d008200000000000000000000000000000000000000000000000000000000000002020600020240e406ae0082020243f505fa0082020248a705a60082020201f60296008202020300020201ff02920082020203000202020202020202020202020202020202020202020202020202020202020387029c0082020202da02930082020202cd02900082020202c1028e0082020202af028c0082020202a30288008202020293028700820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002025601ae008202025c01aa008202026b01a1008202026d019e0082020270019b008202026f019a0082000000000000000000000000000000000000000002020600020202020600020267019800820202690196008202026f019300820000000000000000000000000202060002020202020202020202020202020202020202020202020202020202029e01eb00820202028501ea0082020201e501e200820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202020202020202020202020202020202020202020201e201d00082020201da01cf0082000000000000000000000000000000000000000000000000000000000202020202020202020201e601d10082020201d601cb0082020201cf01ca0082000000000000000000000000000000000000000000000000020202020202020201db01cc0082020201cb01c6008200000000000000000000000000000000000002020202020200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000088000 (by decide) ⟨48, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b10 (w : C1) (x : C2) (y : C3) (z : C4) : CB ⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨37,1,true⟩,⟨67,1,true⟩,⟨71,2,true⟩],181,4⟩ :=
  MK (.nil) 45 971 0x020206e503df0082020206f003dc0082020206f303d70082020206ea03d500820202078703c70082020206de03b10082020206c703aa0082020206b203a700820202069003a00082020205f603970082020205d103940082020205a4038700820202058603800082020204e902fa0082020204ce02f40082020204ab02f200820202048502ed0082020203f202e90082020203d002e800820202039c02e00082020202fd02d70082020202f402d40082020202ec02d30082020202d602d10082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202020202000202078b03c800820202078a03c50082020206e603a90082020206a80394008202020693038d0082020205ff038a0082020205df03850082020205c602fd0082020205a402fa0082020204fa02ef0082020204bb02e900820202048802e30082020203eb02de0082020203d302dc0082020203b802d70082020203a902d400820202039102d30082020202e902cc0082020202d102c40082020202ca02c200820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020202020205e302f30082020205d002ed0082020205be02eb0082020205a002e600820202058302df0082020204ba02dd0082020203f102d30082020203c802ce0082020203a702c900820202039402c500820202038302c30082020202f002bf0082020202e602bd0082020202d502bb0082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020205a902dd00820202059802db0082020204d802d60082020204a902d00082020203f202ce0082020203ba02c500820202039902c00082020202fe02bc0082020202ee02b80082020202e002b70082020202d102b30082020202c802b00082020202ba02af0082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020202020202020202038102b50082020202e802b00082020202d302ac0082020202c602a80082020202bb02a70082020202af02a40082020202a802a200820000000000000000000000000000000000000000000000000000020202020202000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007c800 (by decide) ⟨90, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b11 (w : C1) (x : C2) (y : C3) (z : C4) : CB ⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨37,1,true⟩,⟨67,1,true⟩,⟨71,2,true⟩],151,4⟩ :=
  MK (.cons (b10 w x y z) (.nil)) 69 1211 0x020204a504c20082020204d104b70082020204f404b00082020205a104a70082020205b9049d0082020205c3049a0082020205ea048c00820202068004890082020205fd048400820202068c04810082020206a803f30082020206a103e50082020206b403e10082020206b903df0082020206c303da0082020206c003d40082020206b903d30082020206ab03c900820202068603c40082020205e303bf0082020205cd03ba0082020205b903b80082020205a003b300820202059203b00082020204f703af0082020204c503a70082020204a4039d008202020499039b00820202048f03990082020203f203970082020203d5038e0082020203bf038b0082020203b003850082020203a8038400820202039d038200820202038d02fe0082020202fe02fa0082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202058404ac0082020205ae04a60082020205c7049c0082020205f104930082020205f5049000820202069c048200820202069403ff0082020206a603fa0082020206ad03f70082020206ae03e90082020206c703dc0082020206cb03d70082020206d703d50082020206c803d10082020206c703cb0082020206c003ca00820202068c03c00082020205e803bb0082020205c703b60082020205b203b100820202059e03af00820202058603ab0082020204f903a80082020204df03a60082020204af039d00820202048f0390008202020485038d0082020203fb038b0082020203df03880082020203b902fe00820202039f02fa00820202038e02f400820202038702f30082020202fb02f1008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020205d4049b0082020205ef049200820202068c048900820202069a04860082020206ba03f80082020206b203f60082020206c803f10082020206bf03ee0082020206d603e00082020206e203d30082020206d203cf0082020206cb03cd0082020206e603c90082020206c903c30082020206a103c10082020205ef03b80082020205cd03b30082020205ad03ab00820202059903a300820202058503a10082020204ee039a0082020204e103960082020204c8039400820202049b038a0082020203ef02fe0082020203e002fb0082020203d302fa0082020203b002f700820202039002ee0082020202fb02ea0082020202ed02e5008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020202020002020202020002020000000000000000000000000000000000000000000009b800 (by decide) ⟨75, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b12 (w : C1) (x : C2) (y : C3) (z : C4) : CB ⟨(P3 2 false [⟨67,1,false⟩,⟨71,2,true⟩]),127,4⟩ :=
  MK (.cons (b11 w x y z) (.nil)) 81 1301 0x02021b0587008202023f05820082020201a004f60082020201f304ea0082020202a304e30082020202e404d800820202039704ce0082020203a804cb0082020203f204bb0082020203ff04b800820202049404b300820202049d04b00082020204cf04a00082020204fb04910082020204fc048c008202020588048a00820202058d048500820202059d03ff0082020205a203fd0082020205a303f20082020205b503ed0082020205a903e70082020205ba03e10082020205b503e00082020205c403da0082020205c303d70082020205c303d50082020205b303cd00820202058b03c30082020204ff03c00082020204f303be0082020204d103bc0082020204ad03b200820202049403ae00820202048103a80082020203f903a70082020203eb03a40082020203d803a10082020203c6039c0082020203b803990082020203ac03960082020203a1039400820202039203900082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020202020002020202020002020202000000000000000000000000000000000202020202020202020202c101ec0082020201c301b000820202218b02b0008200000000020202c801e80082020201b501ac008202020aec02a5008200000000020202b401e400820202078d029b00820000020202020202020201f301d80082020203970285008200000202020201dd01d10082020202d201f9008200000202020202a201f50082020201fb01ec0082020201e801e6008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020202020202020202020202020202020202020202020202020202ab01ef00820202028f01ee0082020201ed01e600820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020202020202020202020202020202020202020202020202029001e60082020201f901e50082000000000000000000000000000000000000000000000000000000000000000000000000000000000000020202020202029401d50082020203fd01f8008200000202028301d10082020203ab01f100820000020202020202020201cc01c600820202028e01e000820000020201f801d90082020201ee01d80082020201e601d600820000000000000000000000000000000000000000000000000000000000000000020201f901cd00820202038201ea00820000020202020202020201c401c20082020201fd01da00820000020201e901d30082020201e101d20082020201d901d0008200000000000000000000000000000000000000000000000000000000020202020202020201ef01d50082020201dd01ce0082020201d601cd0082000000000000000000000000000000000000000002020202020201e701d10082020201d601cb0082020201cf01ca008200000000000000000000000000000000020201ef01ce0082020201dd01cd0082020201cd01c70082000000000000000000000202000000000000000000000000000000000000000000000000000000000000000000000000000000000a9200 (by decide) ⟨63, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b13 (w : C1) (x : C2) (y : C3) (z : C4) : CB ⟨(P3 2 false [⟨67,1,false⟩,⟨71,2,true⟩]),103,4⟩ :=
  MK (.cons (b12 w x y z) (.nil)) 76 1080 0x0202020239c207c9008202020200020202023d9f06ff0082020202000202020242e8068e00820202020002024b04dc00820202019d04cb0082020201b504c60082020201c104c30082020201d704be0082020201f304b70082020201fc04b50082020202a304a90082020202b904a30082020202cc049d0082020202db04970082020202dd04950082020202f0048f0082020202f7048b0082020202f9048900820202038d04800082020203a103f40082020203a403f10082020203a803f00082020203ad03ec0082020203bc03e20082020203bf03de0082020203c603d70082020203c303d50082020203c503d30082020203c903cf0082020203c903ca0082020203d003c60082020203cd03c20082020203d003c00082020203c903bd0082020203cd03b80082020203d303b60082020203bf03b20082020203b203ac008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020242e404b800820202520196008202020700020202020202020202910287008202025e8903a40082000000000202029b0281008202025ff7038f0082000000000202029d01fd0082020260a302fd008200000000020202020202020202a201f0008202020ca502d50082000002020202029001e80082020206f002c30082000002020202020203ce02ad00820202039002a20082020202fe029f0082020202ef029d0082020202d8029a0082020202c802960082020202b4029500820202029d028f00820202028f028b0082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002024e01b2008202025601af008202026701a5008202026801a3008202026e019f008202026d019e008200000000000000000000000000000000000000000202060002025701ac008202026501a2008202026a01a0008202026c019c008202026b019b00820000000000000000000000000000000000000202060002020202020002020200020268019d008202020600020269019a00820202060002020202020202020202020202020202020202020202020202020202020202cc028b0082020202ab02820082020202a1028000820202029701fe00820202028a01fc00820202028001f90082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008b500 (by decide) ⟨51, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b14 (w : C1) (x : C2) (y : C3) (z : C4) : CB ⟨(P3 2 false [⟨67,1,false⟩,⟨71,2,true⟩]),97,4⟩ :=
  MK (.cons (b13 w x y z) (.nil)) 73 1094 0x02021cfe0fd90082020222880e880082020202022bc60ad0008202020200020202022fd109c300820202020002020202368707fb00820202020002021404d0008202023804c8008202024304c6008202027604ba00820202018f04b40082020201a904ad0082020201bd04a70082020201c504a50082020201d8049f0082020201e3049b0082020201ea04990082020201ff04900082020202a004840082020202a704800082020202a803ff0082020202b203fb0082020202c503f10082020202cc03ec0082020202d703e50082020202d803e40082020202dd03e10082020202e203dd0082020202e703d80082020202eb03d40082020202ee03d00082020202f003ce0082020202f003ca0082020202f003c60082020202f703c30082020202f003bf0082020202f503b90082020202fc03b80082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202489c05ab008202024cd204f7008202024fa404bb008202020202020201f8028f0082020257ba03df0082000000000202028402890082020259a703c4008200000000020202860284008202022af003ae0082000000000202020202020202029001f7008202025c8802fc0082000000000202020202020202020201ea01e50082020204fd02cb008200000202048e02be0082020203ef02ba0082020203d502b80082020203b002b400820202039702af0082020202f902ae0082020202d702a60082020202c302a20082020202b2029f0082020202a8029b00820202029f029a0082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020202022cf20aa80082020202000202020234e608ab00820202020002020202398e07d2008202020200020202023ee106cd0082020202000202020202000202020002024eb304d8008202026401ac00820202060002026b01a90082020206000202020202027301a10082020206000202020202020202020202020202020202020202020203fa02b60082020203b102aa00820202039d02a700820202038a02a50082020202f002a20082020202de029e0082020202c7029c0082020202ad029600820202029e0292008202020290028f0082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c300 (by decide) ⟨48, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b15 (w : C1) (x : C2) (y : C3) (z : C4) : CB ⟨(P3 2 false [⟨67,1,false⟩]),71,5⟩ :=
  MK (.cons (b8 w x y z) (.cons (b9 w x y z) (.cons (b14 w x y z) (.nil)))) 77 1609 0x02020301e7008202021b01e0008202021f01de008202022901da008202023201d6008202023701d3008202023e01d0008202024401cc008202024501cb008202024d01c60082000000000000000000000000000000000000000000000000000000000000000000000000020202000202060002021601e0008202022101dc008202022f01d7008202023201d6008202024301cf008202024601cd008202024d01c9008202025401c6008202025701c3008202025c01c0008202026001bd00820000000000000000000000000000000000000000000000000000000000000000000000000000000000000202020002020600020207fc1085008202020202020002020200020223b50cf500820202298b0ae500820202309c08e30082020231bb08a50082020239f506ce008202023c9d06b0008202023fc205e40082020241e105a90082020243a5058900820202468404e00082020246f504be0082020248ce04b4008202024a85048a008202024afe0483008202020202020202020202020202020d9103a3008202020acd039a0082020208ac03970082020206c6038a0082020205d8038300820202058602fc0082020204db02f60082020204b602f400820202048f02ef0082020203fb02ec0082020203d802ea0082020203a202e200820202038202d90082020202f902d60082020202f102d50082020202da02d3008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020301dd008202021301d8008202021b01d6008202022801d3008202024801c7008202024f01c4008202025901bf008202025a01be008202026501b7008202026301b6008202026701b3008202026e01af00820000000000000000000000000000000000000000000000000000000000000000000000000000000000000202060000000000000000000000000000000000020205000202050002020000000002020202020200000202000002020202020202020602850082020213028100820202170280008202022701f9008202022a01f7008202022f01f5008202023201f4008202023f01ed008202024901e600820000000000000000000000000000000000000000000000000000000000000000020202020202020202022f01fc008202023c01f7008202024301f4008202024c01f0008202025401ec008202025601ea008202025f01e4008202026201e3008202026601e1008202026701e000820000000000000000000000000000000000000000000000000000000000000000000002024801f2008202024e01ef008202025701eb008202025e01e7008202026101e6008202026801e0008202026b01df008202026e01dc008202026f01db008200000000000000000000000000000000000000000000000000000000000002025901eb008202026001e7008202026601e3008202026801e2008202026f01dc008202027101db008202027501d800820000000000000000000000000000000000000000000000000202020202020202018001d000820202018101cf008200000000000002020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202020002020202060002020801e0008202021701dc008202023d01cf008202024501cc008202024f01c8008202025101c6008202025f01bf008202026001be008202026301ba008202026901b7008202026901b50082000000000000000000000000000000000000000000000000000000000000000000000000000000000202060002020c01d9008202021501d7008202022401d3008202022a01d1008202023601cd008202025401c1008202025a01be008202026101ba008202026101b9008202026c01b2008202026a01b1008202026f01ae008202027301ab0082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202060000000000000000000000000000000202020002020500020205000000000000000cc600 (by decide) ⟨35, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b16 (w : C1) (x : C2) (y : C3) (z : C4) : CB ⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨37,1,true⟩,⟨59,2,true⟩],131,5⟩ :=
  MK (.nil) 29 1005 0x020202020202020201dd01df0082020201e101db0082020201e901d80082020201ea01d40082020201e201d10082020201e001cf0082020201d201ca0082020201cb01c9008200000000000000000000000000000000000000000000000000000000020201e801d60082020201e901d40082020201e101d00082020201e601cd0082020201d701cb0082020201ca01c6008200000000000000000000000000000000000000000000020201ed01d00082020201e701cc0082020201dd01c90082020201cf01c80082000000000000000000000000000002020202000000000000000000000000000000000000000000000000000000000202020002020202020201df01da0082020201ee01d60082020201e801d30082020201ef01d00082020201e401cc0082020201d601cb0082020201c901c600820000000000000000000000000000000000000000000000000000020201e501d20082020201ee01cf0082020201e601cc0082020201dc01c80082020201ce01c70082000000000000000000000000000000000000020201ed01cb0082020201dd01c80082020201d301c40082020201c601c300820000000000000000000000000000020202020000000000000000000000000000000000000000000000000202020002020202020201ed01c8008202020200020202020202020202e201f90082020202bc01f00082020202ad01ee00820202029f01ec00820202028601ea0082020201e601e3008200000000000000000000000000000000000000000000000000000000000000000000020202020202020202c701f20082020202a601e900820202029901e800820202028d01e50082020201f701e400820000000000000000000000000000000000000000000000000000020201c401bc0082000000000202020002020202020201fa01da0082020201f001d90082020201e801d60082000000000000000000000202020201d701cf0082000000000000000000000000000000000000000000000000000000000000000002020202020202d201ec0082020202ae01ea00820202029201e300820202028701e10082020201fc01df0082020201e901de00820000000000000000000000000000000000000000000000000000020201bc01b80082000000000202020002020202020201eb01d40082020201e201d30082020201db01d1008200000000000000000000020200000000000000000000000000000000000000000000020201b501b50082000000000202020002020202020201df01cf0082020201d701ce008200000000000002020000000000000000000000000000000000000202020202020000000000000000000000000000000000000000000000000000000000000000000007ea00 (by decide) ⟨65, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b17 (w : C1) (x : C2) (y : C3) (z : C4) : CB ⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨37,1,true⟩,⟨59,2,true⟩,⟨127,1,true⟩],131,4⟩ :=
  MK (.nil) 38 969 0x020201a702840082020201ad02820082020201ba01f90082020201c001f80082020201c801f30082020201cc01ee0082020201d101eb0082020201d401e70082020201d701e30082020201d501e20082020201d801dc0082020201d601db0082020201d101d90082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020200020201b601fc0082020201c901f40082020201c701f20082020201d001ed0082020201d701e90082020201d201e60082020201da01e20082020201dc01de0082020201da01dd0082020201da01d70082020201d801d60082020201e001d40082000000000000000000000000000000000000000000000000000000000000000000000000000000000202020002020202020201e001e2008202020200020201dc01de008202020200020202020202020201e701d30082020202000202020201d201cc008202020200020203f8029e0082020203af029c0082020202de02910082020202b902880082020202ae02850082020202a40284008202020295028100820202028b01fe00820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020201df01da008202020200020202020202020201de01cf0082020202000202020201ca01c8008202020200020203bf029400820202038502920082020202c102880082020202a201ff00820202029901fd00820202029001fb00820202028301f90082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020202020202020201d601cb0082020202000202020203b0028f008202020395028b0082020202e402890082020202ab028000820202029001f800820202028801f500820202028001f40082020201f501f200820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020201e901cd0082020201df01c90082020201d101c800820000000000000000000002020200020201d701c60082020201c901c50082000000000000020202000202020202ea01fc0082020202d601fa0082020202c501f70082020202a501f60082020201fd01ed0082020201e901e6008200000000000000000000000000000000000000000202020202a501ed00820202028a01ec0082020201e901e400820000000000000000000002020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007c600 (by decide) ⟨65, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b18 (w : C1) (x : C2) (y : C3) (z : C4) : CB ⟨(P3 2 false [⟨59,2,true⟩]),107,5⟩ :=
  MK (.cons (b16 w x y z) (.cons (b17 w x y z) (.nil))) 37 946 0x02020202019c0199008202020197019700820202019b019400820000000000000000000000000202000000000000000000000202050002020202018d018c00820000000000000000000000000202050002024e029e00820202640298008202026a0296008202020184028c00820202018b028b00820202019402850082020201a002810082020201a401fd0082020201ac01f90082020201b101f50082020201b201f30082020201b601ed0082020201b401ec0082020201b901e90082020201bf01e80082020201c001e200820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202020202020202020201c301f00082020201cb01eb0082020201cc01e80082020201ce01e40082020201d201e10082020201d501df0082020201d301d90082020201d001d80082020201d801d600820000000000000000000000000000000000000000000000000000000000000000020201ce01e70082020201ce01e40082020201d601e00082020201d801dc0082020201d601db0082020201d601d50082020201d401d40082020201cf01d2008200000000000000000000000000000000000000000000000000000000020201d501e00082020201d701dc0082020201d001d80082020201da01d70082020201dd01d10082020201da01d00082020201d401ce0082000000000000000000000000000000000000000000000000020202020202020201cb01c7008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020202020202020202020202020202020202020202020000000000000000000000000000000000000000000000000000000000000000000000000000020202020202020202020202020202020000000000000000000000000000000002020202000000000000000002020000000000000000000000000000000000000000000000000000000000000000020202000000000000000202020202020202020202020202020200000000000000000000000000000000000000000000000000000000020202020202020202020202000000000000000000000000000000000000000002020202020201bc01af00820000020201b001ab00820000000000000000000000000000000000000000000000000000020202020202020200000000000000000000000000000000020202020202000000000000000000000000020200000000000000000000000000000000000000000000000007af00 (by decide) ⟨53, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b19 (w : C1) (x : C2) (y : C3) (z : C4) : CB ⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨37,1,true⟩,⟨59,2,true⟩,⟨103,1,true⟩],157,4⟩ :=
  MK (.nil) 42 979 0x020201af01f2008202020200020202020202020201c101e50082020202000202020201c301de008202020200020202020202068602db0082020204e802cc0082020204be02c800820202049b02c60082020203eb02c20082020203cb02bc0082020203a502bb0082020202fc02b30082020202e302af0082020202cf02ab0082020202c302a70082020202b802a60082020202ac02a2008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020202020202020201c401e10082020202000202020201c601da0082020202000202020207f502de00820202059002cd00820202049a02c00082020203fa02bc0082020203df02ba0082020203b902b600820202039f02b10082020202ff02b00082020202dd02a80082020202c802a40082020202b602a00082020202ac029d0082020202a3029c00820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020201c301e40082020201c601e00082020201c401de0082020201cb01d90082020201cb01d70082020201ca01d50082000000000000000000000000000000000000000002020200020201c901dc0082020201cc01db0082020201ca01d50082020201c701d40082020201cf01d20082000000000000000000000000000000000202020002020202020201ca01cf0082020202000202069b02bf0082020204f402bc0082020203d502af00820202039602a400820202038302a00082020202f3029f0082020202dc029c0082020202cb02970082020202b702960082020202a00290008202020292028c00820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020201cd01c90082000002020200020204f102ae00820202048502ac00820202039402a00082020202e402960082020202d602930082020202c902910082020202b7028f0082020202aa028b0082020202990289008200000000000000000000000000000000000000000000000000000000000002020202020202b402860082020202a902830082020202a0028200820202029101ff00820202028701fc00820000000000000000000000000000000000000202029501fb00820202028c01fa00820202028001f7008200000000000000000000020202020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007d000 (by decide) ⟨78, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b20 (w : C1) (x : C2) (y : C3) (z : C4) : CB ⟨(P3 3 false [⟨59,2,true⟩,⟨103,1,false⟩]),127,4⟩ :=
  MK (.cons (b19 w x y z) (.nil)) 64 1006 0x020204ee059d0082020205d8058f008202020683058a00820202078c04f400820202079e04f00082020207d904e400820202088c04d80082020208a404d10082020208c104c70082020208dd04bd0082020208d104ba0082020208f40491008202020982048a00820202098503fc00820202099503f500820202098a03d40082020201a901e6008202020200020208e703b20082020208ca03af00820202089c03a80082020207f9039e0082020207c9039c0082020206ec038e0082020205f4038700820202059d03800082020204ee02fa0082020204c802f800820202049e02f300820202048902ef0082020203e402ed0082020203ab02e600820202038a02dc00820202038102d90082020202f802d80082020202e102d6008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002023802a10082020240029e008202025f0295008202026502930082020272028e008202027f0289008202020187028500820202018f028100820202019701fc00820202019901fb0082020201a201f40082020201a401f30082020201a601f10082020201a401ef0082020201ad01e9008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202020002025602980082020273028f0082020279028d00820202018402880082020201900283008202020197028000820202019e01fb0082020201a201f70082020201a301f60082020201ab01ef0082020201aa01ee0082020201b101eb0082020201b101ea0082020201b701e30082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202020002020202020209c504820082020209b503e50082020202020202020201b901ea0082020202000202020201bd01e300820202020002020202020207c102eb0082020205d802db00820202059f02d60082020204f002d40082020204b002d000820202048702ca0082020203d602c80082020203a402bf00820202038602ba0082020202ed02b60082020202df02b20082020202d202b10082020202c402ad0082020202bc02ab0082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007eb00 (by decide) ⟨63, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b21 (w : C1) (x : C2) (y : C3) (z : C4) : CB ⟨(P3 2 false [⟨59,2,true⟩,⟨101,1,false⟩]),107,4⟩ :=
  MK (.nil) 39 919 0x0202018801af00820202018b01ac00820202019601a200820202019701a000820202019a019c008202020197019b00820000000000000000000000000000000000000000020206000202020206000202020201a001a2008202020500020201a101a00082020205000202020201a0019b0082000002020500000000000000000000000000000002021602a8008202021e02a60082020243029c0082020248029a008202025902940082020267028f008202026f028c008202027902870082020201800283008202020184028200820202019001fb00820202018f01f900820202019401f700820202019701f600820202019d01ef0082020201a101e80082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020202020202020202019801fe0082020201a201f90082020201a701f60082020201ac01f20082020201b301ee0082020201b401ec0082020201ba01e60082020201b901e50082020201bc01e20082020201bb01e1008200000000000000000000000000000000000000000000000000000000000000000000020201aa01f40082020201ae01f10082020201b601ed0082020201b801e90082020201b601e80082020201c001e20082020201be01e00082020201bf01de0082020201c101dd0082000000000000000000000000000000000000000000000000000000000000020201b501ed0082020201b701e90082020201c001e50082020201bf01e30082020201c201dd0082020201c001dc0082020201c501da0082000000000000000000000000000000000000000000000000020202020202020201c401d20082020201c201d10082020201c901cf00820000000000000000000002020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020202000202020202020202020202020202020202020202020202020202000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020196019100820000000002020500020202020202020202020202020202020202000000000000000000000000000000000000000000000202020202020202000000000000000000000000000000000202020202020000000000000000000000000202000000000000000000000000000000000000000000000000000000000000000000000000000000000000079400 (by decide) ⟨53, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b22 (w : C1) (x : C2) (y : C3) (z : C4) : CB ⟨(P3 2 false [⟨59,2,true⟩]),101,5⟩ :=
  MK (.cons (b18 w x y z) (.cons (b20 w x y z) (.cons (b21 w x y z) (.nil)))) 41 1174 0x02020202018701b90082020205000202020002020202018c01b70082020205000202020002020202019001b40082020205000202020002020b029f0082020210029e008202022502960082020229029500820202300292008202023302910082020244028900820202510282008202025501ff008202025701fe008202025a01fc008202025e01f9008200000000000000000000000000000000000000000000000000000000000000000000000000000000000002020200020202000202019601aa0082020205000202019b01a700820202050002020202020202020202020202020202020202020202020202020202020201ed01e6008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202018d01ad00820202019201aa00820202019901a1008202020198019e00820202019d019b00820202019c019900820000000000000000000000000000000000000000020206000202019101a7008202020197019e008202020198019b0082020201990198008202020197019700820000000000000000000000000000000000000202060002020502aa008202020d02a8008202022102a20082020233029d008202023d0299008202024b0294008202025602900082020259028e00820202680287008202026c02860082020270028300820202720282008202027d01fa00820202018601f400820202018601f100820202018901f00082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020202000202020002020192019800820202060002020195019600820202060002020202020202020202020202020202020202020202020202020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202020202020202020202ce01e600820202039301e200820000020202b501e10082020202d101dc00820000020202a301dd0082020202ab01d700820000020202020202020201e501d20082020201d501ca008200000202020201d001cb00820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020202020202020202020202020202020202020202020200000000000000000000000000000000000000000000000000000000000000000000000000000000020202020202020202020202020202020202020200000000000000000000000000000000000000000000000000000000000000000000020202020202028401cf0082020201ee01c200820000020201f401cb0082020201da01bd008200000202020202020000000000000000000000000000000000000000020201eb01c60082020201cf01b900820000020202020202000000000000000000000000000000000202020200000000000000000202000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000099300 (by decide) ⟨50, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b23 (w : C1) (x : C2) (y : C3) (z : C4) : CB ⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨37,1,true⟩,⟨59,2,true⟩,⟨97,1,true⟩],157,4⟩ :=
  MK (.nil) 45 1013 0x020208fc049100820202099503fd00820202098703e400820202020201a801ec0082020202000202020202020202020208ae03830082020207cb02f10082020206e802eb00820202069a02e90082020205b602e40082020204f702dd0082020204b102db0082020203ea02d20082020203c202cc0082020203a202c800820202038f02c30082020202ff02c20082020202ec02be0082020202e302bb0082020202d102ba008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020209b503e0008202020202020201ae01e800820202020002020202020202020202088602f200820202069802e10082020205d502dd00820202059e02da0082020204d502d60082020204a602d00082020203f002ce0082020203b802c500820202039702c00082020202fd02bc0082020202ed02b70082020202df02b60082020202d002b20082020202c802b00082020202b902af0082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020201af01ea0082020201b401e60082020201b201e50082020201b801df0082020201ba01de0082020201bb01dc0082020201bd01db00820000000000000000000000000000000000000000000002020200020201b801e20082020201ba01e10082020201be01db0082020201bc01da0082020201c001d8008200000000000000000000000000000000020202000202020202020202020207e902dd00820202058b02cd00820202049702bf0082020203f702bb0082020203dc02b90082020203b602b600820202039d02b10082020202fd02af0082020202db02a80082020202c702a40082020202b502a00082020202ab029d0082020202a2029b0082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020201c001d00082020201bc01cd008200000000000002020200020202020202020202f9029c0082020202e902990082020202db02970082020202c602940082020202b802900082020202a6028f00820202029102890082000000000000000000000000000000000000000000000000020202cb028f0082020202bf028e0082020202ad028b0082020202a102870082020202910286008200000000000000000000000000000000020202020202000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007f200 (by decide) ⟨78, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b24 (w : C1) (x : C2) (y : C3) (z : C4) : CB ⟨(P3 3 false [⟨59,2,true⟩,⟨97,1,false⟩]),127,4⟩ :=
  MK (.cons (b23 w x y z) (.nil)) 71 1091 0x020202fc05b200820202048205a30082020204a9059e0082020205c705870082020205e405830082020206ae04f60082020206e504ea0082020206f904e30082020207b504d80082020207d904ce0082020207df04cb00820202088404bb00820202088d04b800820202088504b30082020207fa04b00082020208a904a00082020208be03fd0082020208c403f30082020208ba03ee0082020208a803e50082020208b803d900820202088503d50082020207c403c300820202079803ba0082020206ef03b20082020206d503aa0082020206bd03a700820202069f03a00082020205f2039c0082020205a8039a0082020204bc039000820202048203840082020203f303810082020203e402ff0082020203be02fc00820202039c02f300820202038602ef0082020202f702ea0082020202f002e90082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020702a9008202021002a70082020236029d008202023c029b008202024d0296008202025b02910082020264028d008202026e028900820202770284008202027b028300820202018701fc00820202018801fb00820202018b01f800820202018c01f700820202019601f000820202019b01e900820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202020002022b02a1008202024d02970082020253029500820202620290008202026e028b00820202750287008202020180028300820202018601fe00820202018a01fd00820202019301f600820202019601f500820202019801f300820202019b01f10082020201a201ea0082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202020002020202020208be04c20082020208ee04b60082020208eb04a0008202020999048300820202098d03ea00820202098003e300820202020202020202020208d8039600820202088a03830082020207ef02fd0082020207d502fa0082020206c802f50082020205ef02ed00820202058d02eb0082020204af02e10082020203fc02db0082020203d302d60082020203bc02d10082020203a702cf00820202039102cb00820202038502c80082020202f002c70082020202cf02c00082020202ba02b9008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c000 (by decide) ⟨63, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b25 (w : C1) (x : C2) (y : C3) (z : C4) : CB ⟨(P3 2 false [⟨59,2,true⟩,⟨97,1,false⟩]),103,4⟩ :=
  MK (.cons (b24 w x y z) (.nil)) 93 1678 0x020202027901b800820202070002020200020202027a01b400820202070002020200020202027701ae0082020207000202020002027405bc0082020201dd05af00820202029b05a60082020202ec059b0082020203b0058f0082020203c8058c0082020204a404fa0082020204b004f70082020204cf04f10082020204d904ee0082020205a004dc0082020205ce04cb0082020205e304c60082020205ea04c30082020205ee04be0082020205fe04b700820202068a04b500820202069e04a90082020206a004a30082020206ac049d0082020206b104970082020206b004950082020206b6048f0082020206b9048b0082020206b304890082020206ba04800082020206a303f500820202069403f100820202068503f00082020205db03ed0082020205b003e200820202059003de0082020204f903d70082020204ef03d50082020204dd03d30082020204c603cf0082020204b003ca00820202049e03c600820202049003c300820202048303c00082020203f003bd0082020203e203b80082020203d303b60082020203bf03b20082020203b303ac00820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020202e7029e008202027aa803820082000000000202750196008202020700020202020202020202ff02870082020201a001a20082020272b602b80082000000000000020202fd0282008202020e9102ac00820000020202fd01fd0082020208b102a200820000020202020202020202ac01f00082020203b5028a0082000002020202020202020202028601f10082020201f101ea0082020201ea01e800820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202018301b200820202018901af00820202018e01a500820202019301a3008202020196019f008202020198019e00820000000000000000000000000000000000000000020206000202018401ac00820202019201a200820202019201a0008202020194019c008202020192019b00820000000000000000000000000000000000000202060002020302a5008202020f02a2008202021f029d008202022d0298008202023102970082020244028f0082020247028e008202024d028b0082020250028a008202025e0282008202026801fb008202026c01f9008202026d01f8008202026f01f6008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020200020202000202018c019d00820202060002020190019a0082020206000202020202020202020202020202020202020202020202020202020200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202020202020202020202e201ed00820202049201f300820000020202c801e80082020203a601ec00820000020202b501e40082020202ec01e500820000020202020202020201f301d80082020201f401d6008200000202020202020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202020202020202020202020202020202020202020202020000000000000000000000000000000000000000000000000000000000000000000000000000000002020202020202020202020202020202020202020202000000000000000000000000000000000000000000000000000000000000000000000000020202020202029401d500820202029501ce008200000202028301d10082020201fa01c900820000020202020202020201cc01c60082000000000000000000000000000000000000000000000000020201f901cd0082020201ec01c400820000020202020202020201c401c200820000000000000000000000000000000000000000020202020202000000000000000000000000020202020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d8b00 (by decide) ⟨51, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b26 (w : C1) (x : C2) (y : C3) (z : C4) : CB ⟨(P3 2 false [⟨59,2,true⟩]),89,5⟩ :=
  MK (.cons (b22 w x y z) (.cons (b25 w x y z) (.nil))) 48 969 0x02024a01df008202025201dd008202025f01d8008202026501d6008202027101d300820202018a01c700820202018d01c400820202019101bf00820202019601be00820202019601b800820202019c01b600820202019f01b30082020201a001af0082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002026101d8008202026d01d4008202027401d2008202027d01ce00820202019201c300820202019901c000820202019c01bc00820202019a01ba0082020201a301b40082020201a401b300820202019f01af0082020201a401ac00820000000000000000000000000000000000000000000000000000000000000000000000000000000002027301d2008202027a01d000820202018301cc00820202019301c100820202019c01be00820202019901ba0082020201a001b80082020201a501b20082020201a201b10082020201a701ae008200000000000000000000000000000000000000000000000000000000000000000000020202020202019f01b80082020201ab01b50082020201ac01b10082020201ac01b00082020201b001aa0082020201ae01a90082020201a701a60082000000000000000000000000000000000000000000000000020201b201ab0082020201b101a70082020201b501a60082020201a901a000820000000000000000000000000000020201b501a50082020201b201a40082020201a4019e008200000000000000000000020201aa01a000820202019d019a0082000000000000000000000000000000000000000000000000000000000000000000000000000002020500020202025dd204f8008202020200020202027b01bf00820202060002020200020202027e01bd0082020206000202020002020202018501ba00820202060002020200020204029a00820202080299008202021c0291008202022d0289008202023102870082020233028600820202370284008202023d0280008202023f01ff0082000000000000000000000000000000000000000000000000000000000000000002020200020202000202019001af0082020206000202019601ac0082020206000202019401a9008202020600020202020202019d01a100820202060002020202020202020202020202020202020202020202029401f70082020201fd01ef0082020201f501ed0082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007c600 (by decide) ⟨44, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b27 (w : C1) (x : C2) (y : C3) (z : C4) : CB ⟨(P3 2 false [⟨59,2,true⟩,⟨83,1,false⟩]),127,4⟩ :=
  MK (.nil) 38 1017 0x02020d02940082020211029300820202190290008202021c028f008202022e0287008202023c0280008202024001fe008202024101fd008202024401fa008202024a01f7008200000000000000000000000000000000000000000000000000000000000000000000000002020202020202020202170298008202022702920082020231028f008202023d028a00820202490286008202024c0285008202025b01fe008202025d01fc008202026201fa008202026401f8008202026f01f1008202027701eb008202027801e9008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020238028d0082020240028a008202024d028500820202560281008202025901ff008202026601f9008202026701f7008202026d01f5008202026d01f4008202027801ed008202027d01e60082000000000000000000000000000000000000000000000000000000000000000000000000000002024e028500820202590280008202026201fc008202026501fb008202026d01f4008202027301f3008202027601f0008202027601ef00820202018001e800820000000000000000000000000000000000000000000000000000000000000202020202020202018601e800820202018701e600820202018801e400820202018b01e3008200000000000000000000000002020202019201dd00820202019101dc0082000000000000020200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202020002020200020201af01b7008202020500020202020202020201b801ab008202020500020201ab01a8008202020500020202020202020202020202020202020202020201ff01ee0082020201eb01e7008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020201b301b10082020201b701af0082020201b501a90082020201b301a8008200000000000000000000000002020500020201ba01ab0082020201b401a60082020201ab01a500820000000000000000020205000202020202020202020202020202020202020202020201e901d7008200000000000000000000000000000000000000000000000000000000000000000202020202020202020202020202020201dc01d10082000000000000000000000000000000000000000000000000000000000202020202020202020202020000000000000000000000000000000000000000020202020202020201c601c400820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007f600 (by decide) ⟨63, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b28 (w : C1) (x : C2) (y : C3) (z : C4) : CB ⟨(P3 2 false [⟨59,2,true⟩,⟨83,1,false⟩]),97,4⟩ :=
  MK (.cons (b27 w x y z) (.nil)) 61 1068 0x02021f9810fc0082020225ad0eff00820202020230ae0b930082020202000202020235a009f9008202020200020202023cee08a000820202020000000202020002020200020252fe05bb0082020255e6058500820202018801cd0082020205000202018601cc00820202050002020202019301c30082020205000202019801c00082020205000202019b01bc008202020500020202020202020202020202020202020202020202020202020203bd02b70082020203a302b200820202038302b10082020202e002a90082020202cb02a50082020202b902a10082020202ae029e0082020202a5029d008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020202329a0ae7008202020200020202023bfa08d40082020202000202020240b307f400820202020002020202488306e700820202020002020202018301d10082020205000202018901ce0082020205000202019401c90082020205000202019601c800820202050002020202019f01c00082020205000202019d01bc008202020500020201a001b800820202019c01b60082000000000000000002020500000000000000000000000000000000000000000000000000000000000000000000000000000002020202418d07ea0082020202000202020245b6079b008202020200020202024be806a4008202020200000002020200020202000202018a01cf0082020205000202019101cc0082020205000202019501c70082020205000202019a01c60082020205000202020201a001be008202020500020201a301ba008202020500020201a601b700820202050002020202020202020202020202020202020202020202020202f802a00082020202e0029d0082020202cf02990082020202ba02970082020202a30291008202020294028e0082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002025801c1008202026101bd008202027601b3008202027701b0008202027e01ac008202027f01ab00820202018001a5008202027e01a400820000000000000000000000000000000000000000000000000000020206000202020206000202020201a001c5008202020500020201a501c2008202020500020201aa01be00820202050002020202020201aa01b50082020201af01b20082020201ae01ae008200000000000000000000020205000000000000000000000000000000000000000000000000000000000000000000000000000000000008a900 (by decide) ⟨48, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b29 (w : C1) (x : C2) (y : C3) (z : C4) : CB ⟨(P3 2 false [⟨59,2,true⟩]),73,5⟩ :=
  MK (.cons (b26 w x y z) (.cons (b28 w x y z) (.nil))) 43 1181 0x0202020202020202050281008202023c01f2008202024701ee008202025701e9008202025a01e8008202026c01e0008202026f01de008202027701da008202027b01d6008202027f01d300820202018101d000820202018601cc00820202018501cb00820202018c01c600820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020202020b0280008202021601fe008202022901f9008202025901eb008202026201e7008202026f01e2008202027401e100820202018201d900820202018501d800820202018601d300820202018b01d000820202018e01cd00820202019601c900820202019701c600820202019601c50082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202020202020202019f01d00082020201a401cc0082020201a201ca0082020201aa01c30082020201a801c20082020201ab01be0082020201b401bb0082020201b101b90082020201b401b5008200000000000000000000000000000000000000000000000000000000000000000202020202020202020201ba01af0082020201af01ab008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020200020205000202020202020501fb008202021101f8008202022501f4008202022e01f2008202023f01ed008202026801e0008202027001dc008202027901d8008202027c01d600820202018a01cf00820202018801cd00820202018f01c900820202019301c600820202019301c300820202019901c000820202019a01bd00820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020202024401ed008202024c01ea008202025901e6008202027d01d900820202018301d600820202018d01d100820202018b01d000820202019801c900820202019901c700820202019e01c30082020201a101c00082020201a001bd0082020201a301ba008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020202020202020201af01c10082020201b301bc0082020201b401bb0082020201b501b50082020201b201b30082020201b801b00082020201b101ad0082000000000000000000000000000000000000000000000000020202020202020200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020202000202050002020001ee008202021301ea008202021c01e8008202022b01e4008202025201d7008202025b01d3008202026501cf008202026801cd008202027401c6008202027401c5008202027801c1008202027e01be00820202018001bb00820202018301b8008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202020002020600000000000000000000000000000000000000099a00 (by decide) ⟨36, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b30 (w : C1) (x : C2) (y : C3) (z : C4) : CB ⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨37,1,true⟩,⟨59,2,true⟩,⟨71,2,true⟩],97,4⟩ :=
  MK (.nil) 33 955 0x02022801f9008202023501f5008202024501f0008202024a01ee008202025e01e6008202025f01e4008202026a01e0008202027201dc008202027601d9008202027b01d5008202027e01d200820202018001d100820202018501cb00820202018401ca008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202060283008202023e01f4008202024a01f0008202025901eb008202025d01e9008202026e01e1008202027101e0008202027801dc00820202018001d700820202018101d500820202018301d100820202018901ce00820202018701cc00820202018e01c700820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020202000202120280008202024701f2008202025301ee008202026001e9008202026501e7008202027601df008202027901de00820202018001d900820202018601d500820202018501d300820202018b01cf00820202018c01cc00820202019101ca00820202019301c50082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202020202026e01e7008202027701e300820202018101de00820202018301dd00820202019301d500820202019101d400820202019801d000820202019d01cc00820202019c01c90082020201a201c60082020201a401c20082020201a301c100820000000000000000000000000000000000000000000000000000000000000000000000000000000000000202019401d600820202019d01d20082020201a001d00082020201a801c90082020201aa01c80082020201ab01c40082020201ae01c00082020201a901be0082020201af01bb00820000000000000000000000000000000000000000000000000000000000000000020201a101ce0082020201a601cd0082020201ab01c60082020201ac01c50082020201af01c10082020201b201bd0082020201b401bb0082020201af01b8008200000000000000000000000000000000000000000000000000000000020201ab01c80082020201b001c20082020201ae01c00082020201b301bd0082020201b201b90082020201b701b70082000000000000000000000000000000000000000002020202020201b901b40082020201b901b000820000000000000000020201b101ad00820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007b800 (by decide) ⟨48, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b31 (w : C1) (x : C2) (y : C3) (z : C4) : CB ⟨(P3 2 true [⟨59,2,true⟩,⟨67,1,false⟩]),151,4⟩ :=
  MK (.nil) 35 1005 0x0202029f02800082020261db03830082000000000202029901fb008202022ae302f2008200000000020202020202020202a801ee0082020209f302cd0082000002020202028d01e700820202068702bb0082000002020202020203af02a60082020202f9029c0082020202e902990082020202db02970082020202c602940082020202b802900082020202a6028f0082020202910289008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202029e01f60082020201ae01b7008202025bf302e200820000000000000202020202020202029c01ea0082020207c102bf0082000002020202028301e200820202058902af008200000202020202020385029c0082020202d902920082020202cb028f0082020202bf028e0082020202ae028b0082020202a10287008202020292028600820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202020202020202029201e500820202069102b4008200000202020201f901de0082020204b402a50082000002020202020202e502930082020202bf028a0082020202b302870082020202a9028600820202029a028300820202028f01ff00820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202020202020202020202020202039f02980082020202d3028d0082020202b102850082020202a6028200820202029d028100820202028f01fe00820202028501fb0082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020202020202020202020202fe02900082020202bd028600820202029f01fe00820202029501fb00820202028d01fa00820202028001f8008200000000000000000000000000000000000000000000000000000000000000000000000002020202020201e001d30082020203a4028d008200000202020202dc02870082020202a501fe00820202028b01f600820202028301f30082020201fc01f2008200000000000000000000000000000000000000000000000000000202020202e201ff0082020202bd01fe00820202028e01f50082020201f801ed0082020201f101eb00820000000000000000000000000000000000000000020202dc01fd0082020202b701fc00820202028b01f30082020201f501ec0082020201ee01ea00820000000000000000000000000000000000000202020200000000000000000000000000000000000000000000000000000000000000000000000007ea00 (by decide) ⟨75, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b32 (w : C1) (x : C2) (y : C3) (z : C4) : CB ⟨[⟨3,4,true⟩,⟨5,3,true⟩,⟨37,1,true⟩,⟨59,2,true⟩,⟨67,1,true⟩],223,4⟩ :=
  MK (.nil) 46 905 0x020204f503dc0082020204fa03da0082020204fa03d600820202058803d000820202058303ce00820202059103c500820202058a03bf00820202059a03ba00820202058b03b500820202059d03b400820202059303af00820202058503ac0082020204ea03aa0082020204ba03a3008202020499039900820202048f039700820202048503950082020203e903930082020203cc038a0082020203b603870082020203a703810082020203a0038000820202039402fe00820202038502fb00820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202020202020202020205a103b300820202059b03ae00820202059f03a900820202058b03a50082020204f803a30082020204e2039f0082020204d5039c0082020204bc039a00820202048f03930082020203f1038a0082020203e703870082020203de03860082020203c403840082020203a902fb00820202039602f800820202038802f200820202038102f10082020202f602ef00820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020202020202020202049e038700820202049303840082020203fd03830082020203d502fc0082020203ba02f30082020203b102f10082020203a902f000820202039202ee0082020202fa02e60082020202e902e300820000000000000000000000000000000000000000000000000000000000000000000000000202048703800082020203f202ff0082020203cb02f80082020203b002ef0082020203a802ed0082020203a002ec00820202038902ea0082020202f202e20082020202e102df008200000000000000000000000000000000000000000000000000000000000000000202020203c102f40082020203a702eb00820202039f02e900820202039702e800820202038102e60082020202ea02de0082000000000000000000000000000000000000000000000202020202fe02db0082020202f702da0082020202e302d70082000000000000000000000202020202dc02d4008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000078600 (by decide) ⟨111, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b33 (w : C1) (x : C2) (y : C3) (z : C4) : CB ⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨37,1,true⟩,⟨59,2,true⟩,⟨67,1,true⟩],181,4⟩ :=
  MK (.cons (b32 w x y z) (.nil)) 66 1168 0x020202bb04c00082020202ca04bd0082020202e104b70082020202f204b40082020203b104a40082020203e304950082020203ee04900082020203ef048e0082020203f50489008202020492048300820202049604810082020204a703f60082020204b003f10082020204bd03eb0082020204be03e50082020204c503e40082020204ca03de0082020204cb03db0082020204cd03d90082020204cc03d10082020204d103c60082020204db03c30082020204d703c20082020204da03bf0082020204b603b600820202049c03b200820202048a03ab00820202048103aa0082020203f203a80082020203df03a40082020203cd03a00082020203bf039c0082020203b303990082020203a80397008202020399039400820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020101fa008202020701f7008202020a01f6008202021a01ef008202022601e800820000000000000000000000000000000002020200020203b304a50082020203ba04a20082020203f8049300820202049d04840082020204a104800082020204af03fd0082020204b603f90082020204bf03f30082020204c803f10082020204d303e70082020204e003e10082020204e603db0082020204e603d60082020204eb03d40082020204e803cf0082020204f203cc0082020204ed03ca0082020204e303c20082020204ed03b80082020204e103b50082020204d503b40082020204b503b100820202049303a80082020203fb03a40082020203e9039e0082020203e1039d0082020203d3039a0082020203c203970082020203b103920082020203a3038f008202020398038c00820202038e038a008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020202020204d203ee0082020204d903e90082020204e003e70082020204f003e30082020204f803dd0082020204f203db00820202058103d10082020204fd03cc00820202058a03c700820202058803c200820202058b03c00082020204fd03bb00820202059203b800820202058e03b60082020204db03af0082020204b803a50082020204ad03a20082020204a203a1008202020484039e0082020203e603950082020203cf03920082020203bf038c0082020203b8038b0082020203ac038800820202039b038500820202038c03810082020202ff02fe00820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000098d00 (by decide) ⟨90, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b34 (w : C1) (x : C2) (y : C3) (z : C4) : CB ⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨37,1,true⟩,⟨59,2,true⟩,⟨67,1,true⟩],157,4⟩ :=
  MK (.cons (b33 w x y z) (.nil)) 75 983 0x02022d04ea008202024104e7008202026604e1008202027804de0082020201d304cc00820202029b04bc0082020202ae04b70082020202b804b50082020202ca04b00082020202e304a90082020202e804a600820202038c049b00820202039a04950082020203ac048f0082020203ba04890082020203bb04870082020203c804820082020203cc03fe0082020203ce03fc0082020203dd03f30082020203ef03e80082020203e903e50082020203f203e30082020203f703e00082020203fe03d600820202048103d200820202048103cb0082020203fe03ca00820202048203c70082020203ff03c300820202048603be00820202048303bb0082020203f603b70082020203e903b50082020203d803b10082020203c903ad0082020203bc03ab0082020203a903a7008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020104f3008202021904ef00820202018104df00820202019304dc0082020201b404d60082020201c504d300820202029804c10082020202d904b20082020202ea04ad0082020202f404aa0082020202fe04a5008202020398049f00820202039f049c0082020203bb04910082020203cc048b0082020203da04850082020203e203ff0082020203de03fe0082020203f203f80082020203f403f40082020203f903f300820202048703ea00820202049203df00820202048b03dc00820202049703da00820202049003d700820202049603cd0082020204a003c900820202049e03c200820202049b03c100820202049d03be00820202049403bb00820202048003b60082020203f003b20082020203e303af0082020203d703ad0082020203c603a90082020203b903a50082020203ac03a3008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020201f6008202020401f5008202020901f300820000000000000000000000000202020002020a01f4008202020e01f2008202021001f1008200000000000000000000000002020200020200000000000000000000000000000000000007d400 (by decide) ⟨78, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b35 (w : C1) (x : C2) (y : C3) (z : C4) : CB ⟨(P3 2 false [⟨59,2,true⟩,⟨67,1,false⟩]),127,4⟩ :=
  MK (.cons (b31 w x y z) (.cons (b34 w x y z) (.nil))) 78 1607 0x02021104ca008202022d04c3008202023604c1008202024f04bb008202025e04b7008202026504b500820202018704ab0082020201ad049e0082020201b8049b0082020201bd04990082020201c604960082020201e0048a0082020201e804860082020201fb03fe0082020201fd03fd00820202028303fa00820202028a03f600820202028e03f000820202029903ec00820202029f03e80082020202a203e60082020202a603e20082020202ae03dd0082020202b003db0082020202b203d60082020202ba03d00082020202b903cf0082020202bd03ca0082020202be03c90082020202c003c60082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202020002020200000002020200020202000202020202020a04ed008202021d04ea00820202018104d80082020201d004c80082020201e604c20082020201f204c000820202028404bb0082020202a204b40082020202a804b10082020202cc04a60082020202e304a00082020202f4049900820202038304930082020203840491008202020396048c00820202039d04880082020203a104860082020203af03fd0082020203c303f10082020203c203ee0082020203bf03ed0082020203ca03e90082020203d603df0082020203d503db0082020203dd03d40082020203e303d30082020203e403d00082020203e703cc0082020203df03c70082020203e403c30082020203e803c00082020203e303bd0082020203ea03ba0082020203dc03b50082020203ce03b30082020203ba03af0082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020246f305ec008202024c9f0599008202024cc1058300820202020201ef029c00820202549404a0008200000000020201f9029700820202579f03fd008200000000020201fe02920082020259ce03e10082000000000202020202020202028c0284008202025c9603a300820000000002020202029501fc008202025ccb0387008200000000020202020202028201f10082020207a102e800820000020201f001ea0082020205c602d9008200000202020204e202d20082020204a502ce0082020203fe02c80082020203cf02c600820202039d02bd00820202038102b90082020202e902b40082020202db02b10082020202ce02af0082020202c002ac0082020202b902a90082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202508c04e8008202024ffc04d5008202020202020202020202020202020202020202020202020202020202020204b702c700820202049502c50082020203e602c10082020203c602bb0082020203a102ba0082020202f802b20082020202e002ae0082020202cc02aa0082020202c002a60082020202b602a50082020202aa02a10082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020202020202020202020202020202020202020202020202020202020203f902ba0082020203dd02b60082020203c502b40082020203a202b100820202038b02ac0082020202ee02aa0082020202cf02a30082020202bb029f0082020202ab029c0082020202a10298008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020202020000000000000000000000000000000000000cc400 (by decide) ⟨63, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b36 (w : C1) (x : C2) (y : C3) (z : C4) : CB ⟨(P3 2 false [⟨59,2,true⟩,⟨67,1,false⟩]),103,4⟩ :=
  MK (.cons (b35 w x y z) (.nil)) 75 1004 0x00000202158010ac008202021ca5108c0082020225920d950082020227d60c8d00820202339908ea00820202359108b40082020239db07b4008202023de406d5008202023fc606a30082020243a105e60082020245f005b400820202458e05a600820202498904ea0082020249a004e000820202369404cd008202024ab804c4008202024cbc04980082020201db0284008202024dc603f60082000000000202020202020202020216e603cf008202020d8303be008202020a8003b500820202089803ad0082020207aa03a50082020206d503a30082020205ff039c0082020205d5039800820202059003950082020204ab038c0082020203f503800082020203e602fd0082020203d802fc0082020203b402f900820202039302ef0082020202fe02ec0082020202f002e60082020202e902e500820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002022201c7008202022b01c4008202023401c0008202023801be008202024401b8008202024501b6008202024b01b3008202025001b000820000000000000000000000000000000000000000000000000000000000000202060002020401cf008202022801c3008202022f01c0008202023901bc008202023c01bb008202024601b4008202024801b3008202024d01b0008202025201ac00820000000000000000000000000000000000000000000000000000000000000000020206000000020202000202020002022dce0ad30082020233b90994008202023ae807d5008202023cf907a60082020245aa05fb00820202469f05e20082020248cf05a3008202024dc604f2008202024d9504d70082020250e704b4008202020202020202020202020202020202020202020202020207ed03850082020206c603830082020205b102f70082020204e502f10082020204aa02eb00820202048a02e50082020203ee02e30082020203d002de0082020203c002db0082020203a502da0082020202f902d30082020202df02ca0082020202d802c80082020202d102c700820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007e900 (by decide) ⟨51, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b37 (w : C1) (x : C2) (y : C3) (z : C4) : CB ⟨(P3 2 false [⟨59,2,true⟩,⟨67,1,false⟩]),97,4⟩ :=
  MK (.cons (b36 w x y z) (.nil)) 82 996 0x000002026510ec00820202099210cb0082020213ef109c008202021785108d0082020224a10da50082020226a60cae008202022cb40aa700820202318008f8008202023381089f0082020237cf07b8008202023ad306e8008202023b8a06d1008202023fd505f500820202408305e600820202419505ca0082020241ce05bd0082020240fa04fe0082020238aa04ce0082020245a604c00082020244d804ba0082020246b204ae008202024794049e00820202478c04990082020247b904820082020229f403f60082020215df03eb0082020210ca03e1008202020dc203de008202020b8203d50082020209f903d00082020208b303cd0082020206bd03c10082020205c903b20082020205ab03ae00820202058f03ac0082020204cd03a8008202020492039d0082020203ee03980082020203d603910082020203cc03900082020203bc038d0082020203a703890082020203950385008202020388038200820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020202000202020002020eec10c10082020216ae10a00082020220820fd70082020222fa0e99008202022eac09f20082020230f809af00820202368e0892008202023a9307a1008202023cb006e6008202023fe7069e0082020242a605e50082020242d105d500820202468205900082020245a505850082020247e404f00082020248ba04e6008202024a9004b50082020249e5048f008202024a920484008202024b9b03ff00820202020242b003e90082020233a703e400820202138a03d2008202020d9d03c8008202020a9e03bf0082020208f603b70082020207fa03b400820202078203ad0082020206c903a80082020205ed03a60082020204ed039b0082020204a9038f008202020497038b008202020486038a0082020203dc03870082020203b502fd00820202039c02f900820202038b02f300820202038402f20082020202f802f00082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007e100 (by decide) ⟨48, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b38 (w : C1) (x : C2) (y : C3) (z : C4) : CB ⟨(P3 2 false [⟨59,2,true⟩]),67,5⟩ :=
  MK (.cons (b29 w x y z) (.cons (b30 w x y z) (.cons (b37 w x y z) (.nil)))) 110 968 0x0000020206000000020202000202060002020701dc008202020a01da008202020e01d8008200000000000000000000000002020200020206000000020202000202020002027b10890082020205d20ff0008202020bf00fcd0082020211a40fab0082020212ec0fa00082020219f80eec008202021b880ee3008202021db70eb8008202021ed30de60082020224800b830082020228a909ad00820202298f08f70082020229e308df008202022add08b2008202022ca307f7008202022ce507e6008202022ec6079a008202022fa706f4008202022fc206d3008202022fe506b50082020230cc06ac0082020230fd06930082020231a306830082020231d905fc00820202328b05da0082020232c805b30082020231f405a90082020231cc05a50082020232b5059c008202022f9104ff0082020219d204f400820202139d04e400820202119504e1008202020ece04db008202020c9404d3008202020abb04c80082020209b104c10082020208d404ba00820202088704b50082020207ad04af0082020206ee04a70082020206b904a30082020205f6049c0082020205d004940082020205af0492008202020591048a00820202058004890082020204eb04850082020204d804820082020204c003fe0082020204ae03f90082020204a503f700820202049d03f600820202048903f30082020203f203ed008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020601dd008202020a01db008202021501d7008202021f01d3008202022401d0008202022c01cd008202023101c9008202023401c800820000000000000000000000000000000000000000000000000000000000000202060000000000000000000000000000000000000000000202020202020501f8008202020a01f7008202021901f2008202022501ee008202022c01eb008202023501e7008202023d01e3008202023f01e2008202024a01dc008202024b01da008202024f01d800820000000000000000000000000000000000000000000000000000000000000000000000000000020202000202000000000000000000000000000000000202050000000000000007c500 (by decide) ⟨33, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b39 (w : C1) (x : C2) (y : C3) (z : C4) : CB ⟨(P3 2 true [⟨59,2,true⟩,⟨61,1,false⟩]),163,4⟩ :=
  MK (.nil) 40 1131 0x020202020202020201f701f00082020253d1038c0082000000000202020201f201e90082020217e302f30082000002020202020205e102d70082020204d002c90082020204a902c400820202048902c20082020203dc02bf0082020203be02b900820202039902b80082020202f202b00082020202db02ac0082020202c702a80082020202bc02a40082020202b202a30082020202a602a0008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020202020202020202020202020202059902cf0082020204a102c100820202048002bd0082020203e402bb0082020203bd02b70082020203a202b200820202038202b10082020202df02a90082020202ca02a50082020202b802a10082020202ae029e0082020202a4029d008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020202020202020202020202020204c902c30082020203ea02b70082020203cf02b30082020203b802b100820202039702ae00820202038102a90082020202e602a70082020202c802a00082020202b5029d0082020202a6029900820202029c029600820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020202020201f601dd0082020208ad02cd0082000002020202020203fd02b70082020203b302ab00820202039e02a700820202038c02a60082020202f102a30082020202df029e0082020202c8029d0082020202ae029600820202029f0293008202020291028f008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020202020204c802b60082020203bc02a9008202020383029f0082020202f2029b0082020202e3029a0082020202ce02970082020202bf02930082020202ac0291008202020296028b00820000000000000000000000000000000000000000000000000000000000000000000000000202020204b602b40082020203b202a70082020202fb029c0082020202eb02990082020202dd02980082020202c802950082020202b902910082020202a7028f008202020292028a00820000000000000000000000000000000000000000000000000000000000000000000002020202020202c5028c0082020202b902890082020202ae028700820202029f02850082020202930281008202020285028000820000000000000000000000000000000000000000020202a2028000820202029901ff00820202028b01fd00820202028101f9008200000000000000000000000000000202029301fc00820202028601fa0082020201fc01f7008200000000000000000000020200000000000000000000000000000000000000000000000000000000000000000000000000000000000008e800 (by decide) ⟨81, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b40 (w : C1) (x : C2) (y : C3) (z : C4) : CB ⟨(P3 2 true [⟨59,2,true⟩,⟨61,1,false⟩]),131,4⟩ :=
  MK (.cons (b39 w x y z) (.nil)) 62 1253 0x0202318f08d80082020231ec089b008202023be006c7008202023cd906a900820202418705df0082020242a305a50082020243e805850082020246ca04dd0082020247bc04bb0082020249d904b2008202024acf0488008202024bc90480008202020202020202020202020202020cde03a2008202020aac039800820202089803960082020206b903890082020205ce03820082020204ff02fb0082020204d402f50082020204b002f300820202048a02ee0082020203f602ea0082020203d402e900820202039f02e10082020202ff02d80082020202f602d50082020202ee02d40082020202d802d200820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020239b706ff0082020240bf05e100820202428f05ca0082020244fc058f0082020247d004e00082020249a004c7008202024ae504a6008202024c91048a00820202020202020202020202020202020202020a9e038c0082020208a2038700820202079802ff00820202068902fc00820202058802f10082020204c402ea00820202048f02e50082020203f202df0082020203d802de0082020203bd02d90082020203ae02d600820202039502d40082020202ec02ce0082020202d402c50082020202cd02c30082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202020202024d8004990082020201dd0287008202024dd003f9008200000000020202020202020201ec01fa0082020250c803b60082000000000202020201f301f2008202022bca039800820000000002020202020201ef01e70082020208fa02f600820000020206be02e50082020205f402e00082020205b902de0082020204ea02d90082020204b802d30082020203ff02d10082020203c302c80082020203a102c300820202038502be0082020202f502ba0082020202e702b90082020202d702b50082020202ce02b30082020202be02b100820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020201e202820082020250a403db008200000000020202020202020201ee01f50082020251f2039f0082000000000202020201f601ed0082020251df03840082000002020202020201e501e30082020206f902e500820000020205ae02d60082020204fb02d10082020204d102cf00820202049702cb0082020203f102c50082020203c502c300820202039502bb0082020202fa02b60082020202e202b20082020202d502ae0082020202c902ad0082020202bb02a90082020202b402a700820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009e200 (by decide) ⟨65, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b41 (w : C1) (x : C2) (y : C3) (z : C4) : CB ⟨[⟨3,4,true⟩,⟨5,3,true⟩,⟨37,1,true⟩,⟨59,2,true⟩,⟨61,1,true⟩],223,4⟩ :=
  MK (.nil) 50 1073 0x020202d503f30082020202db03f10082020202e703ec0082020202f503e60082020202fd03e400820202039303da00820202039503d50082020203a503cf0082020203ae03ca0082020203b203c90082020203b903c40082020203b603c00082020203bb03bf0082020203be03b70082020203ce03ad0082020203c803aa0082020203ce03a90082020203d003a60082020203d0039d0082020203d103990082020203d103940082020203c903920082020203bc03900082020203ab038d00820202039b038800820202038e0385008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202020202020202020203b103c80082020203bc03c30082020203ca03be0082020203ce03b90082020203cb03b70082020203d503b20082020203d303af0082020203d903ae0082020203dd03a60082020203e1039d0082020203e3039a0082020203e003990082020203da03960082020203d3038d0082020203be038a0082020203ae03840082020203a7038300820202039b038100820202038b02fe0082020202fd02fa00820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202020202020202020203e2039a0082020203e903970082020203ef03950082020203f3038e0082020203e503850082020203dc03830082020203d303810082020203ba02ff00820202039f02f700820202038c02f40082020202ff02ee0082020202f802ed0082000000000000000000000000000000000000000000000000000000000000000000000000000000000000020203e703920082020203e403910082020203f2038a0082020203db03810082020203d202ff0082020203c902fd0082020203b002fb00820202039602f300820202038402ef0082020202f602ea0082020202f002e9008200000000000000000000000000000000000000000000000000000000000000000000000000000202020203ed03860082020203d102fd0082020203c802fa0082020203bf02f90082020203a702f700820202038e02ef0082020202fb02ec0082020202ee02e60082020202e802e5008200000000000000000000000000000000000000000000000000000000000000000202020203a402eb00820202039c02ea00820202038602e80082020202ef02e00082020202de02dd00820000000000000000000000000000000000000202020202fe02e40082020202e802dd0082000000000000000002020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008ae00 (by decide) ⟨111, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b42 (w : C1) (x : C2) (y : C3) (z : C4) : CB ⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨37,1,true⟩,⟨59,2,true⟩,⟨61,1,true⟩],181,4⟩ :=
  MK (.cons (b41 w x y z) (.nil)) 68 1140 0x02020204be008202025104af008202026704aa008202027204a700820202018604a20082020201a2049c0082020201aa04990082020201d1048f0082020201e404880082020201f8048200820202028803fd00820202028c03fb00820202029b03f50082020202a103f20082020202a803f00082020202b903e70082020202ce03dc0082020202d203d90082020202d603d80082020202db03d50082020202e503cb0082020202ea03c60082020202f103c00082020202ef03bf0082020202eb03bc0082020202f303b80082020202fb03b40082020202fe03b00082020202fe03ad0082020202fa03aa00820202038303a70082020202fe03a300820202038103a1008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202020002020404c0008202021504bd008202026b04ac0082020201af049d0082020201c304980082020201cb04960082020201de04910082020201f5048b0082020201fc048800820202029c03fe0082020202ae03f80082020202ba03f20082020202ca03ed0082020202ce03eb0082020202d803e50082020202df03e20082020202e303e00082020202f303d80082020202fc03cd00820202038303ca00820202038003c900820202038a03c600820202039403bc00820202039303b800820202039a03b200820202039803b100820202039a03ae00820202039d03aa00820202039b03a60082020203a003a20082020203a4039f00820202039f039d0082020203a1039a008202020399039600820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020202020202029404850082020202a104810082020202ad03ff0082020202bb03fa0082020202cb03f40082020202d403f20082020202eb03e80082020202fa03e200820202038103dc00820202038d03d700820202039103d500820202039b03d00082020203a003cd0082020203a203cb0082020203a803c30082020203b603b90082020203b403b60082020203b903b50082020203b403b20082020203c003a90082020203bd03a50082020203c5039f0082020203c2039e0082020203c4039b0082020203c403980082020203b303930082020203a5039000820202039a038d00820202038f038b00820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008f100 (by decide) ⟨90, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b43 (w : C1) (x : C2) (y : C3) (z : C4) : CB ⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨37,1,true⟩,⟨59,2,true⟩,⟨61,1,true⟩],151,4⟩ :=
  MK (.cons (b42 w x y z) (.nil)) 61 970 0x02020c04a5008202021b04a10082020222049f00820202430496008202026a04890082020273048600820202780484008202020181048100820202019d03f60082020201a703f20082020201b703ea0082020201ba03e90082020201bf03e60082020201c703e20082020201d003dd0082020201d603d90082020201dd03d50082020201e003d30082020201e603cf0082020201ec03ca0082020201ec03c80082020201f203c40082020201f903be0082020201fb03bd0082020201ff03b800820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020304af008202021e04a8008202023704a2008202023e04a00082020254049a0082020261049600820202680494008202020185048b0082020201a703ff0082020201b003fc0082020201b303fa0082020201b903f70082020201d203ec0082020201da03e80082020201ea03e10082020201ed03df0082020201f203dd0082020201f503d90082020201ff03d400820202028503d000820202028903cc00820202028903ca00820202028f03c600820202029503c200820202029503bf00820202029b03bb0082020202a103b60082020202a003b5008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002022e04ab008202024904a40082020261049e00820202770498008202027e0496008202020191049000820202019d048c0082020201a3048b0082020201bc04820082020201da03f60082020201e303f20082020201e603f10082020201ee03ee00820202028003e300820202028a03df00820202029203d800820202029503d700820202029c03d40082020202a103d00082020202a403cb0082020202ab03c70082020202ae03c40082020202b103c10082020202b503be0082020202b303b90082020202b903b70082020202bd03b30082020202bf03ae00820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202020000000202020002020000000000000000000000000000000000000000000007c700 (by decide) ⟨75, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b44 (w : C1) (x : C2) (y : C3) (z : C4) : CB ⟨(P3 2 false [⟨59,2,true⟩,⟨61,1,false⟩]),113,4⟩ :=
  MK (.cons (b40 w x y z) (.cons (b43 w x y z) (.nil))) 82 1068 0x0000020202000202020002026110ad0082020208cf108d0082020212de0fdf0082020215dc0fd10082020222980da400820202248d0cad0082020229ef0aa7008202022e9a08f700820202308c089f0082020234b807b80082020237a606e80082020237da06d1008202023c8405f5008202023cae05e5008202023db905ca008202023dee05bd008202023e9c04fd00820202389304ce0082020241ab04c00082020240e204ba0082020242af04ae00820202438c049e00820202438404990082020243ae04820082020229e703f60082020215db03eb0082020210c803e1008202020dc003de008202020b8203d50082020209f903d00082020208b203cd0082020206bd03c10082020205c903b20082020205aa03ae00820202058f03ac0082020204cc03a8008202020492039c0082020203ee03980082020203d603910082020203cc03900082020203bb038d0082020203a7038900820202039503850082020203880382008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020403e7008202020603e5008202021303e0008202021503df008202021c03db008202022003d9008202022703d6008202022e03d2008200000000000000000000000000000000000000000000000000000000000000000202020002020200000002020200020202000202020200000000000000000000000000000000020223f90cdc008202022c830a82008202022ea409b20082020237c807a50082020239830780008202023c9b06a5008202023fcc05e00082020242ab05bb0082020243c2058c0082020246ae04e50082020245ca04da00820202498a04aa0082020248a904a20082020248fb04930082020249f0048c008202023cdf03e70082020201d801f5008202024bdb03cb00820000000002020202020214ec03b8008202020f8f03ad008202020af503aa008202020883039c0082020206e203940082020205f1038d0082020205b7038600820202058703840082020204d402fe0082020204ba02fb00820202048f02f90082020203cc02f10082020203a602e600820202039b02e400820202039102e20082020202f702e00082020202de02d80082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008a900 (by decide) ⟨56, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b45 (w : C1) (x : C2) (y : C3) (z : C4) : CB ⟨(P3 2 false [⟨59,2,true⟩,⟨61,1,false⟩]),101,4⟩ :=
  MK (.cons (b44 w x y z) (.nil)) 94 1311 0x00000202020002020200020204b10ffc0082020207970fef008202020ed50fc70082020214fb0fa20082020218ee0f8b008202021dd60edf0082020221c90cbd0082020223a60bf20082020228ab09e10082020229c009b8008202022baf08f0008202022bee08d000820202308d07ba0082020232ca06d300820202338f06b80082020233f406ab0082020234c706930082020235d605f300820202368a05e90082020236ef05be0082020236c205a80082020237ec05940082020236cd058200820202369904fd0082020238b804ed0082020238ad04e30082020237fa04df008202022fbc04c90082020215ce04b00082020212b804a900820202109104a6008202020bf104a00082020209a1048d0082020207f9048600820202079a03fb0082020206f203f90082020206b803f50082020205f503ef0082020205be03e700820202059603e20082020204f803dd0082020204de03da0082020204be03d60082020204a603d000820202049103ce0082020203f503c80082020203e403c20082020203d503c10082020203c703bc0082020203be03bb0082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020ab20fe8008202020d830fdb00820202148c0fb4008202021a970f8f008202021dc20ef80082020222880cbf0082020225ff0aea0082020227910ab1008202022caa08dc008202022d9408bb008202022eb90881008202022fd007e70082020233bc06eb0082020235ec06930082020236eb05fc0082020236f705f10082020237e005dc0082020238c105c10082020238d705b80082020239b1059200820202388504ff008202023aa404ed0082020239dd04dd0082020239a604d8008202023ade04ca0082020239f304c20082020239bf04be00820202168104aa008202020e940494008202020cdc048e008202020bca048b00820202099b04860082020207c703f40082020206d403ee00820202069003e40082020205f303e20082020205c803de00820202059603d90082020204eb03d20082020204cc03cd0082020204b403c90082020204a003c600820202048603c20082020203f203bd0082020203e003ba0082020203c903b50082020203bb03b000820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020001c9008202020401c7008202021501c0008202021801bf008202022001bb008202022701b8008202022b01b600820000000000000000000000000000000000000000000000000202060002020701c5008202020b01c4008202021b01bd008202021e01bc008202022501b8008202022b01b5008202022f01b200820000000000000000000000000000000000000000000000000000020206000000000000000000000000000a9c00 (by decide) ⟨50, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b46 (w : C1) (x : C2) (y : C3) (z : C4) : CB ⟨(P3 2 false [⟨59,2,true⟩,⟨61,1,false⟩]),83,4⟩ :=
  MK (.cons (b45 w x y z) (.nil)) 127 1445 0x0000020205fc0eb30082020207f30ea30082020208e90e9b008202020aca0e8b008202020cfd0df5008202020ddc0ded0082020210ec0dc90082020212dd0db50082020214a40da10082020215db0d8e0082020216830d8800820202179e0cf60082020218800cea0082020218c10ce40082020219d40c8b008202021bf10ae5008202021ca20abf008202021c8b0aac008202021cec0a8a008202021deb09a4008202021eb608ff008202021ece08ca008202021efe08c0008202021efd08ad008202021fd00893008202021fd507f3008202021fe407dd00820202208607c900820202209f07bc008202021fe007aa0082020220a907940082020220a407890082020220d306f60082020220ce06e00082020220cd06db008202021fd906c7008202021f8f06c4008202021eb506b9008202021ddf06b2008202021aff06a80082020216c0069c0082020214e706960082020213af06930082020210b8068d008202020df005fd008202020cdd05f3008202020be405ee008202020afd05e5008202020ab305e10082020209c405db0082020208fb05cf0082020208a505cd0082020207ce05bd00820202079e05b80082020206f405b00082020206d705ac0082020206c505a70082020206b505a600820202069605a20082020205fa059b0082020205e605970082020205da05940082020205cf05920082020205be058f0082020205b1058b0082020205aa058900820202059a05880082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020200000002020601cc008202020801cb00820000000000000000020206000000020202a20ff00082020209b50fca008202020dc60fb200820202138e0f900082020217f90eef0082020219ad0ee5008202021fcb0d860082020220b60cbe0082020222e20bc30082020223b00b8d0082020228ba099e008202022bc90884008202022cd807dc008202022db207ca008202022dad07a8008202022f9606fb008202022fec06ee0082020231a806b30082020231cf06950082020232a005fa0082020232ba05e20082020232f305db0082020232f405c60082020233cf05ba0082020233c605b40082020233a2059800820202348204f700820202348004ef00820202338204eb008202021eeb04e40082020211e104cc008202020dbf04c3008202020bbd04b5008202020adb04b20082020209d404ad0082020208c304a60082020207d3049d00820202078704960082020206d204900082020206a3048d0082020205ec04870082020205c404800082020205a103fd0082020204f303f70082020204d903f00082020204c203ee0082020204ad03e80082020204a003e600820202049103e300820202048303e00082020203f203dd0082020203e403d80082020203dd03d600820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ba200 (by decide) ⟨41, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b47 (w : C1) (x : C2) (y : C3) (z : C4) : CB ⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨37,1,true⟩,⟨53,2,true⟩],151,5⟩ :=
  MK (.nil) 35 1315 0x020201cd01de008202020200020202020202020201d101d30082020202000202020201d201cc0082020202000202058e02b200820202049902af0082020203a002a30082020202ee02990082020202df02950082020202d102940082020202be02910082020202b0028d00820202029f028c00820202028b0286008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020202020202020201d601cf0082020202000202020201cb01c9008202020200020204b802a70082020203dd02a50082020202fc02990082020202d102900082020202c4028d0082020202b9028b0082020202a8028900820202029c028500820202028d028400820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020201ce01d10082020201d501ce0082020201d701cd0082020201cc01c70082000000000000000000000000000002020200020201d401ca0082020201d201c90082020201c501c4008200000000000000000000020202000202020203e702950082020203c402930082020203a6028f0082020202f2028d0082020202b5028300820202029801fb00820202028f01f900820202028701f70082020201fb01f500820000000000000000000000000000000000000000000000000000000000000202020202f102830082020202c8028100820202029701f80082020201ff01f10082020201f801ee0082020201f101ed008200000000000000000000000000000000000000000202020202020000000000000000000000000000000000000000000000000000000000000000000000000000020202020202020201d601cb00820202020002020202049a02a10082020203f1029d0082020203aa029b0082020202db02900082020202b702870082020202ac02840082020202a20283008202020293028000820202028901fd0082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020201d901cd0082020201d401ca0082020201d101c900820000000000000000000002020200020201d701c60082020201ca01c50082000000000000020202000202020203b2028c008202020396028a0082020202fe02860082020202d2028400820202029e01fb00820202028501f30082020201fe01f10082020201f701f0008200000000000000000000000000000000000000000000000000000202020202d201fb0082020202af01f900820202028501f10082020201f001ea0082000000000000000000000000000002020202000000000000000000000000000000000000000000000000000000000000020201d301c90082020201d701c60082020201c901c500820000000000000000000002020200020201d001c30082020201c201c100820000000000000202020002020202038a02840082020202f302820082020202df01fe0082020202ba01fd00820202028c01f40082020201f601ed0082020201f001ea00820000000000000000000000000000000000000000000000000202020202b901f400820202029b01f20082020201f601ea008200000000000000000000020202020000000000000000000000000000000000000000000000000000020200000000020202000202020202020202028701e30082020201f201e200820000000000000202000000000000000000000202000000000000000000000000000000000000000000000000000000000aa000 (by decide) ⟨75, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b48 (w : C1) (x : C2) (y : C3) (z : C4) : CB ⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨37,1,true⟩,⟨53,2,true⟩,⟨127,1,true⟩],157,4⟩ :=
  MK (.nil) 44 971 0x020201ad01f2008202020200020202020202020201bb01e60082020202000202020201c001df00820202020002020202020206df02e300820202059e02d40082020204ee02cf0082020204c502cd00820202048d02c90082020203e902c30082020203be02c200820202039002b90082020202f502b50082020202de02b10082020202d102ad0082020202c502ab0082020202b802a80082020202b102a600820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020202020202020201c001e20082020202000202020201c501db0082020202000202020208c502e60082020205ce02d50082020204c402c700820202049f02c300820202048002c10082020203d402bd0082020203b702b800820202039402b60082020202ee02ae0082020202d702aa0082020202c402a60082020202b802a30082020202ae02a10082020202a3029e0082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020201bf01e40082020201c201e00082020201c001df0082020201c401d90082020201c701d80082020201c801d60082000000000000000000000000000000000000000002020200020201c001dc0082020201c601db0082020201c701d50082020201c801d40082020201c401d20082000000000000000000000000000000000202020002020202020201cb01cf008202020200020206f902c60082020205ad02c30082020203f402b50082020203ad02a900820202039802a600820202038602a40082020202ed02a10082020202db029d0082020202c4029b0082020202ab029500820202029c029100820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020201cc01ca0082000002020200020205aa02b50082020204ab02b20082020203ab02a50082020202f6029b0082020202e602980082020202d902960082020202c402930082020202b6028f0082020202a4028e00820202029002880082000000000000000000000000000000000000000000000000000000000000000000000202020202020202029f01ff00820202029601fe00820202028901fb0082020201ff01f800820000000000000000000000000000020202020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007c800 (by decide) ⟨78, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b49 (w : C1) (x : C2) (y : C3) (z : C4) : CB ⟨(P3 3 false [⟨53,2,true⟩]),127,5⟩ :=
  MK (.cons (b47 w x y z) (.cons (b48 w x y z) (.nil))) 55 1340 0x02022d02a10082020235029f00820202570295008202025c0294008202026a028e00820202770289008202027e0286008202020187028100820202018e01fd00820202019101fc00820202019901f500820202019c01f400820202019e01f100820202019f01f00082020201a301e9008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202020002024d0299008202026b028f0082020270028d008202027c0288008202020188028300820202018f028000820202019601fc00820202019c01f800820202019f01f60082020201a401f00082020201a701ee0082020201a701ec0082020201a501eb0082020201b001e400820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020200020202020202099504940082020209bb03f500820202099e03e3008202020202020201b201ea0082020202000202020201b901e3008202020200020202020202089d02f40082020206a602e30082020205e102de0082020205a802dc0082020204dd02d70082020204ad02d10082020203f602cf0082020203bc02c600820202039b02c100820202038002bd0082020202f002b90082020202e202b70082020202d302b30082020202ca02b10082020202bb02b000820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020202020202020201a401f80082020201a901f30082020201ad01f00082020201b401ec0082020201b701e80082020201bc01e70082020201bf01e10082020201c101e00082020201c201dd0082020201c001dc008200000000000000000000000000000000000000000000000000000000000000000000020201b501ef0082020201b401ec0082020201be01e80082020201bf01e40082020201c201e20082020201c001dc0082020201c601db0082020201c401d9008200000000000000000000000000000000000000000000000000000000020201bd01e70082020201bf01e30082020201c601df0082020201c301de0082020201c801d80082020201c901d70082020201ca01d50082000000000000000000000000000000000000000000000000020202020202020201c601cd0082020201c401cc0082000000000000020200000000000000000000000000000000000000000000000000000000000000000000000000000202020002020202020201b001f20082020201b701ee0082020201bb01eb0082020201bf01e70082020201c301e30082020201c501e20082020201c901dc0082020201c701db0082020201c801d800820000000000000000000000000000000000000000000000000000000000000000020201bf01e90082020201bf01e70082020201c601e20082020201c401df0082020201ca01dd0082020201cb01d80082020201cd01d60082020201c901d4008200000000000000000000000000000000000000000000000000000000020201c601e20082020201c301de0082020201cc01db0082020201cd01d90082020201c701d40082020201c501d20082020201cc01d00082000000000000000000000000000000000000000000000000020202020202020201cf01c90082020201c901c800820000000000000000000000000000000000000000000000000000000000000000000000000202020002020202000000000000000000000000000000000ab900 (by decide) ⟨63, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b50 (w : C1) (x : C2) (y : C3) (z : C4) : CB ⟨(P3 2 false [⟨53,2,true⟩]),113,5⟩ :=
  MK (.cons (b49 w x y z) (.nil)) 36 1332 0x02020102a9008202021602a30082020228029e0082020233029a00820202410295008202024c02910082020250028f00820202600288008202026302860082020268028400820202690282008202027401fb008202027f01f4008202027f01f200820202018201f1008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020202020202020202026b028b00820202760286008202027b028300820202018601fe00820202018d01fa00820202018e01f900820202019901f200820202019a01f100820202019d01ee00820202019e01ed00820202019f01e60082000000000000000000000000000000000000000000000000000000000000000000000000000002020182028100820202018901fe00820202018f01f900820202019601f500820202019801f40082020201a101ed00820202019f01ec0082020201a401ea0082020201a201e90082020201a501e20082000000000000000000000000000000000000000000000000000000000000000000000202019201f900820202019901f500820202019d01f10082020201a101ef0082020201a301e90082020201a801e80082020201aa01e50082020201a801e400820000000000000000000000000000000000000000000000000000020202020202020201b401dd0082020201b201dc0082020201b701da0082000000000000000000000202020201b901d300820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020202000202020002020194019600820202050002020202020202020202020202020202020202020202020202020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202019501900082000000000202050002020202020202020202020202020202020202020000000000000000000000000000000000000000000000000000020202020202020202020000000000000000000000000000000000000202020202020202000000000000000000000000000002020202000000000000000000000000000000000000000000000000000000000000000000000000000002020202020202020202020202020202020202020202020200000000000000000000000000000000000000000000000000000000000000000000000000000000020202020202020202020202020202020202020200000000000000000000000000000000000000000000000000000000000000000000020202020202028501cf0082020201f501c400820000020201f501cb0082020201e001c000820000020202020202020201c101c10082000000000000000000000000000000000000000000000000020201ec01c70082020201d501bb0082000002020202020200000000000000000000000000000000020202020000000000000000020200000000000000000000000000000000000000000000000000000000000000000202020202020202020202020202020200000000000000000000000000000000000000000202020202020000000000000000000000000202020200000000000000000202000000000000000000000000000000000000000000000000020202020202020202020202000000000000000000000000000000000202020202020000000000000000000000000202000000000000000000000000000000000000000002020202020201bf01b20082000000000000000000000000000000000000000000000000000000000000000000000ab100 (by decide) ⟨56, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b51 (w : C1) (x : C2) (y : C3) (z : C4) : CB ⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨37,1,true⟩,⟨53,2,true⟩,⟨103,1,true⟩],167,4⟩ :=
  MK (.nil) 47 930 0x02027601fd008202027e01f9008202027f01f800820202018a01f100820202018b01f000820202019001ed00820202019001ec00820202019601e500820000000000000000000000000000000000000000000000000000020202000202018701f500820202018801f300820202019101ed00820202019401ec00820202019601e900820202019701e80082000000000000000000000000000000000000020202000202020208d303e10082020208d103db0082020208d603cf0082020208de03ca0082020208bb03ae0082020207ee03980082020207d403910082020207bb038e00820202079303880082020206f4038000820202069602fe00820202059102f20082020204cb02ec00820202049502e60082020203f702e10082020203dd02df0082020203c102da0082020203b202d700820202039902d60082020202ef02cf0082020202d602c60082020202cf02c4008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020201a001e000820202019f01de00820202019e01dd0082000000000000000002020200020208c003ad0082020208b503a90082020207f703900082020207b002fd00820202079702f70082020206ff02f500820202069602f00082020205c602e80082020204ee02e600820202049802dc0082020203e902d60082020203c302d10082020203ad02cd00820202039a02cb00820202038502c70082020202fa02c40082020202e602c30082020202c602bd00820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020202020202020204d902cc0082020204b302ca0082020203fe02c60082020203dc02c00082020203b302bf00820202038702b60082020202ed02b20082020202d702ae0082020202cb02aa0082020202bf02a90082020202b302a60082020202ac02a300820000000000000000000000000000000000000000000000000000000000000000000000000000000000000202020202020202020202da02a70082020202c502a30082020202b402a00082020202aa029c0082020202a1029b0082000000000000000000000000000000000000020202020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000079f00 (by decide) ⟨83, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b52 (w : C1) (x : C2) (y : C3) (z : C4) : CB ⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨37,1,true⟩,⟨53,2,true⟩,⟨103,1,true⟩],151,4⟩ :=
  MK (.cons (b51 w x y z) (.nil)) 65 1117 0x020205ea04f00082020206ad04e50082020206d004dd0082020206f904d300820202079304c900820202079704c60082020207c604b60082020207bc04b30082020207e504ad0082020207e804ab008202020886049b008202020891048c008202020897048100820202088e03fc00820202089403f30082020207fa03e60082020207f203e20082020207b303cf00820202078703c60082020206df03bd0082020206c603b50082020206ad03b200820202069003ab00820202068003a60082020205e003a40082020204e503990082020204a3038d008202020491038a00820202048003880082020203d703850082020203b102fb00820202039802f700820202038802f100820202038002f00082020202f502ee00820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020206dc04d900820202078804d200820202079d04c70082020207ce04bd0082020207d404ba0082020207ea04ab0082020207df04a80082020207fa04a300820202089304a00082020208a2048c00820202089903ec0082020208b203e20082020208b103de00820202089f03d50082020207fc03ca0082020207cb03c600820202078e03b60082020206e503ad0082020206be03a50082020206a6039e00820202068e039c0082020205d103950082020205ac03910082020204ee038f00820202049303850082020203e102fa0082020203d302f70082020203c602f60082020203a502f300820202038602ea0082020202f202e60082020202e502e1008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020207b004c70082020207ca04bc0082020207f204b30082020207fa04b000820202089e04a10082020208a2049e0082020208ac04990082020208a104930082020208ac03ee0082020208c103d10082020208c003c90082020208a403c50082020207f803bd0082020207d603b30082020207a703b00082020206ed03a10082020206c5039900820202069303920082020205d4038b0082020205a003890082020204e903830082020204ce02ff00820202049f02fd0082020203d802f50082020203b002ea0082020203a502e700820202039a02e60082020202ff02e30082020202e602db00820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008da00 (by decide) ⟨75, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b53 (w : C1) (x : C2) (y : C3) (z : C4) : CB ⟨(P3 2 false [⟨53,2,true⟩,⟨103,1,false⟩]),127,4⟩ :=
  MK (.cons (b52 w x y z) (.nil)) 88 1525 0x020201ae05bb0082020201d705b60082020202c205a900820202039a059c0082020203d4059400820202049505890082020204d704fe0082020204e604fa0082020205b704e90082020205b704e60082020205d404e00082020205e704dd00820202069e04cb0082020206c504bb0082020206cc04b60082020206d204b40082020206d104af0082020206e604a80082020206e404a60082020206ea049a0082020206fb0494008202020783048e0082020206ef04880082020206e904860082020206ff04810082020206f203fd0082020206ec03fb0082020206a703f20082020205f803e70082020205ea03e40082020205dc03e20082020205b403df00820202058b03d50082020204ed03d10082020204d703ca0082020204cd03c90082020204bd03c60082020204a703c200820202049203bd00820202048103ba0082020203f403b60082020203e703b40082020203d603b10082020203c803ac0082020203ba03aa0082020203a703a600820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020302a30082020213029e008202022202990082020226029700820202390290008202023d028f0082020243028c0082020246028b00820202540283008202026001fc008202026201fa008202026501f9008202026601f6008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202020002021202a0008202021d029c008202022c029800820202390293008202023d0291008202024d028a008202025102890082020256028600820202590285008202026501fd008202026f01f6008202027101f4008202027301f3008202027601f10082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020200020202020000000000000000000000000000000002027a01920082020207000202020202020202038e01ff008202020ee002a300820000020202ff01fb0082020207da029800820000020202e801f60082020205ce0290008200000202020202020202029b01e90082020202ec01fb0082000002020202028201e20082020202b401f10082000002020202020201ea01e500820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202020202020202020202020202020202020202020202020202020200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020202020202020202020202020202020202020202020202020201e801dd008200000000000000000000000000000000000000000000000000000000000000000000000000000000000002020202020202c201e60082020203bb01ef00820000020202af01e20082020202fb01e800820000020202020202020201ee01d60082020201fb01d9008200000202020201d901cf0082020201df01d100820000020201d701cf00820000000000000000000000000000000000000000000000000000000000000000020202a301dd0082020202da01e200820000020202020202020201e501d20082020201ec01d3008200000202020201d001cb0082020201d301cc00820000000000000000000000000000000000000000000000000000020202020202020201dd01ce0082020201df01ce008200000202020201c901c80082020201c901c700820000000000000000000000000000000000000000000002020202020202020000000000000000000000000000020202020000000000000202000000000000000000000000000000000000000000000000000000000000000000000000000000000bf200 (by decide) ⟨63, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b54 (w : C1) (x : C2) (y : C3) (z : C4) : CB ⟨(P3 2 false [⟨53,2,true⟩,⟨101,1,false⟩]),127,4⟩ :=
  MK (.nil) 38 957 0x02020002a00082020205029f008202021b0297008202021f02960082020226029300820202290291008202023b028900820202490282008202024c0280008202024e01ff008202025201fd008202025601f90082000000000000000000000000000000000000000000000000000000000000000000000000000000000202020202020202020225029a00820202350295008202023f0292008202024c028d008202025602880082020259028700820202670280008202026a01ff008202026f01fc008202027001fb008202027b01f400820202018101ed00820202018301eb0082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202460290008202024e028c008202025a02880082020263028300820202670282008202027301fb008202027201fa008202027901f7008202027b01f600820202018301ef00820202018a01e80082000000000000000000000000000000000000000000000000000000000000000000000000000002025c028700820202660283008202026f01fe008202027201fd008202027c01f6008202027c01f500820202018201f300820202018401f100820202018c01ea00820000000000000000000000000000000000000000000000000000000000000202020202020202019101ea00820202019201e900820202019501e600820202019601e5008200000000000000000000000002020202019c01df00820202019d01de00820000000000000202000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020200020202000202019c01a800820202050002020202020202020202020202020202020202020202020202020202020201f501ea00820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202019f01a200820202019c01a000820202019e019b008200000000000000000000020205000202019b019d00820000020205000202020202020202020202020202020202020202020200000000000000000000000000000000000000000000000000000000000000000202020202020202020202020202020201d401ce00820000000000000000000000000000000000000000000000000000000002020202020202020202020200000000000000000000000000000000000000000202020202020000000000000000000000000000000000000000000000000000000000000000000000000000000007ba00 (by decide) ⟨63, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b55 (w : C1) (x : C2) (y : C3) (z : C4) : CB ⟨(P3 2 false [⟨53,2,true⟩]),101,5⟩ :=
  MK (.cons (b50 w x y z) (.cons (b53 w x y z) (.cons (b54 w x y z) (.nil)))) 52 1077 0x0202020248ab079a008202020200020202024bfa06d70082020202000202020253a805f00082020202000000020202000202020002027d01bd0082020205000202018001ba0082020205000202018301b60082020205000202018801b500820202050002020202018d01ae0082020205000202019001aa008202020500020202020202020202020202020202020202020202020202020202e102990082020202cc02960082020202bd02920082020202aa0291008202020295028b00820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002026201c3008202026801bf008202027d01b4008202027c01b200820202018401ae00820202018401ac00820202018a01a700820202018a01a5008200000000000000000000000000000000000000000000000000000202060002020202060002020202018d01b50082020205000202018d01b20082020205000202018e01ae008202020500020202020202019801a600820000020205000000000000000000000000000000000000000000000000000000000000000000000002026601c1008202026b01bd008202027e01b300820202018401b000820202018301ac00820202018901ab00820202018d01a500820202018b01a4008200000000000000000000000000000000000000000000000000000202060002026f01ba008202027f01af00820202018401ad00820202018601a900820202018401a800820202018801a200820202018601a100820000000000000000000000000000000000000000000000000202060002020502970082020217028f008202021d028d008202021f028c00820202240289008202022a0286008202022c028500820000000000000000000000000000000000000000000000000000020202000202020002027f01a90082020206000202018201a70082020206000202018501a3008202020600020202020202020202020202020202020202020202020202020202020202029301f900820202028a01f600820202028201f50082020201f701f30082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020202018901ab00820202019101a800820202019401a400820202019301a3008202020193019d008200000000000000000000000000000000000002020202019b019900820202019801970082000000000000000000000000000000000000000002020500020202020193019c0082020201980198008202020198019700820000000000000000000002020000000000000000000000000202050000000000000000000000000008b200 (by decide) ⟨50, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b56 (w : C1) (x : C2) (y : C3) (z : C4) : CB ⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨37,1,true⟩,⟨53,2,true⟩,⟨97,1,true⟩],163,4⟩ :=
  MK (.nil) 61 1238 0x0202069304d80082020206bd04ce0082020206ec04c40082020206ec04c100820202078a04b100820202079c04af00820202079904a90082020207b804a60082020207cc04960082020207e204880082020207d804830082020207e504810082020207eb03fc0082020207e903f30082020207e103ef0082020207a303dc0082020206f903d10082020206d103c80082020206b803bf0082020206a003bd00820202068403b50082020205f303b00082020205d403ae00820202059103a30082020204c603960082020204b1039200820202049f03910082020203f0038d0082020203c603830082020203ab02ff00820202039902f900820202039102f800820202038502f600820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202560285008202025f0281008202026301ff008202026e01f8008202027001f7008202027501f5008202027601f300820202018101ec00820202018701e600820000000000000000000000000000000000000000000000000000000000000202020002026901fc008202026c01fb008202027601f4008202027801f3008202027d01f0008202027e01ef00820202018701e8008200000000000000000000000000000000000000000000020202000202020207f004950082020207f404920082020207fd048d0082020207f3048a0082020207fd03ed00820202089103d000820202089103c70082020207f603c30082020207cb03bc0082020207ab03b20082020206fe03ae0082020206c703a00082020206a003980082020205fd03910082020205cd038a00820202059a03880082020204e503820082020204ca02fe00820202049c02fc0082020203d602f40082020203ae02e90082020203a302e700820202039802e50082020202fd02e30082020202e402db008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202018a01e700820202018d01e500820202018c01e400820000000000000000020202000202020202020202020206cd02f10082020206b702ee0082020205dd02e900820202059802e20082020204ca02e00082020203fd02d60082020203d202d10082020203b002cc00820202039c02c700820202038a02c60082020202f702c20082020202ed02bf0082020202da02be0082020202bc02b800820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202020202020202020203b302c400820202039402bf0082020202f902ba0082020202ea02b60082020202dc02b50082020202cd02b10082020202c502af0082020202b602ae0082000000000000000000000000000000000000000000000000000000000202020202020202020202a1029d0082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009d300 (by decide) ⟨81, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b57 (w : C1) (x : C2) (y : C3) (z : C4) : CB ⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨37,1,true⟩,⟨53,2,true⟩,⟨97,1,true⟩],137,4⟩ :=
  MK (.cons (b56 w x y z) (.nil)) 77 1006 0x02020d029b0082020212029a00820202260292008202022a02910082020231028e0082020234028d00820202440285008202025001fe008202025401fc008202025501fa008202025801f8008200000000000000000000000000000000000000000000000000000000000000000000000000000202020002020202020204ac05830082020204ec04f700820202059504f00082020205cf04e50082020205f404db00820202069004d70082020206be04c70082020206ce04c40082020206db04be0082020206ea04bb00820202079004ab0082020207a7049c0082020207a2049700820202079a04950082020207b6049000820202079e048a0082020207be04870082020207c003fd0082020207bf03f700820202079503f10082020206f903ec0082020206e003ea0082020206c103e40082020206af03e100820202068e03df0082020205d103d20082020205a703c200820202059a03be00820202058d03bc0082020204ea03b80082020204c503ab00820202049b03a70082020203ff039f0082020203f2039e0082020203df039b0082020203c803970082020203b303920082020203a3038e008202020397038b0082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020205bb04eb0082020205de04e400820202068e04d90082020206bc04cf0082020206b604cc0082020206fa04bc0082020206f004b900820202079004b300820202078704b00082020207b604a00082020207bb04910082020207d2048d0082020207c9048b0082020207c604860082020207ca03ff0082020207d803fd0082020207c703f300820202079b03ec0082020206f203e20082020206d703d80082020206bf03d50082020206a103cc00820202069003c70082020205f003c40082020205b503b800820202058d03aa00820202058103a60082020204ee03a40082020204b103a10082020203fc03960082020203db03910082020203c5038a0082020203bb03890082020203ac0387008202020399038300820202038802ff00820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007eb00 (by decide) ⟨68, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b58 (w : C1) (x : C2) (y : C3) (z : C4) : CB ⟨(P3 2 false [⟨53,2,true⟩,⟨97,1,false⟩]),127,4⟩ :=
  MK (.cons (b57 w x y z) (.nil)) 87 1383 0x02023305bd00820202019f05b00082020201df05a80082020202b3059c0082020202f60591008202020391058d0082020203eb04fc0082020203fb04f90082020204a004f20082020204a804ef0082020204ee04dd0082020205a704cd0082020205b904c70082020205bf04c50082020205ce04c00082020205df04b90082020205e304b60082020205ef04ab00820202068304a4008202020685049e00820202068d049800820202068704960082020206940490008202020697048c008202020691048b00820202069b04820082020206a203f600820202069803f300820202068903f10082020205df03ee0082020205b303e300820202059303df0082020204fc03d80082020204f203d70082020204e003d40082020204c903d00082020204b303cb0082020204a103c700820202049303c400820202048503c10082020203f303be0082020203e403b90082020203d603b70082020203c203b30082020203b503ae0082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020e029800820202120297008202021a0294008202021d02930082020230028b008202023e02830082020242028100820202440280008202024801fe008202024d01fb0082000000000000000000000000000000000000000000000000000000000000000000000000020202000202020000000000000000000202750196008202020700020202020202020203810287008202022ebd02be008200000000020202ff02820082020212cf02b200820000020202fe01fd0082020209e402a700820000020202020202020202ad01f00082020203d0028f0082000002020202020202020202029001f50082020201f901ee0082020201f201ec0082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020202020202020202020202020202020202020202020202020202020201ff01ee0082020201eb01e700820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202020202020202020202020202020202020202020202020202020201eb01e500820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020202020202d601ed0082020204da028100820000020202c201e80082020203ea01fa00820000020202020202020201fd01dd0082020202a601e800820000020202020202020201e401db008200000000000000000000000000000000000000000000000000000000000000000000020202b501e40082020203b401f200820000020202020202020201f301d800820202029201e10082000002020202020200000000000000000000000000000000000000000000000000000000020202020202020201ea01d400820202028201dc0082000002020202020201dc01d1008200000000000000000000000000000000000000000000000002020202020202020202020201d601ce00820000000000000000000000000000000000000000020202020202020200000000000000000000000002020202020201c901c700820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ae400 (by decide) ⟨63, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b59 (w : C1) (x : C2) (y : C3) (z : C4) : CB ⟨(P3 2 false [⟨53,2,true⟩,⟨97,1,false⟩]),103,4⟩ :=
  MK (.cons (b58 w x y z) (.nil)) 84 1244 0x020202023d8308ee0082020202000202020241b6088a008202020200020202024a9c06f7008202020200020244058e008202026405880082020273058500820202018f04ff0082020201b604f70082020201c204f50082020201f804e800820202028f04e10082020202af04da0082020202c504d30082020202cd04d10082020202e104ca0082020202ec04c60082020202f204c400820202038b04ba0082020203aa04ad0082020203af04aa0082020203b104a80082020203bd04a40082020203d004990082020203d704940082020203e1048c0082020203de048b0082020203e304880082020203e904830082020203ef03fe0082020203e903f90082020203f203f50082020203f103f30082020203f603ef0082020203f403ea0082020203fb03e80082020203fc03e30082020203f903dd0082020203fd03dc0082020203fd03d60082020203f403d50082020203e903d20082020203de03d00082020203cf03cd00820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020201fc02bf008202025e8804ed00820000000002025a01a700820202070002025e01a000820202070002025d019d0082020207000202020202bc02a4008202026cb203c0008200000000020202c6029f00820202209703a8008200000000020202c9029900820202239a0394008200000000020202020202020202d0028b0082020217ac02e80082000002020202020202020202020201fd01f10082020203c702af0082000002020202020202ff02a70082020202ec02a20082020202d302a10082020202b8029a0082020202a702960082020202990293008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002025501c7008202025f01c3008202027201b8008202027901b5008202027c01b1008202027f01b000820202018001aa00820202018601a900820202018101a600820000000000000000000000000000000000000000000000000000000000000202060002026101c0008202027501b5008202027a01b2008202027d01ae008202027f01ad00820202018301a700820202018101a6008200000000000000000000000000000000000000000000000002020600020202028e0082020204028d008202020f0287008200000000000000000000020202000202020002027801ae00820202060002027a01ac00820202060002027d01a8008202020600020202020202020202020202020202020202020202020202020202020202020202bc028a0082020202b102890082020202a102860082020202960282008202020287028100820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009d900 (by decide) ⟨51, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b60 (w : C1) (x : C2) (y : C3) (z : C4) : CB ⟨(P3 2 false [⟨53,2,true⟩]),89,5⟩ :=
  MK (.cons (b55 w x y z) (.cons (b59 w x y z) (.nil))) 62 1111 0x02020701f1008202021001ef008202022101ea008202024d01dd008202025401da008202026001d5008202026401d3008202027101cc008202027401cb008202027601c7008202027b01c3008202027e01c100820202018101be00820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020901f1008202021d01ec008202022601ea008202023501e6008202025c01d9008202026401d5008202026d01d1008202027001cf008202027801c8008202027e01c700820202018101c300820202018701bf00820202018701bd00820202018801ba008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002022601ea008202022f01e8008202023e01e4008202026301d7008202026a01d3008202027301cf008202027601cd008202027f01c600820202018301c500820202018501c100820202018b01be00820202018a01bb00820202018c01b80082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202020202027e01cd00820202018301ca00820202018901c500820202018c01c400820202019501bd00820202019301bc00820202019701b800820202019a01b500820202019601b3008200000000000000000000000000000000000000000000000000000000000000000202019601be00820202019a01ba00820202019801b90082020201a001b30082020201a301b100820202019d01ae0082020201a101ab00820000000000000000000000000000000000000000000000000202019e01b700820202019c01b60082020201a001b000820202019e01af0082020201a201ab008200000000000000000000000000000000020201a401b20082020201a401ac0082020201a701ab0082020201a601a7008200000000000000000000000002020202000000000000000000000000000000000000000000000000000000000000000000000000000002020500020202022cbd0cef00820202020002020202379f09f7008202020200020202023c9f08fb0082020202000202020244ec07c80082020202000000020202000202020002025a910593008202027301c000820202060002027701bc00820202060002027c01ba00820202060002020202018501b30082020206000202018601af0082020206000202018401ac0082020206000202020202020202020202020202020202020202020202020202039e02af00820202038702aa0082020202ea02a90082020202cc02a20082020202b9029e0082020202a9029a00820202029f0297008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008d400 (by decide) ⟨44, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b61 (w : C1) (x : C2) (y : C3) (z : C4) : CB ⟨(P3 2 false [⟨53,2,true⟩,⟨83,1,false⟩]),127,4⟩ :=
  MK (.nil) 48 1215 0x0000020202020202020202020f02850082020213028300820202160282008202021a0280008202022001fc0082000000000000000000000000000000000000000002020f0287008202021e0280008202022301fe008202022501fd008202022901fb008202022f01f80082000000000000000000000000000000000000000000000000020200028e0082020208028c008202020b028a008202021e0283008202022c01fb008202023001f9008202023201f8008202023501f6008200000000000000000000000000000000000000000000000000000000020202020202020225028200820202280281008202022d01fe008202023101fd008202023f01f5008202024901ef008202024d01ed0082000000000000000000000000000000000000000000000000020202024001f6008202024101f5008202024e01ee008202025701e700820000000000000000000000000000020202020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020200020202000202018d01cc0082020205000202019301c80082020205000202019401c600820202050002020202019e01be0082020205000202019b01ba0082020205000202019d01b7008202020500020202020202020202020202020202020202020202020202038c02a60082020202f102a30082020202df029e0082020202c8029d0082020202af029600820202029f0293008202020291028f008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202019901c50082020205000202019601c30082020205000202019e01bc00820202019c01bb00820202019e01b80082020201a301b40082020201a501b20082000000000000000000000000000000000000020205000000000000000202019f01bf0082020201a001b800820202019e01b70082020201a701b40082020201a101b00082000000000000000000000000000000000202050002020202020201a801ab008202020500020202020202020202020202020202020202020202b8028400820202029b01fc00820202029201fa00820202028901f80082020201fd01f6008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020202020202020202020202020202020202020202a101fc00820202028801f400820202028001f20082020201f901f100820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020202020202020202020202020202020202028f01f50082020201f901ee0082020201f201eb008200000000000000000000000000000000000000000000000000000000000000000000000000000202020202020202020202020202028a01ec0082020201e901e400820000000000000000000000000000000002020202028a01e40082020201f401e3008200000000000002020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009bc00 (by decide) ⟨63, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b62 (w : C1) (x : C2) (y : C3) (z : C4) : CB ⟨(P3 2 false [⟨53,2,true⟩,⟨83,1,false⟩]),97,4⟩ :=
  MK (.cons (b61 w x y z) (.nil)) 73 1182 0x00000202020002020200020220f510ec0082020228900dcf0082020231db0ac80082020233df09ef008202023fc507c90082020241b107a200820202468b06c0008202024ad105f7008202024cf305cf008202024f8a059d0082020251a004f50082020251f404e9008202020202020202020202020202020202020202020202020208e103a30082020207a4039b0082020206a203930082020205e0038d0082020205ab038b0082020204f303840082020204d603810082020204a602ff0082020203de02f60082020203b502ec0082020203a902e900820202039e02e800820202038302e50082020202e902dd008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002027b11e9008202020dc311c00082020202022dab0bf300820202349f0a89008202023bdf08a6008202023faa07ee0082020248d406ab0082020249ee068f008202024ec805c900820202528905920082020253d204f40082020237d004ce00820202018201c400820202018001c300820000000000000202050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020201e511e80082020208c311d30082020214ca11aa008200000202020002020200020232e60ab20082020239b808fc00820202418a07c40082020243e10796008202024cf105f1008202024ead05d8008202025288059b0082020255d304eb008202023ee804d00082020202020202018801c10082020205000202020202020202020202020202020202020202020206ad03800082020205a102f40082020204d802ee00820202049f02e800820202048002e30082020203e602e10082020203c902dc0082020203b902d900820202039f02d80082020202f402d10082020202db02c80082020202d302c60082020202cd02c5008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002021601d7008202022301d3008202024501c7008202024c01c4008202025401c0008202025701be008202026001b8008202026401b6008202026701b3008202026801b0008200000000000000000000000000000000000000000000000000000000000000000000020206000202020206000202020248a706d1008202024dd506830082020253a005ac0082020256820594008202020202018901ca0082020205000202018f01c60082020205000202019101c200820202019101c000820202019701bc00820000000000000000000000000202050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000099b00 (by decide) ⟨48, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b63 (w : C1) (x : C2) (y : C3) (z : C4) : CB ⟨(P3 2 false [⟨53,2,true⟩]),73,5⟩ :=
  MK (.cons (b60 w x y z) (.cons (b62 w x y z) (.nil))) 43 1201 0x02020202020202020f01f9008202021401f7008202022201f2008202022e01ee008202023401eb008202023e01e7008202024601e3008202024801e2008202025101dc008202025301db008202025601d9008200000000000000000000000000000000000000000000000000000000000000000000000000000000020202021001fc008202021601fa008202023001f2008202023401f0008202024001eb008202024a01e7008202025001e4008202025701e0008202025c01dc008202025f01db008202026801d5008202026801d4008202026b01d200820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020202020202025c01e8008202026901e3008202026d01e1008202027c01da008202027e01d800820202018401d400820202018a01d000820202018801ce00820202019001ca00820202019101c700820202019301c50082000000000000000000000000000000000000000000000000000000000000000000000000000002020202020202020202019d01c20082020201a201bf00820202019e01bd0082020201a101b9008200000000000000000000000000000000020201a501bb0082020201a101b90082020201a601b60082000000000000000000000000020201a601b500820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020200020205000202020202020901f9008202021701f5008202022801f0008202022e01ee008202024401e6008202024801e4008202025101e0008202025901dc008202025e01d9008202026501d5008202026801d2008202026a01d1008202026f01cb008202027101ca00820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020202022a01f2008202023701ee008202024601e9008202024b01e7008202025b01df008202026001de008202026801d9008202026e01d5008202027301d3008202027701cf008202027a01cc008202027b01cb008202027e01c5008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020202020202027f01d600820202018401d200820202018a01d000820202019501c900820202019601c800820202019801c400820202019d01c000820202019e01be00820202019b01bb008200000000000000000000000000000000000000000000000000000000000000000202020202020202020201a801b40082020201aa01b000820000000000000000020200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020202000202050002020501eb008202021701e6008202021c01e5008202023101dd008202023401db008202023e01d7008202024601d3008202024b01d1008202025001cd008202025601c9008202025701c800820000000000000000000000000000000000000000000000000000000000000000000000000000020202000202060000000000000000000000000000000000000009ae00 (by decide) ⟨36, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b64 (w : C1) (x : C2) (y : C3) (z : C4) : CB ⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨37,1,true⟩,⟨53,2,true⟩,⟨71,2,true⟩],101,4⟩ :=
  MK (.nil) 37 929 0x02021001fb008202021501f9008202022301f4008202022f01f0008202023601ed008202023f01e9008202024701e5008202024901e4008202025301de008202025501dc008202025701da0082000000000000000000000000000000000000000000000000000000000000000000000000000000000202020002021b01f8008202022001f7008202022d01f2008202023901ed008202023f01eb008202024801e6008202024f01e3008202025201e1008202025b01db008202025d01da008202025f01d8008200000000000000000000000000000000000000000000000000000000000000000000000000000000020202020202090281008202021801fd008202022b01f7008202023101f5008202024801ed008202024c01ec008202025601e7008202025e01e3008202026401e0008202026b01dc008202026f01d8008202027001d7008202027601d1008202027801d0008202027a01ce008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002024c01ef008202025b01e9008202025e01e8008202027001e0008202027201de008202027b01da00820202018001d600820202018301d300820202018901d000820202018701cc00820202018b01cb00820202019001c6008200000000000000000000000000000000000000000000000000000000000000000000000000000000000002026401e6008202026701e4008202027801dc008202027a01db00820202018101d700820202018501d300820202018a01d000820202018d01cc00820202019101c900820202019201c800820000000000000000000000000000000000000000000000000000000000000000000002027201df00820202018201d700820202018301d600820202018a01d200820202019001ce00820202019201cb00820202019301c800820202019501c500820202019701c30082000000000000000000000000000000000000000000000000000000000000020202020202019701c800820202019801c400820202019c01c200820202019e01be00820202019c01bb008200000000000000000000000000000000000000000202019e01c00082020201a101be00820202019b01bb00820000000000000000000000000202019b01bb00820202019e01b700820000000000000000020201a501b500820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000079e00 (by decide) ⟨50, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b65 (w : C1) (x : C2) (y : C3) (z : C4) : CB ⟨(P3 2 true [⟨53,2,true⟩,⟨67,1,false⟩]),167,4⟩ :=
  MK (.nil) 40 995 0x02020202020202020202020202020202020205f002dd0082020205b302d900820202058102d60082020204be02d200820202049302cc0082020203e002ca0082020203ab02c100820202038d02bd0082020202f302b80082020202e402b40082020202d702b30082020202c902af0082020202c102ad008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020202020202020202020202020202058b02d10082020204dd02cd0082020204b602cb00820202048102c70082020203df02c10082020203b502bf00820202038902b70082020202ef02b30082020202d902af0082020202cc02ab0082020202c102aa0082020202b402a60082020202ad02a400820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020202020202028401eb00820202129d02ec0082000002020202020205ae02d10082020204af02c300820202048c02bf0082020203ef02bd0082020203c602ba0082020203ab02b400820202038902b30082020202e502ab0082020202cf02a70082020202bd02a30082020202b202a00082020202a8029f00820202029d029b008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020202020202020204bd02c20082020203e102b50082020203c802b10082020203b102af00820202039202ac0082020202fc02a70082020202e102a60082020202c4029f0082020202b2029b0082020202a302980082020202990294008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020202020204ac02bf0082020203d502b20082020203bd02af0082020203a702ad00820202038902aa0082020202f402a50082020202db02a40082020202be029d0082020202ad029900820202029e02960082000000000000000000000000000000000000000000000000000000000000000000000000000000000000020202020202020202d402920082020202c702910082020202b5028e0082020202a8028a0082020202970289008200000000000000000000000000000000020202bf028e0082020202ae028b0082020202a10287008202020291028600820000000000000000000000000202020202020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007e000 (by decide) ⟨83, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b66 (w : C1) (x : C2) (y : C3) (z : C4) : CB ⟨(P3 2 true [⟨53,2,true⟩,⟨67,1,false⟩]),137,4⟩ :=
  MK (.cons (b65 w x y z) (.nil)) 60 1202 0x020231c80985008202023bb1078a008202023d8006e70082020240f006910082020243cd05cf0082020245e405ab00820202438504fe0082020249cb04d90082020239e704ce008202024cb704a0008202024df204980082020202020202020202020202020202020dba03a8008202020a8203a50082020207c403960082020206b5038f0082020205cf038800820202059903820082020204ed03800082020204be02fa0082020204a602f60082020203fe02f40082020203bf02ec00820202039b02e200820202039102e000820202038702de0082020202ee02dc008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020237019d00820000000002020600020202024b9204ed008202024ce904c3008202024e9704ac008202020202020201e402890082020250e103ed0082000000000202020201f202810082020253df03c6008200000000020202020202020201f801ef008202020b970389008200000202020208b4038000820202078402fa00820202069e02f30082020205b102f00082020204c902e600820202049102e00082020203e502da0082020203cc02d50082020203b602d400820202039e02cf00820202039202cc0082020202fc02cb0082020202d802c50082020202c202bd00820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002024ff1049c0082020202020202020201f002840082020253d603d00082000000000202020201f601fc008202022bee03ae008200000000020202020202020201f101ea00820202089c02f6008200000202020206cf02ee0082020205de02e900820202059902e20082020204cb02e00082020203fe02d60082020203d302d10082020203b002cc00820202039c02c700820202038b02c60082020202f702c20082020202ed02bf0082020202db02be0082020202bc02b800820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020202020202020201f701ff00820202549a03b80082000000000202020201fc01f70082020231d70399008200000000020202020202020201e801e60082020206cd02e6008200000202068102e10082020205c402df0082020204f302db0082020204c002d400820202048402d20082020203c802c90082020203a502c400820202038902c00082020202f802bb0082020202e902ba0082020202d902b60082020202d002b40082020202c102b20082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009af00 (by decide) ⟨68, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b67 (w : C1) (x : C2) (y : C3) (z : C4) : CB ⟨[⟨3,4,true⟩,⟨5,3,true⟩,⟨37,1,true⟩,⟨53,2,true⟩,⟨67,1,true⟩],241,4⟩ :=
  MK (.nil) 44 941 0x020202fc03e500820202038603df00820202039103da00820202039403d400820202039f03d30082020203a603cd0082020203aa03ca0082020203ab03c90082020203b703c10082020203bc03b60082020203c303b40082020203c003b20082020203c503af0082020203c903a60082020203c703a20082020203c6039c0082020203cb039b0082020203c603990082020203be03950082020203ad03910082020203a0038e008202020395038b008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202020202020202020203cd03b30082020203d003b00082020203d103af0082020203d703a70082020203da039d0082020203dc039b0082020203df03990082020203db03970082020203d5038e0082020203bf038b0082020203b003850082020203a8038400820202039c038200820202038d02fe0082020202fe02fa0082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020203d403ab0082020203d803aa0082020203dc03a30082020203e003990082020203da03960082020203d703950082020203df03920082020203cb038a0082020203b503860082020203a6038100820202039f038000820202039402fd00820202038402fa0082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202020203dc039e0082020203d603950082020203de03920082020203e303910082020203dd038e0082020203c103860082020203ac038200820202039d02fd00820202039602fb00820202038b02f90082020202fc02f60082000000000000000000000000000000000000000000000000000000000000000000000000000000000202020203da03820082020203d103810082020203b802fe00820202039e02f600820202038b02f30082020202fd02ed0082020202f702ec00820000000000000000000000000000000000000000000000000202020203af02fb00820202039602f300820202038302ef0082020202f602ea0082020202ef02e900820000000000000000000000000000000000000202020202ee02e50082020202e102e0008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007aa00 (by decide) ⟨120, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b68 (w : C1) (x : C2) (y : C3) (z : C4) : CB ⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨37,1,true⟩,⟨53,2,true⟩,⟨67,1,true⟩],181,4⟩ :=
  MK (.cons (b67 w x y z) (.nil)) 68 1124 0x02021104bd008202021c04bb008202024e04af008202026904a900820202018104a2008202020196049c00820202019c049a0082020201b004940082020201bc04910082020201c2048f0082020201db04860082020201f703fa00820202028003f600820202028203f500820202028a03f200820202029e03e70082020202a303e30082020202af03dc0082020202b203da0082020202b403d80082020202bb03d40082020202bd03cf0082020202c403cb0082020202c703c70082020202cb03c50082020202cb03c10082020202d003bd0082020202d203bb0082020202d403b60082020202d503b100820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202020002021f04bf008202023804b9008202024404b7008202025a04b2008202027904ab00820202018204a90082020201ac049e0082020201c304970082020201d804910082020201ea048b0082020201f004890082020201ff048400820202028a048000820202028c03fe0082020202a303f50082020202ba03ea0082020202bf03e70082020202c203e50082020202c603e20082020202d903d80082020202d903d30082020202e503cd0082020202e603cb0082020202e803c90082020202eb03c50082020202f203c00082020202ec03bc0082020202f403b90082020202f803b70082020202fa03b30082020202fc03af0082020202f803ad0082020202f703a800820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020202020202020201f304920082020201fb049000820202028b048b0082020202a104840082020202a204820082020202c103f80082020202d403f20082020202e203ec0082020202ed03e70082020202ee03e50082020202fa03e000820202038103dc00820202038503db00820202039103d200820202039f03c80082020203a303c50082020203a103c30082020203a203c00082020203ab03b70082020203ad03b30082020203b503ad0082020203b203ab0082020203ae03a90082020203b103a50082020203b403a10082020203b6039d0082020203b6039a0082020203aa039800820202039b039500820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020202020202020200000000000000000000000000000000000000000000000000000000000000000000000008e100 (by decide) ⟨90, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b69 (w : C1) (x : C2) (y : C3) (z : C4) : CB ⟨(P3 2 false [⟨53,2,true⟩,⟨67,1,false⟩]),127,4⟩ :=
  MK (.cons (b66 w x y z) (.cons (b68 w x y z) (.nil))) 74 1717 0x000000000202020002020200000002020200020202000202020202022204950082020230049000820202460489008202024a048700820202510484008202025c0480008202026a03fa008202027303f6008202027c03f200820202018103f000820202018903ec00820202019303e700820202019703e400820202019f03e00082020201a803da0082020201aa03d90082020201b203d30082020201b203d20082020201b703cf0082020201b803cd008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020228049f0082020234049b0082020239049a008202024404960082020265048b0082020272048600820202018303ff00820202018803fd00820202018f03fa00820202019703f60082020201a403f10082020201ab03ed0082020201b303e90082020201b803e60082020201be03e20082020201c503de0082020201c903db0082020201d003d60082020201d803d10082020201da03d00082020201df03ca0082020201e003c90082020201e203c60082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020504b1008202021504ad008202021d04ab008202023f04a1008202026904950082020272049100820202780490008202020180048c00820202019e04810082020201a903fd0082020201b803f50082020201bd03f40082020201c103f10082020201cb03ed0082020201d503e70082020201db03e30082020201e203e00082020201e503dd0082020201ea03d90082020201f103d50082020201f403d20082020201f903ce00820202028003c80082020201ff03c700820202028603c200820202028803c100820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202020000000202020002020000000000000000000000000000000000000000000000000000000000000000000000000000020217e610910082020221b40eea0082020223e40dbf008202022fe109c500820202319b09870082020236cb07f4008202023ac80789008202023ccd06d1008202023fc2068c0082020242b405d600820202439105c600820202458005840082020247a604f900820202489004e50082020247b404dc0082020249c904ac008202024ab00487008202024ae303fd008202024a8f03f8008202020202020225a603de0082020210de03cc008202020c8803c20082020209c203b90082020208b003b10082020207c203af0082020206d603a70082020206a203a30082020205ce03a10082020204d80397008202020498038a00820202048703870082020203f703850082020203cf03820082020203aa02f900820202039202f500820202038202ef0082020202fb02ee0082020202f002ec00820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202279c0c8c008202022aa80b980082020234bb08aa00820202378307fa008202023af90787008202023fb806b100820202418d068300820202448c05ca00820202468e059c0082020246cb058f00820202489004d60082020235f104cd0082020249a204bb008202024bd004b3008202024c9b0489008202020202020202020202020211b803c4008202020b8a03b40082020208e803ab0082020207b003a30082020206d6039c00820202068e039a0082020205c603930082020205a1038f0082020204e5038d00820202048d03840082020203dc02f80082020203ce02f60082020203c102f40082020203a102f100820202038302e80082020202ef02e50082020202e202e000820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000db200 (by decide) ⟨63, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b70 (w : C1) (x : C2) (y : C3) (z : C4) : CB ⟨(P3 2 false [⟨53,2,true⟩,⟨67,1,false⟩]),103,4⟩ :=
  MK (.cons (b69 w x y z) (.nil)) 99 1318 0x0000020205b610af008202020cf310880082020211a70fef0082020216ec0fcb008202021c8e0faa008202021db90f9f0082020223e40c9400820202258e0bd50082020226f90ae90082020228940aba008202022da308e40082020230ab07d80082020231bc07b30082020232a607a20082020233b5078300820202349b06da0082020233e406cd0082020235fd06960082020236d205fa0082020236ea05e10082020237d905cb0082020237a405c40082020237fb05b100820202379505a50082020238b3059f0082020237bb05850082020238ab04e60082020237a104df008202022eb604db0082020216f004d4008202020ee504bd008202020bdb04b4008202020a9504a70082020209c704a40082020208db04a00082020207e3049900820202078604900082020206c5048a00820202069604840082020205ee04810082020205be03fc00820202059a03f50082020204fb03f20082020204d303ec0082020204bb03e50082020204a603e400820202049303dd00820202048703dc0082020203fa03d90082020203ed03d60082020203dd03d30082020203d003cf00820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020301cc008202020701cb008202021001c7008202021901c3008202021d01c1008202022401be008202022901bb0082000000000000000000000000000000000000000000000000000000000202060002020a01c9008202020d01c7008202021601c3008202021e01c0008202022301be008202022801ba008200000000000000000000000000000000000000000000000002020600000002020200020202000202038a10dd0082020206da10cd00820202168510850082020218ce0ff7008202021fc10fbd0082020225970cc90082020228b10ba0008202022cf509e60082020230d308df00820202328908b90082020235cb07a80082020237cb07910082020238d806e700820202399506d4008202023cd505f8008202023fae05b500820202408b05a3008202023fc4059a008202023fc9058a0082020240db04f40082020241b504ed008202023bde04cf00820202418e04bf0082020242ab04b10082020241e604a40082020241a804a00082020226bf0495008202021bfd048d0082020212b4048a008202020b9503fa0082020208db03e700820202089303e20082020207d503e00082020206c603db0082020205d503cd00820202059303c70082020204e903be0082020204d703bd0082020204bc03b900820202049b03b50082020203fe03af0082020203e903ab0082020203d903a70082020203ca03a50082020203b703a10082020203a9039d0082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000aa300 (by decide) ⟨51, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b71 (w : C1) (x : C2) (y : C3) (z : C4) : CB ⟨(P3 2 false [⟨53,2,true⟩,⟨67,1,false⟩]),97,4⟩ :=
  MK (.cons (b70 w x y z) (.nil)) 106 1289 0x0000020204f61088008202020af30fe5008202020ccd0fda0082020214d50fa50082020215df0f9b0082020218c60f870082020219d90efd008202021fde0d980082020224c40aee0082020226970aa60082020226e50a860082020227fe09cb0082020229b508ff0082020229d308e8008202022bd60889008202022cc407d9008202022dab07b0008202022ebb078c008202022ef80781008202022fcf06e2008202022f9406cf00820202309506c60082020230ce069e00820202318b05f000820202319e05e40082020231dc05de00820202318c05d40082020231dd05b20082020230eb05a6008202022cee0593008202022384058f0082020219e9058800820202138504ff008202020f9704f3008202020d8104ea008202020bd304e2008202020acb04dd0082020209b504d60082020208cf04cd0082020207fc04c800820202079804c00082020206e004b70082020206b204b500820202068804ac0082020205ef04ab0082020205d304a60082020205ba04a300820202059a049e00820202058104990082020204f504960082020204eb04950082020204d004920082020204b3048b0082020204a30486008202020495048400820202048703ff008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202020002020200020206e2109c008202020bb010830082020211c10fdf0082020216c20fbd0082020218a10fb2008202021fa00ea20082020220b40dcc0082020222f70cbb0082020223ec0bfd00820202299909eb008202022cfc08bd008202022eb00891008202022dfd07fc008202022ff907d700820202319207a60082020231af07970082020232da06d60082020232f806b60082020234c406990082020234b605ff0082020234ec05f700820202358b05e100820202359805d30082020235ff05cd0082020235fa05af0082020235fd058c0082020235a405840082020234f904ff0082020233da04f700820202179104de0082020210b204d4008202020dc104c5008202020cba04c3008202020b8704bd0082020209cc04b60082020208c004ac0082020207e304a50082020207a2049f0082020206eb049b0082020206aa04950082020205fb048e0082020205d2048b00820202059e048400820202058103fc0082020204e703fb0082020204cf03f40082020204c003f30082020204b003ef0082020204a003ec00820202048c03e90082020203fd03e40082020203f603e20082020203ef03e100820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a8600 (by decide) ⟨48, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b72 (w : C1) (x : C2) (y : C3) (z : C4) : CB ⟨(P3 2 false [⟨53,2,true⟩,⟨67,1,false⟩]),79,4⟩ :=
  MK (.cons (b71 w x y z) (.nil)) 143 908 0x0000020202000202060000000202400ee30082020201ba0edb0082020205e30eb60082020208850ea0008202020a880e8b008202020bf60df7008202020cbd0df0008202020e990ddd008202020f940dd0008202020fce0dca0082020211eb0dac0082020214ba0d850082020215880cfa0082020215b10cf50082020215e30cea0082020217d20cc70082020218900cb90082020219a30bf00082020219bb0bdd0082020219e60bba008202021a9c0b89008202021ad00ace008202021b890aa7008202021bb20a83008202021bcf09ed008202021be709ce008202021c8809a8008202021cad0997008202021cca08f6008202021ccc08d1008202021cbb08ca008202021cd008aa008202021cbf08a4008202021d970893008202021cf50888008202021d9a07f8008202021da207e4008202021d8207db008202021dae07d6008202021dac07ce008202021cce07b5008202021bf507a6008202021b9f079e008202021acc0791008202021a89078a0082020218f907810082020215af06ef0082020211f306ec008202020f8206d4008202020dd106cd008202020cc006c1008202020be506bb008202020bae06b5008202020afc06b2008202020aa406ac0082020209d806a30082020209a6069d00820202098706980082020208ea06960082020208c206910082020208a3068c00820202089206890082020207ec06870082020207b705fe00820202079d05f700820202079105f60082020206fe05f30082020206e805ef0082020206da05eb0082020206c305ea0082020206ab05e200820202069d05e000820202068b05dd0082020205f505d80082020205e005d30082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020202000000000002020600000000000000000000000000078900 (by decide) ⟨39, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b73 (w : C1) (x : C2) (y : C3) (z : C4) : CB ⟨(P3 2 true [⟨53,2,true⟩,⟨61,1,false⟩]),181,4⟩ :=
  MK (.nil) 43 1113 0x0202469003f50082020245b303ee0082020246e803e2008202020202020201cf01e50082020216d603a600820000020210f6039f008202020dcd039c008202020aaa03960082020208d9038d00820202078f038a0082020205e202fe00820202058b02f70082020204c902f10082020204a502eb00820202048702ea0082020203e602e40082020203d402e10082020203b702e000820202038702d80082020202eb02cf0082020202e302cd0082020202dc02cc0082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020202020202020202020cad038e008202020ab7038800820202098803850082020207be02ff0082020206cb02f70082020205d202f50082020204e102ea0082020204a402e40082020203f502de0082020203da02d90082020203c302d80082020203aa02d300820202039d02d000820202038502cf0082020202e002c80082020202c902c00082020202c202be008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020202020202020bb1038a0082020209dd03840082020208c3038100820202078f02fb0082020206a602f40082020205b702f10082020204cd02e600820202049502e10082020203e802db0082020203ce02d60082020203b902d50082020203a102d000820202039402cd0082020202fd02cc0082020202d902c50082020202c302bd00820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202020202020202059c02d60082020204ed02d30082020204ae02cf00820202048502c90082020203d502c70082020203a202bf00820202038502ba0082020202ec02b60082020202de02b20082020202d102b10082020202c302ad0082020202bb02ab0082000000000000000000000000000000000000000000000000000000000000000000000000000000000000020204d002cf00820202049702cb0082020203f102c50082020203c402c300820202039502bb0082020202f902b60082020202e202b20082020202d502ae0082020202c902ad0082020202bb02a90082020202b402a700820000000000000000000000000000000000000000000000000000000000000000000000000000020202020202020202ef02af0082020202d802ab0082020202c502a70082020202ba02a30082020202af02a20082020202a4029f0082000000000000000000000000000000000000000000000202020202ac029c0082020202a20299008200000000000000000202029b0295008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008d600 (by decide) ⟨90, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b74 (w : C1) (x : C2) (y : C3) (z : C4) : CB ⟨(P3 2 true [⟨53,2,true⟩,⟨61,1,false⟩]),163,4⟩ :=
  MK (.cons (b73 w x y z) (.nil)) 56 955 0x02023afe05f6008202023d9005bf008202023f810593008202023ea80586008202023aa904cf00820202428204c50082020242fb04b40082020242e104ac0082020243a304830082020231cd03e40082020244e803db00820202449b03d700820202348f03ce008202021ae303c3008202020ff503c0008202020ab803b00082020208b403a700820202078b03a00082020206b803980082020205f503960082020205b1039000820202058e038c0082020204d6038a00820202048103810082020203d202f50082020203c502f30082020203b902f100820202039a02ee0082020202fc02e60082020202e902e20082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002023ec0059d00820202409b04f40082020240dd04e80082020243b404b600820202439804ae0082020244a0049e00820202448904970082020244e603f10082020244af03d300820202020244a503c7008202021ab303bf0082020211ec03b5008202020ca203b20082020208de03a30082020207a2039b0082020206a103930082020205df038d0082020205aa038a0082020204f203840082020204d503800082020204a602ff0082020203dd02f60082020203b402ec0082020203a902e900820202039e02e700820202038202e50082020202e802dd0082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020238ef04ce0082020242a904c40082020244bb04970082020243e0048f0082020245bc04810082020244e303fb0082020202020202020218b003b2008202020fc603ac008202020c9003a20082020209a2039f00820202078c039100820202068c038a0082020205af03830082020204fe02fd0082020204d602fb0082020204aa02f500820202049402f20082020203ee02f00082020203b302e800820202039002de00820202038702dc0082020202fe02db0082020202e602d80082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202000000000000000000000000000007b800 (by decide) ⟨81, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b75 (w : C1) (x : C2) (y : C3) (z : C4) : CB ⟨(P3 2 true [⟨53,2,true⟩,⟨61,1,false⟩]),137,4⟩ :=
  MK (.cons (b74 w x y z) (.nil)) 81 1343 0x020209830fe70082020216cc0fa20082020218f40f95008202021f980e970082020224a40bda0082020227a40ac6008202022ba609a1008202022def08a8008202022f8d08860082020233e507810082020234b606ec0082020235e706c50082020235a206b40082020239ae05de008202023b8d05a0008202023b8e058e008202023acc0586008202023c9104f7008202023cc404e2008202023c8404dc008202023cb204bf008202023dc004b1008202023cfc04a3008202023cf70497008202022fbd0493008202021ab904880082020215830481008202020f8f03fe0082020209ee03ef0082020207f303dc0082020207b703d800820202078303d500820202068a03d10082020205a703c30082020204ed03be0082020204c803b50082020204b803b400820202049f03b100820202048103ac0082020203e703a70082020203d403a30082020203c5039f0082020203b7039d0082020203a6039900820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002021601a5008202021801a4008200000000000002020600020202022d8e08e70082020231c607e40082020233d607a100820202368606d00082020238da0690008202023a9105fd008202023ce705b1008202023c9605a5008202023de6058e008202023d9705830082020236c204cd00820202419e04a40082020241ff04980082020241b504930082020241e104890082020241ce03fb0082020242cf03f6008202021dce03e20082020211c803d8008202020cd303ce008202020adb03c50082020209ab03c200820202088a03ba0082020207be03b60082020206c903b30082020205ab03a80082020204da039b0082020204c403970082020204b103950082020203ff03920082020203d203880082020203b603840082020203a302fd00820202039b02fc00820202038e02fa0082020202fe02f60082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020235d606f50082020237b206c0008202023abf05fe008202023ca805c9008202023dad05ba00820202408204fa00820202409404f000820202408b04dc008202023fb804d30082020242a804a40082020243d0048100820202448303f70082020243b703f20082020242a303e90082020243a503dc008202021ea403d8008202020f9503c7008202020b9c03bd0082020208fe03b50082020207fb03ad00820202079703aa0082020206b403a3008202020684039f0082020205b6039d0082020204c7039300820202048b03860082020203fa03830082020203eb03820082020203c502ff0082020203a102f500820202038b02f20082020202fb02ec0082020202f402eb0082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000abc00 (by decide) ⟨68, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b76 (w : C1) (x : C2) (y : C3) (z : C4) : CB ⟨(P3 2 true [⟨53,2,true⟩,⟨61,1,false⟩]),127,4⟩ :=
  MK (.cons (b75 w x y z) (.nil)) 92 1113 0x020206960fed0082020208f10fe00082020210940fb90082020216a40f94008202021a810efd008202021ec40dfe0082020222e70bf700820202248e0bb20082020229aa09b6008202022aa50990008202022bd508cc008202022cc008ae0082020230d007a10082020233a406bf0082020233ce06a50082020234da06980082020234ee06820082020235df05e300820202369605da00820202378105b10082020237a9059b008202023785058800820202389804f70082020238be04f10082020238ac04e20082020237c504d900820202379304d400820202239d04c00082020212d404a700820202109f04a1008202020eb6049e008202020af704980082020208d504860082020207c103fe0082020206ec03f40082020206c803f200820202069303ee0082020205d603e80082020205a303e10082020204fe03dc0082020204e203d70082020204ca03d40082020204ac03d000820202049503ca00820202048103c80082020203e703c30082020203d703bd0082020203c803bc0082020203bb03b60082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020dae0fce008202020ff70fc10082020216df0f9b008202021cca0ef6008202021fdb0dcc0082020224aa0bc300820202288e0a8c0082020228d609da008202022cfa089e008202022e9908810082020230b507cd0082020230dd07b50082020234c506c40082020236fb05f40082020237e105de0082020237a205d40082020238bd05c100820202388105a7008202023999059f0082020237f404fc008202023a8f04ea0082020239c404da008202023af704cb008202023ac004c600820202399e04b9008202023ab504b1008202022a9b04ad0082020210fc049b008202020bf10485008202020aee0480008202020a8203fd00820202089903f80082020206ed03e700820202068e03e10082020205d403d70082020205bc03d600820202059703d20082020204ea03cd0082020204c503c70082020204a903c200820202049503be00820202048203bb0082020203eb03b70082020203d903b20082020203c903b00082020203b403ac008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008d600 (by decide) ⟨63, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b77 (w : C1) (x : C2) (y : C3) (z : C4) : CB ⟨[⟨3,4,true⟩,⟨5,3,true⟩,⟨37,1,true⟩,⟨53,2,true⟩,⟨61,1,true⟩],241,4⟩ :=
  MK (.nil) 48 1134 0x02022d03fc008202024303f6008202025703f0008202026903eb008202026f03e900820202018003e400820202018903e000820202018e03de0082020201a203d60082020201bc03cb0082020201c303c80082020201c603c70082020201cc03c40082020201dd03ba0082020201e003b60082020201ec03b00082020201eb03af0082020201f103ac0082020201f503a90082020201fb03a40082020201fd03a1008202020282039d008202020284039b00820202028703980082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202020202020202020201d003c80082020201d803c50082020201da03c30082020201e903bb0082020201fd03b100820202028103ae00820202028303ad00820202028603aa00820202029303a1008202020299039e00820202029f039800820202029d03960082020202a103940082020202a403910082020202a1038c0082020202a703890082020202a9038600820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020201e303c00082020201e603be0082020201f303b700820202028503ad00820202028b03aa00820202028a03a800820202028f03a600820202029b039d00820202029c03990082020202a203930082020202a603920082020202a603900082020202a1038c0082020202ad03880082020202ae038500820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202020201fe03b200820202028f03a800820202029303a500820202029203a400820202029803a10082020202a003980082020202a503950082020202a5038f0082020202a3038e0082020202ab038b0082020202ad03880082020202b103840082020202b4038100820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202020202aa03940082020202ab03930082020202a703910082020202b303880082020202b503850082020202bb02ff0082020202bb02fe0082020202ba02fc0082020202bf02f8008200000000000000000000000000000000000000000000000000000000000000000202020202ad038d0082020202b903840082020202bc03810082020202bf02fb0082020202bd02fa0082020202be02f80082020202c102f5008200000000000000000000000000000000000000000000000000000202020202c202f60082020202c302f10082020202c102f00082020202c502ee00820000000000000000000000000000020202c502ed0082020202c302ec0082000000000000020200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008eb00 (by decide) ⟨120, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b78 (w : C1) (x : C2) (y : C3) (z : C4) : CB ⟨(P3 2 false [⟨53,2,true⟩,⟨61,1,false⟩]),113,4⟩ :=
  MK (.cons (b76 w x y z) (.cons (b77 w x y z) (.nil))) 106 1400 0x000002020200020204d40fcd008202020aa30fab008202020c810fa00082020213be0eec0082020214c00ee20082020217920ecf00820202189d0ec6008202021df50d970082020222b90aee0082020223ff0aa60082020224c90a850082020225da09ca00820202278608ff0082020227a208e800820202299708880082020229ff07d9008202022adf07b0008202022be7078c008202022ca00781008202022cf306e2008202022cbb06cf008202022db506c6008202022dea069e008202022ea405ef008202022eb605e4008202022ef005de008202022ea405d4008202022ef105b2008202022e8605a6008202022cbb05930082020222fb058f0082020219e4058800820202138204ff008202020f9504f2008202020d8004ea008202020bd204e2008202020aca04dd0082020209b404d60082020208ce04cd0082020207fc04c800820202079704c00082020206e004b70082020206b104b500820202068804ac0082020205ef04ab0082020205d304a60082020205b904a3008202020599049e00820202058104990082020204f504960082020204ea04940082020204d004920082020204b3048a0082020204a30486008202020495048400820202048703ff00820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020200020202000000020202000202020002020202000000000000000002020200000002020200020202020003ea008202020e03e5008202021803e1008202022103dd008202022703db008202022f03d7008202023a03d2008202023e03d0008202024703cb008202025203c6008202025303c5008202025c03bf008202025e03be008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202020002021a03ee008202022603ea008202023903e3008202023c03e1008202024303df008202024d03db008202025803d5008202026003d2008202026703ce008202026d03cc008202027303c8008202027a03c3008202027f03c100820202018603bd00820202018d03b700820202018c03b6008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202020202020202060484008202021c03fe008202022203fc008202023603f7008202024203f3008202024703f1008202026103e900820202018003de00820202018703da00820202018b03d900820202019303d60082020201a803cc0082020201b103c80082020201bd03c10082020201be03c00082020201c303bd0082020201c903ba0082020201d003b50082020201d503b10082020201d803ae0082020201dc03ac0082020201dd03a80082020201e403a40082020201e603a200820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202020002020202020200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000af500 (by decide) ⟨56, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b79 (w : C1) (x : C2) (y : C3) (z : C4) : CB ⟨(P3 2 false [⟨53,2,true⟩,⟨61,1,false⟩]),101,4⟩ :=
  MK (.cons (b78 w x y z) (.nil)) 124 1505 0x00000202048d0ef8008202020adb0ec4008202020cc90eb4008202020dbf0eac008202020f9e0e9c0082020211c20e8500820202129a0dfd0082020215be0dd90082020217920dc50082020218d40db10082020219fa0d9e008202021a880d93008202021ba50ca9008202021c960bec008202021cac0bd0008202021e8d0ad5008202021fe709d3008202021ff509b400820202209109a50082020220b009890082020221d208b600820202218608980082020222c207eb0082020222cc07e30082020222e107d300820202238407bd00820202239307a20082020223ac078f0082020223b306fe0082020223c106f30082020223a406e400820202239b06d10082020223d806c800820202239406b700820202229306a400820202219a06a0008202021fc7068f008202021afb068c0082020216ee06820082020213f505fc0082020210f705f4008202020f8605e9008202020ea205e3008202020dca05e1008202020c8905dc008202020ad005ce0082020209f805c50082020209ad05c10082020208ec05b90082020208bb05b50082020207f005af0082020207be05a500820202078105a30082020206c2059500820202069f05910082020205ff058a0082020205ea05860082020205dc05820082020205cf05810082020205b704fd0082020205a104f700820202059204f400820202058904f000820202058004ef0082020204f304ec008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202020000000000020201bc0f9e0082020209ab0ee6008202020fc00eb200820202119c0ea20082020212900e9a0082020213e10e8a0082020215f20df30082020216c60dec0082020219ab0dc8008202021af90da1008202021c970caa008202021dc70bc8008202021dfe0baa008202021eee0adb008202021f9e0aad008202021ffc0a9700820202219c09b80082020222c608d100820202238e08b80082020222f108ac0082020223d108960082020224ad07d20082020224cc07b90082020224f70794008202022585078d0082020225a306ff0082020225be06ed0082020225ac06d60082020225e606c700820202259a06b80082020225db06af0082020225ef06a200820202258e0691008202022482068a00820202218505fb0082020219c405eb0082020214fe05e80082020211eb05d90082020210a305d6008202020ed705ce008202020db405c8008202020bfe05c1008202020b8105b7008202020acb05b3008202020a9a05b10082020209aa05ac0082020208b905a000820202088005980082020207cf05950082020207a3058e008202020782058a0082020206ce05850082020206aa04fc0082020205fe04fb0082020205d004ee0082020205b504ea00820202059d04e400820202058d04e000820202058204dd0082020204f904dc0082020204e604d8008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020206000000020206000000000000000000000000000bde00 (by decide) ⟨50, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b80 (w : C1) (x : C2) (y : C3) (z : C4) : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,true⟩,⟨53,2,true⟩,⟨61,1,true⟩,⟨83,1,true⟩],449,3⟩ :=
  MK (.nil) 146 913 0x020208c40ba60082020208ff0b9a00820202099e0b930082020209aa0b900082020209bc0b8a008202020a900af8008202020abb0aed008202020acc0ae7008202020ae50adc008202020b860ad6008202020ba30ace008202020bcc0abf008202020bd60abc008202020c900aa6008202020caa0a9e008202020cc60a93008202020cd00a8c008202020ce20a85008202020cdc0a83008202020ce909fc008202020cf509f1008202020d9109ea008202020d9609e4008202020d9009e2008202020da109dc008202020d9709d6008202020db209d2008202020db409d0008202020dc309c4008202020db409ba008202020dcb09b9008202020dc009b5008202020dd609af008202020dc609aa008202020dda09a8008202020dd5099d008202020de1099a008202020dd10995008202020de6098e008202020de80986008202020de208ff008202020de608f7008202020de108f1008202020dc408ec008202020dad08e7008202020d9108e4008202020cf208de008202020cdd08da008202020cc308d7008202020caa08d1008202020c8608ce008202020bd808c4008202020baf08be008202020b9608b6008202020b8108b4008202020aec08ae008202020ae208ac008202020ad808aa008202020ac508a8008202020a9f08a2008202020a8308990082020209fa08970082020209f108960082020209d708930082020209be088b0082020209b608890082020209ae088700820202098e08850082020208ef07fa0082020208e007f70082020208cb07f30082020208b607ee0082020208a807e900820202089d07e700820202088f07e40082020207fa07e10082020207e707da0082020207dd07d8008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000078e00 (by decide) ⟨224, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b81 (w : C1) (x : C2) (y : C3) (z : C4) : CB ⟨(P3 2 false [⟨53,2,true⟩,⟨61,1,false⟩]),83,4⟩ :=
  MK (.cons (b79 w x y z) (.cons (b80 w x y z) (.nil))) 141 1044 0x0202440cc00082020201b10cb30082020202970ca60082020202d70c9e0082020203b20c920082020204a20c820082020204d90bfa0082020205bd0beb0082020206ae0bd90082020206c50bd60082020207a50bc40082020207bc0bc10082020207ec0bb70082020208940bb000820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202020000000000020206000000020201fe0ed90082020203820ed10082020204fd0ec10082020207d20ea90082020208c00ea2008202020ca10dfd008202020e970de80082020210850dd40082020211d30dc00082020212900dba0082020213bc0da70082020214b60d9b0082020214ed0d950082020216ce0cf80082020218ea0cd20082020219a70cb70082020219bb0c9d008202021a800bed008202021bb60ae2008202021bd40ab1008202021cd309ea008202021cbe09dd008202021cfe09c4008202021dbb09a2008202021dd008f9008202021def08dd008202021ea108c3008202021ea308b3008202021de7089c008202021eaa0881008202021ede07f4008202021ede07db008202021edf07c0008202021f8e07bb008202021f9507a2008202021fa5079e008202021fa20790008202021efe0788008202021ec906fc008202021de306ec008202021db206e5008202021d8106e2008202021c8506db0082020217ce06c80082020214bb06bc00820202129006b60082020210a506ab008202020f8706a6008202020da6069e008202020c9b0690008202020aff068e0082020209eb05fb00820202099c05f50082020208d805ec0082020208ab05e700820202089005e20082020207f605e00082020207c705db00820202079d05d300820202078105cf0082020206ef05ca0082020206df05c90082020206c705c50082020206b505c10082020206aa05be00820202069305bd0082020205f305b50082020205e205b00082020205da05ae0082020205ce05ac0082020205c005a90082020205b705a60082020205a805a500820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000089100 (by decide) ⟨41, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b82 (w : C1) (x : C2) (y : C3) (z : C4) : CB ⟨(P3 2 false [⟨53,2,true⟩]),59,5⟩ :=
  MK (.cons (b63 w x y z) (.cons (b64 w x y z) (.cons (b72 w x y z) (.cons (b81 w x y z) (.nil))))) 50 1057 0x020202020000020202000202000000000202020000000202020202020101f8008202020401f7008202021401f0008202022001e9008200000000000000000000000000000202020002020501fe008202021101fa008202021c01f6008202022001f4008202022e01ee008202023001ec008202023501ea008202023701e9008202024301e20082000000000000000000000000000000000000000000000000000000000000000002020b01fd008202021301fa008202021f01f6008202022901f2008202022c01f0008202023a01ea008202023b01e9008202024001e6008202024201e5008200000000000000000000000000000000000000000000000000000000000000000202010281008202021101fc008202021e01f8008202022601f5008202023101f0008202023a01ec008202023c01eb008202024801e5008202024a01e4008202024e01e1008202024f01e0008200000000000000000000000000000000000000000000000000000000000000000000000000000202020202023601f0008202024101ec008202024701e9008202025001e5008202025601e1008202025801e0008202026101da008202026101d9008202026601d70082000000000000000000000000000000000000000000000000000000000000000002024c01e7008202025101e5008202025901e1008202025f01dd008202026101dc008202026901d6008202026a01d5008202026b01d300820000000000000000000000000000000000000000000000000000000002025a01e0008202026101dd008202026601d9008202026801d8008202026e01d2008202027101d1008202027101cf008200000000000000000000000000000000000000000000000002026601da008202026901d6008202026b01d5008202027201cf008202027301ce00820000000000000000000000000000000002026f01d2008202027101d1008202027701cc008202027901cb0082000000000000000000000000020202027c01c700820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020500020205000000020206000000000002020200020206000000020202000202060000000000000000000000000000000000020206000000020202000202060000000000000000000202020202020501e8008200000000000002020200020202020c01f9008202021901f5008202022101f2008202022b01ed008202023401e9008202023701e8008202024301e2008202024501e1008202024801df008202024a01dd0082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020500000000000000000000000000089e00 (by decide) ⟨29, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b83 (w : C1) (x : C2) (y : C3) (z : C4) : CB ⟨(P3 2 false []),45,6⟩ :=
  MK (.cons (b15 w x y z) (.cons (b38 w x y z) (.cons (b46 w x y z) (.cons (b82 w x y z) (.cons w (.cons x (.cons y (.cons z .nil)))))))) 136 860 0x020200000000000000000000020204000202040000000202180aa5008202023b0a9e00820202710a9200820202018f0a8b0082020201ad0a850082020201b60a820082020201d209fc0082020201fd09f100820202029609ea0082020202ad09e40082020202b509e20082020202cb09dc0082020202e009d60082020202ee09d20082020202f509d000820202039c09c40082020203b909ba0082020203bf09b80082020203ca09b50082020203db09af0082020203ea09aa0082020203ec09a800820202048c099d008202020493099a0082020204a009940082020204b3098e0082020204c609850082020204d308ff0082020204e408f70082020204f108f00082020204fc08ec00820202058308e700820202058708e400820202059508de00820202059908da0082020205a108d70082020205ac08d10082020205aa08ce0082020205c008c40082020205c608bd0082020205d408b50082020205d408b40082020205dc08ad0082020205df08ac0082020205df08aa0082020205e308a80082020205ec08a20082020205f508990082020205f808970082020205f608960082020205fb08930082020205fc088b00820202068308880082020206850887008202020685088500820202069007fa00820202068c07f700820202069307f300820202069607ed00820202069b07e900820202069707e700820202069907e400820202069f07e100820202069f07d900820202069c07d7008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020600000002020200020206000000020202000202060000000000000000000000000000000000000000000202040002020400000000000000000000000000000000000000000006d900 (by decide) ⟨22, rfl⟩ (by decide +kernel)
theorem target_gH3_closed (w : C1) (x : C2) (y : C3) (z : C4) : CB ⟨(P3 2 false []),45,6⟩ := b83 w x y z
end OddWeirdSubproblems
open OddWeirdSubproblems
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R3_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro ⟨h1, h2, h3, h4⟩
  change rawFangClosedBelow [(3, 4, true), (5, 2, false), (37, 1, false)] 45 6 (10 ^ 21)
  exact box_closedBelow_iff_raw.mp (target_gH3_closed (box_closedBelow_iff_raw.mpr h1) (box_closedBelow_iff_raw.mpr h2) (box_closedBelow_iff_raw.mpr h3) (box_closedBelow_iff_raw.mpr h4))
